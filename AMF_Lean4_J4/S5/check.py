"""Check two post-review copy menus against S1. Optionally replay all 270 attempts."""
import argparse
from hashlib import sha256
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true', help='Regenerate both 135-row copy records.')
    parser.add_argument('--jobs', default=3, type=int, choices=range(1, 5))
    args = parser.parse_args()
    if sys.version_info < (3, 10) or not __debug__:
        raise SystemExit('Use Python 3.10+ without -O.')
    for line in (ROOT / 'inputs.sha256').read_text(encoding='utf-8').splitlines():
        digest, path = line.split('  ', 1)
        if sha256((ROOT / path).read_bytes()).hexdigest() != digest:
            raise ValueError('Unexpected input ' + path)
    with tempfile.TemporaryDirectory() as wd:
        out = Path(wd)
        data = ROOT / 'data'
        if args.lean:
            import run_copy
            run_copy.regenerate(args.jobs, out)
            data = out
        import compare
        compare.check(data, out)
        for name in ('by_goal.csv', 'coverage.csv', 'one_seed_objections.csv'):
            if (ROOT / 'data' / name).read_bytes() != (out / name).read_bytes():
                raise ValueError('Recomputed table differs from ' + name)
        import verify
        verify.check()
    print('PASS S5 support and ban-mask checks.' +
          (' Lean replayed 270 copy attempts.' if args.lean else ' Recorded tables only.'))


if __name__ == '__main__':
    main()
