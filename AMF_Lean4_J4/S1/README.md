# S1 · Which proofs should we keep?

AMF for Lean 4 · J4 · Interactive supplement 1.2  
IHATOV RESEARCH LAB, Japan

## Try to break the selection

Open AMF_Lean4_J4_S1.html locally in a browser with JavaScript. No account, server, model or network access is needed. The displayed results use the frozen L6 observations. No proof is compiled in the browser.

1. At n20, keep G only and ban And.left. The original pair allows T. Keeping only G loses the answer. Reverse the choice and ban And.right. Select both proofs and ban both names. The correct outcome is now an empty set even before storage.
2. At n25, try to defeat T alone. Its monitored names are a subset of G’s. All bans tolerated by G therefore also allow T. Each proof uses the same three axioms. The additional S proof uses only propext and is ineligible for this exact request.
3. Open Explore 40 goals. Each storage rule applies before the displayed request. Rows show retention and eligibility separately. The first-per-profile rule uses CSV order. Edit individual IDs to test a custom store at the current goal. The n34 example shows two simultaneous bans defeating a choice that works under all singleton bans. The controls have no persistent storage.
4. Under Vary the monitors, remove And.right and then restore it. The scope of allowed future bans changes while the exact axiom labels stay fixed. The four switches vary the four names distinguishing G from T at n20. The other 312 names remain in scope. The separate Python analysis enumerates additional scopes.

## Reproduce the evidence

Run the following commands from S1. Tested on Linux with Python 3.12.16, using its standard library. Python 3.10+ is needed for bit counts. Keep assertions enabled. Install the specified Lean toolchain in advance. The required release is leanprover/lean4:v4.33.1, Linux x86-64 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Use trusted copies only. Lean code executes locally.

| Command | Question |
|---|---|
| `python3 verify.py` | Which subpools cover all complementary bans? Compare expected.txt. |
| `python3 crosscheck.py` | Do 40 statements, 85 proof rows, scripts, attempt flags, 71 separating bans, local integer labels and 70 Lean guards match? Are all nonempty survivor masks covered? |
| `python3 sensitivity.py .` | How many optimal stores exist? Which names are decisive? What if at most one ban is allowed? |
| `python3 sensitivity.py . --details choices.csv` | Which ID choices are possible in each goal? Supply a new path. |
| `python3 design/build.py` | Do the display sources and data yield the attached HTML byte for byte? Without --write this changes nothing. |
| `node check.cjs` | Does the embedded policy logic give the expected decisions? This optional check uses Node 18+ without packages. |
| `python3 theory.py` | Do Selection, Single, Pair, Profile, CheckRows, Basic, Witness and Exact compile? CheckRows uses 70 finite guards. Witness exercises two monitored names in RC1. |
| `python3 attempts.py` | Which of the original 240 tactic scripts pass in the six diagnostic batches? The accepted IDs, order and tactic text must agree. |
| `python3 replay.py n20` | Do the three successful n20 scripts pass separately with matching type digests, axiom sets and monitored names? |
| `python3 replay.py --jobs 2` | Repeat the isolated checks for all 85 successes. Use --jobs 1 for lower memory. |

The parent directory has a single entry point named review.py. Its default mode audits the listed files and the counting studies including S4–S6. Run with --lean for the Lean stages and --js for both apps. Local checksums require an independently trusted copy to establish origin.

## Data and formal boundary

The research team designed 40 finite goals and six templates. data/goals.csv records each target. data/attempts.csv records whether the corresponding template succeeded. A failure records the outcome of a bounded attempt, not a disproof. data/proofs.csv lists the 85 successes, canonical axiom names and a fixed monitored dependency projection. Each (goal, action) is one ID. A dash denotes an empty set. Axiom labels are independent of the display filter.

The monitored projection includes the reported axioms. The other names are restricted to selected theorems reachable from the value but absent from the target closure. The exact namespace and identifier filter is NAMES in replay.py. The RC1 example instead uses its full traversal with two named bans. data/scripts.json contains the successful scripts. data/types.json holds the SHA-256 digests of the Lean type representations from the archived L6 matrix. These depend on the toolchain. data/origins.txt identifies these inputs. The sorted per-goal labels in lean/CheckRows.lean correspond to the same projection. data/witnesses.csv gives a complement ban for each chosen joint representative and all equivalent IDs.

The abstract results assume the supplied sets and labels. Pair.lean handles a shared goal and one class. It proves the criterion for one witness to suffice, the two-direction criterion for needing both and preservation of inclusion by projection. Profile.lean applies the finite result within each class. Proof checking, extracting a projection, matching a message and preserving a named proof remain distinct tasks.

## 日本語の手引き

AMF_Lean4_J4_S1.html を開き、右上の「日本語」で切り替えます。内蔵した記録を使うので、インターネットも本人の研究サイトへのアクセスも不要です。

- n20 では片方だけを残すと、もう一方が必要になる禁止条件があります。n25 は T を選び直せば1本で足ります。
- 「全40題を調べる」で公理集合、禁止名、保存方法を変えられます。n05 と n24 は元の6手順で成功がなかった命題です。
- 「監視範囲を変える」は、将来どの名前を禁止できるかの実験です。現在の禁止を実際に指定する操作と区別してください。
- 展開先の最上層から `python3 review.py` で記録を照合し、`python3 review.py --lean` で240件の再試行と85本の個別検査まで進めます。検査を実行する際は信頼できる資料を使用してください。

本数は固定した命題ごとのID数です。必要なバイト数、登録外の証明、上流の監査表示の一致は検証の範囲外です。配布条件は最上層の NOTICE.md を参照してください。

## J4 controls

S1 always restricts its answers to registered candidates. The extra files do not add a row to the original 85. To compare new terms with the original answers, use S3's separate comparison tab or inspect S4. Run `python3 optional.py` for the propext-only extension to the bans-only portfolio, the small-class counts, and the effect of single-name restrictions. The Lean test in `lean/Exact.lean` repeats the n20 comparison in a fresh environment with an additional exact-profile filter after RC1. It operates on four explicitly supplied terms. S3 works offline on recorded evidence.

S1の表は登録済み候補だけが対象です。追加で作った証明を含む場合との比較には、S3の「補完比較」とS4を使います。S1のExact.leanは、n20で禁止条件と公理完全一致を別々に検査するための制御例です。
