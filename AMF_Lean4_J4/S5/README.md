# S5 · Control and v1 copying after optional extension

This retrospective test uses the same 40 synthetic goals and 85 registered scripts as S1. A seed is the ID of a retained script for a particular goal. A request fixes one axiom profile observed at that goal and bans any set of L6 monitored names. For each policy, minimize the number of seeds that can answer every request for which the original pool had a witness. A policy may make previously infeasible requests feasible. An audit of the historical record needs to distinguish those outcomes.

## How J4 uses this experiment

S5 preserves the control and v1 experiments. The historical label `crea` refers to v1. S6 measures v2, the revised procedure contributed by the same collaborator. Its route table lives here as `data/runs_v2.csv` and is checked by `../S6/check.py`. For v2 use S6/data/by_goal.csv. The old `ideal` row below is a prediction kept for reproducibility. The measured v2 result agrees with it on all 135 routes. Proposition 3 explains the agreement with Table 2 of the paper.

## Findings

| Policy in CSV | Seeds | Optimal ID sets | Changed classes out of 70 | Goals with a change | Goals with no exact replay |
|---|---:|---:|---:|---:|---:|
| registered | 71 | 256 | 0 | 0 | 0 |
| extend | 51 | 32 | 32 | 24 | 24 |
| plain | 42 | 512 | 62 | 37 | 37 |
| crea | 39 | 512 | 67 | 38 | 38 |
| ideal | 38 | 512 | 67 | 38 | 38 |

Changes refer to the lexicographically first minimum selection per goal. A class is one goal paired with one exact axiom profile. Count the class once if at least one ban turns an earlier NO into YES. The final column instead examines every selection at that goal, including nonminimal selections, for equality of all answers in both directions. The unit of cost is a retained original ID. The number of generated helpers, storage size and run time are separate quantities.

- **registered** offers each retained proof at its original profile. It cannot add a YES.
- **extend** also offers direct reuse or the S4 unused-argument construction for each observed profile containing the original one, even when a registered proof already has the requested profile.
- **crea** adds the checked results of applying the reviewer's copier once to each direct or extended term. The original routes stay available. The copier can duplicate relevant definitions and theorems under fresh names, redirect references, and simplify two expression forms involving autoParam and panicWithPosWithDecl. It does not remove reported axioms. A failed copy adds no route.
- **plain** tests the same traversal with the two expression rewrites disabled. This control has its own success set. A failure can prevent copying a route that succeeded under the other implementation.
- **ideal** is a conditional calculation. Suppose every eligible route can realize exactly the requested axioms as its monitored set. Each nonempty goal here has a least axiom profile, so one seed per such goal would suffice. This calculation imposes exact profiles and arbitrary L6 bans. Proposition 3 shows that the feasible retained sets coincide with those for axiom-only bans under its stated assumptions.

### A two-request lower bound for v1

Each of 38 nonempty goals needs a seed even for the empty ban. At n23, the grind seed cannot supply the two-axiom profile of omega. The omega seed can supply all three axioms, but banning Nat.add_pos_right blocks both its extension and the copy of that extension under crea. The original grind proof survives. Thus n23 needs two seeds. One seed suffices at each of the other 37 nonempty goals, as witnessed in data/coverage.csv. The goals n05 and n24 have no registered success.

At n20, both copiers reduced the monitored counts for S, G, T and S+ from 5, 17, 15 and 7 to 1, 3, 3 and 3 respectively. This example illustrates the effect of monitoring names. Under extend alone, the S seed already suffices at n20.

## Replication

From this directory use a trusted copy with S1 and S4 in the same parent directory. The first command uses Python 3.10+ and the supplied records. The second also needs the Linux x86-64 Lean 4.33.1 release specified in S1 on PATH. Set jobs to 1 for a serial run. The scripts use local inputs and execute the supplied code without installing software.

```sh
python3 -IB check.py
python3 -IB check.py --lean --jobs 4
```

The script checks inputs.sha256, regenerates the three comparison tables in temporary storage and compares them byte for byte with the supplied tables. The Lean option additionally regenerates both run tables in temporary storage, using a fresh process for each of 135 routes per copier. The 135 routes comprise 85 direct attempts and 50 strict extensions. The generator keeps the S1 target check and uses S1's Probe.lean to check the roots with the Lean kernel and extract the reference graph. It requires the archived target representation, requested axiom set and original L6 projection before copying. Checked copies must have the same type and profile, and neither route may depend on a registered ID or refer back to the temporary seed root. A successful copy may retain monitored theorem names.

| Copier | Only axioms monitored | Theorem names remain | Unsupported |
|---|---:|---:|---:|
| crea | 112 | 21 | 2 |
| plain | 111 | 0 | 24 |

For crea the two unsupported attempts encounter Lean.Grind.OrderedRing.mk at n16 and n17 (grind). For plain the unsupported attempts encounter ByteArray.IsValidUTF8.intro. The checker requires the specific recorded error on the specific route and verifies the base term even when the copy fails. An unsupported row has empty copies and actual_D fields. A successful empty monitored set is written with a dash. An unexpected failure stops the check.

## Reading the records

- data/runs_crea.csv and data/runs_plain.csv record seed, requested profile t, original or extended support base_D, status, addDecl call count copies (including root), measured support actual_D and diagnostic comment.
- data/by_goal.csv has 40 rows per policy. It records local minima, numbers of optimal selections, the first optimal selection, number of exact replays at any size, and changed classes for the first optimum.
- data/coverage.csv links every old ID to a witness under each policy. Check that profiles match and witness_minus_original is empty. Where possible the table prefers reuse or extension to a copy.
- data/one_seed_objections.csv gives a failed request for each singleton selection at a goal needing multiple seeds.
- compare.py enumerates 230 goal-local subsets per policy. Each old proof must have a new witness at the same profile whose monitored set is contained in the old set. If none exists, banning all monitored names outside the old set separates the two pools.
- verify.py reads the same observations independently. It enumerates all ban effects by taking unions of single-name blocking masks, compares all 200 goal-policy rows, and checks both directions of the 39-seed bound. The two calculations share measured inputs and do not constitute an external replication.

## The 39-seed certificate

The additional proof in Certificate/ uses the measured CREA outputs. To check the encoding from S5, run `python3 -IB Certificate/encode.py`. Add `--lean` to compile the two Lean files and check the reported dependencies. The full command in the parent README already includes both steps. The minimum proof and copy replay are separate tests.

## Provenance and scope

CREA_J2_check_copy.lean is the unmodified code supplied with the internal J2 review by CREA (Claude). Its standalone examples are separate from the experiment. The J3 harness in run_copy.py extracts the selector and copying procedure, constructs both variants and scores outputs using S1's L6 filter. The selector used to decide what to copy is distinct from the scoring rule. In particular, S1 includes all reported axioms and uses an identifier filter on selected theorem names. Newly created helper names lie outside that filter. Measurement depends on the available declaration bodies and structural references in the fixed environment. No statement is made about arbitrary proof synthesis, other copiers, iteration, a different order of operations, or changes to the monitored namespaces. The team carried out this check internally. See the package NOTICE.md before distribution.

---

## 日本語での確認

**以前「可」だった要求をすべて満たす**という条件で、元になる登録済みIDの最小数を比べた。合成40題のうち38題に成功例がある。要求は各題で観測した公理集合への完全一致と、L6で監視する名前の任意の禁止である。補助宣言の本数や保存容量は費用に含めない。

登録済みだけなら71本、公理参照の補完も許せば51本。各候補を直接使うか補完した後、複製を1回試し、成功した経路も選べるようにした。式の簡約を省く対照では42本、CREAのv1では39本が必要だった。S5の ideal は当初の予測を検算用に残した行。S6でv2を実測し、135経路で要求公理だけが監視集合に残り、最小38本となった。v2の測定表はこのフォルダーの data/runs_v2.csv にある。検査は S6/check.py で行う。

v1では n23で grind だけを残すと、omega の2公理に一致する証明を供給できない。omega だけを残し、3公理を要求して Nat.add_pos_right を禁じると、補完版とその複製版の両方が失格になる。元の grind は通る。従ってこの題には2本が要る。他の非空37題には各1本で足り、計39本である。n20は複製によって監視名が減る例だが、補完だけで既に1本で足りる。

上表の変更組数は、各題で辞書順最初の最適案を選んだとき、少なくとも一つの禁止で「不可」から「可」に変わる題・公理集合の組数である。CREAのv1では70組中67組に変化がある。後から作った合格例には固有の来歴がある。登録当時の可否を調べる場合は記録を区別する。

上の1行目のコマンドは保存表を検査する。2行目はさらに、指定版Leanで直接利用85経路と補完50経路を各方式で再実行する。v1の135件のうち112件は監視名が公理のみ、21件には定理名が残り、2件は複製器の未対応箇所に達した。対照では111件が公理のみ、24件が未対応。未対応は複製成功に数えず、元の経路は残す。検査は一時領域で行い、保存表を上書きしない。

最上層の検査では、さらに Certificate/encode.py で入力を照合する。Leanを指定すると、定理 FixedCopy.minimum39 の上下限を検査する。対象は記録済みの有限な選択肢。268件には元の135経路と成功した133複製を含む。
