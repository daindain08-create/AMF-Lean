# S6 · One retained ID per solved goal

AMF for Lean 4 · J4 · Proposition 3, the v2 experiment and the fixed minimum

**Result.** For each of the 38 goals with a registered success, the v2 procedure can answer all previously feasible requests from one retained ID. A request names a goal, an observed exact axiom profile and an arbitrary set of forbidden L6 names. Each output must come from a seed at that goal. The empty ban therefore requires at least one retained seed per nonempty goal. The 38-ID count excludes generated declarations, storage bytes and replay time. The two goals with no registered success, n05 and n24, require no seed under this objective.

## Reproduction

Keep S1, S4, S5 and S6 together. Run from S6 in a trusted local copy. Use Python 3.10+ with assertions enabled. The second command requires the x86-64 Linux release in S1/lean-toolchain, Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, on PATH. Set the worker count from 1 to 4.

```sh
python3 -IB check.py
python3 -IB check.py --lean --jobs 3
```

- The first command checks archived records, regenerates tables in memory and verifies the v2 certificate encoding in both directions. It cannot establish that Lean produced the recorded terms.
- The second repeats those checks, compiles the two S6 proofs with their prerequisites, reruns five n23 controls and measures all 135 v2 routes in separate Lean processes. It uses temporary directories. The scripts use local files and make no model calls or network requests.
- Run the top-level `review.py --lean --js` with Python to include the earlier attempts, v1 and control experiments, v1 certificate, S6 and both browser tests. In the browser the copy comparison uses recorded results.

## Five procedures on the same inputs

Each of the three copying procedures makes one copy attempt per eligible route, after optional extension. The original 85 direct and 50 extended outputs remain available. An unsupported copy adds no output. Counts retain duplicate support patterns when the outputs differ by provenance.

| Policy in data/by_goal.csv | Outputs | Minimum IDs | Optimal sets | Classes with a new YES |
|---|---:|---:|---:|---:|
| registered | 85 | 71 | 256 | 0 |
| extend | 135 | 51 | 32 | 32 |
| plain | 246 | 42 | 512 | 62 |
| crea (v1) | 268 | 39 | 512 | 67 |
| v2 | 270 | 38 | 512 | 67 |

All 70 classes are pairs of a goal and an observed exact axiom profile. A class counts once if any ban that originally had no witness now has one. The last column is invariant across optimal sets for each procedure. A positive count matters for reproducing previous NO decisions. By construction every feasible set still covers every previous YES.

1. `compare_all.py` enumerates 230 goal-local subsets per procedure, including empty selections. To cover each old row at the given profile, at least one available support must be a subset of the old support. The complement of that support is a separating ban if coverage fails. The script compares all five summaries with the retained S5 predictions. The label `ideal` there corresponds to the hypothetical support now realized by v2.
2. `verify_v2.py` uses a separate calculation. It closes the single-name blocking masks under union to enumerate all possible ban effects. It also decodes the Lean inputs using the S5 codebook. It checks 85 seed IDs, 270 outputs, 316 name indices, 70 classes and both bound witnesses. `encode_v2.py` reconstructs the file in memory from the CSV records and S5/Certificate/Proof.inc, then compares the bytes.
3. For every pair of optimal selections, v2 preserves every v1 YES. A strict gain occurs in exactly eight classes across n12, n14, n23, n26 and n39. A single ban on Nat.add_pos_right witnesses each difference. Dropping candidate_n23_grind maps the 512 v1 optima bijectively to the 512 v2 optima.

## Formal statements and empirical premises

`AxiomSupport.lean` imports the S4 results. Write a(q) for a registered proof's axiom profile and D(q) for its monitored support. Assume a(q) ⊆ D(q), no output drops an axiom of its seed and each seed p can realize support exactly t at every observed profile t containing a(p).

- `cover_iff_axiom_bans` identifies the feasible retained sets for positive coverage with exact profiles and arbitrary monitored bans, and for preserving every answer under axiom-only bans without exact profiles. These request languages differ.
- `cover_iff_represents` gives the equivalent condition of representing each inclusion-minimal axiom profile.
- If all outputs also contain their reported axioms in their supports, `answer_iff` gives the answer for a covering selection. A request passes exactly when its ban avoids t.
- `change_iff` characterizes classes gaining at least one YES. Under the inclusion assumption above this happens exactly when no old support at that profile equals t. The three unchanged classes have empty profiles at n07, n10 and n16.

All four general statements compile without axiom dependencies. `check_axioms.py` checks the empirical premises on the fixed records and counts the choices independently from the least profiles. Every nonempty goal here has a least profile. The abstract result allows several incomparable minimal profiles.

`FixedCopyV2.lean` uses S5/Certificate/Menu.lean. Its theorem `FixedCopyV2.minimum38` uses propext, Classical.choice and Quot.sound. The upper witness consists of 38 registered IDs. The lower witness contains one old row for each of the 38 nonempty goals. No seed can supply two of those rows. The theorem concerns encoded rows. Matching them to measured Lean declarations, assigning numeric codes and extracting the monitor projection remain separate checks.

## Measurement and controls

`copier_v2.lean` is a fragment inserted by the runner. It uses the S5 selector, traces references toward monitored names and can copy a single non-nested inductive declaration with its constructors. It strips autoParam wrappers and simplifies the panicWithPosWithDecl expression in the copied terms. Mutual and nested inductives are outside this implementation's scope.

`strict.py` shares the S5 term generator and S1 graph exporter. It checks process status, source and target types, kernel rechecking of both roots, exact reported axioms, graph completeness and the L6 projection. Fresh declarations are checked for unexpected kinds, unsafe flags and sorry. References to registered IDs and to the temporary seed root are rejected in either root's dependencies. Only after all 135 routes have run does the script compare them against S5/data/runs_v2.csv and the measured count table. All 135 copied outputs have L6 support equal to the requested profile, including grind at n16 and n17. This is a claim about a projection of names. Other dependencies remain.

`causal_n23.py` instruments a temporary S1 probe. Starting from omega extended to three axioms, restoring either of the two autoParam annotations on the type of LawfulGetElem.mk reproduces the complete v1 set of 44 names. Removing both leaves three. The printed path uses V for a value edge, T for a type edge and S for a structural reference. A route through the annotations, string handling and arithmetic explains why Nat.add_pos_right was observed. A path in the graph alone does not establish mathematical necessity.

At the **three-axiom** profile, v1 can answer the ban on Nat.add_pos_right via grind. At the **two-axiom** profile, grind is ineligible and neither v1 output from omega avoids the ban. Under v2, retaining only omega suffices at both profiles.

## Data guide

| Relative path | Contents |
|---|---|
| ../S5/data/runs_v2.csv | 135 measured routes. `base_D` and `actual_D` are supports before and after copying. A dash denotes an empty set. |
| data/by_goal.csv | 40 rows per policy. Includes local minimum, optimum count, lexicographically first optimum, all-size full-replay count and changed profiles for that first optimum. |
| data/coverage_v2.csv | One copied witness per original proof using the first optimum. The 85 rows reference 38 distinct seeds. |
| data/differences.csv | Eight differing classes. Each space-separated name is a separate singleton ban working for every pair of optima in its row. Fourteen names work in all eight rows. |
| data/strict_counts.csv | Per-route measurements including the copied root. The `copies` field counts addDecl calls and `new_names` counts new constants in the environment. These differ on 23 routes. |
| data/n23.csv | Five three-axiom controls. The first two flags refer to getElem! and getElem? annotations on the constructor. The last flag denotes detection of the named theorem. |

For the n23 omega extension, v2 makes 598 calls and adds 600 names, including 599 reachable from the copied root. One inductive call also registers a constructor and a recursor. This distinction does not change the retained-ID minimum.

## Provenance

CREA contributed the v2 copying procedure, measurement records and fixed certificate during internal review. The three files copier_v2.lean, ../S5/data/runs_v2.csv and FixedCopyV2.lean are preserved byte for byte. SERA supplied the general Lean statements, strict replay, controls and cross-checks. The calculations share the original synthetic data and components of the Lean pipeline. They provide an internal replication on the supplied cases. No success rate on other projects or independent external validation is inferred.

## 日本語の手引き

上のコマンドをS6内で実行する。1本目は保存表と符号化の検査。2本目ではLeanによる証明の検査、n23の対照実験5条件、v2全135経路の再測定まで行う。旧版と対照も含めた検査には、親フォルダーで `python3 review.py --lean --js --jobs 3` を使う。

- 38本は後で使う登録IDの数。題をまたいで共有せず、従来の「可」を保つ。複製後の補助宣言や保存容量は別に数える。
- 各題の選択例は data/by_goal.csv の v2 行、旧85本に対する具体的な代替は data/coverage_v2.csv で確認できる。
- v1とv2で新しい「可」がある組は同じ67組。禁止名ごとに比較すると、5題8組でv2がさらに多くの要求を満たす。data/differences.csv に並ぶ名前は一つずつ禁止する。
- n23では3公理指定のとき、v1で必要だった2本目をv2で省ける。2公理指定では、同じ禁止名に対してv1の「不可」がv2の「可」に変わる。追加処理598回、新定数名600個、根から到達する新定数名599個の区別は data/n23.csv にある。
- 「公理だけ」はL6で監視される名前の範囲に限る。命題3は仮定付きの一般結果である。固定例の38本の最小性、抽出された記録、実際の再測定は個別に検査する。

## Optional negative controls　／　負例の点検

Run `python3 -IB controls.py` in S6 with the specified Lean version. The original certificate must pass. In scratch copies, replacing the n23 omega seed with grind leaves a two-axiom request uncovered. A second artificial edit gives the n23 seed an output at a different goal, invalidating the bound of one obligation per seed. The script requires each edited proof to fail at its intended decision. These edits test the encoded proof and introduce no new experimental route.

元の38本の証明が通ることを確かめたうえで、n23の保存元を取り違えた場合と、題をまたいで出力できるよう符号を変更した場合に、別々の箇所で検査が失敗することを確認する。
