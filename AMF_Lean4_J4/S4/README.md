# S4 · Can new proofs reproduce the old answers?

The input remains the 85 registered proofs in S1. For each proof p and each strictly larger axiom profile t observed at the same goal, the experiment constructs a new local proof. It passes references to the missing axioms as arguments to a function returning that proof. A fresh declaration has its own ID. The original entries in S1 remain unchanged.

## Recheck

Use the top-level command in README.md, or work in this directory with S1 next to it. With a trusted copy and Python 3.10 or later, the following commands require no network. The final line needs the preinstalled x86-64 Linux release of Lean 4.33.1 with commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.

```sh
python3 -IB check.py
python3 -IB recheck.py
python3 -IB kcheck.py
python3 -IB check.py --lean --jobs 3
```

- check.py validates the fixed S1 inputs listed in S1-inputs.sha256. Its table check enumerates the survivor sets obtainable by allowing or forbidding each monitored name. For each goal it examines every subset of the registered pool. Empty goals have minimum zero and one optimal choice.
- recheck.py computes the same counts by a separate implementation. It uses only S1 to derive them, then compares with all three S4 tables. The test uses inclusion on supports. For each support that could witness an earlier YES, the new collection needs a support inside it with the same requested profile. Necessity follows by banning the complement. The reverse comparison detects added positives.
- kcheck.py enumerates 256 set families over three names at each of four ban limits. It tests the bound in English §6.3 and its counterexample for equality of counts versus equality of selections. This finite check supplements the paper proof.
- With --lean, check.py loads Selection.lean and Coverage.lean, checks the reported axiom dependencies of five theorems and calls extend.py. Each of 50 cases runs in a fresh Lean process. We compare the generated table byte for byte with data/terms.csv. We check the type, proof term, reported axioms, monitored names and absence of references to registered IDs. The scripts create temporary files and run trusted local code. The browser shows records from this experiment. No Lean process runs inside it.

## Interpretation and fields

- **data/terms.csv** contains 50 strict extensions. A dash denotes an empty set. The seed identifies a script in S1. The fresh_id identifies a new term. The requested and added fields identify the resulting set and the references added. actual_D is the observed projection. type_sha256 refers to the type representation. It is not a proof hash. The selected_seed values yes, tie and nonminimal account for 35, 3 and 12 extensions. We use the lexicographically first representative of each distinct minimal monitored set.
- **data/classes.csv** has one row per observed goal and exact axiom set. All 70 classes retain all earlier positive answers under extension. In 32 classes there is also a new positive. They consist of all 19 absent from the 51 seeds and 13 of the 51 still represented. Each of the 32 has at least one single-name ban witnessing the change. The one_ban and seed fields show one such example. The class count is distinct from the number of requests.
- **data/subpools.csv** contains 40 goal-level rows. The columns bans, exact, both, gen and cover count the minimum IDs for bans alone, exact profiles alone, both under fixed registration, both with extension allowed on each side, and coverage of the original YES answers with extension. Columns beginning n_ count optimal choices. feasible_subpools counts all seed subsets reproducing both YES and NO from the original pool when extensions are allowed on the retained side. For 24 goals this count is zero.

## Formal scope

The results cover_iff, gen_iff, no_extra_iff, replay_iff and cannot_replay in Coverage.lean concern the set model. For the combined conclusion the retained set lies in the original pool, every observed profile is allowed, all reported axioms are monitored, and monitored-set inclusion implies axiom-set inclusion. The experiment satisfies the last two conditions by projecting onto the three standard axioms. Exact tags use a fixed canonical order. Every subset of monitored names can be banned. An eligible extension is allowed even when the requested profile is already present.

The model assumes the new monitored set is the union of the seed set and the requested profile. The fifty measured terms meet this assumption under S1. A different extractor, an updated environment, a policy permitting extensions only on certain requests, or an audit requiring an original named ID can change the answer.

## 日本語での確認

和文5〜8頁に対応します。登録済みの表はS1に残し、補完した50本はS4に別のIDで記録しました。上記の最初の3行は保存表と紙上の議論の有限例を検査します。最後の行は5定理を検査し、50本を再生成します。S3の「補完比較」で参照できるのは内蔵資料の記録です。

補完後に新しく「可」が生じた24題32組は、一つの合成データに対する事後の観測です。過去の「可」をすべて満たすことと、過去の「不可」も含めて保存することを区別してください。命題2は集合の関係を扱います。任意のLean環境で同じ補完ができることや、証明にその公理が数学的に必要なことは示していません。
