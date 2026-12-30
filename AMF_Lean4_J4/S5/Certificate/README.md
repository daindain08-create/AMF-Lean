# What does the 39-seed certificate prove?

The input is a snapshot of one experiment, the v1 copier in S5. No network or third-party libraries are used. Run from this directory.

```sh
python3 -IB encode.py
python3 -IB encode.py --lean
```

The first command regenerates FixedCopy.lean in memory and checks exact bytes. The second also compiles Menu.lean and FixedCopy.lean using the Lean 4.33.1 installation specified in S1, in temporary storage. The parent command with --lean also regenerates the measured copy tables, a distinct task. The three standard axioms propext, Classical.choice and Quot.sound occur in the reported dependencies of FixedCopy.minimum39. The computation uses decide +kernel.

For the 38-seed experiment see ../../S6/FixedCopyV2.lean. The two proofs share Menu.lean and use different output collections.

## Translation of the data

The unit of cost is an original ID. A nonnegative integer encodes a monitored set with a distinct bit for each name. A row is a goal–profile code and one such mask. FixedCopy.lean lists the codebook in comments. The class includes the goal, so a witness from another goal cannot be used. Menus are tagged with different IDs even when their rows agree.

- S1/data/proofs.csv supplies 85 old rows. S5/data/runs_crea.csv gives 135 reuse or extension routes and the 133 accepted outputs of the single copy attempt on each route. All 268 entries are included, even when several can meet the same request. An unsupported attempt adds no entry.
- S5/data/by_goal.csv supplies one proposed selection. Its optimality column is not used as a premise. The chosen subset has 39 entries. The proof also reads the old rows as 39 obligations, taking both registered rows at n23 and one row at each of the 37 other nonempty goals.
- The generator uses the measured data and Proof.inc to make the fixed instance. A mistake in the translation or missing declaration bodies would require separate checks. The Lean theorem takes these integer codes as given.

## Proof objects

Menu.cover_iff proves the coverage criterion for arbitrary predicates on name indices. If no output support is contained in a given old support at the same class, prohibit every bit outside that old support. This is a separating ban. Conversely, a contained support works whenever the old one did.

FixedCopy.upper39 proves that the proposed 39 entries are in the pool and cover all old positives. For the lower bound, every individual seed serves at most one of the 39 chosen obligations under this criterion. Menu.lower bounds the number of obligations served by the length of the seed list, including lists with repetitions. FixedCopy.lower39 and FixedCopy.minimum39 finish the proof. Counting the 512 optimal subsets, measuring changes in old negatives, and checking the control or v2 procedures are separate computations. None is an assumption needed for the minimum.

## 日本語

Menu.lean は、公理集合と題を一致させた上で、出力の監視集合が元の監視集合に含まれることを使い、全ての旧「可」を満たす条件を証明する。FixedCopy.lean は旧85本の全てについて、選んだ39本からそのような出力が得られることを確認する。下限用には n23 の元の2本と、他の非空37題から各1本を選ぶ。この39件のうち、1本の生成元が上の条件を満たせるのは高々1件である。したがって39本未満では足りない。抽出、符号化、証明を作る手続き自体の正しさ、512案という組合せの計数はこの定理の外にある。

## Optional negative controls / 任意の反証テスト

Run `python3 -IB controls.py` here. This first requires the unaltered instance to pass, then compiles two intentionally altered versions in temporary directories. The test accepts only the expected negative decisions. The altered files are discarded.

1. Replace grind at n23 by a second copy of omega in the proposed list. Its length stays 39 but upper39 fails the coverage check.
2. Give omega an additional hypothetical output with the support of the copy of grind at the three-axiom profile. The one-obligation bound in lower39 now fails. This edit changes the available outputs. It does not produce a new Lean proof of the n23 goal from omega.

元の証明が通った後で、一時ファイルだけを変更する。①選択した39本のうち n23 の grind を omega の重複に置き換えると、旧「可」の被覆検査が失敗する。②生成元 omega に grind の複製と同じ監視集合の出力を仮に与えると、「各生成元は下限用の要求を高々1件しか満たせない」という検査が失敗する。どちらも、意図した判定だけが失敗したことを確認する。②は出力表に仮の行を加えたテストであり、新たな証明生成手順は示さない。
