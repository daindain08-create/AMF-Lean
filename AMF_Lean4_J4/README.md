# Which Lean proofs should a maintainer keep?

AMF for Lean 4 · J4 · Electronic supplements S1–S6  
dinastand research team · IHATOV RESEARCH LAB, Japan · 29 December 2026

## Start with the 38 retained IDs　／　38本の内訳から読む

Open **AMF_Lean4_J4_Appendix.pdf**. Its first page explains the test. Its two tables identify a representative for every solved goal and give all nine interchangeable alternatives. Choose one per row with a representative. This describes all 512 optimal sets for v2. Index.csv contains the same choices. Each ID joins the prefix candidate, goal and action with underscores. The app in S3 is identical to the standalone HTML.

**最初に AMF_Lean4_J4_Appendix.pdf を開く。** 2〜3頁で、どの証明を残せるかを全40題について確認できる。元の登録IDを1本ずつ残す38題のうち、9題は2本のどちらでもよい。残る2題では固定した6手順で成功例がなかった。命題の真偽については結論できない。日本語論文は同名のHTML版も収録した。

| English text | 日本語版 | Reader materials |
|---|---|---|
| §§4–6, 11 | 3〜6、14頁 | S1 · 40 goals, 240 attempts, 85 scripts, 71 representatives. Bilingual interactive example. |
| §§9–10, 12, Appendix C | 15〜17、20頁 | S2 · Recount of coded observations on migration, repair and proposals. |
| Appendix B | 13、19頁 | S3 · Offline application, tests, sample JSON and embedded local exporter. |
| §§7–8.2 | 7〜8頁 | S4 · Proposition 2, extensions and changed decisions. |
| §§8.3–8.4 | 9〜10頁 | S5 · Control and v1, 39-ID certificate and the three copy measurement tables. |
| §§8.3–8.6 | 9〜12頁 | S6 · v2, Proposition 3, four general lemmas, 38-ID certificate and five n23 controls. |
| References | 21〜24頁 | Source · 28 references, English LaTeX, Japanese print and HTML sources, appendix generator. |

The English paper is the primary text. The Japanese paper presents the same work in a different order. Both PDFs are distributed alongside this archive. The supplements can be checked without the two paper PDFs.

## One name, two requests　／　n23の手順

1. Open S3/AMF_Lean4_J4_Desk.html locally. Choose **38本の実測結果を見る** or **複製比較**. Version 2 starts with n23, exactly three axioms and a ban on Nat.add_pos_right. With only omega retained the answer is YES.
2. Switch to **複製 v1** and deselect grind. The answer becomes NO. The full v1 optimum includes both seeds and passes via grind. This is why v1 needs an extra ID.
3. With the same ban select the two-axiom request. This time even the full v1 selection fails, while v2 passes. Use **v1 と v2 の差　5題8組** to see the other changed cases. Both versions have 67 classes with a new positive relative to the original pool.
4. The browser reads fixed measurements and computes eligibility. It performs no Lean checks. Imported JSON uses its own supplied data. It cannot be inserted into the built-in copying experiment.

n23の3公理指定では、旧「可」の維持に必要だった2本目をv2が省ける。2公理指定では、旧「不可」がv2で「可」に変わる。いずれも同じ名前だけを禁止する。各回で最小案に戻し、残すIDを確認する。実測と証明は S6、元表は S1 と S5 にある。

## Reproduce the results　／　再検査

Extract the entire archive to a new directory. Use a trusted local copy. Run from the directory containing this README. Python 3.10+ with assertions enabled suffices for the record checks. For the optional JavaScript and Lean stages supply Node 18+ and the x86-64 Linux Lean 4.33.1 release in S1/lean-toolchain on PATH. The commands do not install packages, fetch projects or call models.

```sh
python3 -IB review.py
python3 -IB review.py --js
python3 -IB review.py --lean --js --jobs 3
```

- The first command checks file digests and calculations on records, including the fixed encodings. The second adds Node tests of the two browser tools. The last includes Lean. Set --jobs to 1–4. Run the last command alone for all three layers of evidence. The separate index and optional negative tests are below.
- Lean checks the finite theory and examples, 240 attempts, 85 successful scripts, 50 strict extensions, 135 copy attempts per procedure (405 total), five constructor controls, and both minimum certificates. The 155 unsuccessful bounded attempts and 24 control and two v1 unsupported copies are expected. A failed copy contributes no additional route.
- To check the v2 portion alone, run `python3 -IB S6/check.py --lean --jobs 3`. To run optional negative controls, use `python3 -IB S5/Certificate/controls.py` and `python3 -IB S6/controls.py`. Each checks an intact certificate and two intentionally altered examples in temporary storage. To reproduce the index without a PDF renderer, run `python3 -IB Source/guide.py`.
- To regenerate the English PDF, extract Source/AMF_Lean4_J4_Overleaf.zip and compile main.tex twice with pdfLaTeX. For Japanese see Source/JA/README.md. With the same Chromium, fonts and Python Playwright as the Japanese build, `python3 -IB Source/guide.py --out new-guide` generates the appendix and index in a fresh directory.
- See Verification/ for the executed analysis and controls. Internal manifests detect accidental changes relative to a trusted copy. They cannot authenticate their own provenance.

最上層の3行は順に、保存表の照合、JavaScriptを加えた照合、Leanまで含む一括検査。3行目だけでも本体の全検査ができる。索引の再生成と意図的な負例検査は別コマンド。ブラウザで実測の再実行はできない。外部プロジェクトの再構築、AIの再実行、原典の再調査は対象外である。来歴と責任は NOTICE.md、改訂の対応は REVISION.md を参照。

## How to read the two minima

The v1 certificate concerns 268 encoded outputs. For v2 there are 270. In S5/data/by_goal.csv the original conditional row is retained as ideal for regression testing. For the measured v2 result use **S6/data/by_goal.csv** and **S5/data/runs_v2.csv**. A fresh helper can still implement the old argument. The 38-ID result is specific to the fixed L6 projection, permitted operations, coverage objective and goal-local accounting. Preserving earlier negative answers requires a different policy.
