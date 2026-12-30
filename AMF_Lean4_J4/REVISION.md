# J4 revision record　／　チーム最終査読への対応

29 December 2026 · AMF for Lean 4

The J4 manuscript incorporates feedback on the J3 materials. It retains the original 40 goals, 85 proof IDs, 70 observed classes and the L6 rule. The new procedure is a post hoc comparison. Nothing in this record describes a fresh vote on J4 or an external peer-review decision.

| Review issue | J4 response | Evidence |
|---|---|---|
| What is being minimized? | The abstract, Table 7 and the conclusion count original, goal-local IDs. Newly introduced declarations, bytes and time are excluded. | EN pp. 1, 10, 18 · JA pp. 1, 9, 18 |
| Does n23 force two seeds? | Only under v1. Both lower bounds are retained with different fixed outputs. | EN pp. 11–13 · JA pp. 10–12 · S5/Certificate and S6 |
| Is 38 hypothetical? | The v2 monitor returned precisely the requested axioms on all 85 direct and 50 extended routes. | S5/data/runs_v2.csv · S6/data/coverage_v2.csv |
| Why does the axiom-only calculation agree? | Proposition 3 characterizes the entire family of feasible stores. The v1 case shows why attaining the requested support matters. | EN §8.5 · JA p. 11 · S6/AxiomSupport.lean |
| Are all old decisions preserved? | v2 covers prior positives. It creates a positive in 67 of 70 classes. Even optimal v1 and v2 solutions differ on five goals and eight classes. | EN §8.6 · JA p. 12 · S6/data/differences.csv |
| Do 598 calls mean 598 new names? | In the n23 extension there are 600 names, including the root. The two measures differ on 23 routes. | Table 8a · S6/data/n23.csv and strict_counts.csv |
| How was the v2 contribution checked? | Recheck exit status, roots, types, axioms, fresh constants and references. Recompute bans separately and decode both fixed inputs. | S5 and S6 scripts · Verification/ |
| What does the app run? | Saved proof sets, new witnesses and external inputs remain distinct. The browser tests eligibility locally. | EN Appendix B · JA pp. 13, 19 · S3 |
| Which material is primary? | The English paper is primary. The Japanese paper has a separate page order. The appendix and Index.csv show all choices. | README.md · Source/ |

## 改稿の判断

J3で測定した39本はv1の268出力に対して成立する。改良したv2は270出力を持ち、38本で全ての旧「可」を満たす。従って38本を実測値として本文に採用した。比較のため対照42本とv1の39本を残し、v1の失敗の原因を注釈の対照実験で調べた。S5の旧予測行は回帰検査のため保持し、S6とアプリではv2の新しい測定表を使った。

SENA・RUKAのJ3に対する検討を受けて、数える単位、有限の選択肢、増えた「可」、式と出典の対応、閲覧と実行の違いを明記した。CREAのJ3での提案と実装は研究への寄与として記載した。SERAによる追試、一般補題4本と検査資料を加えた。SENA・RUKAによるv2の再検査を実施済みとはしていない。
