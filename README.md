# AMF Lean · Which Lean proofs should a maintainer keep?
Researcher · [dinastand (Daisuke Abe / 阿部大輔) · ORCID 0009-0008-5871-5451](https://orcid.org/0009-0008-5871-5451)


[![J4 checks](https://github.com/daindain08-create/AMF-Lean/actions/workflows/verify.yml/badge.svg?branch=main&event=push)](https://github.com/daindain08-create/AMF-Lean/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25729883.svg)](https://doi.org/10.5281/zenodo.25729883)
[Research page / 研究所](https://ihatov-research-lab.skillfulpecan32.chatgpt.site/publications/amf-lean4/) · [English PDF](https://zenodo.org/records/25729883/files/AMF_Lean4_J4_EN.pdf) · [日本語 PDF](https://zenodo.org/records/25729883/files/AMF_Lean4_J4_JA.pdf) · [Supplement guide / 検算手順](Verification-guide.md)

**dinastand research team · IHATOV RESEARCH LAB, Japan**  
J4 preprint · 29 December 2026 · [Research responsibility and AI assistance](NOTICE.md)

Which Lean 4 proofs must a maintainer retain to reproduce an earlier audit of axioms and dependencies? On 40 synthetic goals, 85 proofs succeeded across 38 goals. With the original pool, 71 proof IDs were necessary and sufficient to reproduce all decisions. Under a different requirement, allowing new witnesses and preserving earlier positive answers, the v2 copying experiment reached 38 retained IDs. This count excludes generated declarations, storage and replay time.

**Leanの証明を、どこまで残すべきか**  
合成40題のうち38題で証明に成功しました。元の証明集合で過去の監査判定をすべて再現するには71本のIDが必要です。新しい証明を許して過去の肯定判定を維持する条件では、複製実験で38本に到達しました。両者の条件は異なり、生成した宣言数、保存容量、再実行時間はこの本数に含みません。

## Inspect and reproduce

[Browse all 120 files](AMF_Lean4_J4/) · [Lean theory](AMF_Lean4_J4/S1/lean/) · [38-ID certificate](AMF_Lean4_J4/S6/FixedCopyV2.lean) · [Python entry point](AMF_Lean4_J4/review.py)

The badge tracks push checks on main. Each push to main and pull request checks the archive digest, compares the expanded tree with the archive, and runs the Python and JavaScript checks. Use **Actions → J4 checks → Run workflow** with the Lean option for the extended replay.

バッジは main の更新時に行う原本照合と Python・JavaScript 検算の状態です。Lean 4.33.1 による再実行は手動で選べます。検算範囲は[付録の手順](AMF_Lean4_J4/README.md)に記載しています。

For offline use, download [AMF_Lean4_J4_Supplement.zip](AMF_Lean4_J4_Supplement.zip) and extract it into a new directory. Start with the [appendix](AMF_Lean4_J4_Appendix.pdf) and [choice table](Index.csv). The archive is a byte-for-byte copy of the [Zenodo supplement](https://zenodo.org/records/25729883/files/AMF_Lean4_J4_Supplement.zip). Archive SHA-256 is `d38a79dcd560429e0be2ca1100084396f78a8042ad80ab190d1ab805cee9032c`.

From the repository root on Linux with Python 3.10+ and Node 18+:

```sh
cd AMF_Lean4_J4
sha256sum -c CHECKSUMS.sha256
python3 -IB review.py --js
```

These checks cover stored records and JavaScript behavior. To rerun the Lean checks, see the [guide](Verification-guide.md) for Lean 4.33.1 on x86-64 Linux.

## Cite and reuse / 引用と利用条件

dinastand research team (2026). *Which Lean proofs should a maintainer keep?* J4, preprint. Zenodo. https://doi.org/10.5281/zenodo.25729883

Please cite the preprint using [CITATION.cff](CITATION.cff). 研究成果を参照する際は上記の著者名と版別DOIをご利用ください。

[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) applies to papers, documentation and original data. [MIT](LICENSE-MIT) applies to original code and app. Third-party materials retain their own terms. See [NOTICE](NOTICE.md).
