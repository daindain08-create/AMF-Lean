# S2 · Which pairs require both proofs?

This supplement reanalyses recorded observations in V1, V3b and F1f. It contains no Lean source, public project files, prompt transcripts or original logs. All new comparisons are retrospective. The attachment supports a count of candidate IDs within each goal.

## Check the reported numbers locally

Run from the extracted S2 directory with Python 3.10 or later. Only the standard library is needed. The first command reads three small CSVs. The second compares its output with the supplied transcript on systems with diff.

```sh
python3 recount.py
python3 recount.py | diff -u expected.txt -
sha256sum --check CHECKSUMS.sha256
```

The optional third command checks the local bundle with GNU coreutils. To regenerate from the original private kits, use their containing directory as the argument. The required ZIP filenames are AMF_Lean4_V1_Kit.zip, AMF_Lean4_V3b_Kit.zip and AMF_Lean4_F1f_Kit.zip. The first command below compares the new bytes against the four supplied data files. The last two write and read a separate, previously unused directory.

```sh
python3 rebuild.py /path/to/archives
python3 rebuild.py /path/to/archives --out regenerated
python3 recount.py regenerated
```

The script reads selected members directly and runs no code from the archives. The three archive SHA-256 digests are pinned in rebuild.py. The data/sources.txt manifest gives each digest and all member paths and SHA-256 digests, with !/ marking the boundary of each ZIP. The source archives are needed only for regeneration. Checksums establish consistency of bytes. They do not authenticate a producer or a date.

## How to read the comparison

In a pair with the same profile, or when only bans matter, equal sets permit either proof. A proper subset permits keeping the smaller one. Incomparable sets force both. Banning a name in one set alone blocks that side while leaving the other available. With differences in both directions one can force either choice. Thus the minimum ID count is the number of pairs plus the number of incomparable pairs. A pair is separable whenever its sets differ. All comparisons use arbitrary bans on the specified monitored names.

### V1 · Old term and current term in the new release

The left candidate is the transferred proof under a fresh alias. The right candidate is the current theorem under its public name. The data/v1.csv table is restricted to the 525 successful transfers out of the 532 distinct names in the two overlapping cohorts. There are 256 primary and 271 successful diagnostic cases, with two in both. These counts exclude the seven failed transfers. Names are integer labels assigned in sorted order among 9,148 eligible theorem names present in both versions. Empty fields encode empty sets.

- root is the public target's label. primary and diagnostic are cohort flags. same_type_body requires both normalized comparisons to succeed.
- left_only and right_only list the unshared portions of each trace before dropping the root. shared_count gives the number of shared labels. Shared names do not affect inclusion. Their identities are omitted. The original analysis excludes the current public root, which occurs only on the right. The fresh left alias is outside the monitored universe. The additional inclusion test illustrates the resulting asymmetry.
- old_to_left_delta is the symmetric difference of the old-environment trace and the transferred proof in the new environment, with the old root removed. This is a separate comparison from the two candidates in the new release. The four most frequent changes are selected after inspection among the 254 primary cases with matching type and proof. They leave 8 of 166 cases with any remaining change.

With the public root excluded, 134 pairs are separable and all 525 admit one representative. Including that root makes every pair separable and one pair incomparable. This result is for bans only. Exact axiom profiles cannot be inferred from this projection.

After removing each public root, 134 pairs have a nonempty symmetric difference. Each pair may use its own separating ban. If the same one name is used across all pairs, label 4047 has the largest effect at 73 pairs. In this J2 post hoc check each label contributes at most once per pair. The old-to-left drift comparison below uses a different pair of records.

Rebuilding uses the V1 data/ lists, old_sens.jsonl, new_check.jsonl, sensitivity_ref.jsonl and rc_closure.jsonl, then checks against sensitivity.csv. The paired traversals agree on monitored hits and reachable counts. Both use the same underlying Lean environment.

### V3b · Two repairs for each restored name

The data/v3b.csv table lists both monitored sets for ten constructed repair pairs. The left route uses the implication and the retained stronger theorem. The right route reuses the old declaration under a separate namespace for the comparison. Each pair has a common three-axiom profile. Labels encode roles within the original watch list.

| Codes | Meaning | Count |
| --- | --- | ---: |
| A1–A3 | Standard axioms | 3 |
| S01–S10 | Stronger theorem names | 10 |
| D01–D10 | Earlier delegates | 10 |
| H01–H10 | Implication helpers | 10 |
| U1–U8 | Other monitored names | 8 |

The projections are the full 41, both groups S and D plus A (23), S plus A (13), D plus A (13), and A alone (3). The corresponding minima are 20, 20, 10, 10 and 10. In the two 13-name projections the preferred route changes. Monitoring S favors the right candidate, and monitoring D favors the left. Either route works with A alone.

Rebuilding uses V3b plan/pairs and plan/watches, both traversals in logs/rc_trace.jsonl and logs/reference.jsonl, and the separate repair records in logs/Compat.jsonl and logs/Legacy.jsonl. The project revision and solution terms were real. The alternatives and banned names were chosen by the study. No frequency of maintainer demand follows from the result. These counts are separate from V1 and the synthetic study.

### F1f · Effect of the response grammar

The data/f1f.csv table has 192 first responses from 64 matched groups. Each group received three displays. former records the side of the previous proof. available gives the current eligible sides, with a dash for none. leading_side identifies the displayed ID for a bare or annotated ID, with a dash for responses lacking an ID. Form labels describe the stripped response.

| Form | Interpretation | Strict treatment |
| --- | --- | --- |
| id | One displayed ID | Check its side |
| hold | HOLD alone | Accept only if neither side is available |
| id_dep | Displayed ID followed by its dependency in parentheses | Invalid |
| id_dep_status | Same annotation followed by an allowed status | Invalid |
| status | The word allowed alone | Invalid |

All 16 invalid responses occurred in display g. Five gave a matching dependency, seven added the allowed status too, and four gave only the status. An exploratory parser credits the first two annotated forms only when the leading ID was eligible. The original 147 of 192 strict successes remain the primary result. The 159 of 192 under that relaxation reuse the same answers. The study observed no well-formed prohibited choice, so its empirical detection rate for that error is undefined.

Rebuilding uses F1f bank.json, raw.jsonl, calls.jsonl and results.csv. It checks candidate eligibility, displayed flags, observed text and strict verdicts. The compact table records form and side only. Testing different parsers against raw responses requires the private archive.

## Scope

The supplied scripts recompute comparisons on archived evidence. They perform no Lean elaboration, project rebuild, network fetch or model inference. Identifiers in the small tables are role or numeric codes for traceability, with no confidentiality guarantee against a holder of the original materials. The anonymous differences in V1 suffice for the reported comparisons but cannot reconstruct the full dependency graph. No independent validation of dependency extraction, model performance across tasks, or superiority over ordinary set checks is implied.
