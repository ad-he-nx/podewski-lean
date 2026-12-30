# Sources and attribution

Adam Henriksson, [A proof of Podewski’s conjecture in characteristic zero](paper.pdf), revised 30 December 2026. Theorems 1 and 2 appear on p. 1. Page 9 discusses Lean, Mathlib and AI assistance.

The [Zenodo series](https://doi.org/10.5281/zenodo.25773141) has two deposits as of 30 December 2026.

- [Version 1](https://doi.org/10.5281/zenodo.25773142), 30 December 2026. The earlier manuscript *Sixth roots and minimal fields of characteristic zero*.
- [Version 2](https://doi.org/10.5281/zenodo.25778108), 30 December 2026. The revised manuscript and Lean development used here.

| Version 2 file | SHA-256 |
| --- | --- |
| `Podewski.pdf` | `111334abf16d7a9b1e21f2f7fe4c4624860e6ddfd2f690778c1f67a3634acf78` |
| `Podewski-Lean.zip` | `b85d4d4d9c7b77dd0096050334ae20489a29b859df9ad69995aea26174c61a7a` |

The [PDF](paper.pdf), [LaTeX](paper.tex), all 25 archived Lean sources including [Verify.lean](Verify.lean), and [the original verification script](scripts/verify.sh) are copied unchanged. The archived README supplied the table of correspondences. The archive retains the compressed certificate and additional replay utilities. [Archive checksums](provenance/inputs.tsv) cover every file in the ZIP. [Repository checksums](provenance/SHA256SUMS) cover the committed files apart from the checksum list itself.

The preprint credits GPT-6.3 Astra with the main AI contributions to the proof. OpenAI Codex (GPT-6) prepared the two comparison statements and their direct applications of the existing proofs, pinned the Mathlib revision by commit, adjusted build settings and prepared the metadata, documentation and additional verification scripts.

Original material and adaptations © 2026 Adam Henriksson. Distributed under [Creative Commons Attribution 4.0 International](LICENSE). Cited works and dependencies retain their respective licences.
