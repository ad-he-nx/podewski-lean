# A proof of Podewski’s conjecture in characteristic zero

Adam Henriksson · [Preprint](paper.pdf) · [LaTeX](paper.tex) · [Zenodo v2](https://doi.org/10.5281/zenodo.25778108) · [Statements](Challenge.lean) · [Proofs](Solution.lean)

An infinite field is **minimal** if every subset definable in the language of rings, with parameters from the field, is finite or cofinite. Podewski conjectured that every minimal field is algebraically closed. Wagner proved the positive-characteristic case in [Minimal fields](https://doi.org/10.2307/2695078).

## The two theorems

**Theorem 1.** Every nonconstant polynomial over a minimal field of characteristic zero has a root in that field. In [`Podewski.polynomial_root`](Challenge.lean), positive natural degree expresses nonconstancy. The hypothesis applies to the given field alone. Its elementary extensions need not satisfy any extra hypothesis.

**Theorem 2.** In any minimal expansion of a field of characteristic zero, a uniformly definable family of finite sets cannot be cofinal under inclusion. In [`Podewski.no_cofinal_family`](Challenge.lean), the family has a fixed number of index variables. One formula with parameters defines membership across the whole family. There is no uniform bound on the sizes of its members in the hypotheses.

The reduction in [Section 2](paper.pdf#page=2) explains why the obstruction in Theorem 2 matters. If two cofinite quantifiers fail to commute, a binary relation produces just such a family with one index variable. Commutativity, in turn, rules out proper finite extensions. To rule out the family, the proof uses Gaussian weights on a lattice, changes of sign and a counting argument. Together they would make all finite initial segments of the nonnegative integers uniformly definable. That would make the nonnegative integers themselves definable, contradicting minimality.

## Correspondence with the paper

The two [solution declarations](Solution.lean) apply the original results directly. [Challenge](Challenge.lean) imports only Mathlib. Its two placeholders specify the goals for Comparator. All proofs are in the separate solution and its imports.

| Paper | Lean declaration | Source |
| --- | --- | --- |
| Theorem 1 | `UP0540`, `MF.algebraicallyClosed`, `UP0540_finite_parameters` | [MinimalFields](MinimalFields.lean) |
| Theorem 2 | `MF.Expansion.no_cofinal_expansion` | [Expansion](MinimalFields/Expansion.lean) |
| Lemma 3 | `MF.Dimension.no_compression` | [Dimension](MinimalFields/Dimension.lean) |
| Finite extensions | `MF.isAlgClosed_of_commute` | [DimensionAlgebra](MinimalFields/DimensionAlgebra.lean) |
| Lemma 4 | `MF.Expansion.eventually_rotation` | [Rotation](MinimalFields/Expansion/Rotation.lean) |
| Proposition 5 | `MF.simultaneous` | [Lattice](MinimalFields/Lattice.lean) |
| Lemma 6 | `MF.Expansion.selectable_of_frequent` applied to `MF.simultaneous` | [Coding](MinimalFields/Expansion/Coding.lean) |
| Lemma 7 | `MF.difference_interval` | [Counting](MinimalFields/Counting.lean) |
| Initial intervals | `MF.Expansion.exact_window`, `MF.Expansion.not_selectable` | [Intervals](MinimalFields/Expansion/Intervals.lean) |

In Lemma 4 the code quantifies first over a fixed sign vector. Taking the intersection of finitely many cofinite sets makes the exceptional set uniform over sign vectors. Proposition 5 has the explicit factor 4096. Its lattice identity is checked by expanding the two coordinates of each block. In Lemma 7 the hypothesis that the finite set contains the desired interval is used in the application to `exact_window`.

## Verification

The project uses Lean 4.37.1 and [Mathlib at commit 58f6e1a](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). Run these commands from the repository root with Elan, Git, Bash and Python 3.11 or later. Two Lake threads suffice for the build. The library uses one thread per Lean compiler.

```sh
export LEAN_NUM_THREADS=2
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
bash scripts/verify.sh
```

`scripts/audit.py` checks the transitive axiom dependencies of both comparison targets. The original `scripts/verify.sh` also checks the two consumer statements in `Verify.lean` and all nine original axiom reports. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

On a Linux host with bubblewrap available and user namespaces enabled, run `bash scripts/verify-comparator.sh` for local comparison. The [Palomar workflow](.github/workflows/preflight.yml) runs the full mechanical preflight for the selected commit with [comparator.json](comparator.json).

### Reproducing the certificate

The original [Zenodo archive](https://zenodo.org/records/25778108) includes a compressed export of five results. Palomar builds from source. To reproduce the original export and check it with the Lean kernel and its paranoid mode, run the following after building.

```sh
bash scripts/verify.sh --replay
sha256sum .lake/audit/UP0540.ndjson
```

The uncompressed export has SHA-256 `3cc75c840be0ebeeb72e72ce0256a1116a58c3fe9055a4c78d96958293fdd926`. This export and the two-target Palomar comparison have different lists of declarations.

## Attribution and review

The [preprint](paper.pdf#page=9) reports AI assistance with the research, programs and a manuscript draft, and credits GPT-6.3 Astra with the main AI contributions to the proof. The preprint reports no independent review. [Attribution](NOTICE.md) and [formalization metadata](formalization.yaml) describe the source files, other contributions and scope. The project is distributed under [CC BY 4.0](LICENSE).
