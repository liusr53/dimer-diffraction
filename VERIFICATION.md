# Verification record

## Formal statements

| Manuscript result | Lean declaration | Coverage |
| --- | --- | --- |
| Theorem 1, forward implication | `Dimer.side_gauge`, `Dimer.odd_rigidity`, `Dimer.classify` | Arbitrary index type and commutative field. The side graph is given by predicate propagation from a root. Incidence is explicit. Central graph connectivity is propagation of edge-invariant predicates. `Odd` excludes a two-colouring. For finite undirected graphs this is equivalent to containing an odd cycle. |
| Theorem 1, converse | `Dimer.mask_iff` | Exact equivalence for signals over the rationals. The explicit values 1, −1, 2, 3, 1/3 also give counterexamples over the reals. |
| Theorem 2 | `Dimer.Aperture.coefficients`, `Dimer.Aperture.eight_lags`, `Dimer.compatible_data`, `Dimer.unique_of_minor` | The code sums unordered pairs of sorted physical sites at the selected positive lags. Arbitrary natural period parameter with $q\ge4$. For generic uniqueness a nonzero two-by-two minor rules out a common swap. |
| Lemma 4 | `Dimer.Support48.sieve`, `Dimer.Support48.no_five` | Exact exclusions on four or three free six-bit coordinates. Six-site variables are strictly increasing between 1 and 48. Both binary LRAT certificates are stored. |
| Theorem 3 | `Dimer.Support48.screen_from_data`, `Dimer.Support48.recover_support`, `Dimer.Support48.orbit_geometry` | Starts with nonzero occupied weights, active required bins, silence outside them, and two observable product inequalities. The list of folded pair sums excludes diagonal energy. The conclusion identifies normalized coordinates with one of six actual dihedral images. |
| Positive targets | `Dimer.Support48.residuals`, `Dimer.Support48.positive_recovery` | Any ordered field with the indicated order laws. Target entries are positive; rival entries need only be nonzero. Exact equality is required at all folded pair-sum bins. |

The manuscript proves the Fourier/autocorrelation identity, normalization by translating an occupied adjacent pair to 0,1, the padding argument for fewer than five sites, and the Zariski-open interpretation. It combines the formalized results after aligning the recovered support. These reductions are ordinary mathematical proofs in the paper. There is no formal complex-DFT implementation in this repository.

## Replaying the checks

Use the repository root as the working directory.

```sh
lake build
lake env lean Audit.lean
python scripts/verify.py
```

The pinned toolchain is `leanprover/lean4:v4.36.0`. The project has no external Lean packages. A push or pull request can replay these commands in the supplied GitHub Actions workflow. The local checks were performed on Windows. The GitHub-hosted workflow has not been run as part of this delivery.

Golden counts from the independent Python implementation:

| Stage | Count |
| --- | ---: |
| Five-site tails tested / covering all required distances | 15,180 / 0 |
| Six-site tails tested / covering all required distances | 163,185 / 222 |
| Six-site tails surviving the singleton-outside-bin test | 10 |
| Normalized survivors in each of the three dihedral classes | 6, 2, 2 |

The script calculates every indicated unordered multiplicity, canonicalizes rotations and reflections, and checks formulas against a dense periodic autocorrelation sum. These independent computations illustrate and cross-check the theorems. The universal amplitude and period statements are proved symbolically in Lean.

## Certificate and axiom audit

Lean elaborated the proof scripts without proof holes. `Audit.lean` prints the transitive dependencies of the listed declarations. The symbolic field, graph and known-aperture statements depend on `propext`, `Classical.choice` and `Quot.sound`. The period-48 sieve and five-site exclusion each add an automatically generated `_native.bv_decide.ax_…` dependency. Each comes from native execution of the Lean LRAT checker, so the compiler is in the trusted base for these two computations and results using them. No mathematical assumption about the unknown support is introduced by the authors of the code. The independent enumeration uses a different search procedure.

The checked-in files `certificates/six.lrat` and `certificates/five.lrat` are replayed by `bv_check`. To regenerate a certificate, replace the relevant call locally by `bv_decide?` with its existing configuration, rebuild, and use the suggested output file. Lean's LRAT interface is version-sensitive. The root manifest pins the toolchain for this reason.
