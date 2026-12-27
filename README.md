# A Tauberian Theorem for Taylor Series with Arbitrary Boundary Singular Sets

Lean 4 formalisation accompanying the revised manuscript (27 December 2026).

## Reproduce

Use Lean **4.37.1** and mathlib **v4.37.1** (git commit
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`).
The supplied `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`
pin the environment. In a terminal, run:

```sh
lake update
lake exe cache get
bash check.sh
```

On Windows, WSL with Lean's elan installation is convenient. The check
script compiles all sources in dependency order and audits the reported
axioms. The logs shipped here record actual successful Lean invocations.
No compiled objects or third-party dependency caches are included.

## Paper-facing declarations

All declarations below are in namespace `Ransford.Manuscript` unless stated otherwise.

| Manuscript item | Lean entry |
|---|---|
| Theorem 1.1 (arbitrary closed E, local PF off E; both conclusions) | `theorem_1_1_revised_full`, `global_pf_iff_decay` |
| Corollary 1.2, pointwise limit for actual analytic quotient | `corollary_1_2_actual`, `actualQuotient_F` |
| Corollary 1.2, uniform convergence on compact regular arcs | `corollary_1_2_regular_revised` |
| Lemma 2.1 (right-limit distribution and support) | `lemma_2_1_revised` |
| Lemma 2.2 | `lemma_2_2` |
| Lemma 2.3 (upper and lower domains) | `lemma_2_3_upper_exists`, `lemma_2_3_upper`, `lemma_2_3_lower_exists`, `lemma_2_3_lower` |
| Lemma 3.1 | `lemma_3_1` |
| Remark 4.1 | `Ransford.Analytic.geometric_counterexample` |
| Remark 4.2 | `Ransford.Example.positive_measure_example`, `f_exact_singular_set` in that namespace |
| Remark 4.3 | `Ransford.Analytic.residual_unboundedness` |
| Remark 4.4 (actual PM quotient condition) | `remark_4_4_actual`, `remark_4_4_corollary`, `remark_4_4_regular` |

## Encoding and proof scope

`TaylorInside` encodes the Taylor series of a holomorphic function on
the unit disk by absolute convergence at every interior radius.
`LocalPFBoundary` and `LocalPMBoundary` use the radial integral
against actual C-infinity circle tests, parameterized by radius exp(-t).
They record the local boundary functional via its values on test
functions and its localized Fourier decay or bound; the implication does
not need to separately assume continuity of that functional. An ordinary
distribution with the manuscript's stated boundary property therefore
supplies these hypotheses. For global PF the proof constructs the
Fourier pairing from the coefficient sequence. This is an encoding of
the mathematical results, not a claim that Lean parses the typeset text.

The proof of the revised main theorem uses the manuscript's right-limit,
support inclusion, local support elimination, and Baire argument.
The unchanged lemmas and examples are retained in their original
verified modules. The cited Debruyne–Vindas Tauberian steps needed for
the corollary and pseudomeasure remark are verified in the exact discrete
special cases used here, rather than importing an unproved literature
axiom. The cited Fatou–Riesz convergence conclusion uses the verified
Fourier-cutoff proof of the classical result. The PM remark includes the
finite smooth partition of unity and global bounded-coefficient step.
The quotients are identified with the actual analytic series, and rotation
and scaling of local boundary conditions are verified. All proof
dependencies use only the standard Lean axioms reported in the logs.

The code was generated with AI assistance; the verification does not
constitute an independent peer review or an assessment of originality.
