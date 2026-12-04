# Genus-Degree Asymptotics of Smooth Complex Legendrian Curves in Three-Dimensional Projective Space

[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Authors: Shubham Milind Phal and Gemini (Google DeepMind)

Self-contained Lean 4 (`leanprover/lean4:v4.35.0-rc2`) and Mathlib formalization resolving all three open questions of [MathOverflow Question 506075](https://mathoverflow.net/questions/506075) (*"Legendrian curves in $\mathbb{P}^3_{\mathbb C}$ with high genus relative to degree"*, posed by Timofey on 2025-12-18), accompanied by a 20-page mathematical paper in [`paper/mathoverflow_506075.pdf`](paper/mathoverflow_506075.pdf) ([`paper/mathoverflow_506075.tex`](paper/mathoverflow_506075.tex)).

## Problem Statement and Main Results

Let $C \subset \mathbb{P}^3_{\mathbb{C}}$ be a smooth connected complex projective curve of genus $g$ and degree $d$ that is Legendrian with respect to the standard holomorphic contact form $\omega = Z_0\,dZ_1 - Z_1\,dZ_0 + Z_2\,dZ_3 - Z_3\,dZ_2$ (the unique holomorphic contact structure on $\mathbb{P}^3_{\mathbb{C}}$ up to projective automorphism). MathOverflow Question 506075 asks:

- **Question 1:** Does there exist a smooth complex Legendrian curve $C \subset \mathbb{P}^3_{\mathbb{C}}$ with $g / d \ge 2$ (beyond the ratio $g / d \approx 1.87$ arising from cuspidal plane curves)?
- **Question 2:** Does there exist a constant $\alpha > 0$ such that $g \ge \alpha d^2$ for infinitely many distinct pairs $(g, d)$ arising from smooth complex Legendrian curves in $\mathbb{P}^3_{\mathbb{C}}$?
- **Question 3:** Are there upper bounds on $g$ in terms of $d$ for smooth complex Legendrian curves in $\mathbb{P}^3_{\mathbb{C}}$ that are stronger than Castelnuovo's bound $\lfloor (d - 2)^2 / 4 \rfloor$?

The module [`Mathoverflow506075.lean`](Mathoverflow506075.lean) resolves all three questions from first principles over six foundational Mathlib imports:

1. **Question 1 (affirmative, with unbounded $g / d = \Theta(\log d)$)** ([`fermat_kummer_duality_legendrian_family`](Mathoverflow506075.lean#L7311), [`binary_line_kummer_duality_legendrian_family`](Mathoverflow506075.lean#L7363), [`legendrian_genus_over_degree_unbounded`](Mathoverflow506075.lean#L7382), [`mathoverflow_506075_question1`](Mathoverflow506075.lean#L7404)): alternating projective duality on the incidence flag threefold $F = \mathbb{P}(T^*\mathbb{P}^2_{\mathbb{C}}) \subset \mathbb{P}^2_{\mathbb{C}} \times (\mathbb{P}^2_{\mathbb{C}})^\vee$ with general-position diagonal Kummer contact lifts and embedding into $\mathbb{P}^3_{\mathbb{C}}$ via a single-formula bihomogeneous Darboux contact morphism yields a Fermat-seeded tower of smooth complex Legendrian curves of degree $d_k = 9 \cdot 4^k$ and genus $g_k = \lfloor 9 k \cdot 4^k / 2 \rfloor + 1$ for all $k \ge 0$ (giving $(d_4, g_4) = (2304, 4609)$ with $g_4 / d_4 = 4609 / 2304 > 2$ and $g_k / d_k = (4 \log 2)^{-1} \log(d_k / 9) + d_k^{-1} \to +\infty$), together with a binary line-seeded tower of degree $d_t = 4^t$ and genus $g_t$ satisfying $6(g_t - 1) = (3 t - 5) 4^t - (-2)^t$ for all $t \ge 1$.
2. **Contact-surface genus bound and low-degree rigidity** ([`legendrian_contact_surface_genus_bound`](Mathoverflow506075.lean#L3272), [`legendrian_low_surface_genus_zero`](Mathoverflow506075.lean#L3413), [`legendrian_planar_is_line`](Mathoverflow506075.lean#L3525)): every smooth complex Legendrian curve $C \subset \mathbb{P}^3_{\mathbb{C}}$ of genus $g$, degree $d$, and minimal containing homogeneous surface degree $s \ge 1$ ([`HasMinSurfaceDegree`](Mathoverflow506075.lean#L162)) satisfies $2 g - 2 \le (s - 2) d$; moreover, $s \le 2$ forces $g = 0$ (no positive-genus Legendrian curve lies on any plane or quadric surface), and $s = 1$ forces $d = 1$ and $g = 0$.
3. **Question 2 (negative) and Question 3 (affirmative)** ([`legendrian_subquadratic_genus_bound`](Mathoverflow506075.lean#L3642), [`mathoverflow_506075_question2_false`](Mathoverflow506075.lean#L3660), [`mathoverflow_506075_question3`](Mathoverflow506075.lean#L3711)): combining the contact-surface bound with elementary jet evaluation yields $d \ge 1$, $g \le L(d)$ ([`legendrianGenusBound`](Mathoverflow506075.lean#L178)), and $4 g^2 < 6 d^3$ for every smooth complex Legendrian curve in $\mathbb{P}^3_{\mathbb{C}}$. Consequently no real $\alpha > 0$ admits infinitely many Legendrian pairs $(g, d)$ with $g \ge \alpha d^2$, and $L(d)$ is strictly smaller than Castelnuovo's bound [`castelnuovoBound`](Mathoverflow506075.lean#L171) $\lfloor (d - 2)^2 / 4 \rfloor$ for $d \in \{4, 11, 13\}$ and all $d \ge 15$, with $\lim_{d \to \infty} L(d) / C(d) = 0$.

## Repository Layout

| Path | Description |
| --- | --- |
| [`Mathoverflow506075.lean`](Mathoverflow506075.lean) | Complete Lean 4 formalization (7,412 lines, 6 public Mathlib imports, 18 public definitions and abbreviation, 10 exported theorems, and 454 private helper declarations). |
| [`Challenge.lean`](Challenge.lean) | Standalone statement-only challenge module mirroring all 18 public definitions and all 10 exported theorem signatures with `sorry` stubs for `comparator` verification. |
| [`Solution.lean`](Solution.lean) | Solution entry-point module re-exporting `Mathoverflow506075`. |
| [`comparator.json`](comparator.json) | Configuration for [`leanprover/comparator`](https://github.com/leanprover/comparator) checking all 10 exported theorems against `Challenge` using only `[propext, Quot.sound, Classical.choice]` with `enable_nanoda: true`. |
| [`formalization.yaml`](formalization.yaml) | Metadata and 1-to-1 statement alignment conforming to the [`formalization.yaml` `v0.4`](https://github.com/mathlib-initiative/formalization.yaml) schema. |
| [`paper/mathoverflow_506075.pdf`](paper/mathoverflow_506075.pdf) | Compiled 20-page AMS paper ([`paper/mathoverflow_506075.tex`](paper/mathoverflow_506075.tex)). |
| [`lakefile.toml`](lakefile.toml), [`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json) | Lake package configuration pinned to `leanprover/lean4:v4.35.0-rc2` and the matching Mathlib revision. |
| [`docbuild/`](docbuild/), [`scripts/`](scripts/), [`test/`](test/), [`.github/workflows/`](.github/workflows/) | API documentation build, source hygiene check (`scripts/check-lean-sources.py`), `formalization.yaml` validator and test suite, and CI workflows. |

## Definitions and Exported Theorems in `Mathoverflow506075.lean`

- **Projective, Legendrian, degree, genus, and surface-bound definitions**: [`ComplexProj`](Mathoverflow506075.lean#L42), [`projMk`](Mathoverflow506075.lean#L46), [`IsProjectiveAlgebraic`](Mathoverflow506075.lean#L51), [`IsHolomorphicCurveChart`](Mathoverflow506075.lean#L60), [`IsSmoothComplexProjectiveCurve`](Mathoverflow506075.lean#L75), [`standardContactForm`](Mathoverflow506075.lean#L80), [`IsLegendrianCurve`](Mathoverflow506075.lean#L85), [`projHyperplane`](Mathoverflow506075.lean#L91), [`IsTransverseHyperplane`](Mathoverflow506075.lean#L97), [`HasCurveDegree`](Mathoverflow506075.lean#L103), [`IsHolomorphicMapToP1`](Mathoverflow506075.lean#L111), [`HasLocalMultiplicity`](Mathoverflow506075.lean#L123), [`HasMapDegreeToP1`](Mathoverflow506075.lean#L135), [`HasCurveGenus`](Mathoverflow506075.lean#L147), [`IsSmoothLegendrianCurve`](Mathoverflow506075.lean#L157), [`HasMinSurfaceDegree`](Mathoverflow506075.lean#L162), [`castelnuovoBound`](Mathoverflow506075.lean#L171), [`legendrianGenusBound`](Mathoverflow506075.lean#L178).
- **Contact-surface and subquadratic upper-bound theorems (Questions 2 and 3)**: [`legendrian_contact_surface_genus_bound`](Mathoverflow506075.lean#L3272), [`legendrian_low_surface_genus_zero`](Mathoverflow506075.lean#L3413), [`legendrian_planar_is_line`](Mathoverflow506075.lean#L3525), [`legendrian_subquadratic_genus_bound`](Mathoverflow506075.lean#L3642), [`mathoverflow_506075_question2_false`](Mathoverflow506075.lean#L3660), [`mathoverflow_506075_question3`](Mathoverflow506075.lean#L3711).
- **Iterated Kummer-duality and Darboux-embedding theorems (Question 1)**: [`fermat_kummer_duality_legendrian_family`](Mathoverflow506075.lean#L7311), [`binary_line_kummer_duality_legendrian_family`](Mathoverflow506075.lean#L7363), [`legendrian_genus_over_degree_unbounded`](Mathoverflow506075.lean#L7382), [`mathoverflow_506075_question1`](Mathoverflow506075.lean#L7404).

## Building and Verification

Prerequisites: [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0-rc2` from [`lean-toolchain`](lean-toolchain)), Python 3, and Ruby 3.

```bash
# Fetch cached Mathlib build artifacts and build the library and solution
lake exe cache get
lake build Mathoverflow506075 Solution

# Check source hygiene (no forbidden commands, options, or tactics)
python3 scripts/check-lean-sources.py Mathoverflow506075.lean Solution.lean

# Validate formalization.yaml and run the validator unit tests
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

Kernel-level statement verification against [`Challenge.lean`](Challenge.lean) runs via [`leanprover/comparator`](https://github.com/leanprover/comparator) using [`comparator.json`](comparator.json) (`lake env comparator --config comparator.json`). Every exported theorem depends solely on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`, zero custom axioms, zero `native_decide`, and zero `set_option` overrides.

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)).
