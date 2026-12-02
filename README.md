# ControlSystems

A **Lean 4** formalization of control theory, built on [Mathlib](https://github.com/leanprover-community/mathlib4).

## Project Structure

```
ControlSystems/
├── lakefile.toml                    # Lake build configuration
├── lean-toolchain                   # Lean version pinning
├── ControlSystems/
│   ├── Init.lean                    # Common Mathlib imports
│   └── DiscreteTime/
│       ├── Basic.lean               # Discrete-time linear system state-space representation
│       ├── zTransform.lean          # Z-transform: definitions, linearity, delay, final value theorem
│       ├── AsymptoticStability.lean # Gelfand spectral radius & asymptotic stability
│       ├── Reachability.lean        # Reachable sets and reachability criteria
│       ├── Controllability.lean     # Controllability matrix & Kalman rank condition
│       ├── Cayley.lean              # Cayley–Hamilton theorem for controllability
│       └── EdgeTheorem/             # Lemmas 6.1 and 6.2, the Edge Theorem, and examples
│           ├── EdgeTheoremDefs.lean     # Core definitions
│           ├── BasicLemmas.lean         # General-purpose helper lemmas
│           ├── PreliminaryLemmas.lean   # Dimension & boundary point lemmas
│           ├── RelativeInterior.lean    # Relative-interior machinery
│           ├── ExposedFaceLemmas.lean   # Exposed face construction (Hahn–Banach)
│           ├── SubfaceConstruction.lean # Proper subface construction
│           ├── VertexEdge.lean          # Zero-dimensional faces lie on exposed edges
│           ├── EdgeDescent.lean         # Recursive dimension descent
│           ├── Lemma61.lean             # Lemma 6.1 (real and complex cases)
│           ├── Lemma62.lean             # Lemma 6.2 (∂R(F) ⊆ R(∂F))
│           ├── EdgeTheorem.lean         # Edge Theorem and Schur-stability corollaries
│           ├── Example62.lean           # Book Example 6.2 (a stable loop)
│           └── PendulumFamily.lean      # Pendulum family (an unstable loop)
└── Main.lean                       # Executable entry point
```

## Discrete-Time Linear Systems

The `DiscreteTime/` directory formalizes the standard state-space model

```
x(k+1) = A·x(k) + B·u(k),    x(0) = x₀
```

| Module | Content |
|--------|---------|
| `Basic.lean` | `DiscreteLinearSystemState` structure, system evolution, state equation |
| `zTransform.lean` | Z-transform of discrete signals, linearity, time delay, final value theorem |
| `AsymptoticStability.lean` | Spectral radius < 1 ⇒ asymptotic stability (Gelfand formula) |
| `Reachability.lean` | Reachable sets in k steps, total reachable set |
| `Controllability.lean` | Controllability matrix, Kalman rank condition |
| `Cayley.lean` | Cayley–Hamilton theorem applied to controllability |

## Edge Theorem (`EdgeTheorem/`)

The **Edge Theorem** (from *"Robust Control: The Parametric Approach"* by Bhattacharyya, Chapellat, Keel) characterizes the root locations of a family of polynomials whose coefficients vary within a box.

All results below are fully proved: the project contains no `sorry` and no custom `axiom`.

### Lemma 6.1 (`lemma61_real`, `lemma61_complex`, `lemma61`)

> If a real `s` belongs to the root space `R(Ω)` of a polytope `Ω`, then there exists an **exposed edge** `E` of `Ω` such that `s ∈ R(E)`; if a non-real `s` belongs to `R(Ω)`, then there exists an **exposed face** `F` such that `s ∈ R(F)`.

The complex case assumes a positive leading coefficient on every vertex (Assumption 6.1). The proof proceeds by **dimension descent**: starting from a root vector `δ ∈ Ω`, it finds a boundary point on the frontier, constructs an exposed face containing it, and iteratively finds a strictly smaller subface until the affine dimension reaches 1 (an exposed edge) or 0 (a singleton face, which lies on an exposed edge by `VertexEdge.lean`).

### Lemma 6.2 (`lemma62`)

> For a 2-dimensional exposed face `F` of a polytope, `∂R(F) ⊆ R(∂F)`.

### Edge Theorem (`edge_theorem`)

> If all polynomials in the family have the same degree (positive leading coefficient on every vertex), every boundary root of the family is a root of a polynomial on an exposed edge.

On top of these, `EdgeTheorem.lean` proves the **Schur-stability corollaries** used in robust control:

- `edge_theorem_to_schur_stability`: if the denominator coefficient vector lies in `P` and every exposed edge is Schur (`EdgewiseSchur P`), the transfer function is Schur stable;
- `edge_theorem_to_schur_stability_char`: the same for the closed-loop characteristic polynomial `charPoly K H` of a unity-feedback loop;
- `roots_norm_lt_one_of_sum_norm_lt` / `roots_norm_lt_one_of_coeff_bounds`: a dominance criterion turning coefficient bounds into Schur stability.

### Examples

| File | Result |
|------|--------|
| `Example62.lean` | Book Example 6.2: the edge condition holds (`edgewise_schur62`), and the loop is Schur stable (`T62_schur`, `loop62_schur`) |
| `PendulumFamily.lean` | The pendulum loop of `matrices.jl`, with a ±1 mm arm-length tolerance box: no member is Schur stable (`famPend_not_schur`), the edge condition fails (`not_edgewiseSchur`), and `famPend_schur_iff` records the equivalence for this family |

`PendulumFamily.lean` is an **instability counterexample**, not a stable example: the nominal denominator has poles with moduli `(0.1904, 0.5633, 2.9814, 2.9814)`, so the family is provably not Schur stable. The coefficient intervals are data computed from the Julia model, not derived in Lean.

### Files

| File | Purpose |
|------|---------|
| `EdgeTheoremDefs.lean` | Core definitions: `CoeffBox`, `Polytope`, `RootSpace`, `RootSpaceSet`, `SupportingHyperplane`, `ExposedFace`, `IsExposedEdge`, `evalLinear`, `P_sr`, `P_sc` |
| `BasicLemmas.lean` | Simp lemmas, frontier/segment helpers, ray escape, convex coefficient positivity |
| `PreliminaryLemmas.lean` | `P_sr_dimension`, `P_sc_dimension`, `intersection_affine_dim_ge_one`, boundary point existence |
| `RelativeInterior.lean` | Relative-interior machinery for polytopes in proper affine slices (`δ₃ = 1`) |
| `ExposedFaceLemmas.lean` | Exposed face compactness, convexity, and construction from a boundary point (`geometric_hahn_banach_open_point`) |
| `SubfaceConstruction.lean` | `exists_proper_subface_of_boundary_point`: a proper exposed subface with strictly smaller affine dimension |
| `VertexEdge.lean` | A zero-dimensional exposed face is a singleton lying on an exposed edge (replaces the old vertex axiom) |
| `EdgeDescent.lean` | Recursive descent to an exposed edge (`descend_to_exposed_edge`) or a face of dimension below 3 (`descend_to_exposed_face_with_dim`) |
| `Lemma61.lean` | `lemma61_real`, `lemma61_complex`, and the bundled `lemma61` |
| `Lemma62.lean` | `lemma62`: `∂R(F) ⊆ R(∂F)` for 2-dimensional exposed faces |
| `EdgeTheorem.lean` | Transfer-function bridge (`denomCoeffVec`, `charCoeffVec`), `edge_theorem`, Schur-stability corollaries, dominance criterion |
| `Example62.lean` | Book Example 6.2: edge check and Schur stability of the loop |
| `PendulumFamily.lean` | Pendulum coefficient box and transfer function; proof that the family is unstable |

## Build

Requires Lean 4.27.0 and Mathlib v4.27.0.

```bash
lake build
```

## Documentation

API documentation (Mathlib-docs style, generated with
[doc-gen4](https://github.com/leanprover/doc-gen4)) is built from the nested
Lake project in `docbuild/`, which is pinned to the doc-gen4 release matching
the toolchain (`v4.27.0`):

```bash
cd docbuild
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update doc-gen4   # first time only
lake build ControlSystems:docs
```

The generated site is written to `docbuild/.lake/build/doc/`. It must be served
over HTTP (opening `index.html` directly leaves search and links broken):

```bash
python3 -m http.server 8000 --directory docbuild/.lake/build/doc
# then open http://localhost:8000
```

Run `lake build ControlSystems:docs` again after changing any Lean source;
docstrings (`/-- ... -/` and `/-! ... -/` sections) appear in the output.
`docbuild/` is generated (locally by `lake update`, in CI by the docs workflow)
and is not tracked, so a fresh clone only needs the commands above.

### Hosted documentation

The generated site is published to Netlify, so it can be read without building
anything:

**https://controlsystemslean.netlify.app/**

To rebuild and redeploy after changing any Lean source:

```bash
cd docbuild
lake build ControlSystems:docs
cd ..
netlify deploy --prod --dir=docbuild/.lake/build/doc
```

The repository is linked to the Netlify project `controlsystemslean` (the site
ID is stored in `.netlify/state.json`). `.github/workflows/docs.yml` builds the
same site in CI on pushes to `master`; it is set up to publish to GitHub Pages
once Pages is enabled for the repository
(Settings → Pages → Build and deployment → Source: **GitHub Actions**). The
first CI run also generates the pages for the Mathlib modules in the import
closure, which takes a while; later runs restore them from the Actions cache.

## Dependencies

- [Mathlib](https://github.com/leanprover-community/mathlib4) (v4.27.0)
