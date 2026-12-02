module

public import ControlSystems.DiscreteTime.EdgeTheorem.EdgeTheoremDefs
public import ControlSystems.DiscreteTime.EdgeTheorem.BasicLemmas
public import ControlSystems.DiscreteTime.EdgeTheorem.PreliminaryLemmas
public import ControlSystems.DiscreteTime.EdgeTheorem.ExposedFaceLemmas
public import ControlSystems.DiscreteTime.EdgeTheorem.EdgeDescent
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

open Polynomial Affine FiniteDimensional LinearMap Set Complex
open Filter Topology

namespace CoeffBox

/-! # Lemma 6.2 (edgetheorem.md, Lemma 6.2): ∂R(F) ⊆ R(∂F)

For a 2-dimensional exposed face `F` of a polytope `P`, the frontier of the
root space of `F` lies in the root space of the relative boundary of `F`.

`lemma62` proves this uniformly in `s*`, following the book's complex-case
argument:

- Case A (`dim (P_sc ⊓ dir F) ≥ 1`, the book's `[V, −W]` rank-deficient):
  `exists_boundary_point_in_face_rootspace_complex` moves `δ*` to a point of
  `relativeBoundary F` that is still a root at `s*`.
- Case B (`dim (P_sc ⊓ dir F) = 0`, the book's `[V, −W]` of full rank):
  `aff(F)` is parametrized by two basis vectors `faceCols`, and for each `k`
  the two real equations `Re δ(sₖ) = Im δ(sₖ) = 0` are solved for the two
  coordinates by Cramer's rule (`detOf`); the solution `δₖ` tends to `δ*`
  and lies in `aff(F) ∖ F`, so `δ*` is not in the relative interior.
  This is equivalent to the book's (6.10) and (6.15)–(6.16), but works in the
  2-dimensional parametrization of `aff(F)` instead of inverting the
  `(n+1) × (n+1)` matrix `[V, −Wₖ]`, so the `W`-matrix and the offsets `νₖ`
  are not needed.

The book's real-variable shortcut (a ray `δ* + t • v` with
`v ∈ P_sr ∩ dir F` escaping the bounded face `F`) is the real-axis alternative
to Case A: at real `s*` the kernel `P_sr` has dimension `n` in `ℝ^{n+1}`, so
its intersection with the 2-dimensional `dir F` is nontrivial. Off the real
axis the kernel `P_sc` has dimension `n − 1` and Case B can occur, while both
cases above are uniform in `s*`; the shortcut is therefore omitted rather than
kept as a parallel proof.
-/

/-- Evaluation at a complex point expanded as a finite power sum in the point. -/
lemma evalAtComplex_eq_sum (δ : CoeffVec n) (s : ℂ) :
    evalAtComplex (n := n) s δ =
      ∑ j : Fin (n + 1), (algebraMap ℝ ℂ) (δ j) * (s ^ (j.val : ℕ)) := by
  have h : ((polyOfVec δ).map (algebraMap ℝ ℂ)).eval s =
      ∑ j : Fin (n + 1), (algebraMap ℝ ℂ) (δ j) * (s ^ (j.val : ℕ)) := by
    calc
      ((polyOfVec δ).map (algebraMap ℝ ℂ)).eval s = (polyOfVec δ).eval₂ (algebraMap ℝ ℂ) s := by
        rw [Polynomial.eval_map]
      _ = (∑ j : Fin (n+1), Polynomial.monomial j.val (δ j)).eval₂ (algebraMap ℝ ℂ) s := rfl
      _ = ∑ j : Fin (n+1), ((Polynomial.monomial j.val (δ j)).eval₂ (algebraMap ℝ ℂ) s) := by
        simp [Polynomial.eval₂_finset_sum]
      _ = ∑ j : Fin (n+1), (algebraMap ℝ ℂ : ℝ → ℂ) (δ j) * (s ^ (j.val : ℕ)) := by
        simp [Polynomial.eval₂_monomial]
  simpa [evalAtComplex] using h

/-- If `W` is compact, then `RootSpaceSet W` is closed in ℂ.
Proof: `evalAtComplex s δ = ((polyOfVec δ).map (algebraMap ℝ ℂ)).eval s` is jointly continuous
in `(δ, s)`, so its zero set intersected with `W × ℂ` is closed. Projecting to ℂ via `snd`
preserves closedness because `W` is compact. -/
lemma rootSpaceSet_isClosed_of_isCompact {n : ℕ} {W : Set (CoeffVec n)} (hW : IsCompact W) :
    IsClosed (RootSpaceSet W) := by
  haveI : CompactSpace (Subtype W) := isCompact_iff_compactSpace.mp hW
  have h_closed_map : IsClosedMap (Prod.snd : (Subtype W) × ℂ → ℂ) :=
    isClosedMap_snd_of_compactSpace
  let Z : Set ((Subtype W) × ℂ) := { p | evalAtComplex (n := n) p.2 p.1.val = 0 }
  have hZ_closed : IsClosed Z := by
    have h_sum : Continuous (fun p : (Subtype W) × ℂ =>
        ∑ j : Fin (n + 1), (algebraMap ℝ ℂ : ℝ → ℂ) (p.1.val j) * (p.2 ^ (j.val : ℕ))) := by
      refine continuous_finset_sum _ (fun j _ => ?_)
      exact Continuous.mul
        ((continuous_algebraMap ℝ ℂ).comp
          (((continuous_apply j).comp continuous_subtype_val).comp continuous_fst))
        (continuous_snd.pow (j.val : ℕ))
    have h_fun : (fun p : (Subtype W) × ℂ => evalAtComplex (n := n) p.2 p.1.val) =
        fun p => ∑ j : Fin (n + 1), (algebraMap ℝ ℂ : ℝ → ℂ) (p.1.val j) * (p.2 ^ (j.val : ℕ)) :=
      funext fun p => evalAtComplex_eq_sum p.1.val p.2
    have h_cont : Continuous (fun p : (Subtype W) × ℂ => evalAtComplex (n := n) p.2 p.1.val) := by
      rw [h_fun]
      exact h_sum
    exact isClosed_singleton.preimage h_cont
  have h_image : Prod.snd '' Z = RootSpaceSet W := by
    ext s; constructor
    · rintro ⟨a, ha, ha_eq⟩
      rcases a with ⟨x, s'⟩
      have h_s'_eq_s : s' = s := by simpa using ha_eq
      rw [RootSpaceSet, Set.mem_setOf_eq]
      refine ⟨x.val, x.property, ?_⟩
      rwa [← h_s'_eq_s]
    · rintro ⟨δ, hδ, hroot⟩
      let x : Subtype W := ⟨δ, hδ⟩
      refine ⟨(x, s), ?_, rfl⟩
      rw [Polynomial.IsRoot] at hroot
      exact hroot
  rw [← h_image]
  exact h_closed_map Z hZ_closed

/-! ### Building blocks -/

/-- Positive dimension of the linear intersection
`P_sc n s ⊓ (affineSpan ℝ F).direction` transfers to positive dimension of
the direction of `affineSpan ℝ (↑(P_sc n s) ∩ ↑(affineSpan ℝ F))`. -/
private lemma h_inter_dim_of_meet {n : ℕ} (F : Set (CoeffVec n)) (s : ℂ)
    (δ : CoeffVec n) (hδU : δ ∈ PscSet n s) (hδF : δ ∈ F)
    (h : dim (P_sc n s ⊓ (affineSpan ℝ F).direction) ≥ 1) :
    dim (meetDir n (P_sc n s) (affineSpan ℝ F)) ≥ 1 := by
  unfold meetDir
  have hδA : δ ∈ affineSpan ℝ F := subset_affineSpan ℝ F hδF
  have hA : affineSpan ℝ (PscSet n s ∩ (affineSpan ℝ F : Set (CoeffVec n))) =
      (P_sc n s).toAffineSubspace ⊓ affineSpan ℝ F := by
    rw [affineSpan_inter (P_sc n s) (affineSpan ℝ F)]
  have hD : ((P_sc n s).toAffineSubspace ⊓ affineSpan ℝ F).direction =
      P_sc n s ⊓ (affineSpan ℝ F).direction :=
    intersection_direction_eq (P_sc n s) (affineSpan ℝ F) δ hδU hδA
  rw [hA, hD]
  exact h

/-- For fixed `δ`, the map `s ↦ evalAtComplex s δ` is continuous. -/
lemma continuous_evalAtComplex (δ : CoeffVec n) :
    Continuous fun s : ℂ => evalAtComplex (n := n) s δ := by
  have h_fun : (fun s : ℂ => evalAtComplex (n := n) s δ) =
      (fun s : ℂ => ∑ j : Fin (n + 1), (algebraMap ℝ ℂ) (δ j) * s ^ (j.val : ℕ)) :=
    funext fun s => evalAtComplex_eq_sum δ s
  rw [h_fun]
  refine continuous_finset_sum _ (fun j _ => ?_)
  exact continuous_const.mul ((continuous_id).pow (j.val : ℕ))

/-- Sequential form of `continuous_evalAtComplex`. -/
lemma tendsto_evalAtComplex {α : Type*} [TopologicalSpace α] {l : Filter α}
    {s : α → ℂ} {s₀ : ℂ} (hs : Tendsto s l (𝓝 s₀)) (δ : CoeffVec n) :
    Tendsto (fun x => evalAtComplex (n := n) (s x) δ) l
      (𝓝 (evalAtComplex (n := n) s₀ δ)) :=
  ((continuous_evalAtComplex (n := n) δ).tendsto s₀).comp hs

/-- Real and imaginary parts of `evalAtComplex` along a convergent sequence. -/
private lemma tendsto_re_im_evalAtComplex {α : Type*} [TopologicalSpace α] {l : Filter α}
    {s : α → ℂ} {s₀ : ℂ} (hs : Tendsto s l (𝓝 s₀)) (δ : CoeffVec n) :
    Tendsto (fun x => (evalAtComplex (n := n) (s x) δ).re) l
        (𝓝 (evalAtComplex (n := n) s₀ δ).re) ∧
      Tendsto (fun x => (evalAtComplex (n := n) (s x) δ).im) l
        (𝓝 (evalAtComplex (n := n) s₀ δ).im) :=
  ⟨(Complex.continuous_re.tendsto _).comp (tendsto_evalAtComplex hs δ),
    (Complex.continuous_im.tendsto _).comp (tendsto_evalAtComplex hs δ)⟩

/-! ### Affine parametrization of the face -/

/-- A basis of the direction of `affineSpan ℝ F` indexed by `Fin 2`, from
`hF_dim_2` via `Module.finBasisOfFinrankEq`. -/
noncomputable def faceDirBasis {n : ℕ} (F : Set (CoeffVec n))
    (hF_dim_2 : dim (affineSpan ℝ F).direction = 2) :
    Module.Basis (Fin 2) ℝ (affineSpan ℝ F).direction :=
  Module.finBasisOfFinrankEq ℝ _ hF_dim_2

/-- The two basis vectors as ambient coefficient vectors. -/
noncomputable def faceCols {n : ℕ} (F : Set (CoeffVec n))
    (hF_dim_2 : dim (affineSpan ℝ F).direction = 2) :
    Fin 2 → CoeffVec n :=
  fun i => ((faceDirBasis F hF_dim_2 i : (affineSpan ℝ F).direction).val)

/-- Each basis vector lies in the direction. -/
lemma faceCols_mem_dir {n : ℕ} (F : Set (CoeffVec n))
    (hF_dim_2 : dim (affineSpan ℝ F).direction = 2)
    (i : Fin 2) : faceCols F hF_dim_2 i ∈ (affineSpan ℝ F).direction :=
  (faceDirBasis F hF_dim_2 i).property

/-! ### Case B, step 1: the approximating sequence (6.11) -/

/-- From `s* ∈ R(F)` and `s* ∈ closure((R(F))ᶜ)` extract a sequence
`s_seq` with `s_seq k ∉ R(F)`, `s_seq k ≠ s*`, converging to `s*`
(textbook (6.11) setup, radii `1/(k+1)`). -/
lemma exists_seq_notin_RootSpaceSet_tendsto {n : ℕ} {F : Set (CoeffVec n)}
    {s_star : ℂ} (hs_in : s_star ∈ RootSpaceSet F)
    (h : s_star ∈ closure (RootSpaceSet F)ᶜ) :
    ∃ s_seq : ℕ → ℂ, (∀ k, s_seq k ∉ RootSpaceSet F) ∧
      (∀ k, s_seq k ≠ s_star) ∧ Tendsto s_seq atTop (𝓝 s_star) := by
  have h1 : ∀ k : ℕ, ∃ y, y ∉ RootSpaceSet F ∧ dist s_star y < 1 / (k + 1) := by
    intro k
    have hpos : (0:ℝ) < 1 / (k + 1) := by positivity
    obtain ⟨y, hy, hdy⟩ := Metric.mem_closure_iff.mp h _ hpos
    exact ⟨y, hy, hdy⟩
  choose s_seq hs_out hdist using h1
  refine ⟨s_seq, hs_out, ?_, ?_⟩
  · intro k hEq
    exact hs_out k (by rw [hEq]; exact hs_in)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hev : ∀ᶠ k : ℕ in atTop, 1 / (k + 1) < ε :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (eventually_lt_nhds hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact ⟨N, fun k hk => by
      calc dist (s_seq k) s_star = dist s_star (s_seq k) := dist_comm _ _
        _ ≤ 1 / (k + 1) := le_of_lt (hdist k)
        _ < ε := hN k hk⟩

/-- A `faceCols` combination that vanishes has all coefficients zero (basis independence). -/
private lemma eq_zero_of_faceCols_combo {n : ℕ} (F : Set (CoeffVec n))
    (hF_dim_2 : dim (affineSpan ℝ F).direction = 2) (lam : Fin 2 → ℝ)
    (hh : (lam 0 • faceCols F hF_dim_2 0 + lam 1 • faceCols F hF_dim_2 1) = 0) :
    ∀ k : Fin 2, lam k = 0 := by
  classical
  let b := faceDirBasis F hF_dim_2
  have hw : (lam 0 • b 0 + lam 1 • b 1 : (affineSpan ℝ F).direction) = 0 :=
    Subtype.ext (by simpa [faceCols, b] using hh)
  have h1 : b.repr (lam 0 • b 0 + lam 1 • b 1) = (0 : Fin 2 →₀ ℝ) := by rw [hw, map_zero]
  have h2 : b.repr (lam 0 • b 0 + lam 1 • b 1)
      = (lam 0 : ℝ) • Finsupp.single 0 1 + (lam 1 : ℝ) • Finsupp.single 1 1 := by
    rw [LinearEquiv.map_add, LinearEquiv.map_smul, LinearEquiv.map_smul,
      Module.Basis.repr_self (b := b), Module.Basis.repr_self (b := b)]
  rw [h2] at h1
  intro k
  have hk : k = 0 ∨ k = 1 := by
    have hlt := k.isLt
    have : k.val = 0 ∨ k.val = 1 := by lia
    rcases this with hz | ho
    · left; exact Fin.ext hz
    · right; exact Fin.ext ho
  have h3 := DFunLike.congr_fun h1 k
  simp only [Finsupp.zero_apply] at h3
  rcases hk with rfl | rfl
  · have e0 : ((lam 0 : ℝ) • Finsupp.single (0 : Fin 2) (1 : ℝ)
        + (lam 1 : ℝ) • Finsupp.single (1 : Fin 2) (1 : ℝ)) (0 : Fin 2)
        = lam 0 := by
      simp [Finsupp.add_apply, Finsupp.single_eq_same]
    rw [e0] at h3
    exact h3
  · have e1 : ((lam 0 : ℝ) • Finsupp.single (0 : Fin 2) (1 : ℝ)
        + (lam 1 : ℝ) • Finsupp.single (1 : Fin 2) (1 : ℝ)) (1 : Fin 2)
        = lam 1 := by
      simp [Finsupp.add_apply, Finsupp.single_eq_same]
    rw [e1] at h3
    exact h3

/-! ### Case B helpers: transverse 2×2 determinant -/

/-- Determinant of the 2×2 real matrix `[Re c₀, Re c₁; Im c₀, Im c₁]`
where `cᵢ(s) = evalAtComplex s Vᵢ`. Nonvanishing at `s*` is exactly the
transversality `P_sc ∩ dir = ⊥` (textbook `[V,−W]` full-rank, Case B). -/
noncomputable def detOf {n : ℕ} (V0 V1 : CoeffVec n) (s : ℂ) : ℝ :=
  (evalAtComplex (n := n) s V0).re * (evalAtComplex (n := n) s V1).im -
    (evalAtComplex (n := n) s V1).re * (evalAtComplex (n := n) s V0).im

/-- Continuity of `detOf` in `s` (each entry is `Re/Im` of a polynomial in `s`). -/
lemma continuous_detOf {n : ℕ} (V0 V1 : CoeffVec n) :
    Continuous (fun s : ℂ => detOf (n := n) V0 V1 s) := by
  unfold detOf
  apply Continuous.sub
  · apply Continuous.mul
    · exact Complex.continuous_re.comp (continuous_evalAtComplex V0)
    · exact Complex.continuous_im.comp (continuous_evalAtComplex V1)
  · apply Continuous.mul
    · exact Complex.continuous_re.comp (continuous_evalAtComplex V1)
    · exact Complex.continuous_im.comp (continuous_evalAtComplex V0)

/-- Sequential form: `detOf` along a convergent sequence. -/
lemma tendsto_detOf {n : ℕ} (V0 V1 : CoeffVec n) {s_seq : ℕ → ℂ} {s_star : ℂ}
    (hs : Tendsto s_seq atTop (𝓝 s_star)) :
    Tendsto (fun k => detOf (n := n) V0 V1 (s_seq k)) atTop
      (𝓝 (detOf (n := n) V0 V1 s_star)) :=
  ((continuous_detOf (n := n) V0 V1).tendsto s_star).comp hs

/-- `Re` of an `ℝ`-smul on `ℂ`, coordinate-wise. -/
private lemma real_smul_re (x : ℝ) (c : ℂ) : (x • c).re = x * c.re := by
  rw [Algebra.smul_def]
  simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

/-- `Im` of an `ℝ`-smul on `ℂ`, coordinate-wise. -/
private lemma real_smul_im (x : ℝ) (c : ℂ) : (x • c).im = x * c.im := by
  rw [Algebra.smul_def]
  simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]

/-- Transversality implies the 2×2 determinant is nonzero.
If `det = 0`, an explicit nonzero kernel vector `(x,y)` gives
`x•V₀ + y•V₁ ∈ P_sc ⊓ dir = ⊥`, contradicting `faceCols` independence. -/
private lemma detOf_ne_zero_of_transverse {n : ℕ} (F : Set (CoeffVec n))
    (hF_dim_2 : dim (affineSpan ℝ F).direction = 2) (s_star : ℂ)
    (hinf : P_sc n s_star ⊓ (affineSpan ℝ F).direction = ⊥) :
    detOf (n := n) (faceCols F hF_dim_2 0) (faceCols F hF_dim_2 1) s_star ≠ 0 := by
  classical
  set V0 := faceCols F hF_dim_2 0 with hV0
  set V1 := faceCols F hF_dim_2 1 with hV1
  set c0 := evalAtComplex (n := n) s_star V0 with hc0
  set c1 := evalAtComplex (n := n) s_star V1 with hc1
  intro hdet
  have hdet_eq : c0.re * c1.im - c1.re * c0.im = 0 := hdet
  -- Build an explicit nonzero kernel vector for `M = [[Re c₀, Re c₁],[Im c₀, Im c₁]]`.
  obtain ⟨x, y, hne, hrow1, hrow2⟩ :
      ∃ x y : ℝ, ¬ (x = 0 ∧ y = 0) ∧
        (c0.re * x + c1.re * y = 0) ∧ (c0.im * x + c1.im * y = 0) := by
    by_cases hdc : c1.im = 0 ∧ c0.im = 0
    · obtain ⟨hd0, hc0im⟩ := hdc
      by_cases hab : c0.re = 0 ∧ c1.re = 0
      · obtain ⟨ha0, hb0⟩ := hab
        refine ⟨1, 0, by simp, ?_, ?_⟩
        · simp [ha0, hb0]
        · simp [hd0, hc0im]
      · -- second row is zero; kill the first row with `(-b, a)`
        refine ⟨-c1.re, c0.re, ?_, ?_, ?_⟩
        · intro hcon
          rcases hcon with ⟨h1, h2⟩
          apply hab
          constructor
          · linarith
          · linarith
        · ring
        · simp [hd0, hc0im]
    · -- `(d, -c) ≠ 0` kills both rows via `det = 0`
      refine ⟨c1.im, -c0.im, ?_, ?_, ?_⟩
      · intro hcon
        rcases hcon with ⟨h1, h2⟩
        apply hdc
        constructor
        · linarith
        · linarith
      · linarith [hdet_eq]
      · ring
  -- The corresponding direction vector lies in `P_sc ⊓ dir`.
  have heval : evalAtComplex (n := n) s_star (x • V0 + y • V1) = 0 := by
    have hRe : (evalAtComplex (n := n) s_star (x • V0 + y • V1)).re = 0 := by
      have hmap : (evalAtComplex (n := n) s_star (x • V0 + y • V1)).re =
          x * (evalAtComplex (n := n) s_star V0).re +
            y * (evalAtComplex (n := n) s_star V1).re := by
        rw [map_add, map_smul, map_smul, Complex.add_re, real_smul_re,
          real_smul_re]
      rw [hmap]
      have hc0r : (evalAtComplex (n := n) s_star V0).re = c0.re := rfl
      have hc1r : (evalAtComplex (n := n) s_star V1).re = c1.re := rfl
      rw [hc0r, hc1r]
      linarith [hrow1]
    have hIm : (evalAtComplex (n := n) s_star (x • V0 + y • V1)).im = 0 := by
      have hmap : (evalAtComplex (n := n) s_star (x • V0 + y • V1)).im =
          x * (evalAtComplex (n := n) s_star V0).im +
            y * (evalAtComplex (n := n) s_star V1).im := by
        rw [map_add, map_smul, map_smul, Complex.add_im, real_smul_im,
          real_smul_im]
      rw [hmap]
      have hc0i : (evalAtComplex (n := n) s_star V0).im = c0.im := rfl
      have hc1i : (evalAtComplex (n := n) s_star V1).im = c1.im := rfl
      rw [hc0i, hc1i]
      linarith [hrow2]
    exact Complex.ext hRe hIm
  have hmemU : x • V0 + y • V1 ∈ P_sc n s_star := by
    unfold P_sc
    rw [LinearMap.mem_ker]
    exact heval
  have hmemL : x • V0 + y • V1 ∈ (affineSpan ℝ F).direction := by
    apply _root_.Submodule.add_mem
    · apply _root_.Submodule.smul_mem
      exact faceCols_mem_dir F hF_dim_2 0
    · apply _root_.Submodule.smul_mem
      exact faceCols_mem_dir F hF_dim_2 1
  have hmemInf : x • V0 + y • V1 ∈ P_sc n s_star ⊓ (affineSpan ℝ F).direction :=
    ⟨hmemU, hmemL⟩
  rw [hinf] at hmemInf
  have hzero : x • V0 + y • V1 = 0 := by
    simpa using hmemInf
  have hlam : ∀ k : Fin 2, (fun i => if i = 0 then x else y) k = 0 := by
    have h' : ((fun i => if i = 0 then x else y) 0 • V0 +
        (fun i => if i = 0 then x else y) 1 • V1) = 0 := by
      simpa using hzero
    exact eq_zero_of_faceCols_combo F hF_dim_2 _ h'
  have hx0 : x = 0 := hlam 0
  have hy0 : y = 0 := by
    have := hlam 1
    simpa using this
  exact hne ⟨hx0, hy0⟩

/-- **Lemma 6.2:** if `s*` lies on the frontier of `RootSpaceSet F` for a
2-dimensional exposed face `F` of `P`, then `s*` is a root of a coefficient
vector on the relative boundary of `F`: `∂R(F) ⊆ R(∂F)`.

The proof (Case A/B below) is uniform in `s*` and needs neither a reality
hypothesis nor `n ≥ 1`; see the module docstring. -/
theorem lemma62 {n : ℕ} (P : Polytope n)
    (F : Set (CoeffVec n)) (hF_exp : IsExposedFace P F)
    (hF_dim_2 : dim (affineSpan ℝ F).direction = 2)
    (s_star : ℂ) (hs_star_front : s_star ∈ frontier (RootSpaceSet F)) :
    s_star ∈ RootSpaceSet (relativeBoundary F) := by
  have hF_compact : IsCompact F := isExposedFace_isCompact P hF_exp
  have h_root_closed : IsClosed (RootSpaceSet F) :=
    rootSpaceSet_isClosed_of_isCompact hF_compact
  have hs_star_in_RF : s_star ∈ RootSpaceSet F := by
    have h_sub : frontier (RootSpaceSet F) ⊆ RootSpaceSet F := by
      calc
        frontier (RootSpaceSet F) ⊆ closure (RootSpaceSet F) := frontier_subset_closure
        _ = RootSpaceSet F := h_root_closed.closure_eq
    exact h_sub hs_star_front
  rcases hs_star_in_RF with ⟨δ_star, hδ_star_in_F, hδ_star_root⟩
  have hδ_star_Psc : δ_star ∈ PscSet n s_star :=
    mem_P_sc_of_isRoot s_star δ_star hδ_star_root
  by_cases hA : dim (P_sc n s_star ⊓ (affineSpan ℝ F).direction) ≥ 1
  · obtain ⟨δ_hat, ⟨hδ_hat_F, hδ_hat_Psc⟩, _, hδ_hat_notrelint⟩ :=
      exists_boundary_point_in_face_rootspace_complex P s_star δ_star F hF_exp
        hδ_star_in_F hδ_star_Psc
        (h_inter_dim_of_meet F s_star δ_star hδ_star_Psc hδ_star_in_F hA)
    have hk : evalAtComplex (n := n) s_star δ_hat = 0 := by
      simpa only [PscSet, P_sc] using hδ_hat_Psc
    have hroot : ((polyOfVec δ_hat).map (algebraMap ℝ ℂ)).IsRoot s_star := by
      rw [Polynomial.IsRoot]
      have h_eval : ((polyOfVec δ_hat).map (algebraMap ℝ ℂ)).eval s_star
          = evalAtComplex (n := n) s_star δ_hat := rfl
      rw [h_eval, hk]
    exact rootspace_mem_of_isRoot s_star δ_hat hroot (relativeBoundary F)
      ⟨hδ_hat_F, hδ_hat_notrelint⟩
  · -- Case B: transverse (`dim = 0`), textbook `[V,−W]` full-rank.
    -- Then `aff(F) ∩ P_sc = {δ*}`, and the approximating `sₙ → s*`
    -- give `δₙ ∈ aff(F) ∖ F` with `δₙ → δ*`, so `δ* ∈ ∂F`.
    have hdim0 : dim (P_sc n s_star ⊓ (affineSpan ℝ F).direction) = 0 := by
      lia
    have hinf : P_sc n s_star ⊓ (affineSpan ℝ F).direction = ⊥ :=
      (Submodule.finrank_eq_zero (R := ℝ) (M := CoeffVec n)).mp hdim0
    have hc : s_star ∈ closure (RootSpaceSet F)ᶜ := by
      rw [frontier_eq_closure_inter_closure] at hs_star_front
      exact hs_star_front.2
    obtain ⟨s_seq, hs_out, _hs_ne, hs_tendsto⟩ :=
      exists_seq_notin_RootSpaceSet_tendsto
        (rootspace_mem_of_isRoot s_star δ_star hδ_star_root F hδ_star_in_F) hc
    -- Face basis and determinant setup.
    set V0 := faceCols F hF_dim_2 0
    set V1 := faceCols F hF_dim_2 1
    have hV0dir : V0 ∈ (affineSpan ℝ F).direction := faceCols_mem_dir F hF_dim_2 0
    have hV1dir : V1 ∈ (affineSpan ℝ F).direction := faceCols_mem_dir F hF_dim_2 1
    have hdet_ne : detOf (n := n) V0 V1 s_star ≠ 0 :=
      detOf_ne_zero_of_transverse F hF_dim_2 s_star hinf
    have hdet_tendsto :
        Tendsto (fun k => detOf (n := n) V0 V1 (s_seq k)) atTop
          (𝓝 (detOf (n := n) V0 V1 s_star)) :=
      tendsto_detOf V0 V1 hs_tendsto
    have hev_det : ∀ᶠ k in atTop, detOf (n := n) V0 V1 (s_seq k) ≠ 0 :=
      hdet_tendsto.eventually_ne hdet_ne
    -- Evaluation data and its limits.
    have heval_star : evalAtComplex (n := n) s_star δ_star = 0 := hδ_star_root
    have ha_tendsto : Tendsto (fun k => (evalAtComplex (n := n) (s_seq k) V0).re)
        atTop (𝓝 (evalAtComplex (n := n) s_star V0).re) :=
      (tendsto_re_im_evalAtComplex hs_tendsto V0).1
    have hb_tendsto : Tendsto (fun k => (evalAtComplex (n := n) (s_seq k) V1).re)
        atTop (𝓝 (evalAtComplex (n := n) s_star V1).re) :=
      (tendsto_re_im_evalAtComplex hs_tendsto V1).1
    have hc_tendsto : Tendsto (fun k => (evalAtComplex (n := n) (s_seq k) V0).im)
        atTop (𝓝 (evalAtComplex (n := n) s_star V0).im) :=
      (tendsto_re_im_evalAtComplex hs_tendsto V0).2
    have hd_tendsto : Tendsto (fun k => (evalAtComplex (n := n) (s_seq k) V1).im)
        atTop (𝓝 (evalAtComplex (n := n) s_star V1).im) :=
      (tendsto_re_im_evalAtComplex hs_tendsto V1).2
    have hb0_tendsto : Tendsto (fun k => -(evalAtComplex (n := n) (s_seq k) δ_star).re)
        atTop (𝓝 0) := by
      have h := (tendsto_re_im_evalAtComplex hs_tendsto δ_star).1
      rw [heval_star] at h
      simpa using h.neg
    have hb1_tendsto : Tendsto (fun k => -(evalAtComplex (n := n) (s_seq k) δ_star).im)
        atTop (𝓝 0) := by
      have h := (tendsto_re_im_evalAtComplex hs_tendsto δ_star).2
      rw [heval_star] at h
      simpa using h.neg
    -- Cramer's rule solution `λₖ` and points `δₖ ∈ aff(F)`.
    set detk : ℕ → ℝ := fun k => detOf (n := n) V0 V1 (s_seq k) with hdetk
    set ak : ℕ → ℝ := fun k => (evalAtComplex (n := n) (s_seq k) V0).re with hak
    set bk : ℕ → ℝ := fun k => (evalAtComplex (n := n) (s_seq k) V1).re with hbk
    set ck : ℕ → ℝ := fun k => (evalAtComplex (n := n) (s_seq k) V0).im with hck
    set dk : ℕ → ℝ := fun k => (evalAtComplex (n := n) (s_seq k) V1).im with hdk
    set b0k : ℕ → ℝ := fun k => -(evalAtComplex (n := n) (s_seq k) δ_star).re with hb0k
    set b1k : ℕ → ℝ := fun k => -(evalAtComplex (n := n) (s_seq k) δ_star).im with hb1k
    set lam0 : ℕ → ℝ := fun k => (b0k k * dk k - bk k * b1k k) / detk k with hlam0
    set lam1 : ℕ → ℝ := fun k => (ak k * b1k k - b0k k * ck k) / detk k with hlam1
    set deltak : ℕ → CoeffVec n :=
      fun k => δ_star + (lam0 k • V0 + lam1 k • V1) with hdeltak
    have hlam0_tendsto : Tendsto lam0 atTop (𝓝 0) := by
      have hnum : Tendsto (fun k => b0k k * dk k - bk k * b1k k) atTop (𝓝 0) := by
        simpa using (hb0_tendsto.mul hd_tendsto).sub (hb_tendsto.mul hb1_tendsto)
      have hden : Tendsto detk atTop (𝓝 (detOf (n := n) V0 V1 s_star)) := hdet_tendsto
      have := hnum.div hden hdet_ne
      simpa using this
    have hlam1_tendsto : Tendsto lam1 atTop (𝓝 0) := by
      have hnum : Tendsto (fun k => ak k * b1k k - b0k k * ck k) atTop (𝓝 0) := by
        simpa using (ha_tendsto.mul hb1_tendsto).sub (hb0_tendsto.mul hc_tendsto)
      have hden : Tendsto detk atTop (𝓝 (detOf (n := n) V0 V1 s_star)) := hdet_tendsto
      have := hnum.div hden hdet_ne
      simpa using this
    have hδ_aff : δ_star ∈ affineSpan ℝ F := subset_affineSpan ℝ F hδ_star_in_F
    have hdeltak_aff_all : ∀ k, deltak k ∈ affineSpan ℝ F := by
      intro k
      have hcombo : lam0 k • V0 + lam1 k • V1 ∈ (affineSpan ℝ F).direction := by
        apply _root_.Submodule.add_mem
        · apply _root_.Submodule.smul_mem _ _ hV0dir
        · apply _root_.Submodule.smul_mem _ _ hV1dir
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hcombo hδ_aff
      have h_eq : ((lam0 k • V0 + lam1 k • V1) +ᵥ δ_star : CoeffVec n) =
          deltak k := by
        simp only [hdeltak, vadd_eq_add]
        rw [add_comm]
      rwa [h_eq] at hmem
    have hdeltak_aff : ∀ᶠ k in atTop, deltak k ∈ affineSpan ℝ F :=
      Eventually.of_forall hdeltak_aff_all
    -- `δₖ` carries root `sₖ` whenever `detₖ ≠ 0` (Cramer solves `Mₖλ = b`).
    have hev_root : ∀ᶠ k in atTop,
        evalAtComplex (n := n) (s_seq k) (deltak k) = 0 := by
      filter_upwards [hev_det] with k hk
      have hkdet : detk k ≠ 0 := by simpa [hdetk] using hk
      have hdet_eq : detk k = ak k * dk k - bk k * ck k := by
        simp [hdetk, hak, hbk, hck, hdk, detOf]
      have hM0 : ak k * lam0 k + bk k * lam1 k = b0k k := by
        simp only [hlam0, hlam1]
        field_simp
        rw [hdet_eq]
        ring
      have hM1 : ck k * lam0 k + dk k * lam1 k = b1k k := by
        simp only [hlam0, hlam1]
        field_simp
        rw [hdet_eq]
        ring
      have heval_eq : evalAtComplex (n := n) (s_seq k) (deltak k) =
          evalAtComplex (n := n) (s_seq k) δ_star +
            (lam0 k • evalAtComplex (n := n) (s_seq k) V0 +
              lam1 k • evalAtComplex (n := n) (s_seq k) V1) := by
        simp [hdeltak, map_add, map_smul]
      have hRe : (evalAtComplex (n := n) (s_seq k) (deltak k)).re = 0 := by
        rw [heval_eq, Complex.add_re, Complex.add_re, real_smul_re, real_smul_re]
        have hrhs : (evalAtComplex (n := n) (s_seq k) δ_star).re = -b0k k := by
          simp [hb0k]
        have ha0 : (evalAtComplex (n := n) (s_seq k) V0).re = ak k := rfl
        have hb0 : (evalAtComplex (n := n) (s_seq k) V1).re = bk k := rfl
        rw [hrhs, ha0, hb0]
        linarith [hM0]
      have hIm : (evalAtComplex (n := n) (s_seq k) (deltak k)).im = 0 := by
        rw [heval_eq, Complex.add_im, Complex.add_im, real_smul_im, real_smul_im]
        have hrhs : (evalAtComplex (n := n) (s_seq k) δ_star).im = -b1k k := by
          simp [hb1k]
        have hc0 : (evalAtComplex (n := n) (s_seq k) V0).im = ck k := rfl
        have hd0 : (evalAtComplex (n := n) (s_seq k) V1).im = dk k := rfl
        rw [hrhs, hc0, hd0]
        linarith [hM1]
      exact Complex.ext hRe hIm
    have hev_notF : ∀ᶠ k in atTop, deltak k ∉ F := by
      filter_upwards [hev_root, hdeltak_aff] with k hk haff
      intro hmem
      have hroot : ((polyOfVec (deltak k)).map (algebraMap ℝ ℂ)).IsRoot (s_seq k) := by
        rw [Polynomial.IsRoot]
        have h_eval : ((polyOfVec (deltak k)).map (algebraMap ℝ ℂ)).eval (s_seq k)
            = evalAtComplex (n := n) (s_seq k) (deltak k) := rfl
        rw [h_eval, hk]
      exact hs_out k (rootspace_mem_of_isRoot _ _ hroot F hmem)
    have hdeltak_tendsto : Tendsto deltak atTop (𝓝 δ_star) := by
      have hzero_tendsto : Tendsto (fun k => lam0 k • V0 + lam1 k • V1) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k => lam0 k • V0) atTop (𝓝 ((0 : ℝ) • V0)) :=
          hlam0_tendsto.smul tendsto_const_nhds
        have h2 : Tendsto (fun k => lam1 k • V1) atTop (𝓝 ((0 : ℝ) • V1)) :=
          hlam1_tendsto.smul tendsto_const_nhds
        simpa using h1.add h2
      have hadd : Tendsto (fun k => δ_star + (lam0 k • V0 + lam1 k • V1)) atTop
          (𝓝 (δ_star + 0)) :=
        tendsto_const_nhds.add hzero_tendsto
      simpa [hdeltak] using hadd
    -- Hence `δ* ∉ ri(F)`; otherwise `δₖ ∈ F` eventually, contradiction.
    have hnot_ri : δ_star ∉ intrinsicInterior ℝ F := by
      intro hri
      have hpre : (⟨δ_star, hδ_aff⟩ : affineSpan ℝ F) ∈
          interior ((Subtype.val : affineSpan ℝ F → CoeffVec n) ⁻¹' F) := by
        obtain ⟨y, hy, hy_val⟩ := hri
        rwa [show y = ⟨δ_star, hδ_aff⟩ from Subtype.ext hy_val] at hy
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hpre
      have hsub_tendsto : Tendsto
          (fun k : ℕ => (⟨deltak k, hdeltak_aff_all k⟩ : affineSpan ℝ F))
          atTop (𝓝 ⟨δ_star, hδ_aff⟩) := by
        have h := hdeltak_tendsto
        rw [Metric.tendsto_atTop] at h ⊢
        simpa using h
      have hev_inF : ∀ᶠ k in atTop, deltak k ∈ F := by
        filter_upwards [hsub_tendsto.eventually
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))] with k hk
        have hk' : (⟨deltak k, hdeltak_aff_all k⟩ : affineSpan ℝ F) ∈
            (Subtype.val : affineSpan ℝ F → CoeffVec n) ⁻¹' F :=
          interior_subset (hball hk)
        exact hk'
      obtain ⟨N1, hN1⟩ := eventually_atTop.mp hev_inF
      obtain ⟨N2, hN2⟩ := eventually_atTop.mp hev_notF
      exact hN2 _ (le_max_right _ _) (hN1 _ (le_max_left _ _))
    have hrel : δ_star ∈ relativeBoundary F := ⟨hδ_star_in_F, hnot_ri⟩
    exact rootspace_mem_of_isRoot s_star δ_star hδ_star_root (relativeBoundary F) hrel

end CoeffBox
