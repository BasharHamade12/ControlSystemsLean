module

public import ControlSystems.DiscreteTime.EdgeTheorem.EdgeTheoremDefs
public import ControlSystems.DiscreteTime.EdgeTheorem.BasicLemmas
public import ControlSystems.DiscreteTime.EdgeTheorem.PreliminaryLemmas
public import ControlSystems.DiscreteTime.EdgeTheorem.ExposedFaceLemmas
public import ControlSystems.DiscreteTime.EdgeTheorem.SubfaceConstruction
public import ControlSystems.DiscreteTime.EdgeTheorem.EdgeDescent
public import ControlSystems.DiscreteTime.EdgeTheorem.VertexEdge


@[expose] public section

open Polynomial Affine FiniteDimensional LinearMap Set

namespace CoeffBox

/-! # Lemma 6.1 (edgetheorem.md, Lemma 6.1)

Real `s` in `R(Omega)` lies in `R(E)` for an exposed edge `E`;
non-real `s` lies in `R(F)` for an exposed face `F` (Assumption 6.1:
positive leading coefficient on vertices).

Proof idea: `P_sr` has dim n, `P_sc` dim n-1; each meets `aff(Omega)`
in positive dimension, giving a boundary point; Hahn-Banach yields an
exposed face; descent (`EdgeDescent`) lowers `dim aff(F)` to 1 (real)
or at most 2 (complex). See `lemma61_real`, `lemma61_complex`, `lemma61`.
-/

/-- Real case of Lemma 6.1: If `s` is a real root of `P` (i.e., `s.im = 0`), then there exists an exposed edge `E` of `P` such that `s ∈ RootSpaceSet E`. -/
theorem lemma61_real (hn : n ≥ 1) (P : Polytope n) (s : ℂ) (hs : s ∈ RootSpace P)
    (hdir_ne0 : Module.finrank ℝ (affineSpan ℝ P.Ω).direction ≠ 0) :
    s.im = 0 → ∃ E, IsExposedEdge P E ∧ s ∈ RootSpaceSet E := by
  intro hreal
  unfold RootSpace RootSpaceSet at hs
  obtain ⟨δ, hδ_in_Ω, hδ_root⟩ := hs
  have hs_real : s = ↑s.re := by
    apply Complex.ext
    · simp
    · simp [hreal]

  have hδ_in_Psr : δ ∈ (P_sr n s.re : Set (CoeffVec n)) := by
    rw [hs_real] at hδ_root
    exact mem_P_sr_of_isRoot s.re δ hδ_root
  let m := Module.finrank ℝ (affineSpan ℝ (P.Ω)).direction
  by_cases hm : m ≥ 2
  · let U : Submodule ℝ (CoeffVec n) := P_sr n s.re
    let affΩ : AffineSubspace ℝ (CoeffVec n) := affineSpan ℝ (P.Ω)
    have hdim_Psr : Module.finrank ℝ U = n := P_sr_dimension s.re
    have hδ_aff : δ ∈ affΩ := subset_affineSpan ℝ P.Ω hδ_in_Ω
    let dir' := meetDir n U affΩ
    have hA_dim : Module.finrank ℝ (↥dir') ≥ 1 :=
      intersection_affine_dim_ge_one U affΩ δ hδ_in_Psr hδ_aff (by
        dsimp only [affΩ] at ⊢
        have h1 : dim U = n := hdim_Psr
        have h2 : dim (affineSpan ℝ (P.Ω)).direction ≥ 2 := hm
        omega)
    have h_boundary_root : ∃ δ_bound, δ_bound ∈ (P_sr n s.re : Set (CoeffVec n)) ∩ frontier P.Ω :=
      exists_boundary_point_in_Psr P s.re δ hδ_in_Ω hδ_in_Psr affΩ hδ_aff hA_dim
    obtain ⟨δ_bound, hδ_bound⟩ := h_boundary_root
    have hδ_bound_front : δ_bound ∈ frontier P.Ω := hδ_bound.2
    have hδ_bound_Psr : δ_bound ∈ (P_sr n s.re : Set (CoeffVec n)) := hδ_bound.1
    obtain ⟨F, hF_exposed, hδ_in_F, hs_in_RF⟩ :=
      exists_exposed_face_containing_boundary_point P s.re δ_bound hδ_bound_front hδ_bound_Psr
    let m_F := Module.finrank ℝ (affineSpan ℝ F).direction
    by_cases hm_F_ge_2 : m_F ≥ 2
    · obtain ⟨E, hE_edge, h_edge_re⟩ :=
        descend_to_exposed_edge hn P s.re F hF_exposed hs_in_RF hm_F_ge_2 hdir_ne0
      use E, hE_edge
      rw [← hs_real] at h_edge_re
      exact h_edge_re
    · by_cases hm_F_1 : m_F = 1
      · refine ⟨F, isExposedEdge_of_dim_1 hF_exposed hm_F_1, ?_⟩
        rw [hs_real]
        exact hs_in_RF
      · -- F has dim 0: singleton face. Fall back to exists_exposed_edge_through_vertex.
        obtain ⟨E, hE_edge, hs_re_RF⟩ :=
          exists_exposed_edge_through_vertex hn P s.re δ_bound hδ_bound_front hδ_bound_Psr
            hdir_ne0
        use E, hE_edge
        rw [hs_real]
        exact hs_re_RF
  · by_cases hm0 : m = 0
    · omega
    · have hm1 : m = 1 := by omega
      have h_Ω_is_edge : IsExposedEdge P P.Ω :=
        exposed_edge_of_dir_one hn P hm1
      refine ⟨P.Ω, h_Ω_is_edge, ?_⟩
      rw [hs_real]
      exact rootspace_mem_of_eval_zero s.re δ
        (mem_P_sr_of_isRoot s.re δ (by
          rw [← hs_real]
          exact hδ_root)) P.Ω hδ_in_Ω

/-- Complex case of Lemma 6.1: If `s` has nonzero imaginary part and `P` satisfies Assumption 6.1
  (all vertices have positive leading coefficient), then there exists an exposed face `F` of `P`
  such that `s ∈ RootSpaceSet F`. -/
theorem lemma61_complex_with_dim (hn : n ≥ 1) (P : Polytope n) (s : ℂ) (hs : s ∈ RootSpace P)
    (hleading : ∀ v ∈ P.vertices, 0 < v (Fin.last n)) : s.im ≠ 0 →
    ∃ F, IsExposedFace P F ∧ s ∈ RootSpaceSet F ∧
      Module.finrank ℝ (affineSpan ℝ F).direction ≤ 2 := by
  intro hcomplex
  by_cases hn2 : n ≥ 2
  · unfold RootSpace RootSpaceSet at hs
    -- The family `Ω` is non-degenerate here: with `s` complex, `δ` varies, so
    -- `affineSpan ℝ P.Ω` cannot have direction 0. See `hdir_ne0` uses below.
    obtain ⟨δ, hδ_in_Ω, hδ_root⟩ := hs
    have hδ_in_Psc : δ ∈ (P_sc n s : Set (CoeffVec n)) :=
      mem_P_sc_of_isRoot s δ hδ_root
    by_cases hmm3 : Module.finrank ℝ (affineSpan ℝ (P.Ω)).direction ≥ 3
    case neg =>
      -- Direction at most 2 < n + 1 (this branch has n ≥ 2): the family `Ω`
      -- sits in a proper affine slice, so `Ω` itself is an exposed face.
      have hlt : (affineSpan ℝ P.Ω).direction ≠ ⊤ := by
        intro heq
        apply hmm3
        have hdir : Module.finrank ℝ (affineSpan ℝ P.Ω).direction
            = Module.finrank ℝ (CoeffVec n) := by
          rw [heq, finrank_top]
        rw [hdir, finrank_CoeffVec]
        omega
      refine ⟨P.Ω, isExposedFace_Ω_of_direction_ne_top P hlt, ⟨δ, hδ_in_Ω, hδ_root⟩, ?_⟩
      have hle : Module.finrank ℝ ↥(affineSpan ℝ P.Ω).direction < 3 := by
        omega
      omega
    have hmm3' : Module.finrank ℝ (affineSpan ℝ (P.Ω)).direction ≥ 3 := hmm3
    let affΩ : AffineSubspace ℝ (CoeffVec n) := affineSpan ℝ (P.Ω)
    have hdim_Psc : Module.finrank ℝ (P_sc n s) = n - 1 :=
      P_sc_dimension hn s hcomplex
    have hδ_aff : δ ∈ affΩ := subset_affineSpan ℝ P.Ω hδ_in_Ω
    let dir' := meetDir n (P_sc n s) affΩ
    have hA_dim : Module.finrank ℝ (↥dir') ≥ 1 :=
      intersection_affine_dim_ge_one (P_sc n s) affΩ δ hδ_in_Psc hδ_aff (by
        dsimp only [affΩ] at ⊢
        have h1 : dim (P_sc n s) = n - 1 := hdim_Psc
        have h2 : dim (affineSpan ℝ (P.Ω)).direction ≥ 3 := hmm3'
        omega)
    obtain ⟨δ_bound, hδ_bound⟩ :=
      exists_boundary_point_in_Psc P s δ hδ_in_Ω hδ_in_Psc affΩ hδ_aff hA_dim
    have hδ_bound_front : δ_bound ∈ frontier P.Ω := hδ_bound.2
    have hδ_bound_Psc : δ_bound ∈ (P_sc n s : Set (CoeffVec n)) := hδ_bound.1
    obtain ⟨F, hF_exposed, hδ_in_F, hs_in_RF⟩ :=
      exists_exposed_face_containing_boundary_point_complex P s δ_bound
        hδ_bound_front hδ_bound_Psc
    let m_F := Module.finrank ℝ (affineSpan ℝ F).direction
    by_cases hm_F_ge_3 : m_F ≥ 3
    · exact descend_to_exposed_face_with_dim hn P s hcomplex F hF_exposed hs_in_RF hm_F_ge_3
    · exact ⟨F, hF_exposed, hs_in_RF, by omega⟩
  · -- n = 1. By Assumption 6.1 (P.leading_pos), all vertices have positive leading
    -- coefficient, thus so does every δ ∈ P.Ω. Hence (δ 1 : ℂ) ≠ 0, forcing s to be
    -- real, contradicting hcomplex.
    have hn1 : n = 1 := by omega
    subst hn1
    unfold RootSpace RootSpaceSet at hs
    obtain ⟨δ, hδ_in_Ω, hδ_root⟩ := hs
    have h_eval : ((polyOfVec δ).map (algebraMap ℝ ℂ)).eval s = (δ 0 : ℂ) + (δ 1 : ℂ) * s := by
      simp [polyOfVec, Polynomial.eval_add, Polynomial.eval_C, Polynomial.map_add]
    have h_eval_zero : ((polyOfVec δ).map (algebraMap ℝ ℂ)).eval s = 0 := hδ_root
    rw [h_eval] at h_eval_zero
    have h_sum : (δ 0 : ℂ) + (δ 1 : ℂ) * s = 0 := h_eval_zero
    by_cases hδ1_ne_zero : (δ 1 : ℂ) ≠ 0
    · have h_mul : (δ 1 : ℂ) * s = -(δ 0 : ℂ) := by
        calc
          (δ 1 : ℂ) * s = -(δ 0 : ℂ) + (δ 0 : ℂ) + (δ 1 : ℂ) * s := by ring
          _ = -(δ 0 : ℂ) + ((δ 0 : ℂ) + (δ 1 : ℂ) * s) := by ring
          _ = -(δ 0 : ℂ) + 0 := by rw [h_sum]
          _ = -(δ 0 : ℂ) := by simp
      have hs_eq : s = -((δ 0 : ℂ) / (δ 1 : ℂ)) := by
        field_simp [hδ1_ne_zero]
        calc
          s * (δ 1 : ℂ) = (δ 1 : ℂ) * s := mul_comm _ _
          _ = -(δ 0 : ℂ) := h_mul
      have hs_real : s.im = 0 := by
        rw [hs_eq]
        simp
      exact absurd hs_real hcomplex
    · -- δ 1 = 0. Show this contradicts hleading.
      have h_δ1_pos : 0 < δ 1 := by
        have h_mem_conv : δ ∈ convexHull ℝ (P.vertices : Set (CoeffVec 1)) := hδ_in_Ω
        have h_vertices_pos : (P.vertices : Set (CoeffVec 1)) ⊆ {x | 0 < x 1} := by
          intro v hv
          have h := hleading v hv
          simpa [Fin.last] using h
        have h_convex : Convex ℝ {x : CoeffVec 1 | 0 < x 1} := by
          intro x hx y hy a b ha hb hab
          have hx1 : 0 < x 1 := hx
          have hy1 : 0 < y 1 := hy
          have ha_nonneg : 0 ≤ a := ha
          have hb_nonneg : 0 ≤ b := hb
          have hcalc : (a • x + b • y) 1 = a * (x 1) + b * (y 1) := by simp
          have hpos : 0 < a * (x 1) + b * (y 1) := by
            by_cases ha0 : a = 0
            · subst ha0
              have hb1 : b = 1 := by linarith
              subst hb1
              simpa
            · have ha_pos : 0 < a := by
                by_contra! h
                have ha0' : a = 0 := by nlinarith
                exact ha0 ha0'
              have ha_x1_pos : 0 < a * (x 1) := mul_pos ha_pos hx1
              have hb_y1_nonneg : 0 ≤ b * (y 1) := mul_nonneg hb_nonneg (by linarith)
              nlinarith
          simpa [hcalc]
        have h_subset : convexHull ℝ (P.vertices : Set (CoeffVec 1)) ⊆ {x | 0 < x 1} :=
          convexHull_min h_vertices_pos h_convex
        exact h_subset h_mem_conv
      have h_δ1_ne_zero' : (δ 1 : ℂ) ≠ 0 := by exact_mod_cast h_δ1_pos.ne.symm
      exact absurd h_δ1_ne_zero' hδ1_ne_zero

/-- Lemma 6.1's complex case without the additional dimension information. -/
theorem lemma61_complex (hn : n ≥ 1) (P : Polytope n) (s : ℂ) (hs : s ∈ RootSpace P)
    (hleading : ∀ v ∈ P.vertices, 0 < v (Fin.last n)) : s.im ≠ 0 →
    ∃ F, IsExposedFace P F ∧ s ∈ RootSpaceSet F := by
  intro hcomplex
  obtain ⟨F, hF, hsF, _⟩ := lemma61_complex_with_dim hn P s hs hleading hcomplex
  exact ⟨F, hF, hsF⟩

/-- Lemma 6.1: For a polytope `P` satisfying Assumption 6.1 (all vertices have positive leading
  coefficient) and a root `s` of `P`, either `s` is real (in which case there exists an exposed edge
  with `s` in its root space set) or `s` is complex (in which case there exists an exposed face with
  `s` in its root space set). -/
theorem lemma61 (hn : n ≥ 1) (P : Polytope n) (s : ℂ) (hs : s ∈ RootSpace P)
    (hleading : ∀ v ∈ P.vertices, 0 < v (Fin.last n))
    (hdir_ne0 : Module.finrank ℝ (affineSpan ℝ P.Ω).direction ≠ 0) :
    (s.im = 0 → ∃ E, IsExposedEdge P E ∧ s ∈ RootSpaceSet E) ∧
    (s.im ≠ 0 → ∃ F, IsExposedFace P F ∧ s ∈ RootSpaceSet F) :=
  ⟨lemma61_real hn P s hs hdir_ne0, lemma61_complex hn P s hs hleading⟩

end CoeffBox
