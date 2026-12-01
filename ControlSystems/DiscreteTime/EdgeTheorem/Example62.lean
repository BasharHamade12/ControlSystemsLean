module

public import ControlSystems.DiscreteTime.Basic
public import ControlSystems.DiscreteTime.EdgeTheorem.EdgeTheorem

@[expose] public section

/-! # Example 6.2 (book §6.3): Schur stability of a loop from the Edge Theorem

A unity-feedback loop whose forward transfer function is
`G(z) = (δ₁z + δ₀)/(z²(z+δ₂))` has characteristic polynomial
`δ(z) = z³ + δ₂z² + δ₁z + δ₀` with coefficients in the box
`δ₂ ∈ [21/500, 79/500]`, `δ₁ ∈ [−29/500, 29/500]`, `δ₀ ∈ [−3/50, 7/125]`.
The file runs the pipeline *transfer function → characteristic polynomial →
coefficient boundaries → polytope → Edge Theorem → Schur stability*: stage 5
verifies the edge condition `EdgewiseSchur P62`, and stage 6 applies the
library's assemblies — `edge_theorem_to_schur_stability` to the family `Fam62`
(denominator route) and `edge_theorem_to_schur_stability_char` to the plant
`G62` (`charCoeffVec` route).

Degeneracy note: at box points with `δ₀ = 0` or `δ₀ = δ₁·δ₂` a pole cancels
against a zero, so everything is keyed on the uncancelled loop polynomial
`loopPoly p` — no coprimality hypothesis is needed anywhere. -/

namespace CoeffBox.Example62

/-! ## 1 · The transfer function

Example 6.2's unity-feedback loop has forward transfer function
`G(z) = (δ₁z + δ₀)/(z²(z+δ₂))`, the plant `G62` below. -/

/-- A parameter triple in book order `(δ₂, δ₁, δ₀)`. -/
abbrev Params := ℝ × ℝ × ℝ

/-- The second-order coefficient `δ₂`. -/
def D2 (p : Params) : ℝ := p.1

/-- The first-order coefficient `δ₁`. -/
def D1 (p : Params) : ℝ := p.2.1

/-- The constant coefficient `δ₀`. -/
def D0 (p : Params) : ℝ := p.2.2

/-- Plant numerator: `δ₁z + δ₀`. -/
noncomputable def num62 (p : Params) : Polynomial ℂ :=
  Polynomial.C ((D1 p : ℝ) : ℂ) * Polynomial.X + Polynomial.C ((D0 p : ℝ) : ℂ)

/-- Plant denominator: `z²(z + δ₂)`, with poles `0, 0, −δ₂`. -/
noncomputable def q62 (p : Params) : Polynomial ℂ :=
  Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C ((D2 p : ℝ) : ℂ))

private lemma num62_def (p : Params) : num62 p =
    Polynomial.C ((D1 p : ℝ) : ℂ) * Polynomial.X + Polynomial.C ((D0 p : ℝ) : ℂ) := rfl

private lemma q62_def (p : Params) : q62 p =
    Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C ((D2 p : ℝ) : ℂ)) := rfl

/-- The **plant** of Example 6.2: the forward transfer function
`G(z) = (δ₁z + δ₀)/(z²(z+δ₂))`, before the loop is closed. -/
noncomputable def G62 (p : Params) : TransferFunction :=
  TransferFunction.ofPolys (num62 p) (q62 p)

/-- `z²(z+δ₂)` is monic — the hypothesis `charPoly_ofPolys` needs on the plant's
denominator. -/
private theorem q62_monic (p : Params) : (q62 p).Monic := by
  rw [q62_def]
  exact (Polynomial.monic_X.pow 2).mul (Polynomial.monic_X_add_C _)

/-! ## 2 · The characteristic polynomial

Closing the loop with unit gain: the characteristic polynomial is
`δ(z) = z³ + δ₂z² + δ₁z + δ₀` — by hand as `loopPoly`, and via the library's
`charPoly` API on the plant (`charPoly_G62`) — and with it the loop transfer
function `T62`. -/

/-- **The characteristic polynomial** of the unity-feedback loop (unit gain),
kept uncancelled: `δ(z) = z³ + δ₂z² + δ₁z + δ₀`. -/
noncomputable def loopPoly (p : Params) : Polynomial ℂ :=
  Polynomial.X ^ 3 + Polynomial.C ((D2 p : ℝ) : ℂ) * Polynomial.X ^ 2
    + Polynomial.C ((D1 p : ℝ) : ℂ) * Polynomial.X + Polynomial.C ((D0 p : ℝ) : ℂ)

private lemma loopPoly_def (p : Params) : loopPoly p =
    Polynomial.X ^ 3 + Polynomial.C ((D2 p : ℝ) : ℂ) * Polynomial.X ^ 2
      + Polynomial.C ((D1 p : ℝ) : ℂ) * Polynomial.X + Polynomial.C ((D0 p : ℝ) : ℂ) := rfl

/-- `δ(z)` is monic. -/
theorem loopPoly_monic (p : Params) : (loopPoly p).Monic := by
  have h : loopPoly p
      = Polynomial.X ^ 3 + (Polynomial.C ((D2 p : ℝ) : ℂ) * Polynomial.X ^ 2
          + Polynomial.C ((D1 p : ℝ) : ℂ) * Polynomial.X + Polynomial.C ((D0 p : ℝ) : ℂ)) := by
    rw [loopPoly]
    ring
  rw [h]
  refine Polynomial.monic_X_pow_add ?_
  compute_degree!

/-- `δ(z)` has degree `3`. -/
theorem loopPoly_natDegree (p : Params) : (loopPoly p).natDegree = 3 := by
  have h : loopPoly p
      = Polynomial.X ^ 3 + (Polynomial.C ((D2 p : ℝ) : ℂ) * Polynomial.X ^ 2
          + Polynomial.C ((D1 p : ℝ) : ℂ) * Polynomial.X + Polynomial.C ((D0 p : ℝ) : ℂ)) := by
    rw [loopPoly]
    ring
  rw [h]
  compute_degree!

/-- Characteristic polynomial out of the transfer function, hypothesis-free:
`δ(z) = z²(z+δ₂) + (δ₁z+δ₀)`. -/
theorem loopPoly_eq_q62_add_num62 (p : Params) : loopPoly p = q62 p + num62 p := by
  rw [loopPoly_def, q62_def, num62_def]
  ring

/-- The same characteristic polynomial through the library's `charPoly` API: the plant
`G62` closed with unit gain has characteristic polynomial `q62 + num62 = loopPoly p`,
uncancelled exactly under the coprimality hypothesis. -/
theorem charPoly_G62 {p : Params} (hgcd : gcd (num62 p) (q62 p) = 1) :
    (G62 p).charPoly ((1 : ℝ) : ℂ) = loopPoly p := by
  have h : (G62 p).charPoly ((1 : ℝ) : ℂ)
      = q62 p + Polynomial.C ((1 : ℝ) : ℂ) * num62 p :=
    TransferFunction.charPoly_ofPolys
      (p := num62 p) (q := q62 p) (q62_monic p) hgcd ((1 : ℝ) : ℂ)
  rw [h]
  have h1 : Polynomial.C ((1 : ℝ) : ℂ) = 1 := by simp
  rw [h1, one_mul]
  exact (loopPoly_eq_q62_add_num62 p).symm

/-- The loop transfer function of Example 6.2: numerator `δ₁z + δ₀`,
denominator the characteristic polynomial `δ(z)` (unit gain). -/
noncomputable def T62 (p : Params) : TransferFunction :=
  TransferFunction.ofPolys (num62 p) (loopPoly p)

/-! ## 3 · The coefficient boundaries

`δ₂ ∈ [21/500, 79/500]`, `δ₁ ∈ [−29/500, 29/500]`, `δ₀ ∈ [−3/50, 7/125]`;
membership in `Box62` is the file's only assumption. -/

/-- The book's intervals for Example 6.2: `δ₂ ∈ [21/500, 79/500]`,
`δ₁ ∈ [−29/500, 29/500]`, `δ₀ ∈ [−3/50, 7/125]`. -/
noncomputable def d2lo : ℝ := 21 / 500
noncomputable def d2hi : ℝ := 79 / 500
noncomputable def d1lo : ℝ := -29 / 500
noncomputable def d1hi : ℝ := 29 / 500
noncomputable def d0lo : ℝ := -3 / 50
noncomputable def d0hi : ℝ := 7 / 125

/-- Interval endpoints per coefficient axis `(δ₀, δ₁, δ₂, δ₃)` in ascending
`CoeffVec` order; the leading axis is pinned to `1`. -/
noncomputable def bnd : Fin 4 → ℝ × ℝ :=
  fun k => if (k : ℕ) = 0 then (d0lo, d0hi)
    else if (k : ℕ) = 1 then (d1lo, d1hi)
    else if (k : ℕ) = 2 then (d2lo, d2hi)
    else (1, 1)

private lemma bnd_zero : bnd 0 = (d0lo, d0hi) := by simp [bnd]
private lemma bnd_three : bnd 3 = (1, 1) := by simp [bnd]

/-- Lower endpoint of axis `k`. -/
noncomputable def lo (k : Fin 4) : ℝ := (bnd k).1

/-- Upper endpoint of axis `k`. -/
noncomputable def hi (k : Fin 4) : ℝ := (bnd k).2

private lemma lo_zero : lo 0 = d0lo := rfl
private lemma hi_zero : hi 0 = d0hi := rfl
private lemma lo_one : lo 1 = d1lo := rfl
private lemma hi_one : hi 1 = d1hi := rfl
private lemma lo_two : lo 2 = d2lo := rfl
private lemma hi_two : hi 2 = d2hi := rfl
private lemma lo_three : lo 3 = 1 := rfl
private lemma hi_three : hi 3 = 1 := rfl

/-- **The coefficient box** — the honest assumption of this file: the three
variable coefficients lie in their book intervals. -/
def Box62 : Set Params :=
  { p | d2lo ≤ D2 p ∧ D2 p ≤ d2hi ∧ d1lo ≤ D1 p ∧ D1 p ≤ d1hi ∧
        d0lo ≤ D0 p ∧ D0 p ≤ d0hi }

/-! ## 4 · The polytope

The polytope `P62` is the convex hull of the box corners, proved equal to the
axis-aligned box of coefficient vectors `(δ₀, δ₁, δ₂, δ₃ = 1)`. -/

/-! ### The corners and the polytope -/

/-- A corner of the box: axis `j` at its lower (`c j = 0`) or upper
(`c j = 1`) endpoint. -/
noncomputable def cornerPt (c : Fin 4 → Fin 2) : CoeffVec 3 :=
  fun j => if c j = 1 then hi j else lo j

private lemma cornerPt_apply (c : Fin 4 → Fin 2) (j : Fin 4) :
    cornerPt c j = if c j = 1 then hi j else lo j := rfl

/-- The closed coefficient box: every axis coordinate in its interval (the
leading axis pinned to `1`). -/
def box4 : Set (CoeffVec 3) := {δ | ∀ j : Fin 4, lo j ≤ δ j ∧ δ j ≤ hi j}

theorem mem_box4_iff {δ : CoeffVec 3} : δ ∈ box4 ↔ ∀ j : Fin 4, lo j ≤ δ j ∧ δ j ≤ hi j := Iff.rfl

/-- Example 6.2 as a `Polytope`: the convex hull of the box corners. -/
noncomputable def P62 : Polytope 3 where
  vertices := (Set.finite_range cornerPt).toFinset
  nonempty := by
    refine ⟨cornerPt (fun _ => 0), ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun _ => 0, rfl⟩

/-- Every corner is a vertex of `P62`. -/
theorem vertex_mem (b : Fin 4 → Fin 2) : cornerPt b ∈ P62.Ω :=
  subset_convexHull ℝ (P62.vertices : Set (CoeffVec 3))
    ((Set.finite_range cornerPt).mem_toFinset.mpr ⟨b, rfl⟩)

/-- Every corner lies in the affine span of `P62.Ω`. -/
theorem vertex_mem_span (b : Fin 4 → Fin 2) : cornerPt b ∈ affineSpan ℝ P62.Ω :=
  subset_affineSpan ℝ P62.Ω (vertex_mem b)

/-- Assumption 6.1 for `P62`: leading coefficient `1 > 0` at every vertex. -/
theorem leading_pos62 : ∀ v ∈ P62.vertices, 0 < v (Fin.last 3) := by
  intro v hv
  have hv' : v ∈ (Set.finite_range cornerPt).toFinset := by simpa [P62] using hv
  rw [Set.Finite.mem_toFinset] at hv'
  obtain ⟨c, rfl⟩ := hv'
  change 0 < cornerPt c (Fin.last 3)
  rw [show (Fin.last 3 : Fin 4) = 3 from rfl]
  by_cases h : c 3 = 1
  · rw [cornerPt_apply, if_pos h, hi, bnd_three]
    norm_num
  · rw [cornerPt_apply, if_neg h, lo, bnd_three]
    norm_num

/-- The corner hull is at least one-dimensional, so `edge_theorem`'s
`dir ≠ 0` side condition holds. -/
theorem dir62_ne0 : Module.finrank ℝ ↥(affineSpan ℝ P62.Ω).direction ≠ 0 := by
  have hne : (affineSpan ℝ P62.Ω).direction ≠ ⊥ := by
    intro hb
    have hv1 : cornerPt (fun j => if (j : ℕ) = 0 then 1 else 0) -ᵥ cornerPt (fun _ => 0)
        ∈ (affineSpan ℝ P62.Ω).direction :=
      AffineSubspace.vsub_mem_direction
        (vertex_mem_span (fun j => if (j : ℕ) = 0 then 1 else 0)) (vertex_mem_span (fun _ => 0))
    rw [hb, Submodule.mem_bot] at hv1
    have heq : cornerPt (fun j => if (j : ℕ) = 0 then 1 else 0) = cornerPt (fun _ => 0) :=
      vsub_eq_zero_iff_eq.mp hv1
    have hcoord : cornerPt (fun j => if (j : ℕ) = 0 then 1 else 0) 0 = cornerPt (fun _ => 0) 0 :=
      congrFun heq 0
    have e1 : cornerPt (fun j => if (j : ℕ) = 0 then 1 else 0) 0 = d0hi := by
      rw [cornerPt_apply]
      simp [hi, bnd_zero]
    have e2 : cornerPt (fun _ => 0) 0 = d0lo := by
      rw [cornerPt_apply]
      simp [lo, bnd_zero]
    rw [e1, e2] at hcoord
    exact absurd hcoord (by norm_num [d0lo, d0hi])
  have hfin : 1 ≤ Module.finrank ℝ ↥(affineSpan ℝ P62.Ω).direction :=
    Submodule.one_le_finrank_iff.mpr hne
  omega

/-! ### The coefficient-vector bridge

A box point is a coefficient vector; `polyOfVec` turns it back into exactly
the characteristic polynomial. -/

/-- The coefficients of `δ(z)`: `1` at degree `3`, then `δ₂, δ₁, δ₀`, else `0`. -/
private lemma coeff_loopPoly (p : Params) (k : ℕ) :
    (loopPoly p).coeff k
      = if k = 3 then (1:ℂ)
        else if k = 2 then ((D2 p : ℝ) : ℂ) else if k = 1 then ((D1 p : ℝ) : ℂ)
        else if k = 0 then ((D0 p : ℝ) : ℂ) else 0 := by
  rcases Nat.lt_or_ge k 4 with h | h
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · simp [loopPoly]
    · simp [loopPoly]
    · simp [loopPoly]
    · simp [loopPoly]
  · have h3 : (k:ℕ) ≠ 3 := by omega
    have h2 : (k:ℕ) ≠ 2 := by omega
    have h1 : (k:ℕ) ≠ 1 := by omega
    have h0 : (k:ℕ) ≠ 0 := by omega
    have h1' : (1:ℕ) ≠ k := by omega
    simp [loopPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, h3, h2, h1, h0, h1']

/-- The loop-polynomial coefficient vector `(δ₀, δ₁, δ₂, 1)` of a parameter,
in ascending `CoeffVec` order. -/
noncomputable def vec (p : Params) : CoeffVec 3 :=
  fun j => if (j : ℕ) = 3 then 1
    else if (j : ℕ) = 2 then D2 p
    else if (j : ℕ) = 1 then D1 p
    else D0 p

private lemma vec_zero (p : Params) : vec p 0 = D0 p := by simp [vec]
private lemma vec_one (p : Params) : vec p 1 = D1 p := by simp [vec]
private lemma vec_two (p : Params) : vec p 2 = D2 p := by simp [vec]
private lemma vec_last (p : Params) : vec p 3 = 1 := by simp [vec]

/-- For `k < 4`, the `k`-th coefficient of `polyOfVec δ` is `δ k`. -/
private lemma coeff_polyOfVec_of_lt {δ : CoeffVec 3} {k : ℕ} (hk : k < 4) :
    (polyOfVec δ).coeff k = δ ⟨k, hk⟩ := by
  unfold polyOfVec
  rw [Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single_of_mem
    (f := fun j : Fin 4 => (Polynomial.monomial (j.val : ℕ) (δ j)).coeff k)
    (⟨k, hk⟩ : Fin 4) (Finset.mem_univ _)]
  · rw [Polynomial.coeff_monomial, if_pos rfl]
  · intro j _ hj
    rw [Polynomial.coeff_monomial, if_neg (fun h => hj (Fin.val_injective h))]

/-- `polyOfVec δ` has degree at most `3`. -/
private lemma coeff_polyOfVec_ge4 {δ : CoeffVec 3} (k : ℕ) (hk : 4 ≤ k) :
    (polyOfVec δ).coeff k = 0 := by
  unfold polyOfVec
  rw [Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [Polynomial.coeff_monomial, if_neg]
  have hj := j.isLt
  omega

/-- No information is lost: `polyOfVec (vec p)` is exactly `loopPoly p`. -/
theorem polyOfVec_vec (p : Params) :
    (polyOfVec (vec p)).map (algebraMap ℝ ℂ) = loopPoly p := by
  refine Polynomial.ext (fun k => ?_)
  rw [Polynomial.coeff_map]
  rcases Nat.lt_or_ge k 4 with h4 | h4
  · rw [coeff_polyOfVec_of_lt h4, coeff_loopPoly]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · simp [vec_zero]
    · simp [vec_one]
    · simp [vec_two]
    · simp [vec_last]
  · rw [coeff_polyOfVec_ge4 k h4, coeff_loopPoly]
    simp [if_neg (show (k:ℕ) ≠ 3 by omega), if_neg (show (k:ℕ) ≠ 2 by omega),
      if_neg (show (k:ℕ) ≠ 1 by omega), if_neg (show (k:ℕ) ≠ 0 by omega)]

/-! ### The polytope is the box

`P62.Ω` equals the axis-aligned box `box4`: the corners are the functions
picking one endpoint per axis, and Mathlib's `convexHull_pi` turns the hull of
that product set into the product of per-axis intervals. -/

/-- Every interval is nonempty. -/
lemma lo_le_hi (j : Fin 4) : lo j ≤ hi j := by
  fin_cases j <;> simp only [lo, hi] <;> simp [bnd] <;>
    norm_num [d0lo, d0hi, d1lo, d1hi, d2lo, d2hi]

/-- Per axis, the hull of the two endpoints is the interval. -/
private lemma hull_two_Icc (j : Fin 4) :
    convexHull ℝ {lo j, hi j} = Set.Icc (lo j) (hi j) := by
  rw [convexHull_pair, segment_eq_Icc (lo_le_hi j)]

/-- The corners are exactly the functions picking one endpoint per axis. -/
private lemma range_cornerPt :
    Set.range cornerPt = Set.pi Set.univ (fun j : Fin 4 => {lo j, hi j}) := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩ j _
    by_cases h : c j = 1 <;> simp [cornerPt_apply, h]
  · intro hx
    refine ⟨fun j => if x j = hi j then 1 else 0, funext fun j => ?_⟩
    by_cases h : x j = hi j
    · simp [cornerPt_apply, h]
    · have hlo : x j = lo j := by
        rcases Set.mem_pi.mp hx j (Set.mem_univ _) with h' | h'
        · exact h'
        · exact absurd h' h
      rw [cornerPt_apply]
      split
      · rename_i h1
        simp [h1]
      · simp [hlo]

/-- The vertex set of `P62` is the set of corners. -/
private lemma vertices_range : (P62.vertices : Set (CoeffVec 3)) = Set.range cornerPt := by
  simp only [P62]
  exact Set.Finite.coe_toFinset _

/-- The box, as a pi-set of per-axis intervals. -/
private lemma box4_pi : box4 = Set.pi Set.univ (fun j : Fin 4 => Set.Icc (lo j) (hi j)) := by
  ext δ
  constructor
  · intro hδ j _
    exact mem_box4_iff.mp hδ j
  · intro hδ
    rw [mem_box4_iff]
    intro j
    exact hδ j (Set.mem_univ _)

/-- **The polytope is the box**: `P62.Ω` equals the axis-aligned box `box4`. -/
theorem box4_eq_hull : box4 = P62.Ω := by
  change box4 = convexHull ℝ (P62.vertices : Set (CoeffVec 3))
  rw [vertices_range]
  calc box4
      = Set.pi Set.univ (fun j : Fin 4 => Set.Icc (lo j) (hi j)) := box4_pi
    _ = Set.pi Set.univ (fun j : Fin 4 => convexHull ℝ {lo j, hi j}) := by
        simp only [← hull_two_Icc]
    _ = convexHull ℝ (Set.pi Set.univ (fun j : Fin 4 => {lo j, hi j})) :=
        (convexHull_pi Set.univ (fun j : Fin 4 => {lo j, hi j})).symm
    _ = convexHull ℝ (Set.range cornerPt) := by rw [range_cornerPt]

/-- Read-back: a box coefficient vector comes from an honest parameter triple. -/
private theorem boxPoint_params {δ : CoeffVec 3} (hδ : δ ∈ box4) :
    ∃ p : Params, p ∈ Box62 ∧ vec p = δ := by
  have h := mem_box4_iff.mp hδ
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  rw [lo_zero, hi_zero] at h0
  rw [lo_one, hi_one] at h1
  rw [lo_two, hi_two] at h2
  rw [lo_three, hi_three] at h3
  refine ⟨(δ 2, δ 1, δ 0), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact h2.1
    · exact h2.2
    · exact h1.1
    · exact h1.2
    · exact h0.1
    · exact h0.2
  · funext j
    by_cases hj0 : (j : Fin 4) = 0
    · subst hj0
      rw [vec_zero]
      rfl
    · by_cases hj1 : (j : Fin 4) = 1
      · subst hj1
        rw [vec_one]
        rfl
      · by_cases hj2 : (j : Fin 4) = 2
        · subst hj2
          rw [vec_two]
          rfl
        · have hj3 : (j : ℕ) = 3 := by
            have hlt := j.isLt
            have hn0 : (j : ℕ) ≠ 0 := fun hc => hj0 (Fin.val_injective hc)
            have hn1 : (j : ℕ) ≠ 1 := fun hc => hj1 (Fin.val_injective hc)
            have hn2 : (j : ℕ) ≠ 2 := fun hc => hj2 (Fin.val_injective hc)
            omega
          obtain rfl : j = 3 := Fin.val_injective hj3
          rw [vec_last]
          linarith [h3]

/-! ## 5 · The edge theorem on the polytope

The dominance bound `|δ₂| + |δ₁| + |δ₀| ≤ 69/250 < 1` holds on the box, so every
exposed edge of `P62` has its root space in the open unit disc: the hypothesis
`EdgewiseSchur P62` that stage 6 feeds to `edge_theorem_to_schur_stability`. -/

private lemma coeff_loopPoly_two (p : Params) : (loopPoly p).coeff 2 = ((D2 p : ℝ) : ℂ) := by
  rw [coeff_loopPoly p 2]
  rfl

private lemma coeff_loopPoly_one (p : Params) : (loopPoly p).coeff 1 = ((D1 p : ℝ) : ℂ) := by
  rw [coeff_loopPoly p 1]
  rfl

private lemma coeff_loopPoly_zero (p : Params) : (loopPoly p).coeff 0 = ((D0 p : ℝ) : ℂ) := by
  rw [coeff_loopPoly p 0]
  rfl

/-- **Dominance bound**: every root of an honest box point's `δ(z)` has
`‖z‖ < 1`. -/
theorem boxPoint_isRoot_norm_lt {p : Params} (hp : p ∈ Box62) {z : ℂ}
    (hz : (loopPoly p).IsRoot z) : ‖z‖ < 1 := by
  obtain ⟨h2lo, h2hi, h1lo, h1hi, h0lo, h0hi⟩ := hp
  rw [show d2lo = (21/500 : ℝ) from rfl] at h2lo
  rw [show d2hi = (79/500 : ℝ) from rfl] at h2hi
  rw [show d1lo = (-29/500 : ℝ) from rfl] at h1lo
  rw [show d1hi = (29/500 : ℝ) from rfl] at h1hi
  rw [show d0lo = (-3/50 : ℝ) from rfl] at h0lo
  rw [show d0hi = (7/125 : ℝ) from rfl] at h0hi
  have hd : (loopPoly p).natDegree = 3 := loopPoly_natDegree p
  have hc2 : ‖(loopPoly p).coeff 2‖ ≤ 79 / 500 := by
    rw [coeff_loopPoly_two p, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hc1 : ‖(loopPoly p).coeff 1‖ ≤ 29 / 500 := by
    rw [coeff_loopPoly_one p, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hc0 : ‖(loopPoly p).coeff 0‖ ≤ 3 / 50 := by
    rw [coeff_loopPoly_zero p, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine roots_norm_lt_one_of_coeff_bounds (loopPoly_monic p)
    (fun k => if k = 2 then (79/500 : ℝ) else if k = 1 then 29/500 else 3/50) ?_ ?_ hz
  · intro i hi
    rw [hd] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact hc0
    · exact hc1
    · exact hc2
  · rw [hd]
    norm_num [Finset.sum_range_succ, Finset.sum_range_one]

/-- The coefficient vector of an honest box point lies in the box. -/
theorem vec_mem_box4 (p : Params) (hp : p ∈ Box62) : vec p ∈ box4 := by
  obtain ⟨h2lo, h2hi, h1lo, h1hi, h0lo, h0hi⟩ := hp
  intro j
  by_cases hj0 : (j : Fin 4) = 0
  · subst hj0
    rw [vec_zero, lo_zero, hi_zero]
    exact ⟨h0lo, h0hi⟩
  · by_cases hj1 : (j : Fin 4) = 1
    · subst hj1
      rw [vec_one, lo_one, hi_one]
      exact ⟨h1lo, h1hi⟩
    · by_cases hj2 : (j : Fin 4) = 2
      · subst hj2
        rw [vec_two, lo_two, hi_two]
        exact ⟨h2lo, h2hi⟩
      · have hj3 : (j : ℕ) = 3 := by
          have hlt := j.isLt
          have hn0 : (j : ℕ) ≠ 0 := fun hc => hj0 (Fin.val_injective hc)
          have hn1 : (j : ℕ) ≠ 1 := fun hc => hj1 (Fin.val_injective hc)
          have hn2 : (j : ℕ) ≠ 2 := fun hc => hj2 (Fin.val_injective hc)
          omega
        obtain rfl : j = 3 := Fin.val_injective hj3
        rw [vec_last, lo_three, hi_three]
        exact ⟨le_rfl, le_rfl⟩

/-- Every exposed edge of `P62` has all its roots in the open unit disc: the
edge lies in the hull, which reads back into a box point, where the dominance
bound applies. -/
private lemma face_sub_disc {E : Set (CoeffVec 3)} (hE : IsExposedEdge P62 E) :
    RootSpaceSet E ⊆ {s : ℂ | ‖s‖ < 1} := by
  obtain ⟨hsp, hEq, -⟩ := hE
  intro s hs
  obtain ⟨δ, hδE, hroot⟩ := hs
  rw [hEq] at hδE
  obtain ⟨hδΩ, -⟩ := hδE
  rw [box4_eq_hull.symm] at hδΩ
  obtain ⟨p, hp, hvec⟩ := boxPoint_params hδΩ
  rw [← hvec] at hroot
  rw [polyOfVec_vec] at hroot
  exact boxPoint_isRoot_norm_lt hp hroot

/-- **Edge Theorem package**: every exposed edge of `P62` has its root space in
the open unit disc — `EdgewiseSchur P62`, the stability hypothesis of
`edge_theorem_to_schur_stability`. -/
theorem edgewise_schur62 : EdgewiseSchur P62 := fun _ hE => face_sub_disc hE

/-! ## 6 · Schur stability of the transfer function

The library's `edge_theorem_to_schur_stability` promotes `EdgewiseSchur P62`
(stage 5) to Schur stability of every loop whose denominator's coefficient
vector lies in `P62.Ω`. -/

/-- What `denomCoeffVec` reads off a loop polynomial: the box vector `vec p`. -/
private lemma denomCoeffVec_eq_vec {H : TransferFunction} {p : Params}
    (h : H.denom = loopPoly p) : denomCoeffVec (n := 3) H = vec p := by
  funext j
  simp only [denomCoeffVec]
  rw [h]
  fin_cases j
  · simp [coeff_loopPoly p 0, vec, Complex.ofReal_re]
  · simp [coeff_loopPoly p 1, vec, Complex.ofReal_re]
  · simp [coeff_loopPoly p 2, vec, Complex.ofReal_re]
  · simp [coeff_loopPoly p 3, vec, Complex.one_re]

/-- The loop polynomial has real coefficients. -/
private lemma loopPoly_coeff_im (p : Params) (m : ℕ) : ((loopPoly p).coeff m).im = 0 := by
  rw [coeff_loopPoly p m]
  rcases Nat.lt_or_ge m 4 with h | h
  · rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
      simp [Complex.ofReal_im, Complex.one_im]
  · have h3 : (m:ℕ) ≠ 3 := by omega
    have h2 : (m:ℕ) ≠ 2 := by omega
    have h1 : (m:ℕ) ≠ 1 := by omega
    have h0 : (m:ℕ) ≠ 0 := by omega
    simp [h3, h2, h1, h0, Complex.zero_im]

/-- The family of Example 6.2: transfer functions with denominator the
characteristic polynomial of an honest box point. -/
def Fam62 : Set TransferFunction :=
  {H | ∃ p : Params, p ∈ Box62 ∧ H.denom = loopPoly p}

/-- **Main result**: every member of the family is Schur stable — one application
of `edge_theorem_to_schur_stability`, with no hypotheses beyond the box. -/
theorem isSchurStable_of_mem {H : TransferFunction} (hH : H ∈ Fam62) :
    H.IsSchurStable := by
  obtain ⟨p, hp, hdenom⟩ := hH
  refine edge_theorem_to_schur_stability (by decide) P62 H ?_ ?_ ?_
    leading_pos62 dir62_ne0 edgewise_schur62
  · rw [denomCoeffVec_eq_vec hdenom, ← box4_eq_hull]
    exact vec_mem_box4 p hp
  · rw [hdenom]
    exact Nat.le_of_eq (loopPoly_natDegree p)
  · rw [hdenom]
    exact loopPoly_coeff_im p

/-- Coprimality caveat: away from degenerate box points, `T62` really has
denominator `δ(z)`. -/
theorem denom_T62 {p : Params} (hgcd : gcd (num62 p) (loopPoly p) = 1) :
    (T62 p).denom = loopPoly p :=
  denom_ofPolys_of_coprime (loopPoly_monic p) hgcd

/-- **The original transfer function is Schur stable**: the Example 6.2 loop at
an honest box point, through the family (coprimality hypothesis, cf.
`denom_T62`). -/
theorem T62_schur (q : {p : Params // p ∈ Box62})
    (hgcd : gcd (num62 q.1) (loopPoly q.1) = 1) : (T62 q.1).IsSchurStable :=
  isSchurStable_of_mem (Set.mem_setOf_eq.mpr ⟨q.1, q.2, denom_T62 hgcd⟩)

/-! ### The `charCoeffVec` route

The library's closed-loop API: `charCoeffVec` reads off the characteristic-coefficient
vector of the *plant* `G62`, and `edge_theorem_to_schur_stability_char` turns
`EdgewiseSchur P62` into the book's conclusion — every root of the loop's
characteristic polynomial lies in the open unit disc. -/

/-- `charCoeffVec` reads off the box vector: the characteristic-coefficient vector of
the plant `G62 p` at unit gain is `(δ₀, δ₁, δ₂, 1)` (uncancelled exactly under the
coprimality hypothesis, cf. `charPoly_G62`). -/
private theorem charCoeffVec_G62_eq_vec (p : Params) (hgcd : gcd (num62 p) (q62 p) = 1) :
    charCoeffVec (n := 3) 1 (G62 p) = vec p := by
  funext j
  simp only [charCoeffVec]
  rw [charPoly_G62 hgcd]
  fin_cases j
  · simp [coeff_loopPoly p 0, vec, Complex.ofReal_re]
  · simp [coeff_loopPoly p 1, vec, Complex.ofReal_re]
  · simp [coeff_loopPoly p 2, vec, Complex.ofReal_re]
  · simp [coeff_loopPoly p 3, vec, Complex.one_re]

/-- **The loop is Schur stable** (`charCoeffVec` route): every root of the loop's
characteristic polynomial at an honest box point lies in the open unit disc — one
application of the library's `edge_theorem_to_schur_stability_char` to the plant
`G62 q.1` (the transfer-function-level statement is `T62_schur`). -/
theorem loop62_schur (q : {p : Params // p ∈ Box62})
    (hgcd : gcd (num62 q.1) (q62 q.1) = 1) :
    ∀ z : ℂ, ((G62 q.1).charPoly ((1 : ℝ) : ℂ)).IsRoot z → ‖z‖ < 1 := by
  refine edge_theorem_to_schur_stability_char (by decide) P62 1 (G62 q.1) ?_ ?_ ?_
    leading_pos62 dir62_ne0 edgewise_schur62
  · rw [charCoeffVec_G62_eq_vec q.1 hgcd, ← box4_eq_hull]
    exact vec_mem_box4 q.1 q.2
  · rw [charPoly_G62 hgcd]
    exact Nat.le_of_eq (loopPoly_natDegree q.1)
  · rw [charPoly_G62 hgcd]
    exact loopPoly_coeff_im q.1

/-! ## Appendix · printing the polytope

`P62` is noncomputable (real coordinates), but all its coordinates are rational
constants: a computable `ℚ` mirror enumerates the same eight corners. -/

/-- Signed rational rendering: `n` when the denominator is `1`, else `n/d`. -/
def ratStr (q : ℚ) : String :=
  if q.den = 1 then toString q.num else toString q.num ++ "/" ++ toString q.den

/-- One vertex as a tuple `(α₀, α₁, …, αₙ)` in ascending `CoeffVec` order. -/
def showVertexQ {n : ℕ} (v : Fin (n + 1) → ℚ) : String :=
  "(" ++ String.intercalate ", "
      ((List.finRange (n + 1)).map (fun j => ratStr (v j))) ++ ")"

/-- A vertex list, one corner per line. -/
def showVerticesQ {n : ℕ} (vs : List (Fin (n + 1) → ℚ)) : String :=
  String.intercalate "\n" (vs.map showVertexQ)

/-- All `2^k` value-assignments with entries in `Fin 2`, by plain recursion. -/
def assignments : ℕ → List (List (Fin 2))
  | 0 => [[]]
  | (k + 1) => (assignments k).flatMap
      (fun l => (List.finRange 2).map (fun x => l ++ [x]))

/-- The corner list of the axis-aligned box with interval table `b` over `ℚ`:
every lower/upper choice per axis, pinned-axis duplicates removed. -/
def boxCornersQ {n : ℕ} (b : Fin (n + 1) → ℚ × ℚ) : List (Fin (n + 1) → ℚ) :=
  let raw := (assignments (n + 1)).map
      (fun l j => if l[j]! = 1 then (b j).2 else (b j).1)
  let asLists := raw.map (fun v => (List.finRange (n + 1)).map (fun j => v j))
  (asLists.dedup).map (fun l j => l[(j : ℕ)]!)

/-- The `ℚ` mirror of the interval table `bnd`. -/
def bndQ : Fin 4 → ℚ × ℚ :=
  fun k => if (k : ℕ) = 0 then (-3/50, 7/125)
    else if (k : ℕ) = 1 then (-29/500, 29/500)
    else if (k : ℕ) = 2 then (21/500, 79/500)
    else (1, 1)

/-- The vertex list of `P62`, computed: the eight book corners
`(δ₀, δ₁, δ₂, δ₃ = 1)`. -/
def P62verticesQ : List (Fin 4 → ℚ) := boxCornersQ bndQ

-- `#eval` demo: print the polytope `P62` of Example 6.2.
#eval IO.println ("P62 : Polytope 3 — vertices (δ₀, δ₁, δ₂, δ₃), " ++
  toString P62verticesQ.length ++ " corners:\n" ++ showVerticesQ P62verticesQ)

end CoeffBox.Example62
