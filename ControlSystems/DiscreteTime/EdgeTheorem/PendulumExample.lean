module

public import ControlSystems.DiscreteTime.Basic
public import ControlSystems.DiscreteTime.EdgeTheorem.EdgeTheorem
public import Mathlib.Analysis.Polynomial.MahlerMeasure

@[expose] public section

/-! # The GJulia family

`GJulia = Num(z)/Den(z)` is the transfer function printed by `matrices.jl` at
`t = 0`. This file proves it unstable through the coefficient family and the
Edge Theorem:

* `FamPend` is the family of all transfer functions whose denominator is
  `χ(p)` for some `p` in the coefficient box `BoxPend`;
* `GJulia` is the member at the design point `pNom`; `gcd Num Den = 1` proves
  its denominator is exactly `Den`;
* the Edge Theorem says `EdgewiseSchur PPend` would make every member stable;
* every member is in fact unstable (`c₂ ≥ 10.914420 > 6`), so `GJulia` is
  unstable and `EdgewiseSchur PPend` is false.
-/

namespace CoeffBox.Pendulum

/-! ## The coefficient box -/

abbrev Params := ℝ × ℝ × ℝ × ℝ

/-- The `z³` coefficient `c₃`. -/
def c3 (p : Params) : ℝ := p.1

/-- The `z²` coefficient `c₂`. -/
def c2 (p : Params) : ℝ := p.2.1

/-- The `z` coefficient `c₁`. -/
def c1 (p : Params) : ℝ := p.2.2.1

/-- The constant coefficient `c₀`. -/
def c0 (p : Params) : ℝ := p.2.2.2

/-- Closed-loop denominator `χ(z) = z⁴ + c₃·z³ + c₂·z² + c₁·z + c₀`.
Always monic of degree 4: three plant states plus one delay state.
Example: at the design point
`χ(z) = z⁴ - 3.542176·z³ + 11.097576·z² - 6.998276·z + 0.953234`. -/
noncomputable def chiPend (p : Params) : Polynomial ℂ :=
  Polynomial.X ^ 4 + Polynomial.C ((c3 p : ℝ) : ℂ) * Polynomial.X ^ 3
    + Polynomial.C ((c2 p : ℝ) : ℂ) * Polynomial.X ^ 2
    + Polynomial.C ((c1 p : ℝ) : ℂ) * Polynomial.X
    + Polynomial.C ((c0 p : ℝ) : ℂ)

/-- `χ` is monic. -/
theorem chiPend_monic (p : Params) : (chiPend p).Monic := by
  have h : chiPend p
      = Polynomial.X ^ 4 + (Polynomial.C ((c3 p : ℝ) : ℂ) * Polynomial.X ^ 3
          + Polynomial.C ((c2 p : ℝ) : ℂ) * Polynomial.X ^ 2
          + Polynomial.C ((c1 p : ℝ) : ℂ) * Polynomial.X
          + Polynomial.C ((c0 p : ℝ) : ℂ)) := by
    rw [chiPend]
    ring
  rw [h]
  refine Polynomial.monic_X_pow_add ?_
  compute_degree!

/-- `χ` has degree `4`. -/
theorem chiPend_natDegree (p : Params) : (chiPend p).natDegree = 4 := by
  have h : chiPend p
      = Polynomial.X ^ 4 + (Polynomial.C ((c3 p : ℝ) : ℂ) * Polynomial.X ^ 3
          + Polynomial.C ((c2 p : ℝ) : ℂ) * Polynomial.X ^ 2
          + Polynomial.C ((c1 p : ℝ) : ℂ) * Polynomial.X
          + Polynomial.C ((c0 p : ℝ) : ℂ)) := by
    rw [chiPend]
    ring
  rw [h]
  compute_degree!

/-! ## Coefficient vectors and the polytope -/

private lemma coeff_chiPend (p : Params) (k : ℕ) :
    (chiPend p).coeff k
      = if k = 4 then (1 : ℂ)
        else if k = 3 then ((c3 p : ℝ) : ℂ)
        else if k = 2 then ((c2 p : ℝ) : ℂ)
        else if k = 1 then ((c1 p : ℝ) : ℂ)
        else if k = 0 then ((c0 p : ℝ) : ℂ) else 0 := by
  rcases Nat.lt_or_ge k 5 with h | h
  · rcases (by lia : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · simp [chiPend]
    · simp [chiPend]
    · simp [chiPend]
    · simp [chiPend]
    · simp [chiPend]
  · have hdeg : (chiPend p).natDegree < k := by
      rw [chiPend_natDegree p]
      lia
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
    simp only [if_neg (by lia : ¬ (k = 4)), if_neg (by lia : ¬ (k = 3)),
      if_neg (by lia : ¬ (k = 2)), if_neg (by lia : ¬ (k = 1)),
      if_neg (by lia : ¬ (k = 0))]

/-- The characteristic-coefficient vector `(c₀, c₁, c₂, c₃, 1)` of a parameter,
in ascending `CoeffVec` order. -/
noncomputable def vec (p : Params) : CoeffVec 4 :=
  fun j => if (j : ℕ) = 4 then 1
    else if (j : ℕ) = 3 then c3 p
    else if (j : ℕ) = 2 then c2 p
    else if (j : ℕ) = 1 then c1 p
    else c0 p

private lemma vec_zero (p : Params) : vec p 0 = c0 p := by simp [vec]
private lemma vec_one (p : Params) : vec p 1 = c1 p := by simp [vec]
private lemma vec_two (p : Params) : vec p 2 = c2 p := by simp [vec]
private lemma vec_three (p : Params) : vec p 3 = c3 p := by simp [vec]
private lemma vec_last (p : Params) : vec p 4 = 1 := by simp [vec]

/-- Low end of `c₃`: `-3.549821`. -/
noncomputable def c3lo : ℝ := -3.549821
/-- High end of `c₃`: `-3.534739`. Together: `c₃ ∈ [-3.549821, -3.534739]`. -/
noncomputable def c3hi : ℝ := -3.534739
/-- Low end of `c₂`: `10.914420`. Paired with `c2hi` below. -/
noncomputable def c2lo : ℝ := 10.914420
/-- High end of `c₂`: `11.286025`. Together: `c₂ ∈ [10.914420, 11.286025]`. -/
noncomputable def c2hi : ℝ := 11.286025
/-- Low end of `c₁`: `-7.231386`. Paired with `c1hi` below. -/
noncomputable def c1lo : ℝ := -7.231386
/-- High end of `c₁`: `-6.771815`. Together: `c₁ ∈ [-7.231386, -6.771815]`. -/
noncomputable def c1hi : ℝ := -6.771815
/-- Low end of `c₀`: `0.868063`. Paired with `c0hi` below. -/
noncomputable def c0lo : ℝ := 0.868063
/-- High end of `c₀`: `1.040940`. Together: `c₀ ∈ [0.868063, 1.040940]`. -/
noncomputable def c0hi : ℝ := 1.040940

/-- Interval endpoints per coefficient axis `(c₀, c₁, c₂, c₃, c₄)` in ascending
`CoeffVec` order; the leading axis is pinned to `1`. -/
noncomputable def bnd : Fin 5 → ℝ × ℝ :=
  fun k => if (k : ℕ) = 0 then (c0lo, c0hi)
    else if (k : ℕ) = 1 then (c1lo, c1hi)
    else if (k : ℕ) = 2 then (c2lo, c2hi)
    else if (k : ℕ) = 3 then (c3lo, c3hi)
    else (1, 1)

private lemma bnd_zero : bnd 0 = (c0lo, c0hi) := by simp [bnd]

/-- Lower endpoint of axis `k`. -/
noncomputable def lo (k : Fin 5) : ℝ := (bnd k).1

/-- Upper endpoint of axis `k`. -/
noncomputable def hi (k : Fin 5) : ℝ := (bnd k).2

private lemma lo_zero : lo 0 = c0lo := rfl
private lemma hi_zero : hi 0 = c0hi := rfl
private lemma lo_one : lo 1 = c1lo := rfl
private lemma hi_one : hi 1 = c1hi := rfl
private lemma lo_two : lo 2 = c2lo := rfl
private lemma hi_two : hi 2 = c2hi := rfl
private lemma lo_three : lo 3 = c3lo := rfl
private lemma hi_three : hi 3 = c3hi := rfl
private lemma lo_four : lo 4 = 1 := rfl
private lemma hi_four : hi 4 = 1 := rfl
private lemma lo_last : lo (Fin.last 4) = 1 := lo_four
private lemma hi_last : hi (Fin.last 4) = 1 := hi_four

/-- **The coefficient box.** This is the honest assumption of this file: the four
variable coefficients lie in the intervals induced by the length tolerance. -/
def BoxPend : Set Params :=
  { p | c3lo ≤ c3 p ∧ c3 p ≤ c3hi ∧ c2lo ≤ c2 p ∧ c2 p ≤ c2hi ∧
        c1lo ≤ c1 p ∧ c1 p ≤ c1hi ∧ c0lo ≤ c0 p ∧ c0 p ≤ c0hi }

noncomputable def cornerPt (c : Fin 5 → Fin 2) : CoeffVec 4 :=
  fun j => if c j = 1 then hi j else lo j

private lemma cornerPt_apply (c : Fin 5 → Fin 2) (j : Fin 5) :
    cornerPt c j = if c j = 1 then hi j else lo j := rfl

/-- The closed coefficient box: every axis coordinate in its interval (the
leading axis pinned to `1`). -/
def box5 : Set (CoeffVec 4) := {δ | ∀ j : Fin 5, lo j ≤ δ j ∧ δ j ≤ hi j}

theorem mem_box5_iff {δ : CoeffVec 4} :
    δ ∈ box5 ↔ ∀ j : Fin 5, lo j ≤ δ j ∧ δ j ≤ hi j := Iff.rfl

/-- The pendulum example as a `Polytope`: the convex hull of the box corners. -/
noncomputable def PPend : Polytope 4 where
  vertices := (Set.finite_range cornerPt).toFinset
  nonempty := by
    refine ⟨cornerPt (fun _ => 0), ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun _ => 0, rfl⟩

/-- Every corner is a vertex of `PPend`. -/
theorem vertex_mem (b : Fin 5 → Fin 2) : cornerPt b ∈ PPend.Ω :=
  subset_convexHull ℝ (PPend.vertices : Set (CoeffVec 4))
    ((Set.finite_range cornerPt).mem_toFinset.mpr ⟨b, rfl⟩)

/-- Every corner lies in the affine span of `PPend.Ω`. -/
theorem vertex_mem_span (b : Fin 5 → Fin 2) : cornerPt b ∈ affineSpan ℝ PPend.Ω :=
  subset_affineSpan ℝ PPend.Ω (vertex_mem b)

/-- Assumption 6.1 for `PPend`: leading coefficient `1 > 0` at every vertex. -/
theorem leading_pos : ∀ v ∈ PPend.vertices, 0 < v (Fin.last 4) := by
  intro v hv
  have hv' : v ∈ (Set.finite_range cornerPt).toFinset := by simpa [PPend] using hv
  rw [Set.Finite.mem_toFinset] at hv'
  obtain ⟨c, rfl⟩ := hv'
  rw [cornerPt_apply]
  split
  · rw [hi_last]; norm_num
  · rw [lo_last]; norm_num

/-- The corner hull is at least one-dimensional, so `edge_theorem`'s
`dir ≠ 0` side condition holds. -/
theorem dir_ne0 : Module.finrank ℝ ↥(affineSpan ℝ PPend.Ω).direction ≠ 0 := by
  have hne : (affineSpan ℝ PPend.Ω).direction ≠ ⊥ := by
    intro hb
    have hv1 : cornerPt (fun j => if (j : ℕ) = 0 then 1 else 0) -ᵥ cornerPt (fun _ => 0)
        ∈ (affineSpan ℝ PPend.Ω).direction :=
      AffineSubspace.vsub_mem_direction
        (vertex_mem_span (fun j => if (j : ℕ) = 0 then 1 else 0)) (vertex_mem_span (fun _ => 0))
    rw [hb, Submodule.mem_bot] at hv1
    have heq : cornerPt (fun j => if (j : ℕ) = 0 then 1 else 0) = cornerPt (fun _ => 0) :=
      vsub_eq_zero_iff_eq.mp hv1
    have hcoord : cornerPt (fun j => if (j : ℕ) = 0 then 1 else 0) 0 = cornerPt (fun _ => 0) 0 :=
      congrFun heq 0
    have e1 : cornerPt (fun j => if (j : ℕ) = 0 then 1 else 0) 0 = c0hi := by
      rw [cornerPt_apply]
      simp [hi, bnd_zero]
    have e2 : cornerPt (fun _ => 0) 0 = c0lo := by
      rw [cornerPt_apply]
      simp [lo, bnd_zero]
    rw [e1, e2] at hcoord
    exact absurd hcoord (by norm_num [c0lo, c0hi])
  have hfin : 1 ≤ Module.finrank ℝ ↥(affineSpan ℝ PPend.Ω).direction :=
    Submodule.one_le_finrank_iff.mpr hne
  lia

/-- Every interval is nonempty. -/
lemma lo_le_hi (j : Fin 5) : lo j ≤ hi j := by
  fin_cases j <;> simp only [lo, hi] <;> simp [bnd] <;>
    norm_num [c0lo, c0hi, c1lo, c1hi, c2lo, c2hi, c3lo, c3hi]

/-- Per axis, the hull of the two endpoints is the interval. -/
private lemma hull_two_Icc (j : Fin 5) :
    convexHull ℝ {lo j, hi j} = Set.Icc (lo j) (hi j) := by
  rw [convexHull_pair, segment_eq_Icc (lo_le_hi j)]

/-- The corners are exactly the functions picking one endpoint per axis. -/
private lemma range_cornerPt :
    Set.range cornerPt = Set.pi Set.univ (fun j : Fin 5 => {lo j, hi j}) := by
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

/-- The vertex set of `PPend` is the set of corners. -/
private lemma vertices_range : (PPend.vertices : Set (CoeffVec 4)) = Set.range cornerPt := by
  simp only [PPend]
  exact Set.Finite.coe_toFinset _

/-- The box, as a pi-set of per-axis intervals. -/
private lemma box5_pi : box5 = Set.pi Set.univ (fun j : Fin 5 => Set.Icc (lo j) (hi j)) := by
  ext δ
  constructor
  · intro hδ j _
    exact mem_box5_iff.mp hδ j
  · intro hδ
    rw [mem_box5_iff]
    intro j
    exact hδ j (Set.mem_univ _)

/-- **The polytope is the box**: `PPend.Ω` equals the axis-aligned box `box5`. -/
theorem box5_eq_hull : box5 = PPend.Ω := by
  change box5 = convexHull ℝ (PPend.vertices : Set (CoeffVec 4))
  rw [vertices_range]
  calc box5
      = Set.pi Set.univ (fun j : Fin 5 => Set.Icc (lo j) (hi j)) := box5_pi
    _ = Set.pi Set.univ (fun j : Fin 5 => convexHull ℝ {lo j, hi j}) := by
        simp only [← hull_two_Icc]
    _ = convexHull ℝ (Set.pi Set.univ (fun j : Fin 5 => {lo j, hi j})) :=
        (convexHull_pi Set.univ (fun j : Fin 5 => {lo j, hi j})).symm
    _ = convexHull ℝ (Set.range cornerPt) := by rw [range_cornerPt]


theorem vec_mem_box5 (p : Params) (hp : p ∈ BoxPend) : vec p ∈ box5 := by
  obtain ⟨h3lo, h3hi, h2lo, h2hi, h1lo, h1hi, h0lo, h0hi⟩ := hp
  intro j
  fin_cases j
  · change lo 0 ≤ vec p 0 ∧ vec p 0 ≤ hi 0
    rw [vec_zero, lo_zero, hi_zero]
    exact ⟨h0lo, h0hi⟩
  · change lo 1 ≤ vec p 1 ∧ vec p 1 ≤ hi 1
    rw [vec_one, lo_one, hi_one]
    exact ⟨h1lo, h1hi⟩
  · change lo 2 ≤ vec p 2 ∧ vec p 2 ≤ hi 2
    rw [vec_two, lo_two, hi_two]
    exact ⟨h2lo, h2hi⟩
  · change lo 3 ≤ vec p 3 ∧ vec p 3 ≤ hi 3
    rw [vec_three, lo_three, hi_three]
    exact ⟨h3lo, h3hi⟩
  · change lo 4 ≤ vec p 4 ∧ vec p 4 ≤ hi 4
    rw [vec_last, lo_four, hi_four]
    exact ⟨le_rfl, le_rfl⟩

/-! ## The family and the Edge Theorem -/

/-- The GJulia family: every transfer function whose denominator uses an honest
box point `(c₃, c₂, c₁, c₀)` in `BoxPend`. In set notation:
`FamPend = { H | H.denom = χ(p) for some p with all 8 bounds satisfied }`. -/
def FamPend : Set TransferFunction :=
  {H | ∃ p : Params, p ∈ BoxPend ∧ H.denom = chiPend p}

/-- `χ` has real coefficients. -/
private lemma chiPend_coeff_im (p : Params) (m : ℕ) : ((chiPend p).coeff m).im = 0 := by
  rw [coeff_chiPend p m]
  rcases Nat.lt_or_ge m 5 with h | h
  · rcases (by lia : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [Complex.ofReal_im, Complex.one_im]
  · have h4 : (m : ℕ) ≠ 4 := by lia
    have h3 : (m : ℕ) ≠ 3 := by lia
    have h2 : (m : ℕ) ≠ 2 := by lia
    have h1 : (m : ℕ) ≠ 1 := by lia
    have h0 : (m : ℕ) ≠ 0 := by lia
    simp [h4, h3, h2, h1, h0, Complex.zero_im]

/-- What `denomCoeffVec` reads off the characteristic polynomial: the box
vector `vec p`. -/
private lemma denomCoeffVec_eq_vec {H : TransferFunction} {p : Params}
    (h : H.denom = chiPend p) : denomCoeffVec (n := 4) H = vec p := by
  funext j
  simp only [denomCoeffVec]
  rw [h]
  fin_cases j
  · simp [coeff_chiPend p 0, vec, Complex.ofReal_re]
  · simp [coeff_chiPend p 1, vec, Complex.ofReal_re]
  · simp [coeff_chiPend p 2, vec, Complex.ofReal_re]
  · simp [coeff_chiPend p 3, vec, Complex.ofReal_re]
  · simp [coeff_chiPend p 4, vec, Complex.one_re]

/-- Main conditional promise. Read it as:
“If the 32 edges collected in `PPend` are all stable (`hEdge`),
then any `H` from the family `FamPend` is Schur stable.”
The proof is one call to the library theorem `edge_theorem_to_schur_stability`.
-/
theorem isSchurStable_of_mem (hEdge : EdgewiseSchur PPend) {H : TransferFunction}
    (hH : H ∈ FamPend) : H.IsSchurStable := by
  obtain ⟨p, hp, hdenom⟩ := hH
  refine edge_theorem_to_schur_stability (n := 4) (by decide) PPend H ?_ ?_ ?_
    leading_pos dir_ne0 hEdge
  · rw [denomCoeffVec_eq_vec hdenom, ← box5_eq_hull]
    exact vec_mem_box5 p hp
  · rw [hdenom]
    exact Nat.le_of_eq (chiPend_natDegree p)
  · rw [hdenom]
    exact chiPend_coeff_im p

/-! ## The GJulia transfer function -/

/-- Design point `l = 0.075 m`, in `(c₃, c₂, c₁, c₀)` order.
Exact value on this page: `(-3.542176, 11.097576, -6.998276, 0.953234)`.
Each entry lies in its interval in `BoxPend`. -/
def pNom : Params := (-3.542176, 11.097576, -6.998276, 0.953234)

/-- The design point is an honest box point. -/
theorem pNom_mem : pNom ∈ BoxPend := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [pNom, c3, c2, c1, c0, c3lo, c3hi, c2lo, c2hi, c1lo, c1hi, c0lo, c0hi]

/-- Julia's numerator `Num(z)` at `t = 0`, exactly as printed by the script. -/
noncomputable def numJulia : Polynomial ℂ :=
  Polynomial.X ^ 3 - Polynomial.C ((2.271088 : ℝ) : ℂ) * Polynomial.X ^ 2
    + Polynomial.C ((5.525405 : ℝ) : ℂ) * Polynomial.X
    - Polynomial.C ((2.999138 : ℝ) : ℂ)

/-- Julia's denominator `Den(z)` at `t = 0`, exactly as printed by the script. -/
noncomputable def denJulia : Polynomial ℂ := chiPend pNom

/-- The transfer function of `matrices.jl` at the design point: `Num(z) / Den(z)`. -/
noncomputable def GJulia : TransferFunction :=
  TransferFunction.ofPolys numJulia denJulia

/-- `denJulia` is the exact monic quartic printed by Julia. -/
theorem denJulia_monic : denJulia.Monic := by
  simpa [denJulia] using chiPend_monic pNom

/-! ### Coprimality of Julia's `Num` and `Den`

`RatFunc` cancels a common factor of numerator and denominator. To know that
`GJulia.denom` is exactly `Den`, we prove `gcd Num Den = 1`. The proof is a
Bézout identity over `ℚ`: the explicit polynomials `bezoutS`, `bezoutT` below
satisfy `bezoutS · Num + bezoutT · Den = 1`. The identity is checked at the
seven points `0, …, 6`; a polynomial of degree at most six with seven roots is
zero. -/

private noncomputable def numJuliaQ : Polynomial ℚ :=
  Polynomial.X ^ 3 - Polynomial.C (2.271088 : ℚ) * Polynomial.X ^ 2
    + Polynomial.C (5.525405 : ℚ) * Polynomial.X
    - Polynomial.C (2.999138 : ℚ)

private noncomputable def denJuliaQ : Polynomial ℚ :=
  Polynomial.X ^ 4 + Polynomial.C (-3.542176 : ℚ) * Polynomial.X ^ 3
    + Polynomial.C (11.097576 : ℚ) * Polynomial.X ^ 2
    + Polynomial.C (-6.998276 : ℚ) * Polynomial.X
    + Polynomial.C (0.953234 : ℚ)

private noncomputable def bezoutS : Polynomial ℚ :=
  Polynomial.C (-195606308568350328651507500000000000 /
      296189739496151770714932832431629079) * Polynomial.X ^ 3
  + Polynomial.C (13223879468571714520880540240000000 /
      6888133476654692342207740289107653) * Polynomial.X ^ 2
  - Polynomial.C (1798986354661574273294124020876000000 /
      296189739496151770714932832431629079) * Polynomial.X
  + Polynomial.C (58931048215880190171542021282000000 /
      98729913165383923571644277477209693)

private noncomputable def bezoutT : Polynomial ℚ :=
  Polynomial.C (195606308568350328651507500000000000 /
      296189739496151770714932832431629079) * Polynomial.X ^ 2
  - Polynomial.C (319993985603056441852875865160000000 /
      296189739496151770714932832431629079) * Polynomial.X
  + Polynomial.C (288987026532270570880122270188500000 /
      98729913165383923571644277477209693)

private theorem numJulia_eq_map : numJulia = numJuliaQ.map (algebraMap ℚ ℂ) := by
  ext k
  simp [numJulia, numJuliaQ]
  norm_num

private theorem denJulia_eq_map : denJulia = denJuliaQ.map (algebraMap ℚ ℂ) := by
  ext k
  simp [denJulia, chiPend, pNom, c3, c2, c1, c0, denJuliaQ]
  norm_num

private theorem deg_bezoutS : bezoutS.natDegree ≤ 3 := by
  unfold bezoutS
  compute_degree!

private theorem deg_numJuliaQ : numJuliaQ.natDegree ≤ 3 := by
  unfold numJuliaQ
  compute_degree!

private theorem deg_bezoutT : bezoutT.natDegree ≤ 2 := by
  unfold bezoutT
  compute_degree!

private theorem deg_denJuliaQ : denJuliaQ.natDegree ≤ 4 := by
  unfold denJuliaQ
  compute_degree!

private theorem deg_bezout :
    (bezoutS * numJuliaQ + bezoutT * denJuliaQ).natDegree ≤ 6 := by
  have h1 : (bezoutS * numJuliaQ).natDegree ≤ 6 :=
    calc (bezoutS * numJuliaQ).natDegree
        ≤ bezoutS.natDegree + numJuliaQ.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 3 + 3 := by have h1 := deg_bezoutS; have h2 := deg_numJuliaQ; lia
  have h2 : (bezoutT * denJuliaQ).natDegree ≤ 6 :=
    calc (bezoutT * denJuliaQ).natDegree
        ≤ bezoutT.natDegree + denJuliaQ.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 2 + 4 := by have h1 := deg_bezoutT; have h2 := deg_denJuliaQ; lia
  calc (bezoutS * numJuliaQ + bezoutT * denJuliaQ).natDegree
      ≤ max (bezoutS * numJuliaQ).natDegree (bezoutT * denJuliaQ).natDegree :=
        Polynomial.natDegree_add_le _ _
    _ ≤ 6 := max_le h1 h2

private theorem bezout_Q : bezoutS * numJuliaQ + bezoutT * denJuliaQ = 1 := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq'
    (s := (Finset.range 7).image (fun n : ℕ => (n : ℚ)))
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    interval_cases n <;>
      norm_num [bezoutS, numJuliaQ, bezoutT, denJuliaQ,
        Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  · rw [Finset.card_image_of_injective _ (fun a b h => by exact_mod_cast h)]
    simp only [Finset.card_range, Polynomial.natDegree_one]
    have h := deg_bezout
    lia

private theorem bezout_C :
    (bezoutS.map (algebraMap ℚ ℂ)) * numJulia
      + (bezoutT.map (algebraMap ℚ ℂ)) * denJulia = 1 := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℂ)) bezout_Q
  simpa [numJulia_eq_map, denJulia_eq_map, Polynomial.map_add, Polynomial.map_mul] using h

/-- Julia's numerator and denominator are coprime. -/
theorem gcd_numJulia_denJulia : gcd numJulia denJulia = 1 := by
  have hdvd : gcd numJulia denJulia ∣ (1 : Polynomial ℂ) := by
    rw [← bezout_C]
    exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (gcd_dvd_right _ _) _)
  have hunit : IsUnit (gcd numJulia denJulia) := isUnit_of_dvd_one hdvd
  have hneq : gcd numJulia denJulia ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    simp at hdvd
  have hmonic : (gcd numJulia denJulia).Monic := by
    have h := Polynomial.monic_normalize (p := gcd numJulia denJulia) hneq
    rwa [normalize_gcd] at h
  exact hmonic.eq_one_of_isUnit hunit

/-- `GJulia.denom` is exactly Julia's `Den(z)`. -/
theorem GJulia_denom : GJulia.denom = denJulia := by
  unfold GJulia
  exact denom_ofPolys_of_coprime denJulia_monic gcd_numJulia_denJulia

/-- `GJulia` is the member of `FamPend` at the design point `pNom`: its
    denominator is exactly `chiPend pNom`. -/
theorem GJulia_mem : GJulia ∈ FamPend := by
  refine ⟨pNom, pNom_mem, ?_⟩
  simpa [denJulia] using GJulia_denom

/-- **The Edge Theorem applied to the coefficient box.** If all 32 edges of
    `PPend` are Schur stable, `isSchurStable_of_mem` makes every family member
    stable, in particular `GJulia`. -/
theorem GJulia_schur (hEdge : EdgewiseSchur PPend) : GJulia.IsSchurStable :=
  isSchurStable_of_mem hEdge GJulia_mem

/-! ## Instability of every member -/

/-- A stable monic quartic must have `|c₂| ≤ 6`.
Why: `c₂` is the sum of the `C(4,2) = 6` products `λᵢ·λⱼ`; stability gives
each `|λᵢ| < 1`, so each product has size `< 1` and the sum has size `< 6`.
Formally via Mahler measure `= 1` plus
`norm_coeff_le_choose_mul_mahlerMeasure`. -/
theorem norm_coeff_two_le_six {q : Polynomial ℂ} (hmonic : q.Monic)
    (hdeg : q.natDegree = 4) (hroots : ∀ z : ℂ, q.IsRoot z → ‖z‖ < 1) :
    ‖q.coeff 2‖ ≤ 6 := by
  have hM : q.mahlerMeasure = 1 := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hmonic.leadingCoeff,
      norm_one, one_mul]
    have hmap : q.roots.map (fun a => max 1 ‖a‖) = q.roots.map (fun _ => (1 : ℝ)) :=
      Multiset.map_congr rfl fun a ha =>
        max_eq_left (le_of_lt (hroots a (Polynomial.isRoot_of_mem_roots ha)))
    rw [hmap]
    simp
  have h := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure 2 q
  rw [hM, hdeg] at h
  have hchoose : (4 : ℕ).choose 2 = 6 := by decide
  rw [hchoose] at h
  simpa using h

/-- **Every member of the family is unstable**, not just the nominal one: the
    coefficient box forces `c₂ ≥ 10.914420`, while a Schur-stable monic quartic
    must satisfy `‖c₂‖ ≤ 6`. -/
theorem famPend_not_schur {H : TransferFunction} (hH : H ∈ FamPend) :
    ¬ H.IsSchurStable := by
  obtain ⟨p, hp, hden⟩ := hH
  intro hstab
  have hroots : ∀ z : ℂ, (chiPend p).IsRoot z → ‖z‖ < 1 := by
    intro z hz
    exact hstab z (by rw [hden]; exact hz)
  have hb := norm_coeff_two_le_six (chiPend_monic p) (chiPend_natDegree p) hroots
  have hre : |((chiPend p).coeff 2).re| ≤ 6 := (Complex.abs_re_le_norm _).trans hb
  have hcoeff : (chiPend p).coeff 2 = ((c2 p : ℝ) : ℂ) := by
    rw [coeff_chiPend]
    simp
  rw [hcoeff] at hre
  simp only [Complex.ofReal_re] at hre
  have hc2 : (10.914420 : ℝ) ≤ c2 p := by
    have h := hp.2.2.1
    simpa [c2lo] using h
  have hc2abs : (10.914420 : ℝ) ≤ |c2 p| := hc2.trans (le_abs_self _)
  linarith

/-- **`GJulia` is not Schur stable.** This is not a separate coefficient check:
    it is the family theorem `famPend_not_schur` applied to `GJulia_mem`. -/
theorem GJulia_not_schur : ¬ GJulia.IsSchurStable :=
  famPend_not_schur GJulia_mem

/-- **The Edge Theorem's hypothesis fails for the coefficient box.** If
    `EdgewiseSchur PPend` held, `GJulia_schur` would make `GJulia` stable,
    contradicting `GJulia_not_schur`. -/
theorem not_edgewiseSchur : ¬ EdgewiseSchur PPend :=
  fun hEdge => GJulia_not_schur (GJulia_schur hEdge)

end CoeffBox.Pendulum
