module

public import ControlSystems.DiscreteTime.Basic
public import ControlSystems.DiscreteTime.EdgeTheorem.EdgeTheorem
public import Mathlib.Analysis.Polynomial.MahlerMeasure

@[expose] public section

/-! # The pendulum example: the Edge Theorem's hypothesis fails

`matrices_math.md` derives the closed loop of the wheel-actuated inverted
pendulum as `G = Num / Den`, with

  `Den(z) = z⁴ − 3.542176 z³ + 11.097576 z² − 6.998276 z + 0.953234`

at the nominal arm length `l = 0.075` m.  Its pole moduli are
`(0.1904, 0.5633, 2.9814, 2.9814)`, so the loop is **not** Schur stable.

Allowing a `±1` mm arm-length tolerance makes the coefficients sweep the box
`box`, with `c₀ ∈ [0.868063, 1.040940]`, `c₁ ∈ [-7.231386, -6.771815]`,
`c₂ ∈ [10.914420, 11.286025]`, `c₃ ∈ [-3.549821, -3.534739]` and `c₄ = 1`;
`PPend` is the polytope spanned by its corners, and `box_eq_hull` proves that
its points are exactly `box`.  The concrete transfer function
`G` of the Julia model is shown to have the numerator and denominator above
(`G_num`, `G_denom`), and then every member of the family is proved unstable
(`famPend_not_schur`).  Consequently the Edge Theorem's edge-wise hypothesis
fails on `PPend` (`not_edgewiseSchur`), which is the point of the example;
`famPend_schur_iff` records that, for this family, stability of every member is
equivalent to edge-wise stability (the general forward implication is
`edge_theorem_to_schur_stability`).

No member of the family with coefficients in this box is stable:
`famPend_not_schur` shows that `δ₂ ≥ 10.914420 > 6` already forces a pole
outside the disc.  A stable example is the book's Example 6.2
(`Example62.lean`), a different loop.

The intervals `bnd` are the outer enclosure computed from the Julia model;
they are data, not derived in Lean. -/

namespace CoeffBox.PendulumFamily

/-! ## 1. The coefficient box and its polytope -/

/-- Coefficient intervals `(c₀, …, c₄)` ascending; the last is pinned to `1`:
`[0.868063, 1.040940]`, `[-7.231386, -6.771815]`, `[10.914420, 11.286025]`,
`[-3.549821, -3.534739]`, `[1, 1]`. -/
noncomputable def bnd : Fin 5 → ℝ × ℝ :=
  ![(0.868063, 1.040940), (-7.231386, -6.771815), (10.914420, 11.286025),
    (-3.549821, -3.534739), (1, 1)]

/-- Lower endpoint of interval `j`: `lo 0 = 0.868063`, `lo 1 = -7.231386`,
`lo 2 = 10.914420`, `lo 3 = -3.549821`, `lo 4 = 1`. -/
noncomputable def lo (j : Fin 5) : ℝ := (bnd j).1

/-- Upper endpoint of interval `j`: `hi 0 = 1.040940`, `hi 1 = -6.771815`,
`hi 2 = 11.286025`, `hi 3 = -3.534739`, `hi 4 = 1`. -/
noncomputable def hi (j : Fin 5) : ℝ := (bnd j).2

/-- The coefficient box of the `±1 mm` arm-length tolerance: all
`δ = (c₀, c₁, c₂, c₃, c₄)` with `c₀ ∈ [0.868063, 1.040940]`,
`c₁ ∈ [-7.231386, -6.771815]`, `c₂ ∈ [10.914420, 11.286025]`,
`c₃ ∈ [-3.549821, -3.534739]` and `c₄ = 1`. -/
def box : Set (CoeffVec 4) := {δ | ∀ j : Fin 5, lo j ≤ δ j ∧ δ j ≤ hi j}

/-- The box pins the leading coefficient to `1`. -/
theorem box_last {δ : CoeffVec 4} (h : δ ∈ box) : δ 4 = 1 := by
  have h4 := h 4
  simp only [lo, hi, bnd] at h4
  exact le_antisymm h4.2 h4.1

/-- Every interval is nonempty. -/
theorem lo_le_hi (j : Fin 5) : lo j ≤ hi j := by
  fin_cases j <;> simp only [lo, hi, bnd] <;> norm_num

/-- A corner: one endpoint per coefficient. -/
noncomputable def corner (c : Fin 5 → Fin 2) : CoeffVec 4 :=
  fun j => if c j = 1 then hi j else lo j

/-- The polytope: convex hull of the box's `16` corners. -/
noncomputable def PPend : Polytope 4 where
  vertices := (Set.finite_range corner).toFinset
  nonempty := by
    refine ⟨corner (fun _ => 0), ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun _ => 0, rfl⟩

/-- Every corner is a point of `PPend`. -/
theorem corner_mem (c : Fin 5 → Fin 2) : corner c ∈ PPend.Ω :=
  subset_convexHull ℝ (PPend.vertices : Set (CoeffVec 4))
    ((Set.finite_range corner).mem_toFinset.mpr ⟨c, rfl⟩)

/-- Every corner lies in `aff PPend`. -/
theorem corner_mem_span (c : Fin 5 → Fin 2) : corner c ∈ affineSpan ℝ PPend.Ω :=
  subset_affineSpan ℝ PPend.Ω (corner_mem c)

/-- The vertices are exactly the corners. -/
private theorem vertices_range :
    (PPend.vertices : Set (CoeffVec 4)) = Set.range corner := by
  simp only [PPend]
  exact Set.Finite.coe_toFinset _

/-- The corners pick one endpoint per axis. -/
private theorem range_corner :
    Set.range corner = Set.pi Set.univ (fun j : Fin 5 => {lo j, hi j}) := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩ j _
    by_cases h : c j = 1 <;> simp [corner, h]
  · intro hx
    refine ⟨fun j => if x j = hi j then 1 else 0, funext fun j => ?_⟩
    by_cases h : x j = hi j
    · change (if (if x j = hi j then (1 : Fin 2) else 0) = 1 then hi j else lo j) = x j
      rw [if_pos h, if_pos rfl, h]
    · have hlo : x j = lo j := by
        rcases Set.mem_pi.mp hx j (Set.mem_univ _) with h' | h'
        · exact h'
        · exact absurd h' h
      have hc : ¬ ((if x j = hi j then (1 : Fin 2) else 0) = 1) := by
        rw [if_neg h]
        exact Fin.zero_ne_one
      change (if (if x j = hi j then (1 : Fin 2) else 0) = 1 then hi j else lo j) = x j
      rw [if_neg hc, hlo]

/-- Per axis, the hull of the endpoints is the interval. -/
private theorem hull_two_Icc (j : Fin 5) :
    convexHull ℝ {lo j, hi j} = Set.Icc (lo j) (hi j) := by
  rw [convexHull_pair, segment_eq_Icc (lo_le_hi j)]

/-- The box as a product of intervals. -/
private theorem box_pi :
    box = Set.pi Set.univ (fun j : Fin 5 => Set.Icc (lo j) (hi j)) := by
  ext δ
  exact ⟨fun h j _ => h j, fun h j => h j (Set.mem_univ _)⟩

/-- `PPend.Ω` is exactly `box`: the whole coefficient range. -/
theorem box_eq_hull : box = PPend.Ω := by
  change box = convexHull ℝ (PPend.vertices : Set (CoeffVec 4))
  rw [vertices_range]
  calc box
      = Set.pi Set.univ (fun j : Fin 5 => Set.Icc (lo j) (hi j)) := box_pi
    _ = Set.pi Set.univ (fun j : Fin 5 => convexHull ℝ {lo j, hi j}) := by
        simp only [hull_two_Icc]
    _ = convexHull ℝ (Set.pi Set.univ (fun j : Fin 5 => {lo j, hi j})) :=
        (convexHull_pi Set.univ (fun j : Fin 5 => {lo j, hi j})).symm
    _ = convexHull ℝ (Set.range corner) := by rw [range_corner]

/-- Assumption 6.1: the leading coefficient is `1` at every vertex. -/
theorem leading_pos : ∀ v ∈ PPend.vertices, 0 < v (Fin.last 4) := by
  intro v hv
  have hv' : v ∈ (Set.finite_range corner).toFinset := by simpa [PPend] using hv
  rw [Set.Finite.mem_toFinset] at hv'
  obtain ⟨c, rfl⟩ := hv'
  change 0 < (if c (Fin.last 4) = 1 then hi (Fin.last 4) else lo (Fin.last 4))
  rw [show (Fin.last 4 : Fin 5) = 4 from rfl]
  split <;> simp [lo, hi, bnd]

/-- Two corners differ in their constant coefficient, so the direction of
`affineSpan ℝ PPend.Ω` is nontrivial and has nonzero dimension. -/
theorem dir_ne0 : Module.finrank ℝ ↥(affineSpan ℝ PPend.Ω).direction ≠ 0 := by
  have hne : (affineSpan ℝ PPend.Ω).direction ≠ ⊥ := by
    intro hbot
    have hmem : corner (fun j => if (j : ℕ) = 0 then 1 else 0) -ᵥ corner (fun _ => 0)
        ∈ (affineSpan ℝ PPend.Ω).direction :=
      AffineSubspace.vsub_mem_direction
        (corner_mem_span (fun j => if (j : ℕ) = 0 then 1 else 0))
        (corner_mem_span (fun _ => 0))
    rw [hbot, Submodule.mem_bot] at hmem
    have heq : corner (fun j => if (j : ℕ) = 0 then 1 else 0) = corner (fun _ => 0) :=
      vsub_eq_zero_iff_eq.mp hmem
    have hcoord := congrFun heq 0
    have e1 : corner (fun j => if (j : ℕ) = 0 then 1 else 0) 0 = hi 0 := by simp [corner]
    have e2 : corner (fun _ => (0 : Fin 2)) 0 = lo 0 := by simp [corner]
    rw [e1, e2] at hcoord
    norm_num [lo, hi, bnd] at hcoord
  intro h
  exact hne ((Submodule.finrank_eq_zero (R := ℝ) (M := CoeffVec 4)).mp h)

/-! ## 2. The characteristic polynomial and the family -/

/-- `χ(δ)(z) = δ₀ + δ₁z + δ₂z² + δ₃z³ + δ₄z⁴`. -/
noncomputable def chi (δ : CoeffVec 4) : Polynomial ℂ :=
  (polyOfVec δ).map (algebraMap ℝ ℂ)

private lemma coeff_polyOfVec_of_lt {δ : CoeffVec 4} {k : ℕ} (hk : k < 5) :
    (polyOfVec δ).coeff k = δ ⟨k, hk⟩ := by
  unfold polyOfVec
  rw [Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single_of_mem
    (f := fun j : Fin 5 => (Polynomial.monomial (j.val : ℕ) (δ j)).coeff k)
    (⟨k, hk⟩ : Fin 5) (Finset.mem_univ _)]
  · rw [Polynomial.coeff_monomial, if_pos rfl]
  · intro j _ hj
    rw [Polynomial.coeff_monomial, if_neg (fun h => hj (Fin.val_injective h))]

private lemma coeff_polyOfVec_ge {δ : CoeffVec 4} (k : ℕ) (hk : 5 ≤ k) :
    (polyOfVec δ).coeff k = 0 := by
  unfold polyOfVec
  rw [Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [Polynomial.coeff_monomial, if_neg]
  have hj := j.isLt
  lia

/-- The coefficients of `χ δ` are those of `δ`. -/
theorem coeff_chi (δ : CoeffVec 4) (k : ℕ) :
    (chi δ).coeff k = if h : k < 5 then ((δ ⟨k, h⟩ : ℝ) : ℂ) else 0 := by
  rw [chi, Polynomial.coeff_map]
  rcases Nat.lt_or_ge k 5 with h | h
  · rw [dif_pos h, coeff_polyOfVec_of_lt h]
    rfl
  · rw [dif_neg (by lia), coeff_polyOfVec_ge k h, map_zero]

/-- The leading coefficient at `Fin` index `⟨4, _⟩`. -/
private lemma apply_four {δ : CoeffVec 4} (h4 : δ 4 = 1) : δ ⟨4, by norm_num⟩ = 1 := by
  simpa using h4

/-- `χ δ` has degree `4` when `δ 4 = 1`. -/
theorem chi_natDegree {δ : CoeffVec 4} (h4 : δ 4 = 1) : (chi δ).natDegree = 4 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact Polynomial.natDegree_map_le.trans (polyOfVec_natDegree_le δ)
  · rw [coeff_chi, dif_pos (by norm_num), apply_four h4]
    norm_num

/-- `χ δ` is monic when `δ 4 = 1`. -/
theorem chi_monic {δ : CoeffVec 4} (h4 : δ 4 = 1) : (chi δ).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, chi_natDegree h4, coeff_chi,
    dif_pos (by norm_num), apply_four h4]
  norm_num

/-- `χ δ` has real coefficients. -/
theorem chi_coeff_im (δ : CoeffVec 4) (m : ℕ) : ((chi δ).coeff m).im = 0 := by
  rw [coeff_chi]
  split <;> simp

/-- A denominator `χ δ` gives coefficient vector `δ`. -/
theorem denomCoeffVec_chi {H : TransferFunction} {δ : CoeffVec 4} (h : H.denom = chi δ) :
    denomCoeffVec (n := 4) H = δ := by
  funext j
  have hj : (chi δ).coeff j.val = ((δ j : ℝ) : ℂ) := by
    rw [coeff_chi, dif_pos j.isLt]
  simp only [denomCoeffVec]
  rw [h, hj, Complex.ofReal_re]

/-- The pole-polynomial family: denominators are exactly `χ δ`, `δ ∈ box`. -/
def FamPend : Set TransferFunction := {H | ∃ δ ∈ box, H.denom = chi δ}

/-- Every box point is the pole polynomial of a member. -/
theorem exists_famPend {δ : CoeffVec 4} (hδ : δ ∈ box) :
    ∃ H ∈ FamPend, H.denom = chi δ := by
  have hden : (TransferFunction.ofPolys 1 (chi δ)).denom = chi δ :=
    denom_ofPolys_of_coprime (chi_monic (box_last hδ)) (by simp)
  exact ⟨TransferFunction.ofPolys 1 (chi δ), ⟨δ, hδ, hden⟩, hden⟩

/-! ## 3. The transfer function of `matrices.jl` -/

/-- Design point `l = 0.075 m`, ascending order:
`(0.953234, -6.998276, 11.097576, -3.542176, 1)`. -/
noncomputable def pNom : CoeffVec 4 := ![0.953234, -6.998276, 11.097576, -3.542176, 1]

/-- The design point lies in the box. -/
theorem pNom_mem : pNom ∈ box := by
  intro j
  fin_cases j <;> simp [pNom, lo, hi, bnd] <;> norm_num

/-- `Num(z) = z³ − 2.271088 z² + 5.525405 z − 2.999138`, over `ℚ` before mapping to `ℂ`. -/
noncomputable def numJuliaQ : Polynomial ℚ :=
  Polynomial.X ^ 3 - Polynomial.C (2.271088 : ℚ) * Polynomial.X ^ 2
    + Polynomial.C (5.525405 : ℚ) * Polynomial.X - Polynomial.C (2.999138 : ℚ)

/-- `Num(z) = z³ − 2.271088 z² + 5.525405 z − 2.999138` at `t = 0`. -/
noncomputable def numJulia : Polynomial ℂ :=
  Polynomial.map (algebraMap ℚ ℂ) numJuliaQ


/-- `Den(z) = z⁴ − 3.542176 z³ + 11.097576 z² − 6.998276 z + 0.953234`, over `ℚ`
before mapping to `ℂ`. -/
noncomputable def denJuliaQ : Polynomial ℚ :=
  Polynomial.X ^ 4 - Polynomial.C (3.542176 : ℚ) * Polynomial.X ^ 3
    + Polynomial.C (11.097576 : ℚ) * Polynomial.X ^ 2
    - Polynomial.C (6.998276 : ℚ) * Polynomial.X + Polynomial.C (0.953234 : ℚ)

/-- `Den(z) = z⁴ − 3.542176 z³ + 11.097576 z² − 6.998276 z + 0.953234` at `t = 0`. -/
noncomputable def denJulia : Polynomial ℂ := chi pNom

/-- The transfer function `Num(z) / Den(z)` of `matrices.jl`. -/
noncomputable def G : TransferFunction :=
  TransferFunction.ofPolys numJulia denJulia

/-- `Den` is monic of degree `4`. -/
theorem denJulia_monic : denJulia.Monic :=
  chi_monic (by simp [pNom])

/-! ### Coprimality of `Num` and `Den`

`Num` and `Den` are coprime, so `G.denom = Den` with no cancellation.  The
proof is an explicit extended-Euclid identity over `ℚ`: `bezoutS` and
`bezoutT` are Bézout coefficients of degrees `≤ 3` and `≤ 2`, and
`bezout_Q` verifies `bezoutS * numJuliaQ + bezoutT * denJuliaQ = 1` by
evaluating both sides — polynomials of degree `≤ 6` — at the seven points
`0, …, 6`.  The large rational constants are the exact output of the
extended Euclidean algorithm, kept in closed form so that the identity is
checked by `norm_num` rather than by computation. -/

/-- The denominator is the image of the rational quartic `denJuliaQ`. -/
theorem denJulia_eq_map : denJulia = denJuliaQ.map (algebraMap ℚ ℂ) := by
  ext k
  rw [denJulia, coeff_chi, Polynomial.coeff_map]
  rcases Nat.lt_or_ge k 5 with h | h
  · rw [dif_pos h]
    interval_cases k <;>
      simp [pNom, denJuliaQ, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C] <;> norm_num
  · have h1 : denJuliaQ.natDegree ≤ 4 := by unfold denJuliaQ; compute_degree!
    rw [dif_neg (by lia), Polynomial.coeff_eq_zero_of_natDegree_lt (p := _) (by lia)]
    simp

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

private theorem deg_bezout :
    (bezoutS * numJuliaQ + bezoutT * denJuliaQ).natDegree ≤ 6 := by
  have hS : bezoutS.natDegree ≤ 3 := by unfold bezoutS; compute_degree!
  have hN : numJuliaQ.natDegree ≤ 3 := by unfold numJuliaQ; compute_degree!
  have hT : bezoutT.natDegree ≤ 2 := by unfold bezoutT; compute_degree!
  have hD : denJuliaQ.natDegree ≤ 4 := by unfold denJuliaQ; compute_degree!
  have h1 : (bezoutS * numJuliaQ).natDegree ≤ 6 :=
    calc (bezoutS * numJuliaQ).natDegree
        ≤ bezoutS.natDegree + numJuliaQ.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 3 + 3 := by lia
  have h2 : (bezoutT * denJuliaQ).natDegree ≤ 6 :=
    calc (bezoutT * denJuliaQ).natDegree
        ≤ bezoutT.natDegree + denJuliaQ.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 2 + 4 := by lia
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
    simp only [zero_le, sup_of_le_left, gt_iff_lt]
    lia

private theorem bezout_C :
    (bezoutS.map (algebraMap ℚ ℂ)) * numJulia
      + (bezoutT.map (algebraMap ℚ ℂ)) * denJulia = 1 := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℂ)) bezout_Q
  simpa [numJulia, denJulia_eq_map, Polynomial.map_add, Polynomial.map_mul] using h

/-- `Num` and `Den` are coprime. -/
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

/-- `G.denom` is exactly `Den`: nothing was cancelled. -/
theorem G_denom : G.denom = denJulia := by
  unfold G
  exact denom_ofPolys_of_coprime denJulia_monic gcd_numJulia_denJulia

/-- `G.num` is exactly `Num`. -/
theorem G_num : G.num = numJulia := by
  unfold G TransferFunction.ofPolys TransferFunction.num
  rw [RatFunc.mk_eq_div, RatFunc.num_div, gcd_numJulia_denJulia]
  simp [EuclideanDomain.div_one, denJulia_monic.leadingCoeff]

/-- `G` is a member of the pole-polynomial family. -/
theorem G_mem : G ∈ FamPend := by
  refine ⟨pNom, pNom_mem, ?_⟩
  rw [G_denom]
  rfl

/-! ## 4. Instability of every member -/

/-- A Schur-stable monic quartic has `‖c₂‖ ≤ C(4,2) = 6` (Mahler measure `1`). -/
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

/-- Every member is unstable: `c₂ ≥ 10.914420`, but stability needs `‖c₂‖ ≤ 6`. -/
theorem famPend_not_schur {H : TransferFunction} (hH : H ∈ FamPend) :
    ¬ H.IsSchurStable := by
  obtain ⟨δ, hδ, hden⟩ := hH
  intro hstab
  have h4 := box_last hδ
  have hroots : ∀ z : ℂ, (chi δ).IsRoot z → ‖z‖ < 1 := by
    intro z hz
    exact hstab z (by rw [hden]; exact hz)
  have hb := norm_coeff_two_le_six (chi_monic h4) (chi_natDegree h4) hroots
  have hc2 : (chi δ).coeff 2 = ((δ 2 : ℝ) : ℂ) := by
    rw [coeff_chi, dif_pos (by norm_num)]
    congr 1
  rw [hc2] at hb
  have h2abs : |δ 2| ≤ 6 := by simpa using hb
  have h2lo : (10.914420 : ℝ) ≤ δ 2 := by
    have h := (hδ 2).1
    simp only [lo, bnd] at h
    exact h
  linarith [le_abs_self (δ 2)]

/-! ## 5. The Edge Theorem's hypothesis fails -/

/-- The Edge Theorem: edge-wise stability makes every member stable. -/
theorem schur_of_edgewiseSchur (hEdge : EdgewiseSchur PPend) {H : TransferFunction}
    (hH : H ∈ FamPend) : H.IsSchurStable := by
  obtain ⟨δ, hδ, hden⟩ := hH
  have h4 := box_last hδ
  refine edge_theorem_to_schur_stability (n := 4) (by decide) PPend H ?_ ?_ ?_
    leading_pos dir_ne0 hEdge
  · rw [denomCoeffVec_chi hden, ← box_eq_hull]
    exact hδ
  · rw [hden]
    exact (chi_natDegree h4).le
  · rw [hden]
    exact chi_coeff_im δ

/-- Conversely, stable members make `PPend` edge-wise stable. -/
theorem edgewiseSchur_of_forall_schur (h : ∀ H ∈ FamPend, H.IsSchurStable) :
    EdgewiseSchur PPend := by
  intro E hE s hs
  obtain ⟨hp, hEq, -⟩ := hE
  obtain ⟨δ, hδE, hroot⟩ := hs
  have hδΩ : δ ∈ PPend.Ω := by
    have hδF : δ ∈ ExposedFace hp := hEq ▸ hδE
    exact hδF.1
  have hδbox : δ ∈ box := by
    rw [box_eq_hull]
    exact hδΩ
  obtain ⟨H, hHFam, hHden⟩ := exists_famPend hδbox
  exact h H hHFam s (by rw [hHden]; exact hroot)

/-- The Edge Theorem for this family, in both directions. -/
theorem famPend_schur_iff :
    (∀ H ∈ FamPend, H.IsSchurStable) ↔ EdgewiseSchur PPend :=
  ⟨edgewiseSchur_of_forall_schur, fun hEdge _ hH => schur_of_edgewiseSchur hEdge hH⟩

/-- **Step 2.** `PPend` is not edge-wise Schur stable. -/
theorem not_edgewiseSchur : ¬ EdgewiseSchur PPend := fun hEdge =>
  famPend_not_schur G_mem (schur_of_edgewiseSchur hEdge G_mem)

/-- The conclusion fails too: some `δ ∈ box` has a pole outside the disc. -/
theorem exists_box_root_outside_disc :
    ∃ δ ∈ box, ∃ z : ℂ, (chi δ).IsRoot z ∧ 1 ≤ ‖z‖ := by
  have h : ¬ G.IsSchurStable := famPend_not_schur G_mem
  rw [TransferFunction.IsSchurStable, not_forall] at h
  obtain ⟨z, hz⟩ := h
  obtain ⟨hzroot, hz1⟩ := Classical.not_imp.mp hz
  refine ⟨pNom, pNom_mem, z, ?_, not_lt.mp hz1⟩
  rw [G_denom, denJulia] at hzroot
  exact hzroot

/-! ## 6. Step 3: a member is not Schur stable -/

/-- **Step 3.** Some member is not Schur stable — the `∃` form that step 2 yields; the
stronger `∀` is `famPend_not_schur`. -/
theorem exists_famPend_not_schur : ∃ H ∈ FamPend, ¬ H.IsSchurStable := by
  obtain ⟨H, hHFam, -⟩ := exists_famPend pNom_mem
  exact ⟨H, hHFam, famPend_not_schur hHFam⟩

/-- `G` is not Schur stable. -/
theorem G_not_schur : ¬ G.IsSchurStable :=
  famPend_not_schur G_mem

end CoeffBox.PendulumFamily
