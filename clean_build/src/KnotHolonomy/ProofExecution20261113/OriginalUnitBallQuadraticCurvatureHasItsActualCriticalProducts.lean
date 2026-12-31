import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualPhysicalWeightedNeumannInverse

noncomputable section

open MeasureTheory
open scoped ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts

abbrev E4 := S4StereographicMetric.E4
abbrev V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
abbrev bracket := OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear


open Filter KnotHolonomy.FullContracts20261013
open scoped NNReal

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  change (((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹) = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
  norm_cast
  norm_num⟩

local instance : ENNReal.HolderTriple 4 12 3 := ⟨by
  change (((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((12 : ℝ≥0) : ℝ≥0∞)⁻¹) = ((3 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (12 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0)]
  norm_cast
  norm_num⟩

private theorem bracket_zero_diagonal (v : V) : bracket v v = 0 := by
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (bracket v v) = 0
  rw [OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear_full_value, sub_self]

private theorem bracket_swap (v w : V) : bracket v w = -bracket w v := by
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (bracket v w) =
    -ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (bracket w v)
  simp only [OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear_full_value, neg_sub]

private theorem alternating_of_ae_read {μ : Measure E4} {p : ℝ≥0∞}
    (Q : Fin 4 → Fin 4 → Lp V p μ) (a : Fin 4 → E4 → V)
    (hRead : ∀ i j, (fun x : E4 => Q i j x) =ᵐ[μ] fun x => bracket (a i x) (a j x)) :
    (∀ i, Q i i = 0) ∧ (∀ i j, Q i j = -Q j i) := by
  constructor
  · intro i
    apply Lp.ext
    filter_upwards [hRead i i, Lp.coeFn_zero V p μ] with x hx h0
    calc
      Q i i x = bracket (a i x) (a i x) := hx
      _ = 0 := bracket_zero_diagonal _
      _ = (0 : Lp V p μ) x := h0.symm
  · intro i j
    apply Lp.ext
    filter_upwards [hRead i j, hRead j i, Lp.coeFn_neg (Q j i)] with x hij hji hn
    calc
      Q i j x = bracket (a i x) (a j x) := hij
      _ = -bracket (a j x) (a i x) := bracket_swap _ _
      _ = (-Q j i) x := by rw [hn, Pi.neg_apply, hji]

private theorem bound_holder_slot {μ : Measure E4} {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (a : Fin 4 → Lp V p μ) (b : Fin 4 → Lp V q μ) (i j : Fin 4) :
    ‖bracket.holder r (a i) (b j)‖ ≤ ‖bracket‖ * ‖a‖ * ‖b‖ := by
  apply (bracket.norm_holder_apply_apply_le (r := r) (a i) (b j)).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_pi_norm a i) (norm_nonneg bracket))
    (norm_le_pi_norm b j) (norm_nonneg (b j)) (mul_nonneg (norm_nonneg bracket) (norm_nonneg a))

theorem the_actual_ball_quadratic_curvature_has_its_l2_lipschitz_estimate :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ μ : Measure E4,
    let A := Fin 4 → Lp V 4 μ
    let F := Fin 4 → Fin 4 → Lp V 2 μ
    ∃ Q : A → F,
      (∀ (a : A) (i j : Fin 4), (fun x : E4 => Q a i j x) =ᵐ[μ]
        fun x => bracket (a i x) (a j x)) ∧
      (∀ a : A, (∀ i, Q a i i = 0) ∧ (∀ i j, Q a i j = -Q a j i)) ∧
      (∀ a : A, ‖Q a‖ ≤ ‖bracket‖ * ‖a‖ ^ 2) ∧
      ∀ a b : A, ‖Q a - Q b‖ ≤ ‖bracket‖ * (‖a‖ + ‖b‖) * ‖a - b‖ := by
  dsimp only
  intro μ
  let Q (a : Fin 4 → Lp V 4 μ) (i j : Fin 4) := bracket.holder (2 : ℝ≥0∞) (a i) (a j)
  have hRead (a : Fin 4 → Lp V 4 μ) (i j : Fin 4) :
      (fun x : E4 => Q a i j x) =ᵐ[μ] fun x => bracket (a i x) (a j x) :=
    bracket.coeFn_holder (r := 2) (a i) (a j)
  refine ⟨Q, hRead, fun a => alternating_of_ae_read (Q a) (fun i x => a i x) (hRead a), ?_, ?_⟩
  · intro a
    have hBound : 0 ≤ ‖bracket‖ * ‖a‖ ^ 2 := by positivity
    apply (pi_norm_le_iff_of_nonneg hBound).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hBound).2
    intro j
    simpa only [pow_two, ← mul_assoc] using bound_holder_slot (r := 2) a a i j
  · intro a b
    have hBound : 0 ≤ ‖bracket‖ * (‖a‖ + ‖b‖) * ‖a - b‖ := by positivity
    apply (pi_norm_le_iff_of_nonneg hBound).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hBound).2
    intro j
    let H := bracket.holderL μ 4 4 2
    have hDifference :
        Q a i j - Q b i j = H ((a - b) i) (a j) + H (b i) ((a - b) j) := by
      change H (a i) (a j) - H (b i) (b j) =
        H (a i - b i) (a j) + H (b i) (a j - b j)
      rw [map_sub H, sub_apply, map_sub (H (b i))]
      abel
    change ‖Q a i j - Q b i j‖ ≤ _
    rw [hDifference]
    calc
      _ ≤ ‖H ((a - b) i) (a j)‖ + ‖H (b i) ((a - b) j)‖ :=
        norm_add_le (H ((a - b) i) (a j)) (H (b i) ((a - b) j))
      _ ≤ ‖bracket‖ * ‖a - b‖ * ‖a‖ + ‖bracket‖ * ‖b‖ * ‖a - b‖ := by
        exact add_le_add (bound_holder_slot (r := 2) (a - b) a i j)
          (bound_holder_slot (r := 2) b (a - b) i j)
      _ = _ := by ring

theorem the_same_actual_quadratic_curvature_has_its_l2_l3_reads :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (μ : Measure E4) (a : Fin 4 → Lp V 4 μ) (b : Fin 4 → Lp V 12 μ),
    (∀ i, (fun x : E4 => a i x) =ᵐ[μ] fun x => b i x) →
    ∃ (Q₂ : Fin 4 → Fin 4 → Lp V 2 μ) (Q₃ : Fin 4 → Fin 4 → Lp V 3 μ),
      (∀ i j, (fun x : E4 => Q₂ i j x) =ᵐ[μ] fun x => bracket (a i x) (a j x)) ∧
      (∀ i j, (fun x : E4 => Q₃ i j x) =ᵐ[μ] fun x => bracket (a i x) (b j x)) ∧
      (∀ i j, (fun x : E4 => Q₂ i j x) =ᵐ[μ] fun x => Q₃ i j x) ∧
      (∀ i, Q₂ i i = 0 ∧ Q₃ i i = 0) ∧
      (∀ i j, Q₂ i j = -Q₂ j i ∧ Q₃ i j = -Q₃ j i) ∧
      ‖Q₂‖ ≤ ‖bracket‖ * ‖a‖ ^ 2 ∧ ‖Q₃‖ ≤ ‖bracket‖ * ‖a‖ * ‖b‖ := by
  intro μ a b hRep
  obtain ⟨Q, hRead, hAlt, hNorm, _⟩ :=
    the_actual_ball_quadratic_curvature_has_its_l2_lipschitz_estimate μ
  let P (i j : Fin 4) := bracket.holder (3 : ℝ≥0∞) (a i) (b j)
  have hCross (i j : Fin 4) :
      (fun x : E4 => P i j x) =ᵐ[μ] fun x => bracket (a i x) (b j x) :=
    bracket.coeFn_holder (r := 3) (a i) (b j)
  have hSame (i j : Fin 4) :
      (fun x : E4 => bracket (a i x) (a j x)) =ᵐ[μ] fun x => bracket (a i x) (b j x) := by
    filter_upwards [hRep j] with x hx
    exact congrArg (bracket (a i x)) hx
  have hSelf (i j : Fin 4) :
      (fun x : E4 => P i j x) =ᵐ[μ] fun x => bracket (a i x) (a j x) :=
    (hCross i j).trans (hSame i j).symm
  have hPAlt := alternating_of_ae_read P (fun i x => a i x) hSelf
  refine ⟨Q a, P, hRead a, hCross, (fun i j => (hRead a i j).trans (hSelf i j).symm),
    (fun i => ⟨(hAlt a).1 i, hPAlt.1 i⟩), (fun i j => ⟨(hAlt a).2 i j, hPAlt.2 i j⟩), hNorm a, ?_⟩
  have hBound : 0 ≤ ‖bracket‖ * ‖a‖ * ‖b‖ := by positivity
  apply (pi_norm_le_iff_of_nonneg hBound).2
  intro i
  apply (pi_norm_le_iff_of_nonneg hBound).2
  intro j
  exact bound_holder_slot (r := 3) a b i j

#print axioms the_actual_ball_quadratic_curvature_has_its_l2_lipschitz_estimate
#print axioms the_same_actual_quadratic_curvature_has_its_l2_l3_reads

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts
