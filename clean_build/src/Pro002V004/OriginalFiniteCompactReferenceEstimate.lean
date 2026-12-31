import Pro002V004.OriginalCompactReferenceGarding
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set Function ContinuousLinearMap
open scoped Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace Pro002V004.OriginalFiniteCompactReferenceEstimate

/-- The actual finite remainder maps are packed into their dependent Hilbert
product. This construction leaves the original source norm unchanged. -/
def finiteActualRemainder {I X : Type*} [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Z : I → Type*) [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    (K : ∀ i, X →L[ℝ] Z i) : X →L[ℝ] PiLp 2 Z :=
  (PiLp.continuousLinearEquiv 2 ℝ Z).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi K)

theorem finiteActualRemainder_isCompact {I X : Type*} [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Z : I → Type*) [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    (K : ∀ i, X →L[ℝ] Z i) (hK : ∀ i, IsCompactOperator (K i)) :
    IsCompactOperator (finiteActualRemainder Z K) := by
  classical
  have hOne (i : I) :=
    (isCompactOperator_iff_image_closedBall_subset_compact
      (K i).toLinearMap zero_lt_one).mp (hK i)
  choose A hCompact hImage using hOne
  let e := PiLp.continuousLinearEquiv 2 ℝ Z
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (finiteActualRemainder Z K).toLinearMap zero_lt_one).mpr
  refine ⟨e.symm '' Set.pi Set.univ A,
    (isCompact_univ_pi hCompact).image e.symm.continuous, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨e (finiteActualRemainder Z K x),?_,e.symm_apply_apply _⟩
  intro i _
  exact hImage i ⟨x,hx,rfl⟩

/-- Actual finite local estimates and the literal native square reconstruction
give a uniform reference/zero-read bound on its closed reconstruction space.
Compactness is used through closed range and the original injective value.
No local compact remainder is assumed to be bounded by that value. -/
theorem same_finite_native_compact_bounds_control_the_original_reconstruction_space
    {I X Y H : Type*} [Fintype I]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : X →L[ℝ] Y) (value : X →L[ℝ] H) (hValue : Injective value)
    (M : I → X →L[ℝ] X)
    (Z : I → Type*) [∀ i, NormedAddCommGroup (Z i)]
    [∀ i, InnerProductSpace ℝ (Z i)] [∀ i, CompleteSpace (Z i)]
    (K : ∀ i, X →L[ℝ] Z i) (hK : ∀ i, IsCompactOperator (K i))
    (c : I → ℝ) (hc : ∀ i, 0 < c i)
    (hLocal : ∀ i x, ‖M i x‖ ≤ c i * (‖P x‖ + ‖K i x‖)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : X,
      (∑ i : I, M i (M i x)) = x →
      ‖x‖ ≤ C * (‖P x‖ + ‖value x‖) := by
  classical
  let R := finiteActualRemainder Z K
  have hRCompact : IsCompactOperator R := finiteActualRemainder_isCompact Z K hK
  let N : Submodule ℝ X :=
    ((∑ i : I, (M i).comp (M i)) - ContinuousLinearMap.id ℝ X).ker
  letI : CompleteSpace N :=
    ((∑ i : I, (M i).comp (M i)) - ContinuousLinearMap.id ℝ X).isClosed_ker.completeSpace_coe
  let PN := P.comp N.subtypeL
  let VN := value.comp N.subtypeL
  let RN := R.comp N.subtypeL
  have hVN : Injective VN := by
    intro x y hxy
    apply Subtype.ext
    exact hValue hxy
  let cost : ℝ := ∑ i : I, ‖M i‖ * c i
  have hCost : 0 ≤ cost :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (hc i).le)
  have hReconstruct (x : N) : (∑ i : I, M i (M i (x : X))) = (x : X) := by
    have hx := x.property
    change (∑ i : I, (M i).comp (M i)) (x : X) - (x : X) = 0 at hx
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply] at hx
    exact sub_eq_zero.mp hx
  have hEstimate (x : N) : ‖x‖ ≤ (cost+1) * (‖PN x‖ + ‖RN x‖) := by
    have hCoordinate (i : I) : ‖K i (x : X)‖ ≤ ‖R (x : X)‖ :=
      PiLp.norm_apply_le (R (x : X)) i
    have hTerm (i : I) : ‖M i (M i (x : X))‖ ≤
        (‖M i‖ * c i) * (‖P (x : X)‖ + ‖R (x : X)‖) := by
      calc
        ‖M i (M i (x : X))‖ ≤ ‖M i‖ * ‖M i (x : X)‖ := (M i).le_opNorm _
        _ ≤ ‖M i‖ * (c i * (‖P (x : X)‖ + ‖K i (x : X)‖)) :=
          mul_le_mul_of_nonneg_left (hLocal i x) (norm_nonneg _)
        _ ≤ ‖M i‖ * (c i * (‖P (x : X)‖ + ‖R (x : X)‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add (le_refl ‖P (x : X)‖) (hCoordinate i)) (hc i).le)
            (norm_nonneg _)
        _ = _ := by ring
    calc
      ‖x‖ = ‖∑ i : I, M i (M i (x : X))‖ := congrArg norm (hReconstruct x).symm
      _ ≤ ∑ i : I, ‖M i (M i (x : X))‖ := norm_sum_le _ _
      _ ≤ ∑ i : I, (‖M i‖ * c i) * (‖P (x : X)‖ + ‖R (x : X)‖) :=
        Finset.sum_le_sum (fun i _ => hTerm i)
      _ = cost * (‖PN x‖ + ‖RN x‖) := by rw [← Finset.sum_mul]; rfl
      _ ≤ (cost+1) * (‖PN x‖ + ‖RN x‖) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
  obtain ⟨C,hC,hBound⟩ :=
    Pro002V004.OriginalCompactReferenceGarding.same_compact_estimate_and_injective_zero_give_reference_garding
      PN VN hVN RN (hRCompact.comp_clm N.subtypeL) (cost+1) (by linarith) hEstimate
  refine ⟨C,hC,?_⟩
  intro x hx
  let xn : N := ⟨x,by
    change (∑ i : I, (M i).comp (M i)) x - x = 0
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply]
    exact sub_eq_zero.mpr hx⟩
  exact hBound xn

end Pro002V004.OriginalFiniteCompactReferenceEstimate
