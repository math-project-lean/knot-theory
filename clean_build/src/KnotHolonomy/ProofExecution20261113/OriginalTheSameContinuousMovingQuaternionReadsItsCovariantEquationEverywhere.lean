import KnotHolonomy.ProofExecution20261113.OriginalTheContinuousQuaternionAndItsActualWeakRowsHaveOneClassicalDerivative

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 D)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalTheContinuousQuaternionAndItsActualWeakRowsHaveOneClassicalDerivative

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameContinuousMovingQuaternionReadsItsCovariantEquationEverywhere

-- Only the restriction to U enters the comparison of representatives.
-- Off U, the original field on O is multiplied by zero.
private theorem transfer_test
    {O U : Set E4} (hsub : U ⊆ O)
    {f F : E4 → Quaternion ℝ}
    (he : F =ᵐ[volume.restrict U] f)
    {ψ : E4 → ℝ} (hs : tsupport ψ ⊆ U) :
    (∫ x in U, ψ x • F x) = (∫ x in O, ψ x • f x) := by
  have hpair :
      (fun x => ψ x • F x) =ᵐ[volume.restrict U] (fun x => ψ x • f x) := by
    filter_upwards [he] with x hx
    rw [hx]
  calc
    (∫ x in U, ψ x • F x) = (∫ x in U, ψ x • f x) :=
      integral_congr_ae hpair
    _ = (∫ x in U, ψ x • f x ∂(volume.restrict O)) := by
      rw [Measure.restrict_restrict_of_subset hsub]
    _ = (∫ x in O, ψ x • f x) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : ψ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
      rw [hz, zero_smul]

private theorem transfer_direction
    {O U : Set E4} (hsub : U ⊆ O)
    {f F d G : E4 → Quaternion ℝ} {i : Fin 4}
    (hw : weakSixLocalDirection O f d i)
    (he : F =ᵐ[volume.restrict U] f)
    (hd : G =ᵐ[volume.restrict U] d) :
    weakSixLocalDirection U F G i := by
  intro φ hφ hc hs
  have hsD : tsupport (D φ i) ⊆ tsupport φ :=
    tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i)
  have hread :
      (∫ x in U, D φ i x • F x) = (∫ x in O, D φ i x • f x) :=
    transfer_test hsub he (hsD.trans hs)
  calc
    (∫ x in U, φ x • G x) = (∫ x in O, φ x • d x) :=
      transfer_test hsub hd hs
    _ = -(∫ x in O, D φ i x • f x) :=
      hw φ hφ hc (hs.trans hsub)
    _ = -(∫ x in U, D φ i x • F x) := congrArg Neg.neg hread.symm

theorem the_same_continuous_moving_quaternion_reads_its_covariant_equation_everywhere :
  ∀ O U : Set E4, IsOpen U → U ⊆ O →
    ∀ (f : E4 → Quaternion ℝ)
      (B C R T : Fin 4 → E4 → Quaternion ℝ) (W : E4 → Quaternion ℝ),
    (∀ i, weakSixLocalDirection O f
      (fun x => R i x - B i x * f x + f x * C i x) i) →
    (∀ i, ContinuousOn (B i) U ∧ ContinuousOn (C i) U ∧ ContinuousOn (T i) U) →
    ContinuousOn W U →
    W =ᵐ[volume.restrict U] f →
    (∀ i, T i =ᵐ[volume.restrict U] R i) →
    ContDiffOn ℝ 1 W U ∧
    (∀ i z, z ∈ U →
      fderiv ℝ W z (EuclideanSpace.single i (1 : ℝ)) =
        T i z - B i z * W z + W z * C i z) ∧
    ∀ V : E4 → Quaternion ℝ, ContinuousOn V U →
      V =ᵐ[volume.restrict U] f → EqOn V W U := by
  intro O U hU hsub f B C R T W hw hcont hW he hT
  let g (i : Fin 4) (x : E4) := T i x - B i x * W x + W x * C i x
  have hg (i : Fin 4) : ContinuousOn (g i) U := by
    obtain ⟨hB, hC, hTi⟩ := hcont i
    exact (hTi.sub (hB.mul hW)).add (hW.mul hC)
  have hrow (i : Fin 4) :
      g i =ᵐ[volume.restrict U]
        (fun x => R i x - B i x * f x + f x * C i x) := by
    filter_upwards [he, hT i] with x hx htx
    change T i x - B i x * W x + W x * C i x =
      R i x - B i x * f x + f x * C i x
    rw [hx, htx]
  have hweak (i : Fin 4) : weakSixLocalDirection U W (g i) i :=
    transfer_direction hsub (hw i) he (hrow i)
  obtain ⟨hclassical, hderiv⟩ :=
    the_continuous_quaternion_and_its_actual_weak_rows_have_one_classical_derivative
      U hU W g hW hg hweak
  refine ⟨hclassical, hderiv, ?_⟩
  intro V hV hVe
  have hsame : V =ᵐ[volume.restrict U] W := hVe.trans he.symm
  have hregular : U ⊆ closure (interior U) := by
    rw [hU.interior_eq]
    exact subset_closure
  exact Measure.eqOn_of_ae_eq hsame hV hW hregular

private theorem checkedExpected :
  ∀ O U : Set E4, IsOpen U → U ⊆ O →
    ∀ (f : E4 → Quaternion ℝ)
      (B C R T : Fin 4 → E4 → Quaternion ℝ) (W : E4 → Quaternion ℝ),
    (∀ i, weakSixLocalDirection O f
      (fun x => R i x - B i x * f x + f x * C i x) i) →
    (∀ i, ContinuousOn (B i) U ∧ ContinuousOn (C i) U ∧ ContinuousOn (T i) U) →
    ContinuousOn W U →
    W =ᵐ[volume.restrict U] f →
    (∀ i, T i =ᵐ[volume.restrict U] R i) →
    ContDiffOn ℝ 1 W U ∧
    (∀ i z, z ∈ U →
      fderiv ℝ W z (EuclideanSpace.single i (1 : ℝ)) =
        T i z - B i z * W z + W z * C i z) ∧
    ∀ V : E4 → Quaternion ℝ, ContinuousOn V U →
      V =ᵐ[volume.restrict U] f → EqOn V W U := the_same_continuous_moving_quaternion_reads_its_covariant_equation_everywhere

end KnotHolonomy.ProofExecution20261113.OriginalTheSameContinuousMovingQuaternionReadsItsCovariantEquationEverywhere
