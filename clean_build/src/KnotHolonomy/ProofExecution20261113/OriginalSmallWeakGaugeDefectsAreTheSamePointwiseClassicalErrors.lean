import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
set_option maxHeartbeats 34000000
set_option maxRecDepth 18000
set_option maxHeartbeats 56000000
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
set_option maxHeartbeats 47000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallWeakGaugeDefectsAreTheSamePointwiseClassicalErrors

private theorem supported_test_integrable
    {O : Set E4} {G : E4 → Matrix2}
    (hG : LocallyIntegrableOn G O volume)
    (φ : E4 → ℝ) (hφ : Continuous φ)
    (hK : HasCompactSupport φ) (hs : tsupport φ ⊆ O) :
    Integrable (fun x => φ x • G x) volume ∧
    (∫ x, φ x • G x ∂(volume.restrict O)) =
      ∫ x, φ x • G x := by
  have hcompact : IsCompact (tsupport φ) := hK
  have hlocal : IntegrableOn G (tsupport φ) volume :=
    hG.integrableOn_compact_subset hs hcompact
  have hprod : IntegrableOn (fun x => φ x • G x) (tsupport φ) volume :=
    hlocal.continuousOn_smul hφ.continuousOn hcompact
  have hzero (x : E4) (hx : x ∉ tsupport φ) :
      φ x • G x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hsup : Function.support (fun x => φ x • G x) ⊆ tsupport φ := by
    intro x hx
    by_contra hn
    exact hx (hzero x hn)
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsup).mp hprod, ?_⟩
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact hzero x (fun ht => hx (hs ht))

private theorem classical_row_integration
    {O : Set E4} {F : E4 → Matrix2}
    (hO : IsOpen O) (hF : ContDiffOn ℝ 1 F O)
    (j : Fin 4) :
    overlapWeakDerivative O F
      (fun x => fderiv ℝ F x (S4StereographicMetric.basis j)) j := by
  intro φ hφ hK hs
  let v := S4StereographicMetric.basis j
  let R : E4 → Matrix2 := fun x => fderiv ℝ F x v
  let ψ : E4 → ℝ := fun x => direction φ j x
  have hR : ContinuousOn R O :=
    (hF.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have hlocF : LocallyIntegrableOn F O volume :=
    hF.continuousOn.locallyIntegrableOn hO.measurableSet
  have hlocR : LocallyIntegrableOn R O volume :=
    hR.locallyIntegrableOn hO.measurableSet
  have hψ : Continuous ψ :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hKψ : HasCompactSupport ψ :=
    hK.fderiv_apply ℝ v
  have hsψ : tsupport ψ ⊆ O := by
    intro x hx
    apply hs
    exact tsupport_fderiv_apply_subset ℝ v hx
  obtain ⟨hleft, hrestrictL⟩ :=
    supported_test_integrable hlocR φ hφ.continuous hK hs
  obtain ⟨hright, hrestrictR⟩ :=
    supported_test_integrable hlocF ψ hψ hKψ hsψ
  have hbase : Integrable (fun x => φ x • F x) volume :=
    (supported_test_integrable hlocF φ hφ.continuous hK hs).1
  have hdiffφ : ∀ x ∈ tsupport F, DifferentiableAt ℝ φ x := by
    intro x _
    exact hφ.differentiable (by simp) x
  have hdiffF : ∀ x ∈ tsupport φ, DifferentiableAt ℝ F x := by
    intro x hx
    have hneigh : O ∈ 𝓝 x := hO.mem_nhds (hs hx)
    exact (hF.contDiffAt hneigh).differentiableAt (by simp)
  refine ⟨hleft.norm.integrableOn, hright.norm.integrableOn, ?_⟩
  change (∫ x, φ x • R x ∂(volume.restrict O)) =
    -(∫ x, ψ x • F x ∂(volume.restrict O))
  rw [hrestrictL, hrestrictR]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f := φ) (g := F) (v := v) hright hleft hbase hdiffφ hdiffF

private theorem test_difference_vanishes
    {O : Set E4} {F Y R D : E4 → Matrix2}
    {j : Fin 4}
    (hR : LocallyIntegrableOn R O volume)
    (hD : LocallyIntegrableOn D O volume)
    (hclass : overlapWeakDerivative O F R j)
    (hweak : overlapWeakDerivative O Y D j)
    (heq : F =ᵐ[volume.restrict O] Y)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hK : HasCompactSupport φ) (hs : tsupport φ ⊆ O) :
    (∫ x, φ x • (R x - D x)) = 0 := by
  obtain ⟨hintR, hextR⟩ :=
    supported_test_integrable hR φ hφ.continuous hK hs
  obtain ⟨hintD, hextD⟩ :=
    supported_test_integrable hD φ hφ.continuous hK hs
  have htest :
      (fun x => direction φ j x • F x) =ᵐ[volume.restrict O]
        (fun x => direction φ j x • Y x) := by
    filter_upwards [heq] with x hx
    exact congrArg (fun z : Matrix2 => direction φ j x • z) hx
  have hcommon :
      (∫ x, direction φ j x • F x ∂(volume.restrict O)) =
        ∫ x, direction φ j x • Y x ∂(volume.restrict O) :=
    integral_congr_ae htest
  have hpaired : (∫ x, φ x • R x) = ∫ x, φ x • D x := by
    calc
      (∫ x, φ x • R x) =
          ∫ x, φ x • R x ∂(volume.restrict O) := hextR.symm
      _ = -(∫ x, direction φ j x • F x ∂(volume.restrict O)) :=
        (hclass φ hφ hK hs).2.2
      _ = -(∫ x, direction φ j x • Y x ∂(volume.restrict O)) :=
        congrArg Neg.neg hcommon
      _ = ∫ x, φ x • D x ∂(volume.restrict O) :=
        (hweak φ hφ hK hs).2.2.symm
      _ = ∫ x, φ x • D x := hextD
  simp only [smul_sub]
  rw [integral_sub hintR hintD, hpaired, sub_self]

private theorem recover_single_row
    {O : Set E4} {Y F D : E4 → Matrix2}
    (hO : IsOpen O) (hOB : O ⊆ Ball)
    (j : Fin 4)
    (hmem : MemLp D 2 (volume.restrict O))
    (hweak : overlapWeakDerivative O Y D j)
    (hF : ContDiffOn ℝ 1 F O)
    (heq : F =ᵐ[volume.restrict O] Y) :
    ∀ᵐ x ∂(volume.restrict O),
      fderiv ℝ F x (S4StereographicMetric.basis j) = D x := by
  let R : E4 → Matrix2 :=
    fun x => fderiv ℝ F x (S4StereographicMetric.basis j)
  have hfinite : volume O < ⊤ :=
    (measure_mono hOB).trans_lt measure_ball_lt_top
  let : IsFiniteMeasure (volume.restrict O) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfinite⟩
  have hintD : IntegrableOn D O volume :=
    hmem.integrable (by norm_num)
  have hlocD : LocallyIntegrableOn D O volume :=
    hintD.locallyIntegrableOn
  have hcontR : ContinuousOn R O :=
    (hF.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have hlocR : LocallyIntegrableOn R O volume :=
    hcontR.locallyIntegrableOn hO.measurableSet
  have hloc : LocallyIntegrableOn (R - D) O volume :=
    hlocR.sub hlocD
  have hclass : overlapWeakDerivative O F R j :=
    classical_row_integration hO hF j
  have hzero : ∀ᵐ x ∂(volume : Measure E4), x ∈ O → (R - D) x = 0 := by
    apply hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro φ hφ hK hs
    exact test_difference_vanishes hlocR hlocD hclass hweak heq φ hφ hK hs
  apply (ae_restrict_iff' hO.measurableSet).mpr
  filter_upwards [hzero] with x hx
  intro hxO
  have hsub : R x - D x = 0 := hx hxO
  exact sub_eq_zero.mp hsub

private theorem close_continuous_defect
    {O : Set E4} {F : E4 → Matrix2} {a b : E4 → V}
    (hO : IsOpen O) (hF : ContDiffOn ℝ 1 F O)
    (ha : ContinuousOn a O) (hb : ContinuousOn b O)
    (v : E4) (ε : ℝ)
    (hbound : ∀ᵐ x ∂(volume.restrict O),
      ‖fderiv ℝ F x v + matrixRead (a x) * F x -
        F x * matrixRead (b x)‖ < ε) :
    ∀ x ∈ O, ‖fderiv ℝ F x v + matrixRead (a x) * F x -
      F x * matrixRead (b x)‖ ≤ ε := by
  have hread : Continuous (matrixRead : V → Matrix2) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro k
    let C := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointFiber.endInclusion
      (EuclideanSpace ℂ (Fin 2))
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i).comp
      (C.continuous.clm_apply
        (continuous_const : Continuous (fun _ : V =>
          EuclideanSpace.basisFun (Fin 2) ℂ k)))
  have hleft : ContinuousOn (fun x => matrixRead (a x) * F x) O :=
    (hread.comp_continuousOn ha).mul hF.continuousOn
  have hright : ContinuousOn (fun x => F x * matrixRead (b x)) O :=
    hF.continuousOn.mul (hread.comp_continuousOn hb)
  have hrow : ContinuousOn (fun x => fderiv ℝ F x v) O :=
    (hF.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  let err : E4 → ℝ := fun x =>
    ‖fderiv ℝ F x v + matrixRead (a x) * F x - F x * matrixRead (b x)‖
  have herr : ContinuousOn err O :=
    ((hrow.add hleft).sub hright).norm
  have hupper : ContinuousOn (fun x => err x ⊔ ε) O :=
    herr.sup continuousOn_const
  have heq : (fun x => err x ⊔ ε) =ᵐ[volume.restrict O] (fun _ => ε) := by
    filter_upwards [hbound] with x hx
    exact sup_eq_right.mpr hx.le
  have hall : EqOn (fun x => err x ⊔ ε) (fun _ => ε) O :=
    Measure.eqOn_open_of_ae_eq heq hO hupper continuousOn_const
  intro x hx
  exact sup_eq_right.mp (show err x ⊔ ε = ε from hall hx)

theorem the_actual_c1_representative_keeps_the_weak_directional_rows_and_the_defect_bound_at_every_point :
  ∀ (O : Set E4) (Y F : E4 → Matrix2) (D : Fin 4 → E4 → Matrix2)
    (A B a b : Fin 4 → E4 → V) (ε : ℝ),
    let η := (volume : Measure E4).restrict O
    let e := S4StereographicMetric.basis
    IsOpen O → O ⊆ Ball →
    (∀ j, MemLp (D j) 2 η ∧ overlapWeakDerivative O Y (D j) j) →
    ContDiffOn ℝ 1 F O → (F =ᵐ[η] Y) →
    (∀ j, ContinuousOn (a j) O ∧ ContinuousOn (b j) O) →
    (∀ᵐ x ∂η, ∀ j, a j x = A j x ∧ b j x = B j x) →
    (∀ᵐ x ∂η, ∀ j, ‖D j x + matrixRead (A j x) * Y x - Y x * matrixRead (B j x)‖ < ε) →
    (∀ᵐ x ∂η, ∀ j, fderiv ℝ F x (e j) = D j x) ∧
    ∀ x ∈ O, ∀ j, ‖fderiv ℝ F x (e j) +
      matrixRead (a j x) * F x - F x * matrixRead (b j x)‖ ≤ ε := by
  intro O Y F D A B a b ε η e hO hOB hD hF heq hc hab hsmall
  have hrow (j : Fin 4) :
      ∀ᵐ x ∂η, fderiv ℝ F x (e j) = D j x :=
    recover_single_row hO hOB j (hD j).1 (hD j).2 hF heq
  have hall : ∀ᵐ x ∂η, ∀ j, fderiv ℝ F x (e j) = D j x :=
    ae_all_iff.mpr hrow
  refine ⟨hall, ?_⟩
  have htransport : ∀ᵐ x ∂η, ∀ j,
      ‖fderiv ℝ F x (e j) + matrixRead (a j x) * F x -
        F x * matrixRead (b j x)‖ < ε := by
    filter_upwards [hall, heq, hab, hsmall] with x hx hxy hcoeff hdef
    intro j
    obtain ⟨ha, hb⟩ := hcoeff j
    rw [hx j, ha, hb, hxy]
    exact hdef j
  intro x hx j
  have hj : ∀ᵐ z ∂η,
      ‖fderiv ℝ F z (e j) + matrixRead (a j z) * F z -
        F z * matrixRead (b j z)‖ < ε := by
    filter_upwards [htransport] with z hz
    exact hz j
  exact close_continuous_defect hO hF (hc j).1 (hc j).2 (e j) ε hj x hx

end KnotHolonomy.ProofExecution20261113.OriginalSmallWeakGaugeDefectsAreTheSamePointwiseClassicalErrors
