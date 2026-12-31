import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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
set_option backward.isDefEq.respectTransparency false

private abbrev physicalMatrixOpGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] physicalMatrixOpGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsTransferThroughTheirSmoothPhysicalFrame

private lemma test_integrable {ν : Measure E4}
    {ψ : E4 → ℝ} {u : E4 → Matrix2}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hu : Integrable u ν) :
    Integrable (fun x => ψ x • u x) ν := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hψ.continuousOn
  apply hu.bdd_smul (max C 0) hψ.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ tsupport ψ
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

private lemma frame_memLp {O : Set E4} {p : ℝ≥0∞}
    {A : E4 → Matrix2 →L[ℝ] Matrix2} {u : E4 → Matrix2}
    (hO : IsOpen O) (hc : IsCompact (closure O))
    (hA : ContinuousOn A (closure O))
    (hu : MemLp u p (volume.restrict O)) :
    MemLp (fun x => A x (u x)) p (volume.restrict O) := by
  have hAm : AEStronglyMeasurable A (volume.restrict O) :=
    (hA.mono subset_closure).aestronglyMeasurable hO.measurableSet
  have hev : Continuous
      (fun z : (Matrix2 →L[ℝ] Matrix2) × Matrix2 => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm : AEStronglyMeasurable (fun x => A x (u x)) (volume.restrict O) :=
    hev.comp_aestronglyMeasurable (hAm.prodMk hu.aestronglyMeasurable)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hA
  refine hu.of_le_mul (c := C) hm ?_
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  exact ((A x).le_opNorm (u x)).trans
    (mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (norm_nonneg _))

private lemma fixed_frame_test {O : Set E4} {f D : E4 → Matrix2} {i : Fin 4}
    (hf : Integrable f (volume.restrict O))
    (hD : Integrable D (volume.restrict O))
    (hw : overlapWeakDerivative O f D i)
    (A : Matrix2 →L[ℝ] Matrix2)
    (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ O) :
    let ν := (volume : Measure E4).restrict O
    let L := fun x => A (ψ x • D x)
    let R := fun x => A (direction ψ i x • f x)
    Integrable L ν ∧ Integrable R ν ∧
      (∫ x, L x ∂ν) = -(∫ x, R x ∂ν) := by
  intro ν L R
  have hL : Integrable (fun x => ψ x • D x) ν :=
    test_integrable hψ.continuous hc hD
  have hτ : Continuous (direction ψ i) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hτc : HasCompactSupport (direction ψ i) :=
    hc.fderiv_apply ℝ (S4StereographicMetric.basis i)
  have hR : Integrable (fun x => direction ψ i x • f x) ν :=
    test_integrable hτ hτc hf
  refine ⟨A.integrable_comp hL, A.integrable_comp hR, ?_⟩
  calc
    (∫ x, L x ∂ν) = A (∫ x, ψ x • D x ∂ν) :=
      A.integral_comp_comm hL
    _ = A (-(∫ x, direction ψ i x • f x ∂ν)) :=
      congrArg A (hw ψ hψ hc hs).2.2
    _ = -(∫ x, R x ∂ν) := by
      rw [map_neg, ← A.integral_comp_comm hR]

private lemma operator_test {O : Set E4} {f D : E4 → Matrix2} {i : Fin 4}
    (hf : Integrable f (volume.restrict O))
    (hD : Integrable D (volume.restrict O))
    (hw : overlapWeakDerivative O f D i)
    (Ψ : E4 → Matrix2 →L[ℝ] Matrix2)
    (hΨ : ContDiff ℝ ∞ Ψ) (hc : HasCompactSupport Ψ)
    (hs : tsupport Ψ ⊆ O) :
    (∫ x, Ψ x (D x) ∂(volume.restrict O)) =
      -(∫ x, direction Ψ i x (f x) ∂(volume.restrict O)) := by
  classical
  let ν := (volume : Measure E4).restrict O
  let ι := Fin (Module.finrank ℝ (Matrix2 →L[ℝ] Matrix2))
  let B : Module.Basis ι ℝ (Matrix2 →L[ℝ] Matrix2) :=
    Module.finBasis ℝ (Matrix2 →L[ℝ] Matrix2)
  let c : ι → (Matrix2 →L[ℝ] Matrix2) →L[ℝ] ℝ :=
    fun j => (B.coord j).toContinuousLinearMap
  let ψ : ι → E4 → ℝ := fun j => c j ∘ Ψ
  have hrep (A : Matrix2 →L[ℝ] Matrix2) (M : Matrix2) :
      (∑ j, B j (c j A • M)) = A M := by
    have e : (∑ j, c j A • B j) = A := B.sum_repr A
    have he := congrArg (fun L : Matrix2 →L[ℝ] Matrix2 => L M) e
    simpa only [_root_.sum_apply,
      _root_.smul_apply, map_smul] using he
  have hder (j : ι) (x : E4) :
      direction (ψ j) i x = c j (direction Ψ i x) := by
    have hd := (hΨ.differentiable (by simp) x).hasFDerivAt
    have e := ((c j).hasFDerivAt.comp x hd).fderiv
    unfold direction
    rw [show ψ j = c j ∘ Ψ from rfl, e]
    rfl
  let L : ι → E4 → Matrix2 := fun j x => B j (ψ j x • D x)
  let R : ι → E4 → Matrix2 := fun j x => B j (direction (ψ j) i x • f x)
  have hparts (j : ι) :
      Integrable (L j) ν ∧ Integrable (R j) ν ∧
        (∫ x, L j x ∂ν) = -(∫ x, R j x ∂ν) := by
    have hsub : Function.support (ψ j) ⊆ Function.support Ψ := by
      intro x hx
      change Ψ x ≠ 0
      intro hz
      apply hx
      simp [ψ, hz]
    have hsm : ContDiff ℝ ∞ (ψ j) := (c j).contDiff.comp hΨ
    exact fixed_frame_test hf hD hw (B j) (ψ j) hsm
      (hc.mono hsub) ((closure_mono hsub).trans hs)
  have hL (x : E4) : (∑ j, L j x) = Ψ x (D x) :=
    hrep (Ψ x) (D x)
  have hR (x : E4) : (∑ j, R j x) = direction Ψ i x (f x) := by
    simp only [R, hder]
    exact hrep _ _
  calc
    (∫ x, Ψ x (D x) ∂ν) = ∫ x, ∑ j, L j x ∂ν := by
      simp_rw [hL]
    _ = ∑ j, ∫ x, L j x ∂ν :=
      integral_finsetSum Finset.univ (f := L) (fun j _ => (hparts j).1)
    _ = ∑ j, -(∫ x, R j x ∂ν) :=
      Finset.sum_congr rfl fun j _ => (hparts j).2.2
    _ = -(∫ x, ∑ j, R j x ∂ν) := by
      rw [Finset.sum_neg_distrib,
        integral_finsetSum Finset.univ (f := R) (fun j _ => (hparts j).2.1)]
    _ = -(∫ x, direction Ψ i x (f x) ∂ν) := by
      simp_rw [hR]

private lemma frame_test {O W : Set E4}
    {T : E4 → Matrix2 →L[ℝ] Matrix2} {φ : E4 → ℝ}
    (hW : IsOpen W) (hOW : O ⊆ W)
    (hT : ContDiffOn ℝ ∞ T W)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ O) (i : Fin 4) :
    let Ψ := φ • T
    ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧ tsupport Ψ ⊆ O ∧
      ∀ x ∈ O, ∀ M : Matrix2, direction Ψ i x M =
        φ x • direction T i x M + direction φ i x • T x M := by
  intro Ψ
  have hsub : Function.support Ψ ⊆ Function.support φ := by
    intro x hx
    change φ x ≠ 0
    intro hz
    apply hx
    simp [Ψ, hz]
  refine ⟨?_, hc.mono hsub, (closure_mono hsub).trans hs, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ W
    · exact hφ.contDiffAt.smul (hT.contDiffAt (hW.mem_nhds hx))
    · have hn : x ∉ tsupport φ := fun h => hx (hOW (hs h))
      have he : ∀ᶠ y in 𝓝 x, y ∉ tsupport φ :=
        (isClosed_tsupport φ).isOpen_compl.mem_nhds hn
      refine (contDiffAt_const (c := (0 : Matrix2 →L[ℝ] Matrix2))).congr_of_eventuallyEq ?_
      exact he.mono fun y hy => by simp [Ψ, image_eq_zero_of_notMem_tsupport hy]
  · intro x hx M
    have hTx : DifferentiableAt ℝ T x :=
      (hT.contDiffAt (hW.mem_nhds (hOW hx))).differentiableAt (by simp)
    have hφx : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
    simp only [Ψ, direction, fderiv_smul hφx hTx,
      _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply]

theorem a_smooth_physical_change_of_frame_transfers_the_matrix_gauge_and_its_actual_weak_first_rows :
  ∀ (O W : Set E4) (T : E4 → Matrix2 →L[ℝ] Matrix2)
    (f : E4 → Matrix2) (D : Fin 4 → E4 → Matrix2),
    let ν := (volume : Measure E4).restrict O
    let g := fun x => T x (f x)
    let P := fun i x => (fderiv ℝ T x (S4StereographicMetric.basis i)) (f x) + T x (D i x)
    IsOpen O → O ⊆ Ball → IsOpen W → closure O ⊆ W →
    ContDiffOn ℝ ∞ T W → MemLp f ⊤ ν →
    (∀ i, MemLp (D i) 2 ν ∧ overlapWeakDerivative O f (D i) i) →
    MemLp g ⊤ ν ∧ ∀ i, MemLp (P i) 2 ν ∧ overlapWeakDerivative O g (P i) i := by
  intro O W T f D ν g P hO hOB hW hcl hT hf hD
  let _ : IsFiniteMeasure ν := by
    constructor
    change (volume.restrict O) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hOB).trans_lt measure_ball_lt_top
  have hc : IsCompact (closure O) := by
    apply (isCompact_closedBall (0 : E4) 1).of_isClosed_subset isClosed_closure
    exact closure_minimal (hOB.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hOW : O ⊆ W := subset_closure.trans hcl
  have hTc : ContinuousOn T (closure O) := hT.continuousOn.mono hcl
  have hg : MemLp g ⊤ ν := frame_memLp hO hc hTc hf
  refine ⟨hg, fun i => ?_⟩
  obtain ⟨hDi, hw⟩ := hD i
  let A := fun x => direction T i x (f x)
  let B := fun x => T x (D i x)
  have hdT : ContinuousOn (direction T i) (closure O) :=
    ((hT.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply
      (continuousOn_const (c := S4StereographicMetric.basis i))).mono hcl
  have hA : MemLp A 2 ν :=
    frame_memLp hO hc hdT (hf.mono_exponent le_top)
  have hB : MemLp B 2 ν := frame_memLp hO hc hTc hDi
  have hP : MemLp (P i) 2 ν := hA.add hB
  refine ⟨hP, ?_⟩
  intro φ hφ hcs hs
  let τ := direction φ i
  have hτ : Continuous τ :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hτc : HasCompactSupport τ :=
    hcs.fderiv_apply ℝ (S4StereographicMetric.basis i)
  have hiA : Integrable (fun x => φ x • A x) ν :=
    test_integrable hφ.continuous hcs (hA.integrable (by norm_num))
  have hiB : Integrable (fun x => φ x • B x) ν :=
    test_integrable hφ.continuous hcs (hB.integrable (by norm_num))
  have hig : Integrable (fun x => τ x • g x) ν :=
    test_integrable hτ hτc (hg.integrable le_top)
  have hiP : Integrable (fun x => φ x • P i x) ν :=
    test_integrable hφ.continuous hcs (hP.integrable (by norm_num))
  refine ⟨hiP.norm, hig.norm, ?_⟩
  obtain ⟨hΨ, hΨc, hΨs, hdΨ⟩ := frame_test hW hOW hT hφ hcs hs i
  have hIBP : (∫ x, φ x • B x ∂ν) =
      -(∫ x, direction (φ • T) i x (f x) ∂ν) :=
    operator_test (hf.integrable le_top) (hDi.integrable (by norm_num))
      hw (φ • T) hΨ hΨc hΨs
  have he : (∫ x, direction (φ • T) i x (f x) ∂ν) =
      ∫ x, φ x • A x + τ x • g x ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    exact hdΨ x hx (f x)
  change (∫ x, φ x • (A x + B x) ∂ν) = -(∫ x, τ x • g x ∂ν)
  simp_rw [smul_add]
  rw [integral_add hiA hiB, hIBP, he, integral_add hiA hig]
  abel

end KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsTransferThroughTheirSmoothPhysicalFrame
