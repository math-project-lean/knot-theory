import KnotHolonomy.ProofExecution20261113.OriginalBubbleExteriorSuppliesItsActualInfinityAnnuli
import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
import KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyH1ConnectionHasItsActualCoulombGauge

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalInfinityAnnularPatchesHaveTheirActualCoulombGauges

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
open S4StereographicTransitionPositive (transition jacobian)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead actualAd curvatureRow)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (normalFromGram physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)

def ExpectedActualInfinityBandHasItsSameBufferedAffineCover : Prop :=
  ∀ (a a' b' b : ℝ), 0 < a → a < a' → a' ≤ b' → b' < b →
    let band := {x : E4 | a' ≤ ‖x‖ ∧ ‖x‖ ≤ b'}
    let outer := {x : E4 | a < ‖x‖ ∧ ‖x‖ < b}
    ∃ (s : ℝ) (centers : Finset E4), 0 < s ∧ s ≤ 1 ∧ IsCompact band ∧
      (centers : Set E4) ⊆ band ∧ band ⊆ ⋃ c ∈ centers, Metric.ball c (s / 8) ∧
      ∀ c ∈ centers, (fun x : E4 => c + s • x) '' ClosedBall ⊆ outer

def ExpectedActualInfinityColorPullbackReadsItsSameMatrixConnection : Prop :=
  ∀ (Av : Fin 4 → E4 → V) (r : ℝ) (c : E4) (s : ℝ) (i : Fin 4) (x : E4),
    let y := r • (c + s • x)
    matrixRead ((r * s) • (∑ j : Fin 4, jacobian y j i • Av j (transition y))) =
      (r * s) • (∑ j : Fin 4, jacobian y j i • matrixRead (Av j (transition y)))

def ExpectedActualSmoothAnnularColorFieldsSupplyTheirSameWeakRows : Prop :=
  ∀ (K O U : Set E4) (A : Fin 4 → E4 → V),
    let J := fun j i x => fderiv ℝ (A i) x (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis j)
    IsCompact K → IsOpen O → IsOpen U → O ⊆ K → K ⊆ U →
    (∀ i, ContDiffOn ℝ ∞ (A i) U) → OriginalNativeAffineWeakRows K O A J

def ExpectedActualAnnularPullbackKeepsItsSameOrderedColorCurvature : Prop :=
  ∀ (U : Set E4) (A : Fin 4 → E4 → V) (Hv : Fin 4 → Fin 4 → E4 → V),
    let J := fun j i x => fderiv ℝ (A i) x (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis j)
    let M := fun i x => matrixRead (A i x)
    IsOpen U → (∀ i, ContDiffOn ℝ ∞ (A i) U) →
    (∀ x ∈ U, ∀ i j, matrixRead (Hv i j x) =
      nativeMatrixCurvature M (fun l k => derivativeRow (M k) l) i j x) →
    ∀ x ∈ U, ∀ i j, curvatureRow (fun k => A k x) (fun l k => J l k x) i j = Hv i j x

def ExpectedActualAnnularAffinePatchKeepsItsExactRestrictedEnergy : Prop :=
  ∀ (E : E4 → ℝ) (Q : Set E4) (c : E4) (s : ℝ),
    let ψ := fun x : E4 => c + s • x
    0 < s → MeasurableSet Q → IntegrableOn E (ψ '' Q) (volume : Measure E4) →
    IntegrableOn (fun x => s ^ 4 * E (ψ x)) Q (volume : Measure E4) ∧
      (∫ x in Q, s ^ 4 * E (ψ x) ∂(volume : Measure E4)) =
        ∫ x in ψ '' Q, E x ∂(volume : Measure E4)

def ExpectedActualFlatAnnularPatchHasItsSameCoulombCoefficients : Prop :=
  let g : MetricField := fun _ => 1
  let d : E4 → ℝ := fun _ => 1
  ∀ η : ℝ, 0 ≤ η →
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) ∧
    (∀ x ∈ ClosedBall, (g x).PosDef) ∧ physicalCoefficientRows g d g (normalFromGram g) ∧
    (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) ∧
    (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(g x - 1) i j| ≤ η) ∧
    ∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
      |fderiv ℝ (fun y => g y i j) x (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis k)| ≤ η

def ExpectedActualFlatAnnularPatchHasItsSameWeakEnergy : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (F : Curvature 2) (Hv : Fin 4 → Fin 4 → E4 → V),
    let energy := fun x => coordinateTwoSquare (fun i j => Hv i j x)
    (∀ i j, (fun x => F i j x) =ᵐ[μ] Hv i j) → Integrable energy μ →
    actualWeakBallCurvatureEnergy (fun _ => 1) (fun _ => 1) F = ENNReal.ofReal (∫ x, energy x ∂μ)

def ExpectedActualSmallInfinityAnnuliSupplyTheirSamePatchCoulombGauges : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δg ε C : ℝ),
    actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
    0 < δg ∧ 0 < ε ∧ 0 < C ∧
    ∀ (ρ a a' b' b : ℝ) (Av : Fin 4 → E4 → V) (Fv : Fin 4 → Fin 4 → E4 → V),
      let ext := {x : E4 | ρ < ‖x‖}
      let band := {x : E4 | a' ≤ ‖x‖ ∧ ‖x‖ ≤ b'}
      let outer := {x : E4 | a < ‖x‖ ∧ ‖x‖ < b}
      let A := fun i x => matrixRead (Av i x)
      let F := nativeMatrixCurvature A (fun l k => derivativeRow (A k) l)
      let B := fun i x => ∑ j : Fin 4, jacobian x j i • Av j (transition x)
      let Gv := fun i j x =>
        ∑ k : Fin 4, ∑ l : Fin 4, (jacobian x k i * jacobian x l j) • Fv k l (transition x)
      let Br := fun (r : ℝ) i x => r • B i (r • x)
      let Gr := fun (r : ℝ) i j x => r ^ 2 • Gv i j (r • x)
      let g : MetricField := fun _ => 1
      let d : E4 → ℝ := fun _ => 1
      0 < ρ → 0 < a → a < a' → a' ≤ b' → b' < b →
      (∀ i, ContDiffOn ℝ ∞ (Av i) ext) →
      (∀ x ∈ ext, (∀ i j, matrixRead (Fv i j x) = F i j x ∧ Fv i j x = -Fv j i x) ∧
        ∀ p : Fin 6, Fv (pairFirst p) (pairSecond p) x +
          Fv (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) x = 0) →
      IntegrableOn (fun x => coordinateTwoSquare (fun i j => Fv i j x)) ext (volume : Measure E4) →
      ∃ (s δ : ℝ) (centers : Finset E4), 0 < s ∧ s ≤ 1 ∧ 0 < δ ∧ δ * b ≤ ρ⁻¹ ∧
        (centers : Set E4) ⊆ band ∧ band ⊆ ⋃ c ∈ centers, Metric.ball c (s / 8) ∧
        (∀ c ∈ centers, (fun x : E4 => c + s • x) '' ClosedBall ⊆ outer) ∧
        ∀ r : ℝ, 0 < r → r < δ → ∀ c ∈ centers,
          let ψ := fun x : E4 => c + s • x
          let J := fun l k x =>
            fderiv ℝ (Br r k) x (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis l)
          let H := fun i j x => s ^ 2 • Gr r i j (ψ x)
          let energy := fun x => coordinateTwoSquare (fun i j => H i j x)
          ∃ (Ain a : Fin 4 → X) (Fchart : Curvature 2)
            (v : GaugeSecondJet) (U : E4 → SU2) (a₄ : Fin 4 → Lp V 4 μ),
            (∀ i, (fun x => (Ain i).val.1 x) =ᵐ[μ] fun x => s • Br r i (ψ x)) ∧
            (∀ j i, (fun x => (Ain i).val.2 j x) =ᵐ[μ] fun x => s ^ 2 • J j i (ψ x)) ∧
            (∀ i j, (fun x => Fchart i j x) =ᵐ[μ] H i j) ∧
            Integrable energy μ ∧
            actualWeakBallCurvatureEnergy g d Fchart = ENNReal.ofReal (∫ x, energy x ∂μ) ∧
            (∫ x, energy x ∂μ) < ε ^ 2 ∧
            weakMatrixSecond v ∧ Measurable U ∧
            ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
            (∀ᵐ x ∂μ, ∀ i, v.2.1 i x =
              (U x : Matrix2) * matrixRead ((Ain i).val.1 x) -
                matrixRead ((a i).val.1 x) * (U x : Matrix2)) ∧
            traceNormal tr (normalFromGram g) a =ᵐ[σ] (0 : Sphere → V) ∧
            metricDelta d g (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) ∧
            (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
            ‖a₄‖ < δg ∧ ‖(fun i => (a i).val)‖ + ‖a₄‖ ≤ C * Real.sqrt (∫ x, energy x ∂μ) ∧
            (∀ᵐ x ∂μ, ∀ i j,
              curvatureRow (fun k => (a k).val.1 x) (fun l k => (a k).val.2 l x) i j =
                actualAd (U x) (H i j x))

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

open KnotHolonomy.FullContracts20261013
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalPositivePlateauFitsTheActualInnerGoodBall
  (the_actual_affine_quartic_mass_uses_its_own_image)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms
  (metricTwoSquare the_actual_inverse_gram_perturbs_its_original_form_fiber_norms)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (weightedBallVolume)

private abbrev axis := S4StereographicMetric.basis

private def colorRead : V →ₗ[ℝ] Matrix2 where
  toFun := matrixRead
  map_add' A B := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1 A B
  map_smul' t A := by
    ext i j
    rfl


theorem the_actual_infinity_band_has_its_same_buffered_affine_cover :
    ExpectedActualInfinityBandHasItsSameBufferedAffineCover := by
  classical
  intro a a' b' b ha haa hab hbb band outer
  let s := min 1 (min ((a' - a) / 2) ((b - b') / 2))
  have hs : 0 < s := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hs₁ : s ≤ 1 := min_le_left _ _
  have hsLo : s ≤ (a' - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hsHi : s ≤ (b - b') / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hc : IsCompact band := (isCompact_closedBall (0 : E4) b').of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun x hx => mem_closedBall_zero_iff.mpr hx.2)
  have hBig : band ⊆ ⋃ c ∈ band, Metric.ball c (s / 8) := by
    intro x hx
    exact mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨hx, Metric.mem_ball_self (by positivity)⟩⟩
  obtain ⟨centers, hcenters, hFinite, hCover⟩ := hc.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) hBig
  refine ⟨s, hFinite.toFinset, hs, hs₁, hc, ?_, ?_, ?_⟩
  · simpa only [hFinite.coe_toFinset] using hcenters
  · simpa only [hFinite.mem_toFinset] using hCover
  · intro c hc₀
    have hcb := hcenters (hFinite.mem_toFinset.mp hc₀)
    rintro _ ⟨x, hx, rfl⟩
    have hx₁ : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hxS : ‖s • x‖ ≤ s := by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_le_of_le_one_right hs.le hx₁
    have hUpper := norm_add_le c (s • x)
    have hLower := norm_sub_le (c + s • x) (s • x)
    rw [add_sub_cancel_right] at hLower
    exact ⟨by linarith [hcb.1], by linarith [hcb.2]⟩

theorem the_actual_infinity_color_pullback_reads_its_same_matrix_connection :
    ExpectedActualInfinityColorPullbackReadsItsSameMatrixConnection := by
  intro Av r c s i x y
  change colorRead ((r * s) • (∑ j : Fin 4, jacobian y j i • Av j (transition y))) =
    (r * s) • (∑ j : Fin 4, jacobian y j i • colorRead (Av j (transition y)))
  simp only [map_smul, map_sum]

private theorem compact_slot_memLp {K : Set E4} {f : E4 → V} (hK : IsCompact K)
    (hf : ContinuousOn f K) : MemLp f 2 ((volume : Measure E4).restrict K) := by
  let : IsFiniteMeasure ((volume : Measure E4).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hf.norm).bddAbove
  refine MemLp.of_bound (hf.aestronglyMeasurable hK.measurableSet) M ?_
  filter_upwards [ae_restrict_mem (μ := volume) hK.measurableSet] with x hx
  exact hM ⟨x, hx, rfl⟩

private theorem tested_zero_off {φ : E4 → ℝ} {W : Set E4} (f : E4 → V)
    (hS : tsupport φ ⊆ W) {x : E4} (hx : x ∉ W) : φ x • f x = 0 := by
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hS h)), zero_smul]

private theorem integrable_test_on_open {W : Set E4} {φ : E4 → ℝ} {f : E4 → V}
    (hW : IsOpen W) (hφ : Continuous φ) (hC : HasCompactSupport φ) (hS : tsupport φ ⊆ W)
    (hf : ContinuousOn f W) : Integrable (fun x => φ x • f x) (volume : Measure E4) := by
  have hC' : HasCompactSupport (fun x => φ x • f x) :=
    hC.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left φ f)
  have hc : Continuous (fun x => φ x • f x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ W
    · exact hφ.continuousAt.smul (hf.continuousAt (hW.mem_nhds hx))
    · have hx' : x ∈ (tsupport φ)ᶜ := fun hy => hx (hS hy)
      have hZero : (fun y => φ y • f y) =ᶠ[𝓝 x] (fun _ => (0 : V)) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx'] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
      exact continuousAt_const.congr hZero.symm
  exact hc.integrable_of_hasCompactSupport hC'

theorem the_actual_smooth_annular_color_fields_supply_their_same_weak_rows :
    ExpectedActualSmoothAnnularColorFieldsSupplyTheirSameWeakRows := by
  intro K O U A J hK _hO _hU hOK hKU hA
  have hJ (j i : Fin 4) : ContinuousOn (J j i) U :=
    ((hA i).continuousOn_fderiv_of_isOpen _hU (by simp)).clm_apply continuousOn_const
  refine ⟨fun i => compact_slot_memLp hK ((hA i).continuousOn.mono hKU),
    fun j i => compact_slot_memLp hK ((hJ j i).mono hKU), ?_⟩
  intro φ hφ hC hS j i
  let dφ := fun x => fderiv ℝ φ x (axis j)
  have hφs := hS.trans hOK
  have hdφs : tsupport dφ ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ (axis j)
  have hφU := hφs.trans hKU
  have hLeft := integrable_test_on_open _hU hφ.continuous hC hφU (hJ j i)
  have hRight := integrable_test_on_open _hU
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hC.fderiv_apply ℝ (axis j)) (hdφs.trans hφU) (hA i).continuousOn
  have hBase := integrable_test_on_open _hU hφ.continuous hC hφU (hA i).continuousOn
  change (∫ x in K, φ x • J j i x) = -(∫ x in K, dφ x • A i x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => tested_zero_off _ hφs hx),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => tested_zero_off _ (hdφs.trans hφs) hx)]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hRight hLeft hBase
    (fun x _ => hφ.differentiable (by simp) x)
    (fun x hx => ((hA i).contDiffAt (_hU.mem_nhds (hφU hx))).differentiableAt (by simp))

private theorem color_derivative_read (A : E4 → V) (x : E4)
    (hA : DifferentiableAt ℝ A x) (j : Fin 4) :
    derivativeRow (fun y => matrixRead (A y)) j x = matrixRead (fderiv ℝ A x (axis j)) := by
  let L : V →L[ℝ] Matrix2 := colorRead.toContinuousLinearMap
  have h := (L.hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  exact congrArg (fun T : E4 →L[ℝ] Matrix2 => T (axis j)) h

private theorem color_curvature_read {A : Fin 4 → E4 → V} {x : E4}
    (hA : ∀ i, DifferentiableAt ℝ (A i) x) (i j : Fin 4) :
    matrixRead (curvatureRow (fun k => A k x) (fun l k => fderiv ℝ (A k) x (axis l)) i j) =
      nativeMatrixCurvature (fun k y => matrixRead (A k y))
        (fun l k => derivativeRow (fun y => matrixRead (A k y)) l) i j x := by
  obtain ⟨_, hSub, hAdd, hBracket, _⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  simp only [curvatureRow, nativeMatrixCurvature, hSub, hAdd, hBracket,
    color_derivative_read _ _ (hA _)]

theorem the_actual_annular_pullback_keeps_its_same_ordered_color_curvature :
    ExpectedActualAnnularPullbackKeepsItsSameOrderedColorCurvature := by
  intro U A Hv J M hU hA hRead x hx i j
  have hDiff (k : Fin 4) := ((hA k).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  apply the_original_adjoint_rows_read_the_same_unitary_matrix.1
  exact (color_curvature_read hDiff i j).trans (hRead x hx i j).symm

private def affineHomeomorphism (c : E4) (s : ℝ) (hs : s ≠ 0) : E4 ≃ₜ E4 :=
  (Homeomorph.smulOfNeZero s hs).trans (Homeomorph.addLeft c)

theorem the_actual_annular_affine_patch_keeps_its_exact_restricted_energy :
    ExpectedActualAnnularAffinePatchKeepsItsExactRestrictedEnergy := by
  intro E Q c s ψ hs hQ hE
  have hMeas : MeasurableSet (ψ '' Q) :=
    (affineHomeomorphism c s hs.ne').measurableEmbedding.measurableSet_image.mpr hQ
  let f := (ψ '' Q).indicator E
  have hf : Integrable f (volume : Measure E4) := (integrable_indicator_iff hMeas).2 hE
  obtain ⟨hIntegral, hMass⟩ := the_actual_affine_quartic_mass_uses_its_own_image f c s hs hf
  have hAgree : EqOn (fun x => s ^ 4 * f (ψ x)) (fun x => s ^ 4 * E (ψ x)) Q := by
    intro x hx
    simp only [f, Set.indicator_of_mem (mem_image_of_mem ψ hx)]
  refine ⟨hIntegral.integrableOn.congr_fun hAgree hQ, ?_⟩
  exact (setIntegral_congr_fun hQ hAgree.symm).trans ((hMass Q hQ).trans
    (setIntegral_congr_fun hMeas fun x hx => Set.indicator_of_mem hx E))

theorem the_actual_flat_annular_patch_has_its_same_coulomb_coefficients :
    ExpectedActualFlatAnnularPatchHasItsSameCoulombCoefficients := by
  intro η hη
  refine ⟨fun _ _ => contDiff_const, fun _ _ => Matrix.PosDef.one, ?_, ?_, ?_, ?_⟩
  · refine ⟨contDiff_const, fun _ _ => contDiff_const, fun _ _ => ?_, fun _ => rfl⟩
    change (0 : ℝ) < 1 ∧ 1 = Real.sqrt (1 : Matrix (Fin 4) (Fin 4) ℝ).det ∧
      (1 : Matrix (Fin 4) (Fin 4) ℝ) = (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹
    simp
  · intro x hx i j
    change |((1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ - 1) i j| ≤ 1 / 128
    norm_num
  · intro x hx i j
    change |((1 : Matrix (Fin 4) (Fin 4) ℝ) - 1) i j| ≤ η
    simpa using hη
  · intro x hx i j k
    change |fderiv ℝ (fun _ : E4 => (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) x (axis k)| ≤ η
    simpa using hη

private theorem nonneg_twosquare (F : Fin 4 → Fin 4 → V) : 0 ≤ coordinateTwoSquare F := by
  unfold coordinateTwoSquare
  positivity

private theorem flat_twosquare (F : Fin 4 → Fin 4 → V) :
    metricTwoSquare 1 F = coordinateTwoSquare F := by
  have h := (the_actual_inverse_gram_perturbs_its_original_form_fiber_norms
    1 0 le_rfl (by simp)).2 F
  simpa only [mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] using h

theorem the_actual_flat_annular_patch_has_its_same_weak_energy :
    ExpectedActualFlatAnnularPatchHasItsSameWeakEnergy := by
  intro F Hv energy hF hInt
  have hDensity : weightedBallVolume (fun _ => 1) 1 = μ := by
    unfold weightedBallVolume
    simp [OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ]
  unfold actualWeakBallCurvatureEnergy
  rw [hDensity, ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun x =>
    nonneg_twosquare (fun i j => Hv i j x))]
  apply lintegral_congr_ae
  have hall : ∀ᵐ x ∂μ, ∀ i j, F i j x = Hv i j x :=
    eventually_all.2 (fun i => eventually_all.2 (hF i))
  filter_upwards [hall] with x hx
  have he : (fun i j => F i j x) = fun i j => Hv i j x := funext fun i => funext (hx i)
  rw [inv_one, he, flat_twosquare, Real.sq_sqrt (nonneg_twosquare (fun i j => Hv i j x))]



open OriginalBubbleExteriorSuppliesItsActualInfinityAnnuli
  (the_actual_bubble_exterior_supplies_its_same_infinity_annuli)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph
  (the_same_actual_affine_connection_enters_its_trace_graph_and_curvature)
open OriginalSmallEnergyH1ConnectionHasItsActualCoulombGauge
  (the_same_small_energy_h1_connection_has_its_actual_coulomb_gauge)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)

open scoped Matrix.Norms.L2Operator in
private def operatorColorRead : V →L[ℝ] Matrix2 :=
  colorRead.toContinuousLinearMap

open scoped Matrix.Norms.L2Operator in
private theorem operator_color_derivative_read (A : E4 → V) (x : E4)
    (hA : DifferentiableAt ℝ A x) (j : Fin 4) :
    derivativeRow (fun y => matrixRead (A y)) j x = matrixRead (fderiv ℝ A x (axis j)) := by
  have h := (operatorColorRead.hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  exact congrArg (fun T : E4 →L[ℝ] Matrix2 => T (axis j)) h

open scoped Matrix.Norms.L2Operator in
private theorem operator_color_curvature_read {A : Fin 4 → E4 → V} {x : E4}
    (hA : ∀ i, DifferentiableAt ℝ (A i) x) (i j : Fin 4) :
    matrixRead (curvatureRow (fun k => A k x) (fun l k => fderiv ℝ (A k) x (axis l)) i j) =
      nativeMatrixCurvature (fun k y => matrixRead (A k y))
        (fun l k => derivativeRow (fun y => matrixRead (A k y)) l) i j x := by
  obtain ⟨_, hSub, hAdd, hBracket, _⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  simp only [curvatureRow, nativeMatrixCurvature, hSub, hAdd, hBracket,
    operator_color_derivative_read _ _ (hA _)]

open scoped Matrix.Norms.L2Operator in
private theorem smooth_color_of_smooth_read {U : Set E4} {A : E4 → V}
    (hA : ContDiffOn ℝ ∞ (fun x => matrixRead (A x)) U) : ContDiffOn ℝ ∞ A U := by
  have hInjective : Function.Injective colorRead :=
    the_original_adjoint_rows_read_the_same_unitary_matrix.1
  let L := colorRead.leftInverse.toContinuousLinearMap
  have hInv : ∀ x, L (matrixRead (A x)) = A x := fun x =>
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hInjective) (A x)
  exact (L.contDiff.comp_contDiffOn hA).congr (fun x _ => (hInv x).symm)

private theorem coordinate_two_square_scale (s : ℝ) (F : Fin 4 → Fin 4 → V) :
    coordinateTwoSquare (fun i j => s ^ 2 • F i j) = s ^ 4 * coordinateTwoSquare F := by
  have hTerm (i j : Fin 4) : ‖s ^ 2 • F i j‖ ^ 2 = s ^ 4 * ‖F i j‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
    ring
  simp only [coordinateTwoSquare, hTerm, ← Finset.mul_sum]
  ring

private theorem rotation_identity :
    rotationEntry (LinearIsometryEquiv.refl ℝ E4) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  simp [rotationEntry, S4StereographicMetric.basis, EuclideanSpace.inner_single_left,
    Matrix.one_apply, PiLp.single_apply]

private theorem actual_adjoint_identity (v : V) : actualAd (1 : SU2) v = v := by
  have h := the_original_adjoint_rows_read_the_same_unitary_matrix
  apply h.1
  simpa using h.2.2.2.2 (1 : SU2) v

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem identity_connection_rows {X : Submodule ℝ (Jet 2)} (A : Fin 4 → X) (i : Fin 4) :
    (fun x : E4 => (A i).val.1 x) =ᵐ[μ] fun x =>
      ∑ j : Fin 4, rotationEntry (LinearIsometryEquiv.refl ℝ E4) j i •
        actualAd (1 : SU2)⁻¹ ((A j).val.1 ((LinearIsometryEquiv.refl ℝ E4) x)) := by
  filter_upwards [] with x
  simp [rotation_identity, Matrix.one_apply, actual_adjoint_identity]

open scoped Matrix.Norms.L2Operator in
theorem the_actual_small_infinity_annuli_supply_their_same_patch_coulomb_gauges :
    ExpectedActualSmallInfinityAnnuliSupplyTheirSamePatchCoulombGauges := by
  obtain ⟨X, tr, η, δg, hGraph, hClosed, hComplete, hη, hδg, hCoefficients⟩ :=
    the_same_small_energy_h1_connection_has_its_actual_coulomb_gauge.{0}
  let gFlat : MetricField := fun _ => 1
  let dFlat : E4 → ℝ := fun _ => 1
  obtain ⟨hSmoothFlat, hPosFlat, hCoeffFlat, hInvFlat, hNearFlat, hDerivFlat⟩ :=
    the_actual_flat_annular_patch_has_its_same_coulomb_coefficients η hη.le
  obtain ⟨ε, C, hε, hC, hGauges⟩ :=
    hCoefficients gFlat gFlat dFlat (normalFromGram gFlat) hSmoothFlat hPosFlat hCoeffFlat
      hInvFlat hNearFlat hDerivFlat
  refine ⟨X, tr, δg, ε, C, hGraph, hClosed, hComplete, hδg, hε, hC, ?_⟩
  intro ρ a a' b' b Av Fv ext band outer A F B Gv Br Gr g d hρ ha haa hab hbb hAv hFv hEnergy
  have hExt : IsOpen ext := isOpen_lt continuous_const continuous_norm
  have hMatSmooth (i : Fin 4) : ContDiffOn ℝ ∞ (operatorColorRead ∘ Av i) ext :=
    operatorColorRead.contDiff.comp_contDiffOn (hAv i)
  have hFvOp (x : E4) (hx : x ∈ ext) :
      (∀ i j, matrixRead (Fv i j x) =
        nativeMatrixCurvature (fun i y => operatorColorRead (Av i y))
          (fun l k => derivativeRow (operatorColorRead ∘ Av k) l) i j x ∧ Fv i j x = -Fv j i x) ∧
        ∀ p : Fin 6, Fv (pairFirst p) (pairSecond p) x +
          Fv (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) x = 0 := by
    have hDiff (i : Fin 4) := ((hAv i).contDiffAt (hExt.mem_nhds hx)).differentiableAt (by simp)
    refine ⟨fun i j => ⟨?_, (hFv x hx).1 i j |>.2⟩, (hFv x hx).2⟩
    exact ((hFv x hx).1 i j |>.1).trans ((color_curvature_read hDiff i j).symm.trans
      (operator_color_curvature_read hDiff i j))
  have habOuter : a < b := haa.trans (hab.trans_lt hbb)
  obtain ⟨_, hAnnuli, hSmall⟩ := the_actual_bubble_exterior_supplies_its_same_infinity_annuli
    ρ a b (fun i x => operatorColorRead (Av i x)) Fv hρ ha habOuter hMatSmooth hFvOp hEnergy
  obtain ⟨δ, hδ, hδb, hSmallPatch⟩ := hSmall (ε ^ 2) (pow_pos hε 2)
  obtain ⟨s, centers, hs, hs₁, _, hCenters, hCover, hBuffer⟩ :=
    the_actual_infinity_band_has_its_same_buffered_affine_cover a a' b' b ha haa hab hbb
  refine ⟨s, δ, centers, hs, hs₁, hδ, hδb, hCenters, hCover, hBuffer, ?_⟩
  intro r hr hrδ c hc ψ J H energy
  have hb : 0 < b := ha.trans habOuter
  have hrb : r * b < ρ⁻¹ := (mul_lt_mul_of_pos_right hrδ hb).trans_le hδb
  obtain ⟨hOuter, _, hMatrixBr, hMatrixCurv, hMass⟩ := hAnnuli r hr hrb
  let Cᵣ := fun i (x : E4) => r •
    (∑ j : Fin 4, jacobian (r • x) j i • operatorColorRead (Av j (transition (r • x))))
  have hSameRead (i : Fin 4) (x : E4) : matrixRead (Br r i x) = Cᵣ i x := by
    change matrixRead (r • (∑ j : Fin 4, jacobian (r • x) j i • Av j (transition (r • x)))) =
      r • ∑ j : Fin 4, jacobian (r • x) j i • matrixRead (Av j (transition (r • x)))
    have h := the_actual_infinity_color_pullback_reads_its_same_matrix_connection Av r 0 1 i x
    simpa only [one_smul, zero_add, mul_one] using h
  have hBrSmooth (i : Fin 4) : ContDiffOn ℝ ∞ (Br r i) outer :=
    smooth_color_of_smooth_read ((hMatrixBr i).congr (fun x _ => hSameRead i x))
  have hCurvBr (x : E4) (hx : x ∈ outer) (i j : Fin 4) :
      curvatureRow (fun k => Br r k x) (fun l k => J l k x) i j = Gr r i j x := by
    have hDiff (k : Fin 4) :=
      ((hBrSmooth k).contDiffAt (hOuter.mem_nhds hx)).differentiableAt (by simp)
    apply the_original_adjoint_rows_read_the_same_unitary_matrix.1
    have hEq : (fun k x => matrixRead (Br r k x)) = Cᵣ := funext fun k => funext (hSameRead k)
    rw [operator_color_curvature_read hDiff i j, hEq]
    exact ((hMatrixCurv x hx).1 i j).1.symm
  let K := ψ '' ClosedBall
  let O := ψ '' Ball
  have hK : IsCompact K := (isCompact_closedBall (0 : E4) 1).image
    (affineHomeomorphism c s hs.ne').continuous
  have hO : IsOpen O :=
    (affineHomeomorphism c s hs.ne').isOpenMap _ Metric.isOpen_ball
  have hOK : O ⊆ K := image_mono Metric.ball_subset_closedBall
  have hKOuter : K ⊆ outer := hBuffer c hc
  have hOOuter : O ⊆ outer := hOK.trans hKOuter
  have hWeak := the_actual_smooth_annular_color_fields_supply_their_same_weak_rows
    K O outer (Br r) hK hO hOuter hOK hKOuter hBrSmooth
  obtain ⟨Ain, hAin, hJAin, hCurvAin⟩ := the_same_actual_affine_connection_enters_its_trace_graph_and_curvature
    K O (Br r) J c s X tr hK hO hOK hs Subset.rfl hWeak hGraph
  let Eᵣ := fun x => coordinateTwoSquare (fun i j => Gr r i j x)
  have hE : IntegrableOn Eᵣ O (volume : Measure E4) := (hMass O hO.measurableSet hOOuter).1
  obtain ⟨hIntegrable, hChange⟩ := the_actual_annular_affine_patch_keeps_its_exact_restricted_energy
    Eᵣ Ball c s hs Metric.isOpen_ball.measurableSet hE
  have hEnergyEq (x : E4) : energy x = s ^ 4 * Eᵣ (ψ x) :=
    coordinate_two_square_scale s (fun i j => Gr r i j (ψ x))
  have hEnergyFunction : energy = fun x => s ^ 4 * Eᵣ (ψ x) := funext hEnergyEq
  have hEnergyIntegrable : Integrable energy μ := by
    rw [hEnergyFunction]
    exact hIntegrable
  have hEnergyMass : (∫ x, energy x ∂μ) = ∫ x in O, Eᵣ x := by
    rw [hEnergyFunction]
    exact hChange
  have hBounds := hSmallPatch r hr hrδ O hO.measurableSet hOOuter
  have hNonneg : 0 ≤ ∫ x, energy x ∂μ := hEnergyMass ▸ hBounds.1
  have hSmallEnergy : (∫ x, energy x ∂μ) < ε ^ 2 := hEnergyMass ▸ hBounds.2
  let O₀ : Unit → E4 ≃ₗᵢ[ℝ] E4 := fun _ => LinearIsometryEquiv.refl ℝ E4
  let τ₀ : Unit → SU2 := fun _ => 1
  obtain ⟨Fchart, hFchart, _, hGauge⟩ := hGauges Unit O₀ τ₀
    (fun _ _ _ => rfl)
    (fun _ _ v => by simp [τ₀, actual_adjoint_identity])
    (fun _ _ _ i j => by simp [gFlat, O₀, rotation_identity, Matrix.one_apply])
    Ain (fun _ i => identity_connection_rows Ain i)
  have hChart (x : E4) (hx : x ∈ Ball) : ψ x ∈ outer := hOOuter (mem_image_of_mem ψ hx)
  have hChartCurv : ∀ᵐ x ∂μ, ∀ i j,
      curvatureRow (fun k => (Ain k).val.1 x) (fun l k => (Ain k).val.2 l x) i j = H i j x := by
    filter_upwards [hCurvAin, ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet] with x hx hxB
    intro i j
    rw [hx i j, hCurvBr (ψ x) (hChart x hxB) i j]
  have hChartRead (i j : Fin 4) : (fun x => Fchart i j x) =ᵐ[μ] H i j :=
    (hFchart i j).trans (hChartCurv.mono fun _ hx => hx i j)
  have hEnergyRead : actualWeakBallCurvatureEnergy gFlat dFlat Fchart =
      ENNReal.ofReal (∫ x, energy x ∂μ) :=
    the_actual_flat_annular_patch_has_its_same_weak_energy Fchart H hChartRead hEnergyIntegrable
  have hStrict : actualWeakBallCurvatureEnergy gFlat dFlat Fchart < ENNReal.ofReal (ε ^ 2) := by
    rw [hEnergyRead]
    exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos hε 2)).2 hSmallEnergy
  obtain ⟨v, U, aGauge, a₄, hv, hU, hvU, _, hvRow, hTrace, hDelta, hFour, hFourSmall, hNorm, hCov⟩ :=
    hGauge hStrict
  have hGaugeNorm : ‖(fun i => (aGauge i).val)‖ + ‖a₄‖ ≤ C * Real.sqrt (∫ x, energy x ∂μ) := by
    simpa only [hEnergyRead, ENNReal.toReal_ofReal hNonneg] using hNorm
  have hGaugeCurv : ∀ᵐ x ∂μ, ∀ i j,
      curvatureRow (fun k => (aGauge k).val.1 x) (fun l k => (aGauge k).val.2 l x) i j =
        actualAd (U x) (H i j x) := by
    have hAll : ∀ᵐ x ∂μ, ∀ i j, Fchart i j x = H i j x :=
      eventually_all.2 (fun i => eventually_all.2 (hChartRead i))
    filter_upwards [hCov, hAll] with x hx hRead
    intro i j
    rw [hx i j, hRead i j]
  exact ⟨Ain, aGauge, Fchart, v, U, a₄, hAin, hJAin, hChartRead, hEnergyIntegrable,
    hEnergyRead, hSmallEnergy, hv, hU, hvU, hvRow, hTrace, hDelta, hFour, hFourSmall,
    hGaugeNorm, hGaugeCurv⟩



end KnotHolonomy.ProofExecution20261113.OriginalInfinityAnnularPatchesHaveTheirActualCoulombGauges

