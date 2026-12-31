import KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap
import KnotHolonomy.ProofExecution20261113.OriginalWeakNativeSphereHasItsActualMixedChernSimonsDegree
import KnotHolonomy.ProofExecution20261113.B2827OriginalNativeRoundQuaternionNormalization

section B2827PriorTypedC
noncomputable section
open Set Filter MeasureTheory Matrix Manifold DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration (E4 sphereSurfaceMeasure)
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalPhysicalSpherePullbackHasItsActualNonabelianCurvature (actualNativePulledOneForm)
open OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges (actualRoundCurvatureMass)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree (atPhysical gaugeRead)
open OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree (HasOriginalNativeGaugeRows)
open OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod (ambientConnNativeRead)
open B2812ActualWeakMixedSphereAlgebra (Mat weakMixedTangentConnection weakMixedTangentCurvature weakMixedCSDensity)
open B2812NativeWeakCSAnalysis (nativeConnectionEnvelope nativeCurvatureEnvelope)
open scoped ContDiff Manifold ENNReal NNReal BigOperators Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedRoundSphereSmallCurvatureHasItsTrueGlobalGaugeAndSignedChernSimons

def ExpectedWholeB2827 : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (c : E4) (r : ℝ) (O : Set E4) (A : Fin 4 → E4 → V)
      (J : Fin 4 → Fin 4 → E4 → V),
      0 < r → IsOpen O → (∀ p : S3, c + r • (p : E4) ∈ O) →
      (∀ i, ContDiffOn ℝ ∞ (A i) O) →
      (∀ p : S3, ∀ i j : Fin 4, J i j (c + r • (p : E4)) =
        fderiv ℝ (A j) (c + r • (p : E4)) (S4StereographicMetric.basis i)) →
      let B := actualNativePulledOneForm c r A
      let E := actualRoundCurvatureMass B
      E ≤ ENNReal.ofReal (ε ^ 2) →
      ∃ (g : E4 → Mat) (D : Fin 3 → S3 → E4)
        (Q : Fin 3 → Fin 3 → S3 → E4) (f : C(S3,S3)) (k : ℤ),
        ContinuousOn g ((atPhysical c r) '' (Metric.sphere (0 : E4) 1)) ∧
        (∀ p : S3, g (atPhysical c r (p : E4)) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        (∀ i, MemLp (D i) 4 sphereSurfaceMeasure) ∧
        (∀ i j, MemLp (Q i j) 2 sphereSurfaceMeasure) ∧
        HasOriginalNativeGaugeRows (fun p => gaugeRead c r g p) D ∧
        (∀ j, HasOriginalNativeGaugeRows (D j) (fun i => Q i j)) ∧
        (∀ p : S3, (f p : E4) = gaugeRead c r g p) ∧
        integralSingularHomologyMap 3 f = k •
          (LinearMap.id : integralSingularHomology 3 S3 →ₗ[ℤ] integralSingularHomology 3 S3) ∧
        let M : Fin 4 → E4 → Mat := fun a x => matrixRead (A a x)
        let P := weakMixedTangentConnection c r M g D
        let F := weakMixedTangentCurvature c r M g
        let U := nativeConnectionEnvelope P
        let W := nativeCurvatureEnvelope F
        (∀ i, MemLp (P i) 4 sphereSurfaceMeasure) ∧
        (∀ i j, MemLp (F i j) 2 sphereSurfaceMeasure) ∧
        Integrable (weakMixedCSDensity P F) sphereSurfaceMeasure ∧
        Real.sqrt (∫ p, U p ^ 2 ∂sphereSurfaceMeasure) ≤ C * Real.sqrt E.toReal ∧
        (∫ p, U p ^ 3 ∂sphereSurfaceMeasure) ≤ C * (Real.sqrt E.toReal) ^ 3 ∧
        Real.sqrt (∫ p, W p ^ 2 ∂sphereSurfaceMeasure) ≤ C * Real.sqrt E.toReal ∧
        (∫ p, weakMixedCSDensity P F p ∂sphereSurfaceMeasure) -
          ambientConnNativeRead c r M = -(k : ℝ) ∧
        |ambientConnNativeRead c r M - (k : ℝ)| ≤ C * E.toReal

#check (ExpectedWholeB2827 : Prop)

end KnotHolonomy.ProofExecution20261113.OriginalFixedRoundSphereSmallCurvatureHasItsTrueGlobalGaugeAndSignedChernSimons


noncomputable section
open Set Filter MeasureTheory Matrix Manifold
open scoped BigOperators ContDiff Manifold InnerProductSpace ENNReal NNReal _root_.Topology Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Geometry KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity (IntrinsicOneFormCoefficients)
open KnotHolonomy.ProofExecution20261113.OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges
  (E₃ capBasis capBall capVolume CapL2 ActualCapWeakRow)
open KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry
open KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.B2827OriginalCapCompactContinuousRepresentatives

open private nativeScalarCube trueSpatialD trueSpatialD_smooth actualCenteredCube_is_closed
  actualTranslatedCube_pullback_is_bounded_by_same_ball_measure actualCenteredCube_inner_ball_has_fixed_cutoff
  actualPhysicalTranslation_keeps_ordered_derivative actualWeakRow_restricts_to_actual_open_subset
  actualTranslateOriginalBall_volume_eq actualIntegralWeakRow_commutes_with_fixed_real_CLM
  actualWeakSpatialRow_ae_congr_same_chart
  from KnotHolonomy.ProofExecution20261113.B2818NativeAlignedOverlapAnalyticCore
open private exists_lp_pullback ae_pullback from
  KnotHolonomy.ProofExecution20261113.SpatialWeakGradientsPullBackThroughTheirActualSmoothChart
open private entryReCLM entryImCLM from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
open private actualNativeSU2_local_reads_glue_on_their_true_open_patches from
  KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap

/-- A new physical cap admitter, not a second proof of the band oscillation
estimate: apply B2818's actual arbitrary-ball regularization and centered
cube read to a ball chosen inside the original cap. -/
private theorem actualLocalCapScalar_has_continuous_read
    (a : E₃) (ha : a ∈ capBall) :
    ∃ t : ℝ, 0 < t ∧ Metric.ball a t ⊆ capBall ∧
      ∀ (f : Lp ℝ 2 capVolume)
        (D : Fin 3 → Lp ℝ 2 capVolume)
        (Q : Fin 3 → Fin 3 → Lp ℝ 2 capVolume),
        (∀ i, OriginalWeakSpatialRowOn capBall (⇑f) (⇑(D i)) i) →
        (∀ i j, OriginalWeakSpatialRowOn capBall (⇑(D j)) (⇑(Q i j)) i) →
        ∃ g : E₃ → ℝ, Measurable g ∧ ContinuousOn g (Metric.ball a t) ∧
          (g =ᵐ[originalLebesgue.restrict (Metric.ball a t)] ⇑f) := by
  let O := capBall
  let μ := capVolume
  have hO : IsOpen O := Metric.isOpen_ball
  obtain ⟨R,hR,hROS⟩ := Metric.isOpen_iff.mp hO a ha
  let r := R/2
  have hr : 0 < r := by positivity
  let s := r/4
  have hs : 0 < s := by positivity
  have hsr : 3*s < r := by dsimp [s]; linarith
  let S := Metric.ball a (3*r/2)
  let Y := Metric.ball a r
  let Z := nativeScalarCube s
  let T := Metric.ball (0:E₃) (s/2)
  let W := Metric.ball a (s/2)
  let μS := originalLebesgue.restrict S
  let μY := originalLebesgue.restrict Y
  let μZ := originalLebesgue.restrict Z
  let μT := originalLebesgue.restrict T
  let μW := originalLebesgue.restrict W
  have hSO : S ⊆ O := (Metric.ball_subset_ball (by dsimp [r]; linarith)).trans hROS
  have hYS : Y ⊆ S := Metric.ball_subset_ball (by linarith)
  have hWO : W ⊆ O := (Metric.ball_subset_ball (by dsimp [W,s,r]; linarith)).trans hROS
  have hZO := (actualCenteredCube_is_closed s).measurableSet
  have hT : IsOpen T := Metric.isOpen_ball
  have hW : IsOpen W := Metric.isOpen_ball
  have hTZ : T ⊆ Z := by
    intro x hx j
    change dist x 0 < s/2 at hx
    have hh : ‖x‖ < s/2 := by simpa only [dist_zero_right] using hx
    have hc := (PiLp.norm_apply_le x j).trans_lt hh
    have hd : |x j| ≤ s := (show |x j| < s/2 by simpa only [Real.norm_eq_abs] using hc).le.trans (by linarith)
    exact abs_le.1 hd
  let : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  let toS : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μS :=
    Lp.LpToLpOfMeasureLeSMul (c:=(1:ℝ≥0∞)) (by norm_num)
      (by simpa only [one_smul] using (Measure.restrict_mono_set originalLebesgue hSO))
  let toY : Lp ℝ 2 μS →L[ℝ] Lp ℝ 2 μY :=
    Lp.LpToLpOfMeasureLeSMul (c:=(1:ℝ≥0∞)) (by norm_num)
      (by simpa only [one_smul] using (Measure.restrict_mono_set originalLebesgue hYS))
  have hiS (v : Lp ℝ 2 μ) : (⇑(toS v)) =ᵐ[μS] ⇑v :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (by norm_num) _ v
  have hiY (v : Lp ℝ 2 μS) : (⇑(toY v)) =ᵐ[μY] ⇑v :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (by norm_num) _ v
  have hTMeas : Measurable (fun z : E₃ => a+z) := (continuous_const.add continuous_id).measurable
  have hVT := actualTranslatedCube_pullback_is_bounded_by_same_ball_measure a r s hsr
  obtain ⟨pull,hPull⟩ := exists_lp_pullback hTMeas.aemeasurable (c:=(1:ℝ≥0∞)) (by norm_num) hVT
  obtain ⟨χ,hχ,hχc,hχZ,hχT,hTpos⟩ := actualCenteredCube_inner_ball_has_fixed_cutoff s hs
  obtain ⟨K,hK,hCube⟩ := actualCubeWeakRegularization_gives_continuous_coefficient_and_oscillation
    s hs T χ hχ hχc hχZ hχT hT.measurableSet hTpos
  refine ⟨s/2,by positivity,hWO,?_⟩
  intro f D Q hD hQ
  have hS : IsOpen S := Metric.isOpen_ball
  have hD' k : OriginalWeakSpatialRowOn S (⇑(toS f)) (⇑(toS (D k))) k :=
    actualWeakSpatialRow_ae_congr_same_chart (hiS f).symm (hiS (D k)).symm
      (actualWeakRow_restricts_to_actual_open_subset hO hS hSO (hD k))
  have hQ' i j : OriginalWeakSpatialRowOn S (⇑(toS (D j))) (⇑(toS (Q i j))) i :=
    actualWeakSpatialRow_ae_congr_same_chart (hiS (D j)).symm (hiS (Q i j)).symm
      (actualWeakRow_restricts_to_actual_open_subset hO hS hSO (hQ i j))
  obtain ⟨f₀,D₀,Q₀,F,ff,dd,qq,hf₀,hD₀,hQ₀,hF,hFrep,hDrep,hQrep,hfLim,hDLim,hQLim⟩ :=
    actualWeakSecondRows_have_their_common_interior_mollification a r hr
      (toS f) (fun k => toS (D k)) (fun i j => toS (Q i j)) hD' hQ'
  let G (n : ℕ) (z : E₃) := F n (a+z)
  have hG n : ContDiff ℝ ∞ (G n) := (hF n).comp (contDiff_const.add contDiff_id)
  have hRes (w : Lp ℝ 2 μY) {u : E₃ → ℝ} (h : (⇑w) =ᵐ[μY] u) :
      (⇑(pull w)) =ᵐ[μZ] fun z => u (a+z) :=
    (hPull w).trans (ae_pullback hTMeas.aemeasurable hVT h)
  have gF (n : ℕ) : (⇑(pull (ff n))) =ᵐ[μZ] G n := hRes _ (hFrep n)
  have gD (i : Fin 3) (n : ℕ) : (⇑(pull (dd i n))) =ᵐ[μZ] trueSpatialD i (G n) :=
    (hRes _ (hDrep i n)).trans (Eventually.of_forall fun z =>
      (actualPhysicalTranslation_keeps_ordered_derivative (hF n) a z i).symm)
  have gQ (i : Fin 3) (n : ℕ) : (⇑(pull (qq i i n))) =ᵐ[μZ] trueSpatialD i (trueSpatialD i (G n)) := by
    refine (hRes _ (hQrep i i n)).trans (Eventually.of_forall fun z => ?_)
    have hC : trueSpatialD i (G n) = fun w => trueSpatialD i (F n) (a+w) :=
      funext fun w => actualPhysicalTranslation_keeps_ordered_derivative (hF n) a w i
    rw [hC,actualPhysicalTranslation_keeps_ordered_derivative (trueSpatialD_smooth (hF n) i)]
  obtain ⟨g,hm,hc,hGae,hOsc⟩ := hCube G hG (fun n => pull (ff n))
    (fun i n => pull (dd i n)) (fun i n => pull (qq i i n))
    (pull f₀) (fun i => pull (D₀ i)) (fun i => pull (Q₀ i i)) gF gD gQ
    (pull.continuous.continuousAt.tendsto.comp hfLim)
    (fun i => pull.continuous.continuousAt.tendsto.comp (hDLim i))
    (fun i => pull.continuous.continuousAt.tendsto.comp (hQLim i i))
  have hYle : μY ≤ μS := Measure.restrict_mono_set originalLebesgue hYS
  have fOrig : (⇑(pull f₀)) =ᵐ[μZ] fun z => f (a+z) :=
    hRes f₀ (hf₀.trans (ae_mono hYle (hiS f)))
  have hGphys : ∀ᵐ x ∂μT, g x = f (a+x) := by
    have a₁ : μZ.restrict T = μT := Measure.restrict_restrict_of_subset hTZ
    have a₂ := hGae.trans (ae_restrict_of_ae (s:=T) fOrig)
    rwa [a₁] at a₂
  let gp (x : E₃) := g (x-a)
  have hBack : MapsTo (fun x : E₃ => x-a) W T := by
    intro x hx
    change dist (x-a) 0 < s/2
    rw [dist_zero_right]
    simpa only [dist_eq_norm] using (show dist x a < s/2 from hx)
  refine ⟨gp,hm.comp (continuous_id.sub continuous_const).measurable,
    hc.comp (continuous_id.sub continuous_const).continuousOn hBack,?_⟩
  · have hv : Measure.map (fun x : E₃ => x-a) μW = μT := by
      have ht := actualTranslateOriginalBall_volume_eq (-a) a (s/2)
      change Measure.map (fun x : E₃ => x-a) (originalLebesgue.restrict (Metric.ball a (s/2))) =
        originalLebesgue.restrict (Metric.ball (0:E₃) (s/2))
      simpa only [sub_eq_add_neg,add_comm (-a),add_neg_cancel] using ht
    have hMa : AEMeasurable (fun x : E₃ => x-a) μW :=
      (continuous_id.sub continuous_const).measurable.aemeasurable
    have htP : ∀ᵐ y ∂Measure.map (fun x : E₃ => x-a) μW, g y = f (a+y) := by
      rw [hv]
      exact hGphys
    have ho := ae_of_ae_map hMa htP
    filter_upwards [ho] with x hx
    change g (x-a) = f x
    simpa only [add_comm a,sub_add_cancel] using hx

private theorem actualLocalCapMatrix_has_continuous_read
    (a : E₃) (ha : a ∈ capBall) :
    ∃ t : ℝ, 0 < t ∧ Metric.ball a t ⊆ capBall ∧
      ∀ (f : Lp Matrix2 2 capVolume)
        (D : Fin 3 → Lp Matrix2 2 capVolume)
        (Q : Fin 3 → Fin 3 → Lp Matrix2 2 capVolume),
        (∀ i, OriginalWeakSpatialRowOn capBall (⇑f) (⇑(D i)) i) →
        (∀ i j, OriginalWeakSpatialRowOn capBall (⇑(D j)) (⇑(Q i j)) i) →
        ∃ g : E₃ → Matrix2, Measurable g ∧ ContinuousOn g (Metric.ball a t) ∧
          (g =ᵐ[originalLebesgue.restrict (Metric.ball a t)] ⇑f) := by
  obtain ⟨t,ht,hSub,hScal⟩ := actualLocalCapScalar_has_continuous_read a ha
  let W := Metric.ball a t
  let μ := capVolume
  let ν := originalLebesgue.restrict W
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (Metric.ball_subset_closedBall (x:=(0:E₃)) (ε:=(1/2:ℝ)))).trans_lt
      (isCompact_closedBall (0:E₃) (1/2:ℝ)).measure_lt_top⟩
  let : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  refine ⟨t,ht,hSub,?_⟩
  intro f D Q hD hQ
  have read (L : Matrix2 →L[ℝ] ℝ) : ∃ g : E₃ → ℝ, Measurable g ∧
      ContinuousOn g W ∧ g =ᵐ[ν] L ∘ ⇑f := by
    let p (v : Lp Matrix2 2 μ) : Lp ℝ 2 μ := (L.comp_memLp' (Lp.memLp v)).toLp (L ∘ ⇑v)
    have pRep (v : Lp Matrix2 2 μ) : (⇑(p v)) =ᵐ[μ] L ∘ ⇑v := MemLp.coeFn_toLp _
    have Dp i : OriginalWeakSpatialRowOn capBall (⇑(p f)) (⇑(p (D i))) i :=
      actualWeakSpatialRow_ae_congr_same_chart (pRep f).symm (pRep (D i)).symm
        ((actualIntegralWeakRow_commutes_with_fixed_real_CLM L
          ⟨(Lp.memLp f).mono_exponent (by norm_num),(Lp.memLp (D i)).mono_exponent (by norm_num),hD i⟩).2.2)
    have Qp i j : OriginalWeakSpatialRowOn capBall (⇑(p (D j))) (⇑(p (Q i j))) i :=
      actualWeakSpatialRow_ae_congr_same_chart (pRep (D j)).symm (pRep (Q i j)).symm
        ((actualIntegralWeakRow_commutes_with_fixed_real_CLM L
          ⟨(Lp.memLp (D j)).mono_exponent (by norm_num),(Lp.memLp (Q i j)).mono_exponent (by norm_num),hQ i j⟩).2.2)

    obtain ⟨g,hm,hc,he⟩ := hScal (p f) (fun i => p (D i)) (fun i j => p (Q i j)) Dp Qp
    exact ⟨g,hm,hc,he.trans (ae_mono (Measure.restrict_mono_set originalLebesgue hSub) (pRep f))⟩
  choose R hRm hRc hRae using fun i j : Fin 2 => read (entryReCLM i j)
  choose I hIm hIc hIae using fun i j : Fin 2 => read (entryImCLM i j)
  let g (x : E₃) (i j : Fin 2) : ℂ := (R i j x : ℂ)+ Complex.I * (I i j x : ℂ)
  have rg (x : E₃) (i j : Fin 2) : (g x i j).re = R i j x := by simp [g,Complex.mul_re]
  have ig (x : E₃) (i j : Fin 2) : (g x i j).im = I i j x := by simp [g,Complex.mul_im]
  have hgm : Measurable g := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (Complex.continuous_ofReal.measurable.comp (hRm i j)).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hIm i j)))
  have hgc : ContinuousOn g W := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (Complex.continuous_ofReal.comp_continuousOn (hRc i j)).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hIc i j)))
  refine ⟨g,hgm,hgc,?_⟩
  · filter_upwards [ae_all_iff.2 (fun i : Fin 2 => ae_all_iff.2 (hRae i)),
      ae_all_iff.2 (fun i : Fin 2 => ae_all_iff.2 (hIae i))] with x hr hi
    apply Matrix.ext
    intro i j
    apply Complex.ext
    · rw [rg]
      exact hr i j
    · rw [ig]
      exact hi i j

/-- The chosen B2818 individual cap gauge itself, not the relative gauge, has
a continuous SU2 representative near its genuine retained compact support.
The a.e. original gauge and its signed derivatives are unchanged. -/
theorem the_original_cap_gauge_has_its_continuous_su2_read_on_its_compact_support
    {C : ℝ} {p : S3} {B : IntrinsicOneFormCoefficients}
    (N : B2818OriginalCapRead C p B) (K : Set E₃) (hK : IsCompact K) (hKC : K ⊆ capBall) :
    ∃ (W : Set E₃) (U : E₃ → SU2), IsOpen W ∧ K ⊆ W ∧ W ⊆ capBall ∧
      Measurable U ∧ ContinuousOn U W ∧ U =ᵐ[capVolume] N.U := by
  classical
  let f := N.Uintegrable.toLp (fun x => (N.U x : Matrix2))
  have hf : (⇑f) =ᵐ[capVolume] fun x => (N.U x : Matrix2) := N.Uintegrable.coeFn_toLp
  have hD i : OriginalWeakSpatialRowOn capBall (⇑f) (⇑(N.GU i)) i :=
    actualWeakSpatialRow_ae_congr_same_chart hf.symm Filter.EventuallyEq.rfl (N.actualFirst i)
  have hQ i j : OriginalWeakSpatialRowOn capBall (⇑(N.GU j)) (⇑(N.HU i j)) i := N.actualSecond i j
  have hM : Measurable (fun x => (N.U x : Matrix2)) := continuous_subtype_val.measurable.comp N.Umeasurable
  choose t ht hT hLoc using fun a : K => actualLocalCapMatrix_has_continuous_read a (hKC a.property)
  let U (a : K) := Metric.ball (a:E₃) (t a)
  have hU (a : K) : IsOpen (U a) := Metric.isOpen_ball
  have hCov : K ⊆ ⋃ a : K, U a := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x,hx⟩,Metric.mem_ball_self (ht ⟨x,hx⟩)⟩
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover U hU hCov
  let T (j : ↥J) := U j
  have hTb (j : ↥J) : T j ⊆ capBall := hT j
  choose g hgM hgC hgAE using fun j : ↥J => hLoc j f N.GU N.HU hD hQ
  have hgRaw (j : ↥J) :
      g j =ᵐ[originalLebesgue.restrict (T j)] (fun x => (N.U x : Matrix2)) :=
    (hgAE j).trans (ae_mono (Measure.restrict_mono_set originalLebesgue (hTb j)) hf)
  obtain ⟨G,hMeas,hCon,hAE,hEq⟩ :=
    actualNativeSU2_local_reads_glue_on_their_true_open_patches T (fun j => hU j) g hgC N.U hM hgRaw
  refine ⟨⋃ j, T j,G,isOpen_iUnion (fun j => hU j),?_,iUnion_subset hTb,
    hMeas,hCon,ae_restrict_of_ae (s:=capBall) hAE⟩
  intro x hx
  obtain ⟨j,hxj⟩ := Set.mem_iUnion.1 (hJ hx)
  obtain ⟨hj,hxj⟩ := Set.mem_iUnion.1 hxj
  exact Set.mem_iUnion.2 ⟨⟨j,hj⟩,hxj⟩

end KnotHolonomy.ProofExecution20261113.B2827OriginalCapCompactContinuousRepresentatives

noncomputable section
namespace KnotHolonomy.ProofExecution20261113.B2827QuaternionOriginalSignedCancellation

/-- The actual coordinates of the already chosen quaternion embedding
are re-used, not another angle chart or a different imaginary basis. -/
def originalQuaternionProduct (x y : E4) : E4 := _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ x * _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ y)

private theorem originalQuaternionProduct_encode (x y : E4) :
    _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ (originalQuaternionProduct x y) = _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ x * _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ y := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [originalQuaternionProduct,_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ,_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im]
  all_goals ring

private theorem originalQuaternionProduct_norm_square (x y : E4) :
    ‖originalQuaternionProduct x y‖^2 = ‖x‖^2 * ‖y‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,sq_abs, Fin.sum_univ_four]
  simp [originalQuaternionProduct,_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ,_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]
  ring

/-- In particular, right multiplication by a purely imaginary quaternion
is tangent to every original sphere of constant Euclidean quaternion norm. -/
theorem originalQuaternionProduct_inner (x y : E4) :
    ⟪x,originalQuaternionProduct x y⟫_ℝ = y 0 * ‖x‖^2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,star_trivial,
    EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Fin.sum_univ_four]
  simp [originalQuaternionProduct,_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ,_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]
  ring

def originalEncodeQuaternionLinear : E4 →ₗ[ℝ] _root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra.Mat where
  toFun := _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ,Complex.ofReal_add,add_mul]
    all_goals ring
  map_smul' a x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ,Complex.real_smul,Complex.ofReal_mul]
    all_goals ring

def originalReadQuaternionLinear : _root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra.Mat →ₗ[ℝ] E4 where
  toFun := _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ
  map_add' x y := by ext k;fin_cases k <;> simp [_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ]
  map_smul' a x := by ext k;fin_cases k <;> simp [_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ,Complex.real_smul,Complex.mul_re,Complex.mul_im]

def originalEncodeQuaternionCLM : E4 →L[ℝ] _root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra.Mat := originalEncodeQuaternionLinear.toContinuousLinearMap

def originalReadQuaternionCLM : _root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra.Mat →L[ℝ] E4 := originalReadQuaternionLinear.toContinuousLinearMap

@[simp] theorem originalEncodeQuaternionCLM_apply (x : E4) :
    originalEncodeQuaternionCLM x = _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ x := rfl

@[simp] theorem originalReadQuaternionCLM_apply (x : _root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra.Mat) :
    originalReadQuaternionCLM x = _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ x := rfl

@[simp] private theorem originalQuaternionRead_encode (x : E4) : _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ x) = x := by
  ext k;fin_cases k <;> simp [_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ,_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ]


open private unitRadial unitRadial_native_fderiv from
  KnotHolonomy.ProofExecution20261113.OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree

private theorem originalAdjointRead_pureQuaternion (v : _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.V) :
    (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ (_root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead v)) 0 = 0 ∧ _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ (_root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead v)) = _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead v := by
  obtain ⟨L,W,hL,_,_,hW⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  let T : _root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra.Mat := _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead v
  have hR : T ∈ Set.range L := ⟨v,hL v⟩
  rw [hW] at hR
  obtain ⟨hS,hTr⟩ := hR
  have h01 : star (T 0 1) = -T 1 0 := by
    simpa only [Matrix.star_apply, Matrix.neg_apply] using congrFun (congrFun hS 1) 0
  have h00 : star (T 0 0) = -T 0 0 := by
    simpa only [Matrix.star_apply, Matrix.neg_apply] using congrFun (congrFun hS 0) 0
  have h0o : (T 0 0).re = 0 := by
    have h := congrArg Complex.re h00
    simp only [Complex.star_def,Complex.conj_re,Complex.neg_re] at h
    linarith
  have hTr' : T 0 0 + T 1 1 = 0 := by
    simpa only [Matrix.trace,Matrix.diag, Fin.sum_univ_two] using hTr
  have h1 : T 1 1 = -T 0 0 := eq_neg_of_add_eq_zero_right hTr'
  have h0 : T 1 0 = -(star (T 0 1)) := by rw [h01,neg_neg]
  constructor
  · exact h0o
  · change _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ T) = T
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ,_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ,h0,h1,h0o,Complex.star_def,Complex.mul_re,Complex.mul_im]
 
/-- Exact cancellation of the raw A term before the L⁴ estimate: the differential
of the ORIGINAL radial normalization gives the normalized quaternion times
the same original adjoint matrix. -/
theorem originalQuaternionNormalization_cancels_original_signed_A
    (x : E4) (hx : x ≠ 0) (v : _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.V) :
    _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ (fderiv ℝ unitRadial x (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ x * _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead v))) =
      _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ (unitRadial x) * _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead v := by
  obtain ⟨h0,hv⟩ := originalAdjointRead_pureQuaternion v
  let y : E4 := _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ (_root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead v)
  have hp : _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ x * _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead v) = originalQuaternionProduct x y := by
    unfold originalQuaternionProduct
    rw [show _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ y = _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead v from hv]
  have hi : ⟪x,originalQuaternionProduct x y⟫_ℝ = 0 := by
    rw [originalQuaternionProduct_inner, show y 0 = 0 from h0, zero_mul]
  rw [hp,unitRadial_native_fderiv hx,hi,mul_zero,zero_smul,sub_zero,unitRadial]
  simp only [← originalEncodeQuaternionCLM_apply,map_smul]
  simp only [smul_mul_assoc, originalEncodeQuaternionCLM_apply, originalQuaternionProduct_encode]
  rw [show _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ y =
    _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead v from hv]


theorem originalQuaternionNormalization_derivative_norm_bound
    (x v : E4) (hx : (1/2 : ℝ) ≤ ‖x‖) :
    ‖fderiv ℝ unitRadial x v‖ ≤ 4*‖v‖ := by
  have hpos : 0 < ‖x‖ := (by norm_num : (0:ℝ) < 1/2).trans_le hx
  have hn : x ≠ 0 := norm_ne_zero_iff.mp hpos.ne'
  have hInv : ‖x‖⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0:ℝ) < 1/2) hx
    simpa using h
  have hi : |⟪x,v⟫_ℝ| ≤ ‖x‖*‖v‖ := abs_real_inner_le_norm x v
  rw [unitRadial_native_fderiv hn]
  calc
    _ ≤ ‖‖x‖⁻¹ • v‖ + ‖(((‖x‖⁻¹)^3 * ⟪x,v⟫_ℝ):ℝ) • x‖ := norm_sub_le _ _
    _ = ‖x‖⁻¹ * ‖v‖ + (‖x‖⁻¹)^3 * |⟪x,v⟫_ℝ| * ‖x‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
    _ ≤ ‖x‖⁻¹ * ‖v‖ + (‖x‖⁻¹)^3 * (‖x‖*‖v‖) * ‖x‖ := by gcongr
    _ = 2 * ‖x‖⁻¹ * ‖v‖ := by field_simp [hpos.ne']; ring
    _ ≤ 4 * ‖v‖ := by nlinarith [mul_le_mul_of_nonneg_right hInv (norm_nonneg v)]

/-- Once the actual native connection and curvature Lp bounds are supplied,
this exact numerical application preserves B2812's same signed π factor. -/
theorem actualOriginalSignedErrorBoundLinearInMass
    {C₂ C₃ C_F E u m v d : ℝ}
    (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃) (h_F : 0 ≤ C_F) (hE : 0 ≤ E) (hE1 : E ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huE : u ≤ C₂ * Real.sqrt E) (hmE : m ≤ C₃ * (Real.sqrt E)^3)
    (hvE : v ≤ C_F * Real.sqrt E)
    (hd : |d| ≤ (12*(u*v)+16*m)/(8*Real.pi^2)) :
    |d| ≤ ((12*C₂*C_F+16*C₃)/(8*Real.pi^2))*E := by
  have hS : 0 ≤ Real.sqrt E := Real.sqrt_nonneg _
  have hS1 : Real.sqrt E ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hE1
  have hSq : (Real.sqrt E)^2 = E := Real.sq_sqrt hE
  have hCube : (Real.sqrt E)^3 ≤ E := by
    rw [pow_succ,hSq]
    exact mul_le_of_le_one_right hE hS1
  have hProd : u*v ≤ C₂*C_F*E := by
    calc
      _ ≤ (C₂ * Real.sqrt E)*(C_F * Real.sqrt E) :=
        mul_le_mul huE hvE hv (mul_nonneg h₂ hS)
      _ = C₂*C_F*E := by
        calc
          _ = C₂*C_F*(Real.sqrt E)^2 := by ring
          _ = _ := by rw [hSq]
  have hM : m ≤ C₃*E := hmE.trans (mul_le_mul_of_nonneg_left hCube h₃)
  have hDen : 0 < 8 * Real.pi^2 := by positivity
  refine hd.trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hDen.le
  nlinarith only [hProd,hM]


open private evaluateCurvature from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRadialCurvatureSuppliesItsActualTangentTrace
open private su2_inv_eq_star from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

/-- Both curvature rows are the same original center+r p, the same two
ordered r·X slots, and the same _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.V→su(2) map. The bracket is read through
the exact original homomorphism, not replaced by general matrix products. -/
theorem actualOriginalWeakCSCurvature_is_conjugate_of_the_same_B2757_row
    (c : E4) (r : ℝ) (O : Set E4) (hO : IsOpen O)
    (A : Fin 4 → E4 → _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.V) (J : Fin 4 → Fin 4 → E4 → _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.V)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O)
    (p : S3) (hp : _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.atPhysical c r (p:E4) ∈ O)
    (hJ : ∀ i j, J i j (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.atPhysical c r (p:E4)) =
      fderiv ℝ (A j) (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.atPhysical c r (p:E4)) (S4StereographicMetric.basis i))
    (g : E4 → _root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra.Mat) (hU : g (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.atPhysical c r (p:E4)) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (i j : Fin 3) :
    let M : Fin 4 → E4 → _root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra.Mat := fun k x => _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (A k x)
    let U : _root_.KnotHolonomy.Analysis.SU2BoundaryPlane.SU2 := ⟨g (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.atPhysical c r (p:E4)),hU⟩
    _root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra.weakMixedTangentCurvature c r M g i j p =
      _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (_root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd U (_root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.row3 c A J r p i j)) := by
  let x := _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.atPhysical c r (p:E4)
  obtain ⟨L,_,hL,_,_,_⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  obtain ⟨_,hSub,hAdd,hBracket,hAd⟩ := _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix
  let M : Fin 4 → E4 → _root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra.Mat := fun k z => _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (A k z)
  let U : _root_.KnotHolonomy.Analysis.SU2BoundaryPlane.SU2 := ⟨g x,hU⟩
  have Mdef (k : Fin 4) : M k = L ∘ A k := by
    funext z
    exact (hL _).symm
  have dM (a b : Fin 4) : fderiv ℝ (M b) x (_root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod.basis4 a) = _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (J a b x) := by
    have dd := ((hA b x hp).contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
    have h := (L.hasFDerivAt.comp x dd.hasFDerivAt).fderiv
    rw [Mdef b,h,ContinuousLinearMap.comp_apply]
    rw [show _root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod.basis4 a = S4StereographicMetric.basis a from rfl, ←hJ a b,hL]
  have hAmb (a b : Fin 4) : _root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra.nativeAmbientCurvature M a b x = _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (_root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.originalF A J x a b) := by
    simp only [_root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra.nativeAmbientCurvature,_root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod.ambientConnExterior,dM,_root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.originalF,_root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow,hAdd,hSub,hBracket,M]
    abel
  have hRow : _root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra.nativeTangentCurvature c r M i j p = _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (_root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.row3 c A J r p i j) := by
    simp only [_root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra.nativeTangentCurvature,x,hAmb,_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.the_same_native_X_is_its_actual_positive_frame,_root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.row3,evaluateCurvature,
      ←hL,map_sum,map_smul]
    rfl
  change g x * _root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra.nativeTangentCurvature c r M i j p * (g x).conjTranspose =
    _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (_root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd U (_root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.row3 c A J r p i j))
  rw [hRow,hAd,su2_inv_eq_star]
  rfl


/-- Exact original quaternion matrix encoder, now bounded entrywise directly
rather than relying on an operator-norm instance for a matrix alias. -/
theorem actualQuaternionEncode_native_entrywise_norm_le_twice (x : E4) :
    ‖(originalEncodeQuaternionCLM x : Matrix2)‖ ≤ 2*‖x‖ := by
  have h (i : Fin 4) : ‖x i‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f:=fun j : Fin 4 => ‖x j‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hAdd (a b : ℝ) (ha : ‖a‖ ≤ ‖x‖) (hb : ‖b‖ ≤ ‖x‖) :
      ‖(a:ℂ) + (b:ℂ)*Complex.I‖ ≤ 2*‖x‖ := by
    calc
      _ ≤ ‖(a:ℂ)‖ + ‖(b:ℂ)*Complex.I‖ := norm_add_le _ _
      _ = ‖a‖ + ‖b‖ := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
      _ ≤ _ := by linarith
  have hSub (a b : ℝ) (ha : ‖a‖ ≤ ‖x‖) (hb : ‖b‖ ≤ ‖x‖) :
      ‖(a:ℂ) - (b:ℂ)*Complex.I‖ ≤ 2*‖x‖ := by
    calc
      _ ≤ ‖(a:ℂ)‖ + ‖(b:ℂ)*Complex.I‖ := norm_sub_le _ _
      _ = ‖a‖+‖b‖ := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
      _ ≤ _ := by linarith
  let M := originalEncodeQuaternionCLM x
  have h0 : 0 ≤ (2:ℝ)*‖x‖ := by positivity
  change ‖(fun i j => M i j : Fin 2 → Fin 2 → ℂ)‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg h0).2
  intro i
  apply (pi_norm_le_iff_of_nonneg h0).2
  intro j
  fin_cases i <;> fin_cases j
  · change ‖(x 0:ℂ) + (x 1:ℂ)*Complex.I‖ ≤ _
    exact hAdd (x 0) (x 1) (h 0) (h 1)
  · change ‖(x 2:ℂ) + (x 3:ℂ)*Complex.I‖ ≤ _
    exact hAdd (x 2) (x 3) (h 2) (h 3)
  · change ‖-(x 2:ℂ) + (x 3:ℂ)*Complex.I‖ ≤ _
    simpa only [Complex.ofReal_neg] using hAdd (-(x 2)) (x 3)
      (by simpa only [norm_neg] using h 2) (h 3)
  · change ‖(x 0:ℂ) - (x 1:ℂ)*Complex.I‖ ≤ _
    exact hSub (x 0) (x 1) (h 0) (h 1)

end KnotHolonomy.ProofExecution20261113.B2827QuaternionOriginalSignedCancellation

end
end
end
end B2827PriorTypedC

noncomputable section
open Set Filter MeasureTheory Matrix Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SphereIntegration
open OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity (X IntrinsicOneFormCoefficients)
open OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges
  (E₃ capBasis capBall capVolume actualCapChart actualCapDerivative actualCapConnection nativeCapFactor
    nativeCapFactor_pos nativeCapFactor_le_five actualCapChart_smooth
    actualCap_reads_the_same_native_measure_with_its_cubed_factor actualCapChart_is_the_native_overlapping_pole_patch)
open B2818ActualNativeCapOverlapGeometry (actualCapInverse north south originalNorthHeight originalPatchWeight originalBothCapImage)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open scoped ContDiff Manifold ENNReal NNReal InnerProductSpace BigOperators _root_.Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.B2827SameCapActualRoundWeakRows

local notation "σ" => (sphereSurfaceMeasure : Measure S3)
local notation "vol₃" => (volume : Measure E₃)
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance : CompactSpace S3 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E4) 1)

open private capNormalizedFrame capNormalizedOrthonormalBasis capNormalizedOrthonormalBasis_read
  actualCapChart_ambient_eq actualNativeTangent_expansion ambientActualCap_smooth from
  KnotHolonomy.ProofExecution20261113.B2811NativeScaledStereographicSlabGeometry
open private native_X_orthogonal from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
open private actual_frame_OB actual_frame_OB_eq from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate

/-- Correct angular pull coefficient: covector column of (DΦ)⁻¹ on the
literal three ordered round fields, on the original north/south charts. -/
def actualInverseAngularCoefficient (p : S3) (i k : Fin 3) (x : E₃) : ℝ :=
  (nativeCapFactor x)⁻¹ ^ 2 *
    ⟪actualCapDerivative p x (capBasis k), X i (actualCapChart p x : E4)⟫_ℝ

def actualInverseAngularVelocity (p : S3) (i : Fin 3) (x : E₃) : E₃ :=
  ∑ k : Fin 3, actualInverseAngularCoefficient p i k x • capBasis k

theorem actualPhysicalCapDerivative_reads_its_original_inverse_angular_velocity
    (p : S3) (i : Fin 3) (x : E₃) :
    actualCapDerivative p x (actualInverseAngularVelocity p i x) = X i (actualCapChart p x : E4) := by
  let q := actualCapChart p x
  have h := (capNormalizedOrthonormalBasis p x).sum_repr' (X i (q:E4))
  rw [capNormalizedOrthonormalBasis_read, Fin.sum_univ_succ] at h
  have hTang : ⟪(q:E4), X i (q:E4)⟫_ℝ = 0 := native_X_orthogonal q i
  simp only [capNormalizedFrame,Fin.cases_zero,Fin.cases_succ] at h
  have hTang' : ⟪(actualCapChart p x:E4), X i (q:E4)⟫_ℝ = 0 := hTang
  rw [hTang',zero_smul,zero_add] at h
  unfold actualInverseAngularVelocity
  rw [map_sum]
  simp only [map_smul]
  refine (Finset.sum_congr rfl (fun k _ => ?_)).trans h
  simp only [actualInverseAngularCoefficient,real_inner_smul_left,smul_smul,pow_two]
  congr 1
  ring

theorem actualInverseAngularCoefficient_is_smooth (p : S3) (i k : Fin 3) :
    ContDiff ℝ ∞ (actualInverseAngularCoefficient p i k) := by
  have c0 : ContDiff ℝ ∞ (fun x : E₃ => (actualCapChart p x : E4)) :=
    ambientActualCap_smooth p
  have cd : ContDiff ℝ ∞ (fun x : E₃ => actualCapDerivative p x (capBasis k)) :=
    ((c0.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const)
  have cX : ContDiff ℝ ∞ (fun x : E₃ => X i (actualCapChart p x : E4)) := (X i).contDiff.comp c0
  have hDen : ContDiff ℝ ∞ (fun x : E₃ => 25*‖x‖^2+4) :=
    (contDiff_const.mul (contDiff_id.norm_sq ℝ)).add contDiff_const
  have hl : ContDiff ℝ ∞ nativeCapFactor :=
    contDiff_const.div hDen (fun x => by positivity)
  exact ((hl.inv fun x => (nativeCapFactor_pos x).ne').pow 2).mul (cd.inner ℝ cX)

theorem actualPhysicalCapAngularPull_recovers_original_covector
    (p : S3) (B : IntrinsicOneFormCoefficients) (i : Fin 3) (x : E₃) :
    (∑ k : Fin 3, actualInverseAngularCoefficient p i k x • actualCapConnection p B k x) =
      B i (actualCapChart p x) := by
  let q := actualCapChart p x
  let L : E4 →ₗ[ℝ] V :=
    ∑ l : Fin 3, (innerSL ℝ (X l (q:E4))).toLinearMap.smulRight (B l q)
  have hL (v : E4) : L v = ∑ l : Fin 3, ⟪X l (q:E4),v⟫_ℝ • B l q := by
    simp [L,LinearMap.sum_apply,LinearMap.smulRight_apply]
  have hC (k : Fin 3) : actualCapConnection p B k x = L (actualCapDerivative p x (capBasis k)) :=
    (hL _).symm
  simp only [hC,←map_smul,←map_sum]
  have hVel := actualPhysicalCapDerivative_reads_its_original_inverse_angular_velocity p i x
  rw [show (∑ k : Fin 3, actualInverseAngularCoefficient p i k x • capBasis k) =
    actualInverseAngularVelocity p i x from rfl, hVel,hL]
  have vOB (k : Fin 3) : actual_frame_OB q k.succ = X k (q:E4) := by
    have he := congrFun (actual_frame_OB_eq q) (Fin.succ k)
    exact he.trans (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.the_same_native_X_is_its_actual_positive_frame q k).symm
  have hOrth (k : Fin 3) : ⟪X k (q:E4),X i (q:E4)⟫_ℝ = if k=i then 1 else 0 := by
    have h := (orthonormal_iff_ite.mp (actual_frame_OB q).orthonormal) k.succ i.succ
    rw [vOB k, vOB i] at h
    simpa only [Fin.succ_inj] using h
  change (∑ k : Fin 3, ⟪X k (q:E4), X i (q:E4)⟫_ℝ • B k q) = B i q
  simp_rw [hOrth,ite_smul,one_smul,zero_smul]
  simp

/-- Same physical measure, obtained from the original B2811 lintegral for
every measurable test, not merely a comparison of two densities. -/
theorem actualPhysicalCapCubeDensity_maps_to_original_round_sigma (p : S3) :
    Measure.map (actualCapChart p)
      ((vol₃).withDensity (fun x => ENNReal.ofReal (nativeCapFactor x ^ 3))) = σ := by
  refine Measure.ext fun s hs => ?_
  let f : S3 → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hs
  have hp := (actualCapChart_smooth p).continuous.measurable
  have hr := actualCap_reads_the_same_native_measure_with_its_cubed_factor p f hf
  rw [Measure.map_apply hp hs]
  have hi : (∫⁻ q : S3, f q ∂σ) = σ s := by simp [f, lintegral_indicator, hs]
  rw [hi] at hr
  rw [MeasureTheory.withDensity_apply _ (hp hs)]
  refine Eq.trans ?_ hr.symm
  rw [← lintegral_indicator (hp hs)]
  apply lintegral_congr
  intro x
  by_cases hx : actualCapChart p x ∈ s <;> simp [f, hx]


open private offOrigin native_radial_retraction_smooth native_unit_norm from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
open private existsRadialCutoff from
  KnotHolonomy.ProofExecution20261113.OriginalExactChernSimonsFluxHasItsActualGlobalClosedShell
open private actualCapInverse_smoothAt originalNativeCap_ne_its_omitted_pole from
  KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry

/-- Same native B2745 radial retraction, at the actual vector target of the
quaternion rows. The q-values are NOT extended arbitrarily at the origin. -/
private theorem actualSmoothNativeVectorSheet_has_original_ambient_cutoff
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : S3 → Y} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, Y) ∞ f) :
    ∃ F : E4 → Y, ContDiff ℝ ∞ F ∧ ∀ p : S3, F p = f p := by
  obtain ⟨χ,hχ,_,hs,_,hone⟩ :=
    existsRadialCutoff (0 : E4) (l:=1/2) (a:=3/4) (b:=5/4) (u:=3/2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let F (x : E4) := χ x • f (radialDirection x)
  have Hoff : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,Y) ∞ (fun x : offOrigin => f (radialDirection (x:E4))) :=
    hf.comp native_radial_retraction_smooth
  have hsOff : tsupport χ ⊆ (offOrigin : Set E4) := by
    intro x hx
    have hh := (hs hx).1
    change (1/2 : ℝ) < ‖x-0‖ at hh
    change x ∉ ({0} : Set E4)
    intro h
    have hzero : x = 0 := Set.mem_singleton_iff.mp h
    subst x
    norm_num at hh
  refine ⟨F,contDiff_iff_contDiffAt.2 ?_,?_⟩
  · intro x
    by_cases hx : x ∈ offOrigin
    · let y : offOrigin := ⟨x,hx⟩
      have hh : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,Y) ∞ (fun z : E4 => f (radialDirection z)) x :=
        (contMDiffAt_subtype_iff (U:=offOrigin) (x:=y)).mp (Hoff y)
      exact hχ.contDiffAt.smul hh.contDiffAt
    · have hn : (tsupport χ)ᶜ ∈ 𝓝 x :=
        (isClosed_tsupport χ).isOpen_compl.mem_nhds (fun h => hx (hsOff h))
      have he : F =ᶠ[𝓝 x] (fun _ : E4 => 0) := by
        filter_upwards [hn] with y hy
        simp [F,image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro p
    have hp : ‖(p:E4)-0‖ ∈ Ioo (3/4 : ℝ) (5/4) := by
      rw [sub_zero,native_unit_norm]
      constructor <;> norm_num
    have hq : radialDirection (p:E4) = p := by
      simpa only [one_smul] using radialDirection_pos_smul 1 (by norm_num) p
    simp [F,hone (p:E4) hp,hq]

/-- The smooth approximating functions are pushed in the ACTUAL fixed cap inverse,
multiply their own true weight, and do not create a term at the omitted pole. -/
private theorem actualNativeSmoothSupportedChart_sheet
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : S3) (w : S3 → ℝ) (hw : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ w)
    (hp : w =ᶠ[𝓝 p] 0) (f : E₃ → Y) (hs : ContDiff ℝ ∞ f) :
    ContMDiff (𝓡 3) 𝓘(ℝ,Y) ∞ (fun q => w q • f (actualCapInverse p q)) := by
  intro q
  by_cases hq : q = p
  · subst q
    have he : (fun q => w q • f (actualCapInverse p q)) =ᶠ[𝓝 p] (fun _ => (0:Y)) := by
      filter_upwards [hp] with q h
      simp [h]
    exact contMDiffAt_const.congr_of_eventuallyEq he
  · exact (hw q).smul (hs.contDiffAt.contMDiffAt.comp q (actualCapInverse_smoothAt p q hq))

/-- The original X test of the smooth cutoff-stage is literally the stage's
flat derivative evaluated on the proved inverse angular velocity. This step
does not approximate or choose a new cap. -/
private theorem actualNativeAngular_row_of_smooth_weighted_stage
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : S3) (w : S3 → ℝ) {f : E₃ → Y} {F : E4 → Y}
    (hs : ContDiff ℝ ∞ f) (hF : ContDiff ℝ ∞ F)
    (hFread : ∀ q : S3, F q = w q • f (actualCapInverse p q))
    (x : E₃) (i : Fin 3) :
    fderiv ℝ F (actualCapChart p x : E4) (X i (actualCapChart p x : E4)) =
      fderiv ℝ (fun y => w (actualCapChart p y) • f y) x
        (actualInverseAngularVelocity p i x) := by
  let φ (x : E₃) := (actualCapChart p x : E4)
  have hφ : ContDiff ℝ ∞ φ := ambientActualCap_smooth p
  have eq : F ∘ φ = fun y => w (actualCapChart p y) • f y := by
    funext y
    exact (hFread (actualCapChart p y)).trans (by rw [_root_.KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry.actualCapInverse_left])
  rw [← eq,fderiv_comp x (hF.differentiable (by simp) _) (hφ.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply]
  rw [show fderiv ℝ φ x = actualCapDerivative p x from rfl,
    actualPhysicalCapDerivative_reads_its_original_inverse_angular_velocity]


open private originalSouthInner originalHeight_continuous from
  KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry

/-- Native retained support, including the entire genuine equatorial active
band, inside the corresponding (not the opposite) original chart. -/
def actualRetainedPhysicalSide (p : S3) : Set S3 :=
  {q | ⟪(p:E4), (q:E4)⟫_ℝ ≤ (1/8:ℝ)}

def actualRetainedCoordinateSide (p : S3) : Set E₃ :=
  actualCapChart p ⁻¹' actualRetainedPhysicalSide p

theorem actualRetainedPhysicalSide_subset_original_cap (p : S3) :
    actualRetainedPhysicalSide p ⊆ actualCapChart p '' capBall := by
  intro q hq
  apply (actualCapChart_is_the_native_overlapping_pole_patch p q).2
  exact (show ⟪(p:E4), (q:E4)⟫_ℝ ≤ (1/8:ℝ) from hq).trans_lt (by norm_num)

theorem actualRetainedCoordinateSide_is_compact_in_original_cap (p : S3) :
    IsCompact (actualRetainedCoordinateSide p) ∧ actualRetainedCoordinateSide p ⊆ capBall := by
  have hIncl : actualRetainedCoordinateSide p ⊆ capBall := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := actualRetainedPhysicalSide_subset_original_cap p
      (show actualCapChart p x ∈ actualRetainedPhysicalSide p from hx)
    have he : y=x := by simpa only [_root_.KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry.actualCapInverse_left] using congrArg (actualCapInverse p) hxy
    exact he ▸ hy
  have hClosed : IsClosed (actualRetainedCoordinateSide p) := by
    have hc : Continuous (fun q : S3 => ⟪(p:E4), (q:E4)⟫_ℝ) := continuous_const.inner continuous_subtype_val
    exact (isClosed_le hc continuous_const).preimage (actualCapChart_smooth p).continuous
  exact ⟨(isCompact_closedBall (0:E₃) (1/2)).of_isClosed_subset hClosed
    (hIncl.trans Metric.ball_subset_closedBall),hIncl⟩

def originalNorthPatchWeight (q : S3) : ℝ := 1-originalPatchWeight q

def originalSouthPatchWeight (q : S3) : ℝ := originalPatchWeight q

theorem originalNorthPatchWeight_remains_on_its_actual_cap :
    tsupport originalNorthPatchWeight ⊆ actualRetainedPhysicalSide north := by
  have hClosed : IsClosed (actualRetainedPhysicalSide north) :=
    isClosed_le originalHeight_continuous continuous_const
  apply closure_minimal _ hClosed
  intro q h
  by_contra hq
  have hH : (1/16:ℝ) ≤ originalNorthHeight q := by
    have ht : (1/8:ℝ) < originalNorthHeight q := lt_of_not_ge hq
    linarith
  have h1 : originalPatchWeight q = 1 := by
    unfold originalPatchWeight
    exact Real.smoothTransition.one_of_one_le (by linarith)
  exact h (by simp [originalNorthPatchWeight,h1])

theorem originalSouthPatchWeight_remains_on_its_actual_cap :
    tsupport originalSouthPatchWeight ⊆ actualRetainedPhysicalSide south := by
  have hClosed : IsClosed (actualRetainedPhysicalSide south) := by
    exact isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const
  apply closure_minimal _ hClosed
  intro q h
  by_contra hq
  have ht : (1/8:ℝ) < ⟪(south:E4), (q:E4)⟫_ℝ := lt_of_not_ge hq
  rw [originalSouthInner] at ht
  have h0 : originalPatchWeight q = 0 := by
    unfold originalPatchWeight
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  exact h h0


open private actualNativeCapInverse_measurable from
  KnotHolonomy.ProofExecution20261113.B2818NativeAlignedOverlapAnalyticCore

/-- Genuine original physical restriction pulled to the same retained chart
coordinates. The pushforward has the cubic Jacobian, not Euclidean density 1. -/
theorem actualRetainedCap_pullback_of_original_round_sigma (p : S3) :
    Measure.map (actualCapInverse p) ((σ).restrict (actualRetainedPhysicalSide p)) =
      ((vol₃).withDensity (fun x => ENNReal.ofReal (nativeCapFactor x^3))).restrict
        (actualRetainedCoordinateSide p) := by
  let J := (vol₃).withDensity (fun x => ENNReal.ofReal (nativeCapFactor x^3))
  have hs : MeasurableSet (actualRetainedPhysicalSide p) := by
    exact (isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  have hΦ := (actualCapChart_smooth p).continuous.measurable
  have hΨ := actualNativeCapInverse_measurable p
  rw [← actualPhysicalCapCubeDensity_maps_to_original_round_sigma p]
  change Measure.map (actualCapInverse p) ((Measure.map (actualCapChart p) J).restrict
    (actualRetainedPhysicalSide p)) = J.restrict (actualRetainedCoordinateSide p)
  rw [Measure.restrict_map_of_aemeasurable hΦ.aemeasurable hs, Measure.map_map hΨ hΦ]
  change Measure.map (actualCapInverse p ∘ actualCapChart p) (J.restrict (actualRetainedCoordinateSide p)) = _
  rw [show actualCapInverse p ∘ actualCapChart p = id from funext (_root_.KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry.actualCapInverse_left p),Measure.map_id]

theorem actualRetainedCap_pullback_has_its_fixed_lp_domination (p : S3) :
    Measure.map (actualCapInverse p) ((σ).restrict (actualRetainedPhysicalSide p)) ≤
      (125 : ℝ≥0∞) • capVolume := by
  rw [actualRetainedCap_pullback_of_original_round_sigma]
  apply Measure.le_iff.2
  intro s hs
  have hp := (actualCapChart_smooth p).continuous.measurable
  have hSide : MeasurableSet (actualRetainedPhysicalSide p) := by
    exact (isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  have hX : MeasurableSet (actualRetainedCoordinateSide p) := hp hSide
  have hInc := (actualRetainedCoordinateSide_is_compact_in_original_cap p).2
  rw [Measure.restrict_apply hs,MeasureTheory.withDensity_apply _ (hs.inter hX),Measure.smul_apply,
    Measure.restrict_apply hs]
  change (∫⁻ x in (s ∩ actualRetainedCoordinateSide p), ENNReal.ofReal (nativeCapFactor x^3)) ≤
    (125 : ℝ≥0∞) * vol₃ (s ∩ capBall)
  calc
    _ ≤ ∫⁻ _ in (s ∩ actualRetainedCoordinateSide p), (125:ℝ≥0∞) := by
      apply lintegral_mono
      intro x
      have h := pow_le_pow_left₀ (nativeCapFactor_pos x).le (nativeCapFactor_le_five x) 3
      simpa only [show (125:ℝ≥0∞)= ENNReal.ofReal ((5:ℝ)^3) by norm_num] using
        ENNReal.ofReal_le_ofReal h
    _ = (125 : ℝ≥0∞) * vol₃ (s ∩ actualRetainedCoordinateSide p) := by simp
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (measure_mono (Set.inter_subset_inter_right _ hInc)) bot_le

/-- The actual p=2 and p=4 pullback on the same retained cap measure. The
convergence of the eventual weak approximation is transported by this bounded
operator and its exact a.e. read, not inferred from coordinate enumeration. -/
theorem actualRetainedCap_has_its_original_native_lp_pullback
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (p : S3) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    ∃ T : Lp Y r capVolume →L[ℝ] Lp Y r ((σ).restrict (actualRetainedPhysicalSide p)),
      ∀ u, ⇑(T u) =ᵐ[(σ).restrict (actualRetainedPhysicalSide p)]
        (fun q => u (actualCapInverse p q)) := by
  let μ := (σ).restrict (actualRetainedPhysicalSide p)
  let ψ := actualCapInverse p
  have hpM : Measurable ψ := actualNativeCapInverse_measurable p
  let ν := Measure.map ψ μ
  have hP : MeasurePreserving ψ μ ν := ⟨hpM,rfl⟩
  have hD : ν ≤ (125 : ℝ≥0∞) • capVolume :=
    actualRetainedCap_pullback_has_its_fixed_lp_domination p
  have ht : (125 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let resize : Lp Y r capVolume →L[ℝ] Lp Y r ν :=
    Lp.LpToLpOfMeasureLeSMul ht hD
  let carry : Lp Y r ν →L[ℝ] Lp Y r μ :=
    (Lp.compMeasurePreservingₗᵢ ℝ ψ hP).toContinuousLinearMap
  refine ⟨carry.comp resize,fun u => ?_⟩
  have hRep : ⇑(resize u) =ᵐ[ν] ⇑u := Lp.coeFn_LpToLpOfMeasureLeSMul ht hD u
  change ⇑(Lp.compMeasurePreserving ψ hP (resize u)) =ᵐ[μ] fun q => u (ψ q)
  exact (Lp.coeFn_compMeasurePreserving (resize u) hP).trans
    (hP.quasiMeasurePreserving.ae_eq_comp hRep)


/-- Real fixed-weight native chart draw. The value formula lives on the same
physical sphere, with no artificial time or radius change. -/
def actualWeightedNativeSphereRead {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : S3) (w : S3 → ℝ) (u : E₃ → Y) (q : S3) : Y :=
  w q • u (actualCapInverse p q)

def actualWeightedNativeSphereJet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : S3) (w : S3 → ℝ) (dw : Fin 3 → S3 → ℝ)
    (u : E₃ → Y) (D : Fin 3 → E₃ → Y) (i : Fin 3) (q : S3) : Y :=
  let x := actualCapInverse p q
  dw i q • u x + w q • (∑ k : Fin 3, actualInverseAngularCoefficient p i k x • D k x)

/-- Scalar closed native derivative row, using the literal original ambient
test and round X, before real coordinate reconstruction of quaternion values. -/
def HasActualScalarNativeRoundRow (u D : S3 → ℝ) (i : Fin 3) : Prop :=
  ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ →
    (∫ p : S3, φ p * D p ∂σ) =
      -(∫ p : S3, fderiv ℝ φ (p:E4) (X i p) * u p ∂σ)

/-- Labels of the true cutoff and ordered derivatives, not new free weights:
a weight is given by its smooth ambient expression, vanishes away from the
fixed retained compact side, and hence its true angular derivative vanishes
on the same open complement. -/
def actualNativeWeightXRow (w : E4 → ℝ) (i : Fin 3) (q : S3) : ℝ :=
  fderiv ℝ w (q:E4) (X i q)

open private sphereCurveAmbient sphereCurveAmbient_zero sphereCurveAmbient_deriv from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity

private theorem actualNativeWeightXRow_support
    (p : S3) (w : E4 → ℝ) (hw : ContDiff ℝ ∞ w)
    (hs : tsupport (fun q : S3 => w (q:E4)) ⊆ actualRetainedPhysicalSide p) (i : Fin 3) :
    Function.support (actualNativeWeightXRow w i) ⊆ actualRetainedPhysicalSide p := by
  intro q h
  by_contra hq
  have hnot : q ∉ tsupport (fun q : S3 => w (q:E4)) := fun ht => hq (hs ht)
  have hQ : (tsupport (fun q : S3 => w (q:E4)))ᶜ ∈ 𝓝 q :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
  have hc : ContinuousAt (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.sphereTangentCurve q i) 0 := by
    have ha : Continuous (sphereCurveAmbient q i) := by
      unfold sphereCurveAmbient
      exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    exact (ha.subtype_mk _).continuousAt
  have hq0 : _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.sphereTangentCurve q i 0 = q := Subtype.ext (sphereCurveAmbient_zero q i)
  have ht : ∀ᶠ t : ℝ in 𝓝 0, _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.sphereTangentCurve q i t ∉ tsupport (fun q : S3 => w (q:E4)) := by
    change (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.sphereTangentCurve q i) ⁻¹'
      (tsupport (fun q : S3 => w (q:E4)))ᶜ ∈ 𝓝 (0:ℝ)
    exact hc.preimage_mem_nhds (by rwa [hq0])
  have hEq : (w ∘ sphereCurveAmbient q i) =ᶠ[𝓝 0] (fun _ : ℝ => 0) :=
    ht.mono (fun t ht => by
      change w ((_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.sphereTangentCurve q i t):E4) = 0
      by_contra hne
      have hsupport :
          _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.sphereTangentCurve q i t ∈
          Function.support (fun z : S3 => w (z:E4)) := hne
      exact ht (subset_tsupport (fun z : S3 => w (z:E4)) hsupport))
  have hD := (hw.differentiable (by simp) (q:E4)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (sphereCurveAmbient_deriv q i) (sphereCurveAmbient_zero q i).symm
  have hd : deriv (w ∘ sphereCurveAmbient q i) 0 = actualNativeWeightXRow w i q := hD.deriv
  rw [hEq.deriv_eq] at hd
  exact h (by simpa using hd.symm)


open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)

private theorem actualCapInverse_reads_on_its_own_retained_side
    (p : S3) (q : S3) (hq : q ∈ actualRetainedPhysicalSide p) :
    q ≠ p ∧ actualCapInverse p q ∈ actualRetainedCoordinateSide p := by
  obtain ⟨x,hx,rfl⟩ := actualRetainedPhysicalSide_subset_original_cap p hq
  exact ⟨originalNativeCap_ne_its_omitted_pole p x, by rwa [_root_.KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry.actualCapInverse_left]⟩

/-- Multiplying a native sectional read by its actual cutoff is globally
continuous even though the continuous representative is only needed on a
neighborhood of the actual compact cap support. No extension of the
individual gauge across the omitted pole is asserted. -/
theorem actualNativeWeightedRead_continuous_across_its_original_zero_plateau
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : S3) (w : S3 → ℝ) (hw : Continuous w)
    (hSupp : tsupport w ⊆ actualRetainedPhysicalSide p)
    (V : Set E₃) (hV : IsOpen V) (hSide : actualRetainedCoordinateSide p ⊆ V)
    (u : E₃ → Y) (hu : ContinuousOn u V) :
    Continuous (actualWeightedNativeSphereRead p w u) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : q ∈ tsupport w
  · obtain ⟨hp,huq⟩ := actualCapInverse_reads_on_its_own_retained_side p q (hSupp hq)
    have hpq : ContinuousAt (actualCapInverse p) q := (actualCapInverse_smoothAt p q hp).continuousAt
    have hd : ContinuousAt u (actualCapInverse p q) := hu.continuousAt (hV.mem_nhds (hSide huq))
    exact hw.continuousAt.smul (hd.comp hpq)
  · have hn : (tsupport w)ᶜ ∈ 𝓝 q := (isClosed_tsupport w).isOpen_compl.mem_nhds hq
    have he : actualWeightedNativeSphereRead p w u =ᶠ[𝓝 q] (fun _ : S3 => (0:Y)) := by
      filter_upwards [hn] with z hz
      simp [actualWeightedNativeSphereRead,image_eq_zero_of_notMem_tsupport hz]
    exact continuousAt_const.congr_of_eventuallyEq he

/-- The true original cutoff values form a convex pair in the ordered N,S
coordinates, and the original alignment fixes the denominator across their
active belt. This is the nonzero bound before unit normalization. -/
theorem actualOriginalConvexQuaternion_has_its_nonvanishing_bound
    (x y : E4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hy : ‖y‖ = 1)
    (hxy : ‖x-y‖ ≤ (1/2:ℝ)) :
    (1/2:ℝ) ≤ ‖t • x +(1-t) • y‖ := by
  let z := t • x+(1-t) • y
  have hz : z-y = t • (x-y) := by
    dsimp [z]
    rw [sub_smul,one_smul,smul_sub]
    abel
  have hd : ‖z-y‖ ≤ (1/2:ℝ) := by
    rw [hz,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left hxy ht.1).trans (mul_le_of_le_one_left (by norm_num) ht.2)
  have hh : ‖y‖ ≤ ‖y-z‖+‖z‖ := by
    calc
      ‖y‖ = ‖y-z+z‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  rw [norm_sub_rev,hy] at hh
  linarith





private theorem actualRetainedPhysicalSide_isClosed (p : S3) : IsClosed (actualRetainedPhysicalSide p) :=
  isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const

private theorem actualWeightedRead_memLp_and_has_original_fixed_norm
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (p : S3) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : S3 → ℝ) (hW : Continuous W)
      (hSupp : Function.support W ⊆ actualRetainedPhysicalSide p) (f : Lp Y r capVolume),
      MemLp (actualWeightedNativeSphereRead p W (⇑f)) r σ ∧
        (eLpNorm (actualWeightedNativeSphereRead p W (⇑f)) r σ).toReal ≤
          C * ‖(⟨W,hW⟩ : C(S3,ℝ))‖ * ‖f‖ := by
  let K := actualRetainedPhysicalSide p
  let μ := (σ).restrict K
  obtain ⟨T,hT⟩ := actualRetainedCap_has_its_original_native_lp_pullback (Y:=Y) p r
  let C := 1+‖T‖
  have hC : 0 < C := by positivity
  refine ⟨C,hC,?_⟩
  intro W hW hK f
  let Wc : C(S3,ℝ) := ⟨W,hW⟩
  let u := actualWeightedNativeSphereRead p W (⇑f)
  have hTf : MemLp (⇑(T f)) r μ := Lp.memLp (T f)
  have hg : MemLp (fun q => f (actualCapInverse p q)) r μ := (memLp_congr_ae (hT f)).mp (Lp.memLp (T f))
  have hBa : ∀ᵐ q ∂μ, ‖u q‖ ≤ ‖Wc‖ * ‖f (actualCapInverse p q)‖ := by
    filter_upwards [] with q
    change ‖W q • f (actualCapInverse p q)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm Wc q) (norm_nonneg _)
  have hM : MemLp u r μ := hg.of_le_mul
    ((hW.aestronglyMeasurable (μ:=μ)).smul hg.aestronglyMeasurable) hBa
  have hs : MeasurableSet K := (actualRetainedPhysicalSide_isClosed p).measurableSet
  have hE : K.indicator u = u := by
    funext q
    by_cases hq : q ∈ K
    · simp [hq]
    · have hw0 : W q = 0 := by by_contra hn; exact hq (hK hn)
      simp [u,hq,actualWeightedNativeSphereRead,hw0]
  have hFull : MemLp u r σ := by
    have hi : MemLp (K.indicator u) r σ := (memLp_indicator_iff_restrict hs).2 hM
    rwa [hE] at hi
  have hPullNorm : (eLpNorm u r μ).toReal ≤ ‖Wc‖ * ‖T f‖ := by
    have hTae : ∀ᵐ q ∂μ, ‖u q‖ ≤ ‖Wc‖ * ‖(T f) q‖ := by
      filter_upwards [hBa,hT f] with q hx hy
      exact hy.symm ▸ hx
    have hN := Lp.norm_le_mul_norm_of_ae_le_mul (f:=hM.toLp u) (g:=T f) (c:=‖Wc‖) (by
      filter_upwards [hM.coeFn_toLp,hTae] with q hx hy
      simpa only [hx] using hy)
    simpa only [Lp.norm_toLp] using hN
  have hEq : eLpNorm u r σ = eLpNorm u r μ := by
    exact (congrArg (fun g => eLpNorm g r σ) hE.symm).trans (eLpNorm_indicator_eq_eLpNorm_restrict hs)
  refine ⟨hFull,?_⟩
  rw [hEq]
  calc
    _ ≤ ‖Wc‖ * ‖T f‖ := hPullNorm
    _ ≤ ‖Wc‖ * (‖T‖ * ‖f‖) := mul_le_mul_of_nonneg_left (T.le_opNorm f) (norm_nonneg _)
    _ ≤ C * ‖Wc‖ * ‖f‖ := by
      dsimp [C]
      nlinarith only [mul_nonneg (norm_nonneg Wc) (norm_nonneg f)]

open private Xd_integral_zero from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity

/-- The real signed weak row for an actual smooth ambient stage. The
divergence-free Xi test is the B2745 proof on the same round sigma. -/
private theorem actualScalarSmoothRoundAmbientIBP (F : E4 → ℝ) (hF : ContDiff ℝ ∞ F)
    (i : Fin 3) :
    HasActualScalarNativeRoundRow (fun p => F (p:E4))
      (fun p => fderiv ℝ F (p:E4) (X i p)) i := by
  intro φ hφ
  have z := Xd_integral_zero i (hφ.mul hF)
  let df (p : S3) := fderiv ℝ F (p:E4) (X i p)
  let dφ (p : S3) := fderiv ℝ φ (p:E4) (X i p)
  have cdf : Continuous df :=
    ((hF.fderiv_right (m:=∞) (by simp)).continuous.comp continuous_subtype_val).clm_apply
      ((X i).continuous.comp continuous_subtype_val)
  have cdφ : Continuous dφ :=
    ((hφ.fderiv_right (m:=∞) (by simp)).continuous.comp continuous_subtype_val).clm_apply
      ((X i).continuous.comp continuous_subtype_val)
  have h₁ : Integrable (fun p : S3 => φ p * df p) σ :=
    ((hφ.continuous.comp continuous_subtype_val).mul cdf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun p : S3 => dφ p * F p) σ :=
    (cdφ.mul (hF.continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hDer (p : S3) : fderiv ℝ (φ * F) (p:E4) (X i p) = φ p * df p + dφ p * F p := by
    have h := ((hφ.differentiable (by simp) (p:E4)).hasFDerivAt.mul
      (hF.differentiable (by simp) (p:E4)).hasFDerivAt).fderiv
    rw [h]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,df,dφ]
    ring
  change (∫ p : S3, fderiv ℝ (φ * F) (p:E4) (X i p) ∂σ) = 0 at z
  simp_rw [hDer] at z
  rw [integral_add h₁ h₂] at z
  change (∫ p : S3, φ p * df p ∂σ) = -(∫ p : S3, dφ p * F p ∂σ)
  linarith only [z]

private theorem actualNativeWeight_has_zero_germ_at_omitted_pole
    (p : S3) (w : E4 → ℝ)
    (hs : tsupport (fun q : S3 => w (q:E4)) ⊆ actualRetainedPhysicalSide p) :
    (fun q : S3 => w (q:E4)) =ᶠ[𝓝 p] 0 := by
  have hNo : p ∉ actualRetainedPhysicalSide p := by
    intro h
    obtain ⟨x,_,he⟩ := actualRetainedPhysicalSide_subset_original_cap p h
    exact originalNativeCap_ne_its_omitted_pole p x he
  have hp : p ∉ tsupport (fun q : S3 => w (q:E4)) := fun h => hNo (hs h)
  have hN : (tsupport (fun q : S3 => w (q:E4)))ᶜ ∈ 𝓝 p :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds hp
  filter_upwards [hN] with q hq
  change w (q:E4) = 0
  by_contra h
  exact hq (subset_tsupport (fun z : S3 => w (z:E4)) h)

/-- One exact smooth cap stage. On the actual retained cap, the native
positive ordered test is the row built from the real directional derivatives.
Off that cap both weight terms vanish; no other gauge appears there. -/
private theorem actualSmoothWeightedCap_stage_weak_row
    (p : S3) (w : E4 → ℝ) (hw : ContDiff ℝ ∞ w)
    (hSupp : tsupport (fun q : S3 => w (q:E4)) ⊆ actualRetainedPhysicalSide p)
    (u : E₃ → ℝ) (hu : ContDiff ℝ ∞ u) (D : Fin 3 → E₃ → ℝ)
    (hD : ∀ k x, x ∈ actualRetainedCoordinateSide p → fderiv ℝ u x (capBasis k) = D k x)
    (i : Fin 3) :
    HasActualScalarNativeRoundRow (actualWeightedNativeSphereRead p (fun q => w (q:E4)) u)
      (actualWeightedNativeSphereJet p (fun q => w (q:E4)) (actualNativeWeightXRow w) u D i) i := by
  have hWS : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun q : S3 => w (q:E4)) :=
    hw.contMDiff.comp contMDiff_coe_sphere
  have hP := actualNativeWeight_has_zero_germ_at_omitted_pole p w hSupp
  obtain ⟨F,hF,hRead⟩ := actualSmoothNativeVectorSheet_has_original_ambient_cutoff
    (actualNativeSmoothSupportedChart_sheet p (fun q => w (q:E4)) hWS hP u hu)
  have hEq : (fun q : S3 => F (q:E4)) =
      actualWeightedNativeSphereRead p (fun q => w (q:E4)) u := funext hRead
  refine hEq ▸ ?_
  have hDer : (fun q : S3 => fderiv ℝ F (q:E4) (X i q)) =
      actualWeightedNativeSphereJet p (fun q => w (q:E4)) (actualNativeWeightXRow w) u D i := by
    funext q
    by_cases hq : q ∈ actualRetainedPhysicalSide p
    · obtain ⟨x,hx,hxq⟩ := actualRetainedPhysicalSide_subset_original_cap p hq
      have hX : x ∈ actualRetainedCoordinateSide p := by
        change actualCapChart p x ∈ actualRetainedPhysicalSide p
        rwa [hxq]
      subst q
      rw [actualNativeAngular_row_of_smooth_weighted_stage p (fun q => w (q:E4)) hu hF hRead x i]
      let φ (x : E₃) := (actualCapChart p x : E4)
      have hΦ : ContDiff ℝ ∞ φ := ambientActualCap_smooth p
      have hω := hw.comp hΦ
      have hUw := ((hω.differentiable (by simp) x).hasFDerivAt.smul
        (hu.differentiable (by simp) x).hasFDerivAt).fderiv
      have hωD := ((hw.differentiable (by simp) (φ x)).hasFDerivAt.comp x
        (hΦ.differentiable (by simp) x).hasFDerivAt).fderiv
      change fderiv ℝ ((w ∘ φ) • u) x (actualInverseAngularVelocity p i x) = _
      rw [hUw]
      simp only [_root_.add_apply,ContinuousLinearMap.smulRight_apply,_root_.smul_apply,actualWeightedNativeSphereJet,
        _root_.KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry.actualCapInverse_left,hωD,ContinuousLinearMap.comp_apply]
      rw [show fderiv ℝ φ x = actualCapDerivative p x from rfl,
        actualPhysicalCapDerivative_reads_its_original_inverse_angular_velocity]
      change (w (φ x)) • fderiv ℝ u x (actualInverseAngularVelocity p i x) +
          fderiv ℝ w (φ x) (X i (φ x)) • u x = _
      rw [actualInverseAngularVelocity,map_sum]
      simp only [map_smul,fun k => hD k x hX,actualNativeWeightXRow]
      abel
    · have hNo : q ∉ tsupport (fun q : S3 => w (q:E4)) := fun h => hq (hSupp h)
      have hN : (tsupport (fun q : S3 => w (q:E4)))ᶜ ∈ 𝓝 q :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hNo
      have hC : ContinuousAt (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.sphereTangentCurve q i) 0 := by
        have ha : Continuous (sphereCurveAmbient q i) := by
          unfold sphereCurveAmbient
          exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
        exact (ha.subtype_mk _).continuousAt
      have hC0 : _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.sphereTangentCurve q i 0 = q := Subtype.ext (sphereCurveAmbient_zero q i)
      have hZ : ∀ᶠ t : ℝ in 𝓝 0,
          _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.sphereTangentCurve q i t ∉ tsupport (fun q : S3 => w (q:E4)) := by
        change (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.sphereTangentCurve q i) ⁻¹' (tsupport (fun q : S3 => w (q:E4)))ᶜ ∈ 𝓝 (0:ℝ)
        exact hC.preimage_mem_nhds (by rwa [hC0])
      have hF0 : (F ∘ sphereCurveAmbient q i) =ᶠ[𝓝 0] (fun _ : ℝ => 0) := by
        filter_upwards [hZ] with t ht
        change F (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.sphereTangentCurve q i t : E4) = 0
        have hwt : w (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity.sphereTangentCurve q i t:E4) = 0 := by
          by_contra hz
          exact ht (subset_tsupport (fun q : S3 => w (q:E4)) hz)
        rw [hRead,hwt,zero_smul]
      have hFder := ((hF.differentiable (by simp) (q:E4)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (sphereCurveAmbient_deriv q i) (sphereCurveAmbient_zero q i).symm).deriv
      have hd : fderiv ℝ F (q:E4) (X i q) = 0 := by
        rw [hF0.deriv_eq,deriv_const] at hFder
        exact hFder.symm
      have hw0 : w (q:E4) = 0 := (by
        by_contra hz
        exact hNo (subset_tsupport (fun z : S3 => w (z:E4)) hz))
      have hd0 : actualNativeWeightXRow w i q = 0 := by
        by_contra hc
        exact hq (actualNativeWeightXRow_support p w hw hSupp i hc)
      simp [hd,actualWeightedNativeSphereJet,hw0,hd0]
  exact hDer ▸ actualScalarSmoothRoundAmbientIBP F hF i


private theorem actualCapIntegral_has_original_radon_row (p : S3) (u : S3 → ℝ)
    (hu : Measurable u) :
    (∫ q : S3, u q ∂σ) =
      ∫ x : E₃, nativeCapFactor x ^ 3 * u (actualCapChart p x) ∂vol₃ := by
  let ρ (x : E₃) := ENNReal.ofReal (nativeCapFactor x^3)
  let τ := (vol₃).withDensity ρ
  have hΦ := (actualCapChart_smooth p).continuous.measurable
  have hJacFactor : Continuous nativeCapFactor := by
    exact continuous_const.div ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const)
      (fun x => by positivity)
  have hr : Measurable ρ := (hJacFactor.pow 3).measurable.ennreal_ofReal
  have hFin : ∀ᵐ x ∂vol₃, ρ x < ⊤ := Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  calc
    (∫ q : S3, u q ∂σ) = ∫ q : S3, u q ∂(Measure.map (actualCapChart p) τ) := by
      rw [actualPhysicalCapCubeDensity_maps_to_original_round_sigma p]
    _ = ∫ x : E₃, u (actualCapChart p x) ∂τ :=
      integral_map hΦ.aemeasurable hu.aestronglyMeasurable
    _ = ∫ x : E₃, (ρ x).toReal • u (actualCapChart p x) ∂vol₃ :=
      integral_withDensity_eq_integral_toReal_smul hr hFin _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [show (ρ x).toReal = (nativeCapFactor x)^3 from
        ENNReal.toReal_ofReal (pow_nonneg (nativeCapFactor_pos x).le 3),smul_eq_mul]

private theorem actualCapTestWeights_have_their_original_compact_L2_support
    (p : S3) (θ : E₃ → ℝ) (hθ : Continuous θ)
    (hθK : Function.support θ ⊆ actualRetainedCoordinateSide p) :
    MemLp θ 2 capVolume := by
  have hK := (actualRetainedCoordinateSide_is_compact_in_original_cap p).1
  have hS : tsupport θ ⊆ actualRetainedCoordinateSide p := closure_minimal hθK hK.isClosed
  have hC : HasCompactSupport θ := hK.of_isClosed_subset (isClosed_tsupport θ) hS
  exact (hθ.memLp_of_hasCompactSupport hC).restrict capBall

private theorem actualCapTestWeight_zeroOff_original_cap
    (p : S3) (θ f : E₃ → ℝ)
    (hθK : Function.support θ ⊆ actualRetainedCoordinateSide p) :
    (∫ x : E₃, f x * θ x ∂vol₃) = ∫ x : E₃, f x * θ x ∂capVolume := by
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ capBall
  · rw [Set.indicator_of_mem hx]
  · have he : θ x = 0 := by
      by_contra hh
      exact hx ((actualRetainedCoordinateSide_is_compact_in_original_cap p).2 (hθK hh))
    rw [Set.indicator_of_notMem hx,he,mul_zero]

open private actualScalarL2_pairing_keeps_same_test_limit from
  KnotHolonomy.ProofExecution20261113.B2818NativeAlignedOverlapAnalyticCore

private theorem actualTestWeightedProduct_integrable (f θ : E₃ → ℝ)
    (hf : MemLp f 2 capVolume) (hθ : MemLp θ 2 capVolume) :
    Integrable (fun x => f x*θ x) capVolume := by
  let _ : ENNReal.HolderTriple (2:ℝ≥0∞) 2 1 := ⟨by
    change (((2 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹) = ((1 : ℝ≥0) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (1 : ℝ≥0) ≠ 0)]
    norm_cast
    norm_num⟩
  exact memLp_one_iff_integrable.mp (hf.mul hθ)

private theorem actualScalarWeightedRoundRead_integralPair
    (p : S3) (w : E4 → ℝ) (hws : tsupport (fun q : S3 => w (q:E4)) ⊆ actualRetainedPhysicalSide p)
    (f : E₃ → ℝ) (hf : Measurable f) (hw : Continuous w) (φ : S3 → ℝ) (hφ : Continuous φ) :
    (∫ q : S3, φ q * actualWeightedNativeSphereRead p (fun q => w (q:E4)) f q ∂σ) =
    ∫ x : E₃, f x * (nativeCapFactor x^3 * (φ (actualCapChart p x) * w (actualCapChart p x:E4))) ∂capVolume := by
  let θ (x : E₃) :=
    nativeCapFactor x^3 * (φ (actualCapChart p x) * w (actualCapChart p x:E4))
  have hΨ := actualNativeCapInverse_measurable p
  have hMeas : Measurable (fun q : S3 => φ q * actualWeightedNativeSphereRead p (fun q => w (q:E4)) f q) :=
    hφ.measurable.mul ((hw.comp continuous_subtype_val).measurable.mul (hf.comp hΨ))
  have hS : Function.support θ ⊆ actualRetainedCoordinateSide p := by
    intro x hx
    by_contra hn
    have hq : actualCapChart p x ∉ tsupport (fun q : S3 => w (q:E4)) := fun h => hn (hws h)
    have h0 : w (actualCapChart p x:E4) = 0 := by
      by_contra h0
      exact hq (subset_tsupport (fun z : S3 => w (z:E4)) h0)
    exact hx (by simp [θ,h0])
  rw [actualCapIntegral_has_original_radon_row p _ hMeas,
    ← actualCapTestWeight_zeroOff_original_cap p θ f hS]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [actualWeightedNativeSphereRead,_root_.KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry.actualCapInverse_left,smul_eq_mul,θ]
  ring

private theorem actualScalarWeightedRoundJet_integralPair
    (p : S3) (w : E4 → ℝ) (hw : ContDiff ℝ ∞ w)
    (hws : tsupport (fun q : S3 => w (q:E4)) ⊆ actualRetainedPhysicalSide p)
    (f : E₃ → ℝ) (D : Fin 3 → E₃ → ℝ) (hf : Measurable f) (hD : ∀ k, Measurable (D k))
    (hf2 : MemLp f 2 capVolume) (hD2 : ∀ k, MemLp (D k) 2 capVolume)
    (φ : S3 → ℝ) (hφ : Continuous φ) (i : Fin 3) :
    let Q := actualCapChart p
    let θ₀ (x : E₃) := nativeCapFactor x^3*(φ (Q x)*actualNativeWeightXRow w i (Q x))
    let θ (k : Fin 3) (x : E₃) := nativeCapFactor x^3*
      (φ (Q x)*w (Q x:E4)*actualInverseAngularCoefficient p i k x)
    (∫ q : S3, φ q * actualWeightedNativeSphereJet p (fun q => w (q:E4))
      (actualNativeWeightXRow w) f D i q ∂σ) =
      (∫ x, f x * θ₀ x ∂capVolume) + ∑ k : Fin 3, ∫ x, D k x * θ k x ∂capVolume := by
  intro Q θ₀ θ
  have hΦ := (actualCapChart_smooth p).continuous
  have hQₐ : Continuous (fun x : E₃ => (Q x:E4)) := continuous_subtype_val.comp hΦ
  have hB : Continuous (fun q : S3 => w (q:E4)) := hw.continuous.comp continuous_subtype_val
  have hDW : Continuous (actualNativeWeightXRow w i) :=
    ((hw.fderiv_right (m:=∞) (by simp)).continuous.comp continuous_subtype_val).clm_apply
      ((X i).continuous.comp continuous_subtype_val)
  have hJacFactor : Continuous nativeCapFactor := by
    exact continuous_const.div ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const)
      (fun x => by positivity)
  have hC (k : Fin 3) : Continuous (actualInverseAngularCoefficient p i k) :=
    (actualInverseAngularCoefficient_is_smooth p i k).continuous
  have hC₀ : Continuous θ₀ := (hJacFactor.pow 3).mul ((hφ.comp hΦ).mul (hDW.comp hΦ))
  have hC₁ (k : Fin 3) : Continuous (θ k) :=
    (hJacFactor.pow 3).mul (((hφ.comp hΦ).mul (hw.continuous.comp hQₐ)).mul (hC k))
  have hK₀ : Function.support θ₀ ⊆ actualRetainedCoordinateSide p := by
    intro x hx
    by_contra hNo
    have hz : actualNativeWeightXRow w i (Q x)=0 := by
      by_contra h
      exact hNo (actualNativeWeightXRow_support p w hw hws i h)
    exact hx (by simp [θ₀,hz])
  have hK₁ (k : Fin 3) : Function.support (θ k) ⊆ actualRetainedCoordinateSide p := by
    intro x hx
    by_contra hNo
    have hz : w (Q x:E4)=0 := by
      by_contra hz
      exact hNo (hws (subset_tsupport (fun q : S3 => w (q:E4)) hz))
    exact hx (by simp [θ,hz])
  have hI₀ := actualTestWeightedProduct_integrable f θ₀ hf2
    (actualCapTestWeights_have_their_original_compact_L2_support p θ₀ hC₀ hK₀)
  have hI₁ (k : Fin 3) := actualTestWeightedProduct_integrable (D k) (θ k) (hD2 k)
    (actualCapTestWeights_have_their_original_compact_L2_support p (θ k) (hC₁ k) (hK₁ k))
  let T (x : E₃) := f x * θ₀ x + ∑ k : Fin 3, D k x * θ k x
  have hT : Function.support T ⊆ actualRetainedCoordinateSide p := by
    intro x hx
    by_contra hNo
    have hn₀ : θ₀ x = 0 := by by_contra h; exact hNo (hK₀ h)
    have hn₁ k : θ k x = 0 := by by_contra h; exact hNo (hK₁ k h)
    exact hx (by simp [T,hn₀,hn₁])
  have hΨ := actualNativeCapInverse_measurable p
  have hm : Measurable (fun q : S3 => φ q * actualWeightedNativeSphereJet p (fun q => w (q:E4))
      (actualNativeWeightXRow w) f D i q) := by
    refine hφ.measurable.mul ?_
    exact (hDW.measurable.mul (hf.comp hΨ)).add (hB.measurable.mul
      (Finset.measurable_sum _ fun k _ => ((hC k).measurable.comp hΨ).mul ((hD k).comp hΨ)))
  rw [actualCapIntegral_has_original_radon_row p _ hm]
  have he : (fun x => nativeCapFactor x^3 * (φ (Q x) *
      actualWeightedNativeSphereJet p (fun q => w (q:E4)) (actualNativeWeightXRow w) f D i (Q x))) = T := by
    funext x
    simp only [T,θ₀,θ,actualWeightedNativeSphereJet,Q,_root_.KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry.actualCapInverse_left,smul_eq_mul,
      mul_add,Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro k _
      ring
  rw [he]
  calc
    _ = ∫ x, T x ∂capVolume := by
      simpa only [one_mul] using actualCapTestWeight_zeroOff_original_cap p T (fun _ => 1) hT
    _ = _ := by
      rw [show T = (fun x => f x * θ₀ x + ∑ k : Fin 3, D k x * θ k x) from rfl]
      rw [integral_add hI₀ (integrable_finset_sum _ fun k _ => hI₁ k),integral_finset_sum _ fun k _ => hI₁ k]


/-- The same actual compact chart's original weak row is carried to the same
round sphere, using a fixed smooth weight and exact density. Its first
derivative is NOT assumed to be continuous or any provisional approximation. -/
theorem actualNativeWeightedWeakCap_carries_its_ordered_round_row
    (p : S3) (w : E4 → ℝ) (hw : ContDiff ℝ ∞ w)
    (hws : tsupport (fun q : S3 => w (q:E4)) ⊆ actualRetainedPhysicalSide p)
    (f : Lp ℝ 2 capVolume) (D : Fin 3 → Lp ℝ 2 capVolume)
    (hW : ∀ k, _root_.KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap.OriginalWeakSpatialRowOn capBall (⇑f) (⇑(D k)) k)
    (i : Fin 3) :
    HasActualScalarNativeRoundRow (actualWeightedNativeSphereRead p (fun q => w (q:E4)) (⇑f))
      (actualWeightedNativeSphereJet p (fun q => w (q:E4)) (actualNativeWeightXRow w)
        (⇑f) (fun k => ⇑(D k)) i) i := by
  intro φ hφ
  let Q := actualCapChart p
  let K := actualRetainedCoordinateSide p
  let dφ (p : S3) := fderiv ℝ φ (p:E4) (X i p)
  let θ₀ (x : E₃) := nativeCapFactor x^3*(φ (Q x)*actualNativeWeightXRow w i (Q x))
  let θ (k : Fin 3) (x : E₃) := nativeCapFactor x^3*
    (φ (Q x)*w (Q x:E4)*actualInverseAngularCoefficient p i k x)
  let θR (x : E₃) := nativeCapFactor x^3*(dφ (Q x)*w (Q x:E4))
  have hQ := (actualCapChart_smooth p).continuous
  have hCφ : Continuous (fun q : S3 => φ (q:E4)) := hφ.continuous.comp continuous_subtype_val
  have hwφ : Continuous (fun q : S3 => w (q:E4)) := hw.continuous.comp continuous_subtype_val
  have hCdx : Continuous dφ :=
    ((hφ.fderiv_right (m:=∞) (by simp)).continuous.comp continuous_subtype_val).clm_apply
      ((X i).continuous.comp continuous_subtype_val)
  have hCDW : Continuous (actualNativeWeightXRow w i) :=
    ((hw.fderiv_right (m:=∞) (by simp)).continuous.comp continuous_subtype_val).clm_apply
      ((X i).continuous.comp continuous_subtype_val)
  have hJacFactor : Continuous nativeCapFactor := by
    exact continuous_const.div ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const)
      (fun x => by positivity)
  have hw0 (x : E₃) (hx : x ∉ K) : w (Q x:E4) = 0 := by
    by_contra h
    exact hx (hws (subset_tsupport (fun z : S3 => w (z:E4)) h))
  have hwd0 (x : E₃) (hx : x ∉ K) : actualNativeWeightXRow w i (Q x) = 0 := by
    by_contra h
    exact hx (actualNativeWeightXRow_support p w hw hws i h)
  have hθ₀ : MemLp θ₀ 2 capVolume := by
    refine actualCapTestWeights_have_their_original_compact_L2_support p θ₀
      ((hJacFactor.pow 3).mul ((hCφ.comp hQ).mul (hCDW.comp hQ))) ?_
    intro x hx
    by_contra h
    exact hx (by simp [θ₀,hwd0 x h])
  have hθ (k : Fin 3) : MemLp (θ k) 2 capVolume := by
    refine actualCapTestWeights_have_their_original_compact_L2_support p (θ k)
      ((hJacFactor.pow 3).mul (((hCφ.comp hQ).mul (hwφ.comp hQ)).mul
        (actualInverseAngularCoefficient_is_smooth p i k).continuous)) ?_
    intro x hx
    by_contra h
    exact hx (by simp [θ,hw0 x h])
  have hθR : MemLp θR 2 capVolume := by
    refine actualCapTestWeights_have_their_original_compact_L2_support p θR
      ((hJacFactor.pow 3).mul ((hCdx.comp hQ).mul (hwφ.comp hQ))) ?_
    intro x hx
    by_contra h
    exact hx (by simp [θR,hw0 x h])
  have hOcl : IsCompact (closure capBall) := by
    change IsCompact (closure (Metric.ball (0:E₃) (1/2)))
    rw [closure_ball (0:E₃) (by norm_num : (1/2:ℝ) ≠ 0)]
    exact isCompact_closedBall _ _
  have hK := actualRetainedCoordinateSide_is_compact_in_original_cap p
  obtain ⟨W,F,G,fₙ,Dₙ,hOp,hKW,_,hF,hG,hfRep,hDRep,hRows,hfLim,hDLim⟩ :=
    _root_.KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap.actualWeakFirstRows_have_their_same_test_compact_mollification Metric.isOpen_ball hOcl hK.1 hK.2 f D hW
  have hStage (n : ℕ) :
      (∫ x, F n x*θ₀ x ∂capVolume) + (∑ k : Fin 3, ∫ x, G k n x*θ k x ∂capVolume) =
        -(∫ x, F n x*θR x ∂capVolume) := by
    have hwStage := actualSmoothWeightedCap_stage_weak_row p w hw hws (F n) (hF n)
      (fun k => G k n) (fun k x hx => hRows k n x (hKW hx)) i φ hφ
    have hcF : MemLp (F n) 2 capVolume := (memLp_congr_ae (hfRep n)).mp (Lp.memLp (fₙ n))
    have hcG (k : Fin 3) : MemLp (G k n) 2 capVolume := (memLp_congr_ae (hDRep k n)).mp (Lp.memLp (Dₙ k n))
    have hLeft := actualScalarWeightedRoundJet_integralPair p w hw hws (F n) (fun k => G k n)
      (hF n).continuous.measurable (fun k => (hG k n).continuous.measurable)
      hcF hcG (fun q : S3 => φ (q:E4)) hCφ i
    have hRight := actualScalarWeightedRoundRead_integralPair p w hws (F n)
      (hF n).continuous.measurable hw.continuous dφ hCdx
    change _ = -(∫ q : S3, dφ q * actualWeightedNativeSphereRead p (fun q => w (q:E4)) (F n) q ∂σ) at hwStage
    rw [hLeft,hRight] at hwStage
    exact hwStage
  have hL₀ := actualScalarL2_pairing_keeps_same_test_limit fₙ f θ₀ hθ₀ hfLim F hfRep
  have hL (k : Fin 3) := actualScalarL2_pairing_keeps_same_test_limit (Dₙ k) (D k) (θ k)
    (hθ k) (hDLim k) (G k) (hDRep k)
  have hRL := actualScalarL2_pairing_keeps_same_test_limit fₙ f θR hθR hfLim F hfRep
  have hLsum : Tendsto (fun n => ∑ k : Fin 3, ∫ x, G k n x * θ k x ∂capVolume) atTop
      (𝓝 (∑ k : Fin 3, ∫ x, D k x * θ k x ∂capVolume)) :=
    tendsto_finset_sum _ (fun k _ => hL k)
  have e := tendsto_nhds_unique (hL₀.add hLsum) ((hRL.neg).congr (fun n => (hStage n).symm))
  have hFinalL := actualScalarWeightedRoundJet_integralPair p w hw hws (⇑f) (fun k => ⇑(D k))
    (Lp.stronglyMeasurable f).measurable (fun k => (Lp.stronglyMeasurable (D k)).measurable)
    (Lp.memLp f) (fun k => Lp.memLp (D k)) (fun q : S3 => φ (q:E4)) hCφ i
  have hFinalR := actualScalarWeightedRoundRead_integralPair p w hws (⇑f)
    (Lp.stronglyMeasurable f).measurable hw.continuous dφ hCdx
  change _ = -(∫ q : S3, dφ q * actualWeightedNativeSphereRead p (fun q => w (q:E4)) (⇑f) q ∂σ)
  rw [hFinalL,hFinalR]
  exact e



open private OriginalIntegrableWeakSpatialRowOn actualIntegralWeakRow_commutes_with_fixed_real_CLM
  actualWeakSpatialRow_ae_congr_same_chart from
  KnotHolonomy.ProofExecution20261113.B2818NativeAlignedOverlapAnalyticCore
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree
  (HasOriginalNativeGaugeRows)

private def actualCoordinateE4 (a : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj a

private theorem actualCoordinateE4_apply (a : Fin 4) (x : E4) : actualCoordinateE4 a x = x a := rfl

private theorem finiteSphereContinuousMul_is_actual_integrable
    (w : S3 → ℝ) (hw : Continuous w) (f : S3 → E4) (hf : MemLp f 2 σ) :
    Integrable (fun q => w q • f q) σ := by
  let H : C(S3,ℝ) := ⟨w,hw⟩
  have hf₁ : MemLp f 1 σ := hf.mono_exponent (by norm_num)
  exact memLp_one_iff_integrable.mp <| hf₁.of_le_mul
    (hw.aestronglyMeasurable.smul hf₁.aestronglyMeasurable)
    (Eventually.of_forall fun q => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm H q) (norm_nonneg _))

private theorem actualWeightedRoundRead_ae_congr_same_native_sigma
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : S3) {W : S3 → ℝ} (hW : Function.support W ⊆ actualRetainedPhysicalSide p)
    {f g : E₃ → Y} (hfg : f =ᵐ[capVolume] g) :
    actualWeightedNativeSphereRead p W f =ᵐ[σ] actualWeightedNativeSphereRead p W g := by
  let K := actualRetainedPhysicalSide p
  let ψ := actualCapInverse p
  let μ := (σ).restrict K
  have hp : MeasurePreserving ψ μ (Measure.map ψ μ) :=
    ⟨actualNativeCapInverse_measurable p,rfl⟩
  have hd : Measure.map ψ μ ≤ (125:ℝ≥0∞) • capVolume :=
    actualRetainedCap_pullback_has_its_fixed_lp_domination p
  have hA : Measure.map ψ μ ≪ capVolume :=
    Measure.absolutelyContinuous_of_le_smul hd
  have hInv := hp.quasiMeasurePreserving.ae_eq_comp (hA.ae_eq hfg)
  have hK : MeasurableSet K := (actualRetainedPhysicalSide_isClosed p).measurableSet
  have hEq : ∀ᵐ q ∂σ, q ∈ K → f (ψ q) = g (ψ q) :=
    (ae_restrict_iff' hK).mp hInv
  filter_upwards [hEq] with q hq
  by_cases h : q ∈ K
  · exact congrArg (W q • ·) (hq h)
  · have hz : W q = 0 := by by_contra e; exact h (hW e)
    simp [actualWeightedNativeSphereRead,hz]

private theorem actualWeightedRoundJet_ae_congr_same_native_sigma
    (p : S3) {W : S3 → ℝ} {dW : Fin 3 → S3 → ℝ}
    (hW : Function.support W ⊆ actualRetainedPhysicalSide p)
    (hdW : ∀ i, Function.support (dW i) ⊆ actualRetainedPhysicalSide p)
    {f q : E₃ → ℝ} {D J : Fin 3 → E₃ → ℝ}
    (hf : f =ᵐ[capVolume] q) (hD : ∀ i, D i =ᵐ[capVolume] J i)
    (i : Fin 3) :
    actualWeightedNativeSphereJet p W dW f D i =ᵐ[σ]
      actualWeightedNativeSphereJet p W dW q J i := by
  let K := actualRetainedPhysicalSide p
  let ψ := actualCapInverse p
  have hw (k : Fin 3) :
      Function.support (fun x => W x * actualInverseAngularCoefficient p i k (ψ x)) ⊆ K := by
    intro x hx
    apply hW
    intro h
    exact hx (by simp [h])
  have hA := actualWeightedRoundRead_ae_congr_same_native_sigma p (hdW i) hf
  have hB (k : Fin 3) := actualWeightedRoundRead_ae_congr_same_native_sigma p (hw k) (hD k)
  have hAll : ∀ᵐ x ∂σ, ∀ k, actualWeightedNativeSphereRead p
      (fun y => W y * actualInverseAngularCoefficient p i k (ψ y)) (D k) x =
      actualWeightedNativeSphereRead p
      (fun y => W y * actualInverseAngularCoefficient p i k (ψ y)) (J k) x :=
    ae_all_iff.mpr hB
  filter_upwards [hA,hAll] with x h₁ h₂
  simp only [actualWeightedNativeSphereJet, Finset.smul_sum, smul_smul]
  simp only [actualWeightedNativeSphereRead,ψ] at h₁ h₂
  exact congrArg₂ (·+·) h₁ (Finset.sum_congr rfl (fun k _ => h₂ k))

/-- This is actual vector-valued original weak transport on the same σ,
proved by genuine real cap rows and four exact quaternion coordinate tests. -/
theorem actualNativeWeightedWeakCap_carries_its_original_quaternion_rows
    (p : S3) (w : E4 → ℝ) (hw : ContDiff ℝ ∞ w)
    (hws : tsupport (fun q : S3 => w (q:E4)) ⊆ actualRetainedPhysicalSide p)
    (f : E₃ → E4) (D : Fin 3 → E₃ → E4)
    (hf : MemLp f 2 capVolume) (hD : ∀ k, MemLp (D k) 2 capVolume)
    (hW : ∀ k, _root_.KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap.OriginalWeakSpatialRowOn capBall f (D k) k)
    (hᵣ : MemLp (actualWeightedNativeSphereRead p (fun q => w (q:E4)) f) 2 σ)
    (hⱼ : ∀ i, MemLp (actualWeightedNativeSphereJet p (fun q => w (q:E4)) (actualNativeWeightXRow w) f D i) 2 σ) :
    HasOriginalNativeGaugeRows (actualWeightedNativeSphereRead p (fun q => w (q:E4)) f)
      (actualWeightedNativeSphereJet p (fun q => w (q:E4)) (actualNativeWeightXRow w) f D) := by
  letI : IsFiniteMeasure capVolume := by
    change IsFiniteMeasure ((volume : Measure E₃).restrict (Metric.ball (0:E₃) (1/2)))
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall (0:E₃) (1/2)).measure_lt_top
  intro i φ hφ
  let W := fun q : S3 => w (q:E4)
  let dW := actualNativeWeightXRow w
  let dφ := fun q : S3 => fderiv ℝ φ (q:E4) (X i q)
  have hK : Function.support W ⊆ actualRetainedPhysicalSide p :=
    subset_trans (subset_tsupport W) hws
  have hdk (k : Fin 3) : Function.support (dW k) ⊆ actualRetainedPhysicalSide p :=
    actualNativeWeightXRow_support p w hw hws k
  have hφ₀ : Continuous (fun q : S3 => φ (q:E4)) :=
    hφ.continuous.comp continuous_subtype_val
  have hφ₁ : Continuous dφ :=
    ((hφ.fderiv_right (m:=∞) (by simp)).continuous.comp continuous_subtype_val).clm_apply
      ((X i).continuous.comp continuous_subtype_val)
  have hI₀ := finiteSphereContinuousMul_is_actual_integrable _ hφ₀ _ (hⱼ i)
  have hI₁ := finiteSphereContinuousMul_is_actual_integrable _ hφ₁ _ hᵣ
  apply PiLp.ext
  intro a
  let L := actualCoordinateE4 a
  let fₐ := (L.comp_memLp' hf).toLp (L ∘ f)
  let Dₐ (k : Fin 3) := (L.comp_memLp' (hD k)).toLp (L ∘ D k)
  have hb := (L.comp_memLp' hf).coeFn_toLp
  have hj (k : Fin 3) := (L.comp_memLp' (hD k)).coeFn_toLp
  have hWₐ (k : Fin 3) : _root_.KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap.OriginalWeakSpatialRowOn capBall (⇑fₐ) (⇑(Dₐ k)) k := by
    have h13 : OriginalIntegrableWeakSpatialRowOn capBall f (D k) k :=
      ⟨hf.mono_exponent (by norm_num),(hD k).mono_exponent (by norm_num),hW k⟩
    exact actualWeakSpatialRow_ae_congr_same_chart hb.symm (hj k).symm
      (actualIntegralWeakRow_commutes_with_fixed_real_CLM L h13).2.2
  have ha := actualNativeWeightedWeakCap_carries_its_ordered_round_row p w hw hws fₐ Dₐ hWₐ i φ hφ
  have hb₁ := actualWeightedRoundRead_ae_congr_same_native_sigma p hK hb
  have hj₁ := actualWeightedRoundJet_ae_congr_same_native_sigma p hK hdk hb hj i
  have he₀ (x : S3) : L (actualWeightedNativeSphereRead p W f x) =
      actualWeightedNativeSphereRead p W (L ∘ f) x := by simp [actualWeightedNativeSphereRead]
  have he₁ (x : S3) : L (actualWeightedNativeSphereJet p W dW f D i x) =
      actualWeightedNativeSphereJet p W dW (L ∘ f) (fun k => L ∘ D k) i x := by
    simp [actualWeightedNativeSphereJet]
  change L (∫ q : S3, φ q • actualWeightedNativeSphereJet p W dW f D i q ∂σ) =
    L (-(∫ q : S3, dφ q • actualWeightedNativeSphereRead p W f q ∂σ))
  rw [map_neg,← L.integral_comp_comm hI₀,← L.integral_comp_comm hI₁]
  simp only [Function.comp_apply, map_smul,smul_eq_mul]
  change (∫ a : S3, φ a * L (actualWeightedNativeSphereJet p W dW f D i a) ∂σ) =
    -(∫ a : S3, dφ a * L (actualWeightedNativeSphereRead p W f a) ∂σ)
  simp_rw [he₁,he₀]
  rw [← integral_congr_ae (hj₁.mono fun x hx => congrArg (φ x * ·) hx),
    ← integral_congr_ae (hb₁.mono fun x hx => congrArg (dφ x * ·) hx)]
  exact ha

/-- The weighted pullback is a bound for the actual native representative,
not merely a choice of Lp coercion. No bound is assumed on the image itself. -/
private theorem actualWeightedNativeRepresentative_memLp_of_chart
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (p : S3) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : S3 → ℝ) (hW : Continuous W)
      (hSupp : Function.support W ⊆ actualRetainedPhysicalSide p)
      (f : E₃ → Y) (hf : MemLp f r capVolume),
      MemLp (actualWeightedNativeSphereRead p W f) r σ ∧
        (eLpNorm (actualWeightedNativeSphereRead p W f) r σ).toReal ≤
          C * ‖(⟨W,hW⟩ : C(S3,ℝ))‖ * (eLpNorm f r capVolume).toReal := by
  obtain ⟨C,hC,h⟩ := actualWeightedRead_memLp_and_has_original_fixed_norm (Y:=Y) p r
  refine ⟨C,hC,?_⟩
  intro W hw hWs f hf
  let F := hf.toLp f
  obtain ⟨hM,hB⟩ := h W hw hWs F
  have hE := actualWeightedRoundRead_ae_congr_same_native_sigma (Y:=Y) p hWs hf.coeFn_toLp
  refine ⟨(memLp_congr_ae hE).mp hM,?_⟩
  rw [← eLpNorm_congr_ae hE]
  exact hB.trans_eq (by rw [show ‖F‖ = _ from Lp.norm_toLp _ _])

private theorem actualAngularFixedWeights_live_on_same_retained_cap
    (p : S3) (i k : Fin 3) (w : S3 → ℝ) (hw : Continuous w)
    (hSupp : tsupport w ⊆ actualRetainedPhysicalSide p) :
    Continuous (fun q => w q * actualInverseAngularCoefficient p i k (actualCapInverse p q)) ∧
    tsupport (fun q => w q * actualInverseAngularCoefficient p i k (actualCapInverse p q)) ⊆
      actualRetainedPhysicalSide p := by
  have hC : Continuous (actualInverseAngularCoefficient p i k) :=
    (actualInverseAngularCoefficient_is_smooth p i k).continuous
  have h := actualNativeWeightedRead_continuous_across_its_original_zero_plateau p w hw hSupp
    Set.univ isOpen_univ (subset_univ _) _ hC.continuousOn
  change Continuous (fun q => w q • actualInverseAngularCoefficient p i k (actualCapInverse p q)) at h
  refine ⟨by simpa only [smul_eq_mul] using h,?_⟩
  apply closure_minimal _ (actualRetainedPhysicalSide_isClosed p)
  intro x hx
  apply hSupp
  apply subset_tsupport w
  intro e
  exact hx (by simp [e])

private theorem actualNativeWeightedSphereJet_expands_on_true_fixed_chart_coefficients
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : S3) (W : S3 → ℝ) (dW : Fin 3 → S3 → ℝ)
    (f : E₃ → Y) (D : Fin 3 → E₃ → Y) (i : Fin 3) :
    actualWeightedNativeSphereJet p W dW f D i =
      actualWeightedNativeSphereRead p (dW i) f +
        fun q => ∑ k : Fin 3, actualWeightedNativeSphereRead p
          (fun z : S3 => W z * actualInverseAngularCoefficient p i k (actualCapInverse p z)) (D k) q := by
  funext q
  simp only [actualWeightedNativeSphereJet,actualWeightedNativeSphereRead,Pi.add_apply,Finset.smul_sum,smul_smul]
private theorem originalRoundMemLp_finite_real_sum
    {Y : Type*} [NormedAddCommGroup Y] {ι : Type*} (s : Finset ι) (r : ℝ≥0∞)
    (f : ι → S3 → Y) (hf : ∀ k ∈ s, MemLp (f k) r σ) :
    MemLp (fun q => ∑ k ∈ s, f k q) r σ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (MemLp.zero : MemLp (0 : S3 → Y) r σ)
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))


private theorem actualWeightedNativeCapJet_memLp
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (p : S3) (w : E4 → ℝ) (hw : ContDiff ℝ ∞ w)
    (hws : tsupport (fun q : S3 => w (q:E4)) ⊆ actualRetainedPhysicalSide p)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (u : E₃ → Y) (D : Fin 3 → E₃ → Y)
    (hu : MemLp u r capVolume) (hD : ∀ k, MemLp (D k) r capVolume) (i : Fin 3) :
    MemLp (actualWeightedNativeSphereJet p (fun q => w (q:E4)) (actualNativeWeightXRow w) u D i) r σ := by
  let W := fun q : S3 => w (q:E4)
  obtain ⟨_,_,h⟩ := actualWeightedNativeRepresentative_memLp_of_chart (Y:=Y) p r
  have hd : Continuous (actualNativeWeightXRow w i) :=
    ((hw.fderiv_right (m:=∞) (by simp)).continuous.comp continuous_subtype_val).clm_apply
      ((X i).continuous.comp continuous_subtype_val)
  have hD0 := (h _ hd (actualNativeWeightXRow_support p w hw hws i) u hu).1
  have hD1 (k : Fin 3) :
      MemLp (actualWeightedNativeSphereRead p
        (fun q => W q * actualInverseAngularCoefficient p i k (actualCapInverse p q)) (D k)) r σ := by
    obtain ⟨hc,hs⟩ := actualAngularFixedWeights_live_on_same_retained_cap p i k W
      (hw.continuous.comp continuous_subtype_val) hws
    exact (h _ hc ((subset_tsupport _).trans hs) (D k) (hD k)).1
  rw [actualNativeWeightedSphereJet_expands_on_true_fixed_chart_coefficients]
  exact hD0.add (originalRoundMemLp_finite_real_sum Finset.univ r _ (fun k _ => hD1 k))

private theorem actualRoundWeakRows_of_finite_sum
    {ι : Type*} (s : Finset ι) (f : ι → S3 → E4) (D : ι → Fin 3 → S3 → E4)
    (hf : ∀ k ∈ s, MemLp (f k) 2 σ) (hD : ∀ k ∈ s, ∀ i, MemLp (D k i) 2 σ)
    (h : ∀ k ∈ s, HasOriginalNativeGaugeRows (f k) (D k)) :
    HasOriginalNativeGaugeRows (fun q => ∑ k ∈ s, f k q) (fun i q => ∑ k ∈ s, D k i q) := by
  classical
  intro i φ hφ
  let ψ (q : S3) := fderiv ℝ φ (q:E4) (X i q)
  have hφc : Continuous (fun q : S3 => φ (q:E4)) := hφ.continuous.comp continuous_subtype_val
  have hψc : Continuous ψ := ((hφ.fderiv_right (m:=∞) (by simp)).continuous.comp continuous_subtype_val).clm_apply
    ((X i).continuous.comp continuous_subtype_val)
  change (∫ q : S3, φ q • ∑ k ∈ s, D k i q ∂σ) =
    -(∫ q : S3, ψ q • ∑ k ∈ s, f k q ∂σ)
  simp only [Finset.smul_sum]
  rw [integral_finset_sum _ (fun k hk => finiteSphereContinuousMul_is_actual_integrable _ hφc _ (hD k hk i)),
      integral_finset_sum _ (fun k hk => finiteSphereContinuousMul_is_actual_integrable _ hψc _ (hf k hk)),
      ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun k hk => h k hk i φ hφ)

/-- The exact D_iD_j native rows are produced from actual cap jets,
never assuming pointwise continuity of first derivatives or commuting Xi,Xj.
The weight for the H·D(k) term is the genuine w*C_jk on the same retained cap. -/
private theorem actualWeightedCapPatch_has_its_two_native_ordered_weak_rows
    (p : S3) (w : E4 → ℝ) (hw : ContDiff ℝ ∞ w)
    (hws : tsupport (fun q : S3 => w (q:E4)) ⊆ actualRetainedPhysicalSide p)
    (f : E₃ → E4) (D : Fin 3 → E₃ → E4) (Q : Fin 3 → Fin 3 → E₃ → E4)
    (hf4 : MemLp f 4 capVolume) (hD4 : ∀ k, MemLp (D k) 4 capVolume)
    (hQ2 : ∀ k l, MemLp (Q k l) 2 capVolume)
    (hW : ∀ k, _root_.KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap.OriginalWeakSpatialRowOn capBall f (D k) k)
    (hZ : ∀ k l, _root_.KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap.OriginalWeakSpatialRowOn capBall (D l) (Q k l) k) :
    let fS := actualWeightedNativeSphereRead p (fun q => w (q:E4)) f
    let dS := actualWeightedNativeSphereJet p (fun q => w (q:E4)) (actualNativeWeightXRow w) f D
    MemLp fS 4 σ ∧ (∀ k, MemLp (dS k) 4 σ) ∧ HasOriginalNativeGaugeRows fS dS ∧
      ∃ H : Fin 3 → Fin 3 → S3 → E4,
      (∀ k l, MemLp (H k l) 2 σ) ∧
      (∀ l, HasOriginalNativeGaugeRows (dS l) (fun k => H k l)) := by
  letI : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  letI : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  letI : IsFiniteMeasure capVolume := by
    change IsFiniteMeasure ((volume : Measure E₃).restrict (Metric.ball (0:E₃) (1/2)))
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall (0:E₃) (1/2)).measure_lt_top
  let W := fun q : S3 => w (q:E4)
  have hWc : Continuous W := hw.continuous.comp continuous_subtype_val
  have hWs := (subset_tsupport W).trans hws
  let fS := actualWeightedNativeSphereRead p W f
  let dS := actualWeightedNativeSphereJet p W (actualNativeWeightXRow w) f D
  obtain ⟨_,_,hLp4⟩ := actualWeightedNativeRepresentative_memLp_of_chart (Y:=E4) p 4
  have hfS4 : MemLp fS 4 σ := (hLp4 W hWc hWs f hf4).1
  have hdS4 (i : Fin 3) : MemLp (dS i) 4 σ :=
    actualWeightedNativeCapJet_memLp p w hw hws 4 f D hf4 hD4 i
  have hf2 : MemLp f 2 capVolume := hf4.mono_exponent (by norm_num)
  have hd2 (i : Fin 3) : MemLp (D i) 2 capVolume := (hD4 i).mono_exponent (by norm_num)
  refine ⟨hfS4,hdS4,actualNativeWeightedWeakCap_carries_its_original_quaternion_rows p w hw hws f D hf2 hd2 hW
    (hfS4.mono_exponent (by norm_num)) (fun i => (hdS4 i).mono_exponent (by norm_num)),?_⟩
  let α (j : Fin 3) (x : E4) := fderiv ℝ w x (X j x)
  have hα (j : Fin 3) : ContDiff ℝ ∞ (α j) :=
    (hw.fderiv_right (m:=∞) (by simp)).clm_apply (X j).contDiff
  have hαs (j : Fin 3) : tsupport (fun q : S3 => α j (q:E4)) ⊆ actualRetainedPhysicalSide p :=
    closure_minimal (actualNativeWeightXRow_support p w hw hws j) (actualRetainedPhysicalSide_isClosed p)
  have hwMD : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ W := hw.contMDiff.comp contMDiff_coe_sphere
  have hwPole := actualNativeWeight_has_zero_germ_at_omitted_pole p w hws
  have hβ (j k : Fin 3) := actualSmoothNativeVectorSheet_has_original_ambient_cutoff
    (actualNativeSmoothSupportedChart_sheet p W hwMD hwPole (actualInverseAngularCoefficient p j k)
      (actualInverseAngularCoefficient_is_smooth p j k))
  choose β hβsm hβeq using hβ
  have hβs (j k : Fin 3) : tsupport (fun q : S3 => β j k (q:E4)) ⊆ actualRetainedPhysicalSide p := by
    rw [show (fun q : S3 => β j k (q:E4)) = _ from funext (hβeq j k)]
    have h := (actualAngularFixedWeights_live_on_same_retained_cap p j k W hWc hws).2
    simpa only [actualWeightedNativeSphereRead,smul_eq_mul] using h
  let Q₀ (i j : Fin 3) := actualWeightedNativeSphereJet p (fun q => α j (q:E4)) (actualNativeWeightXRow (α j)) f D i
  let Q₁ (i j k : Fin 3) := actualWeightedNativeSphereJet p (fun q => β j k (q:E4)) (actualNativeWeightXRow (β j k)) (D k) (fun l => Q l k) i
  have hQ₀ (i j : Fin 3) : MemLp (Q₀ i j) 2 σ :=
    actualWeightedNativeCapJet_memLp p (α j) (hα j) (hαs j) 2 f D hf2 hd2 i
  have hQ₁ (i j k : Fin 3) : MemLp (Q₁ i j k) 2 σ :=
    actualWeightedNativeCapJet_memLp p (β j k) (hβsm j k) (hβs j k) 2 (D k) (fun l => Q l k) (hd2 k) (fun l => hQ2 l k) i
  let F₀ (j : Fin 3) := actualWeightedNativeSphereRead p (fun q => α j (q:E4)) f
  let F₁ (j k : Fin 3) := actualWeightedNativeSphereRead p (fun q => β j k (q:E4)) (D k)
  obtain ⟨_,_,hlp⟩ := actualWeightedNativeRepresentative_memLp_of_chart (Y:=E4) p 2
  have hF₀ (j : Fin 3) : MemLp (F₀ j) 2 σ :=
    (hlp _ ((hα j).continuous.comp continuous_subtype_val) ((subset_tsupport _).trans (hαs j)) f hf2).1
  have hF₁ (j k : Fin 3) : MemLp (F₁ j k) 2 σ :=
    (hlp _ ((hβsm j k).continuous.comp continuous_subtype_val) ((subset_tsupport _).trans (hβs j k)) (D k) (hd2 k)).1
  have he₀ (j : Fin 3) : HasOriginalNativeGaugeRows (F₀ j) (fun i => Q₀ i j) :=
    actualNativeWeightedWeakCap_carries_its_original_quaternion_rows p (α j) (hα j) (hαs j) f D hf2 hd2 hW (hF₀ j) (fun i => hQ₀ i j)
  have he₁ (j k : Fin 3) : HasOriginalNativeGaugeRows (F₁ j k) (fun i => Q₁ i j k) :=
    actualNativeWeightedWeakCap_carries_its_original_quaternion_rows p (β j k) (hβsm j k) (hβs j k) (D k) (fun l => Q l k)
      (hd2 k) (fun l => hQ2 l k) (fun l => hZ l k) (hF₁ j k) (fun i => hQ₁ i j k)
  have hFE (j : Fin 3) : dS j = fun q => F₀ j q + ∑ k : Fin 3, F₁ j k q := by
    unfold dS
    rw [actualNativeWeightedSphereJet_expands_on_true_fixed_chart_coefficients]
    funext q
    simp only [F₀,F₁,actualWeightedNativeSphereRead,hβeq,smul_eq_mul,α,actualNativeWeightXRow,Pi.add_apply]
  let H (i j : Fin 3) := fun q => Q₀ i j q + ∑ k : Fin 3, Q₁ i j k q
  refine ⟨H, fun i j => (hQ₀ i j).add (originalRoundMemLp_finite_real_sum Finset.univ 2 _ (fun k _ => hQ₁ i j k)),?_⟩
  intro j
  change HasOriginalNativeGaugeRows (dS j) (fun i => H i j)
  rw [hFE j]
  have hs := actualRoundWeakRows_of_finite_sum Finset.univ (F₁ j) (fun k i => Q₁ i j k)
    (fun k _ => hF₁ j k) (fun k _ i => hQ₁ i j k) (fun k _ => he₁ j k)
  intro i φ hφ
  let ψ (q : S3) := fderiv ℝ φ (q:E4) (X i q)
  have hφc : Continuous (fun q : S3 => φ (q:E4)) := hφ.continuous.comp continuous_subtype_val
  have hψc : Continuous ψ :=
    ((hφ.fderiv_right (m:=∞) (by simp)).continuous.comp continuous_subtype_val).clm_apply
      ((X i).continuous.comp continuous_subtype_val)
  have hR₀ : MemLp (fun q => ∑ k : Fin 3, F₁ j k q) 2 σ :=
    originalRoundMemLp_finite_real_sum Finset.univ 2 _ (fun k _ => hF₁ j k)
  have hR₁ : MemLp (fun q => ∑ k : Fin 3, Q₁ i j k q) 2 σ :=
    originalRoundMemLp_finite_real_sum Finset.univ 2 _ (fun k _ => hQ₁ i j k)
  change (∫ q : S3, φ q • H i j q ∂σ) =
    -(∫ q : S3, ψ q • (F₀ j q + ∑ k : Fin 3, F₁ j k q) ∂σ)
  simp only [H,smul_add]
  rw [integral_add (finiteSphereContinuousMul_is_actual_integrable _ hφc _ (hQ₀ i j))
      (finiteSphereContinuousMul_is_actual_integrable _ hφc _ hR₁),
    integral_add (finiteSphereContinuousMul_is_actual_integrable _ hψc _ (hF₀ j))
      (finiteSphereContinuousMul_is_actual_integrable _ hψc _ hR₀),
    he₀ j i φ hφ, hs i φ hφ]
  abel

open scoped Matrix Matrix.Norms.Elementwise

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)

local instance : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℂ))

local instance : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))

local instance : ContinuousENorm (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (ContinuousENorm (Fin 2 → Fin 2 → ℂ))

local instance : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (NormedAddCommGroup (Fin 2 → Fin 2 → ℂ))

local instance : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (NormedSpace ℝ (Fin 2 → Fin 2 → ℂ))

open _root_.KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap
  (B2818OriginalCapRead HasItsActualAlignedCapOverlap actualRelativeCapUnitary overlapVolume actual_overlap_chart_is_quasi_measure_preserving)
open _root_.KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry
  (northToSouth actualCapInverse_right originalBandDomain originalOverlapDomain originalBand_in_both_native_caps
    the_two_B2811_caps_have_their_actual_same_sphere_overlap_transition)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges (actualRoundCurvatureMass)
open _root_.KnotHolonomy.ProofExecution20261113.B2827OriginalCapCompactContinuousRepresentatives
  (the_original_cap_gauge_has_its_continuous_su2_read_on_its_compact_support)
open _root_.KnotHolonomy.ProofExecution20261113.B2827QuaternionOriginalSignedCancellation (originalReadQuaternionCLM originalEncodeQuaternionCLM)
open private su2_inv_eq_star norm_matrix_mul_le mulBoundConst mulBoundConst_pos from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
open private originalOverlap_subset_own_chart from
  KnotHolonomy.ProofExecution20261113.B2818NativeAlignedOverlapAnalyticCore




/-- No continuous representative is postulated. Apply the verified local
compact support construction to the actual B2811 selected N/S gauges;
the signed original B2818 overlap relation then holds at EVERY point of
the original smaller open belt, where both physical charts overlap. -/
private theorem actualB2818Overlap_relative_agrees_for_its_original_continuous_cap_reads
    {C K : ℝ} {B : IntrinsicOneFormCoefficients}
    (N : B2818OriginalCapRead C north B) (S : B2818OriginalCapRead C south B)
    (hO : HasItsActualAlignedCapOverlap K C B N S) :
    let band := {x : E₃ | |originalNorthHeight (actualCapChart north x)| < (1/8:ℝ)}
    ∃ (WN WS : Set E₃) (UN US : E₃ → SU2) (H : E₃ → SU2) (h₀ : SU2),
      IsOpen WN ∧ IsOpen WS ∧
      actualRetainedCoordinateSide north ⊆ WN ∧ actualRetainedCoordinateSide south ⊆ WS ∧
      Measurable UN ∧ Measurable US ∧ ContinuousOn UN WN ∧ ContinuousOn US WS ∧
      UN =ᵐ[capVolume] N.U ∧ US =ᵐ[capVolume] S.U ∧
      Set.EqOn H (actualRelativeCapUnitary UN US) band ∧
      (∀ x ∈ band, ‖(↑(H x * h₀⁻¹ : SU2) : Matrix2) - 1‖ ≤
        K * (Real.sqrt (actualRoundCurvatureMass B).toReal + (actualRoundCurvatureMass B).toReal)) := by
  let band := {x : E₃ | |originalNorthHeight (actualCapChart north x)| < (1/8:ℝ)}
  obtain ⟨_,_,H,h₀,_,_,_,_,_,hHAE,hHC,_,_,_,_,hHBound⟩ := hO
  obtain ⟨hCN,hCNsub⟩ := actualRetainedCoordinateSide_is_compact_in_original_cap north
  obtain ⟨hCS,hCSsub⟩ := actualRetainedCoordinateSide_is_compact_in_original_cap south
  obtain ⟨WN,UN,hWNo,hWNs,_,hUNM,hUNC,hUNA⟩ :=
    the_original_cap_gauge_has_its_continuous_su2_read_on_its_compact_support N _ hCN hCNsub
  obtain ⟨WS,US,hWSo,hWSs,_,hUSM,hUSC,hUSA⟩ :=
    the_original_cap_gauge_has_its_continuous_su2_read_on_its_compact_support S _ hCS hCSsub
  have hBand : IsOpen band :=
    (isOpen_lt originalHeight_continuous.abs continuous_const).preimage (actualCapChart_smooth north).continuous
  have hSmall : band ⊆ originalBandDomain north := by
    intro x hx
    change |originalNorthHeight (actualCapChart north x)| ≤ (1/8:ℝ)
    exact le_of_lt (show |originalNorthHeight (actualCapChart north x)| < (1/8:ℝ) from hx)
  have hOver : band ⊆ originalOverlapDomain north :=
    fun x hx => originalBand_in_both_native_caps (hSmall hx)
  have hNt : band ⊆ actualRetainedCoordinateSide north := by
    intro x hx
    change originalNorthHeight (actualCapChart north x) ≤ (1/8:ℝ)
    have hx' : |originalNorthHeight (actualCapChart north x)| < (1/8:ℝ) := hx
    exact (le_abs_self _).trans hx'.le
  obtain ⟨_,_,_,_,_,_,_,_,_,hTrans,_,_⟩ := the_two_B2811_caps_have_their_actual_same_sphere_overlap_transition
  have hSt : MapsTo northToSouth band (actualRetainedCoordinateSide south) := by
    intro x hx
    change ⟪(south:E4), (actualCapChart south (northToSouth x):E4)⟫_ℝ ≤ (1/8:ℝ)
    rw [(hTrans x (hOver hx)).2.1, originalSouthInner]
    have hx' : |originalNorthHeight (actualCapChart north x)| < (1/8:ℝ) := hx
    exact (neg_le_abs _).trans hx'.le
  have hNca : originalOverlapDomain north ⊆ capBall := originalOverlap_subset_own_chart (p:=north) (Or.inl rfl)
  have hSca : originalOverlapDomain south ⊆ capBall := originalOverlap_subset_own_chart (p:=south) (Or.inr rfl)
  have hA'N : UN =ᵐ[overlapVolume north] N.U := ae_mono (Measure.restrict_mono_set _ hNca) hUNA
  have heS : US =ᵐ[overlapVolume south] S.U := ae_mono (Measure.restrict_mono_set _ hSca) hUSA
  have hA'S : (fun x => US (northToSouth x)) =ᵐ[overlapVolume north] fun x => S.U (northToSouth x) :=
    actual_overlap_chart_is_quasi_measure_preserving.ae_eq_comp heS
  have heA : H =ᵐ[overlapVolume north] actualRelativeCapUnitary UN US := by
    filter_upwards [hHAE,hA'N,hA'S] with x h hN hS
    simpa only [actualRelativeCapUnitary,hN,hS] using h
  have hT : ContinuousOn northToSouth band := by
    intro x hx
    exact (hTrans x (hOver hx)).2.2.2.1.continuousAt.continuousWithinAt
  have hcRel : ContinuousOn (actualRelativeCapUnitary UN US) band := by
    have hCN' := hUNC.mono (hNt.trans hWNs)
    have hCS' := hUSC.comp hT (fun x hx => hWSs (hSt hx))
    have hInv : Continuous (fun y : SU2 => y⁻¹) := by
      have hMat : Continuous (fun y : SU2 => (↑(y⁻¹ : SU2) : Matrix2)) := by
        simpa only [su2_inv_eq_star,Function.comp_def] using
          continuous_star.comp (continuous_subtype_val : Continuous (fun y : SU2 => (y:Matrix2)))
      exact hMat.subtype_mk _
    exact hCN'.mul (hInv.comp_continuousOn hCS')
  have hEq : Set.EqOn H (actualRelativeCapUnitary UN US) band :=
    Measure.eqOn_of_ae_eq (ae_mono (Measure.restrict_mono_set _ hOver) heA) (hHC.mono hSmall) hcRel
      (by rw [hBand.interior_eq]; exact subset_closure)
  exact ⟨WN,WS,UN,US,H,h₀,hWNo,hWSo,hWNs,hWSs,hUNM,hUSM,hUNC,hUSC,hUNA,hUSA,hEq,
    fun x hx => hHBound x (hSmall hx)⟩



/-- The exact native north weight extends its genuinely prescribed scalar
step to ambient smooth coordinates. The complementary south choice is
not a level of an independently selected cutoff. -/
private def actualB2827NorthAmbientWeight (x : E4) : ℝ :=
  1-Real.smoothTransition (8 * ⟪(north:E4),x⟫_ℝ + 1/2)

private def actualB2827SouthAmbientWeight (x : E4) : ℝ :=
  Real.smoothTransition (8 * ⟪(north:E4),x⟫_ℝ + 1/2)

private theorem actualB2827NativeWeights_have_exact_smooth_reads :
    ContDiff ℝ ∞ actualB2827NorthAmbientWeight ∧
    ContDiff ℝ ∞ actualB2827SouthAmbientWeight ∧
    (∀ q : S3, actualB2827NorthAmbientWeight q = originalNorthPatchWeight q) ∧
    (∀ q : S3, actualB2827SouthAmbientWeight q = originalSouthPatchWeight q) := by
  have hs : ContDiff ℝ ∞ (fun x : E4 => 8 * ⟪(north:E4),x⟫_ℝ + 1/2) :=
    (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).add contDiff_const
  have h := Real.smoothTransition.contDiff.comp hs
  exact ⟨contDiff_const.sub h,h,fun _ => rfl,fun _ => rfl⟩

private theorem actualB2827OriginalPatchDerivative_supports_only_the_active_band
    (i : Fin 3) (q : S3) (hq : ¬ |originalNorthHeight q| < (1/8:ℝ)) :
    actualNativeWeightXRow actualB2827NorthAmbientWeight i q = 0 ∧
    actualNativeWeightXRow actualB2827SouthAmbientWeight i q = 0 := by
  have h8 := le_of_not_gt hq
  rcases (le_abs.mp h8).symm with hh|hh
  · have hlt : 8 * ⟪(north:E4),(q:E4)⟫_ℝ + 1/2 < 0 := by
      change (1/8:ℝ) ≤ -originalNorthHeight q at hh
      change 8 * originalNorthHeight q + 1/2 < 0
      linarith
    let F : E4 → ℝ := fun x => 8 * ⟪(north:E4),x⟫_ℝ + 1/2
    have hF : Continuous F := (continuous_const.mul (continuous_const.inner continuous_id)).add continuous_const
    have he : ∀ᶠ x : E4 in 𝓝 (q:E4), F x < 0 :=
      hF.continuousAt.eventually (gt_mem_nhds hlt)
    have heS : actualB2827SouthAmbientWeight =ᶠ[𝓝 (q:E4)] (fun _ : E4 => 0) :=
      he.mono (fun x hx => Real.smoothTransition.zero_of_nonpos hx.le)
    have heN : actualB2827NorthAmbientWeight =ᶠ[𝓝 (q:E4)] (fun _ : E4 => 1) := by
      filter_upwards [heS] with x hx
      change 1-actualB2827SouthAmbientWeight x = 1
      rw [hx,sub_zero]
    simp [actualNativeWeightXRow,heS.fderiv_eq,heN.fderiv_eq]
  · have hgt : 1 < 8 * ⟪(north:E4),(q:E4)⟫_ℝ + 1/2 := by
      change (1/8:ℝ) ≤ originalNorthHeight q at hh
      change 1 < 8 * originalNorthHeight q + 1/2
      linarith
    let F : E4 → ℝ := fun x => 8 * ⟪(north:E4),x⟫_ℝ + 1/2
    have hF : Continuous F := (continuous_const.mul (continuous_const.inner continuous_id)).add continuous_const
    have he : ∀ᶠ x : E4 in 𝓝 (q:E4), 1 < F x :=
      hF.continuousAt.eventually (lt_mem_nhds hgt)
    have heS : actualB2827SouthAmbientWeight =ᶠ[𝓝 (q:E4)] (fun _ : E4 => 1) :=
      he.mono (fun x hx => Real.smoothTransition.one_of_one_le hx.le)
    have heN : actualB2827NorthAmbientWeight =ᶠ[𝓝 (q:E4)] (fun _ : E4 => 0) := by
      filter_upwards [heS] with x hx
      change 1-actualB2827SouthAmbientWeight x = 0
      rw [hx,sub_self]
    simp [actualNativeWeightXRow,heS.fderiv_eq,heN.fderiv_eq]



open private actualNativeMatrixProduct_memLp_one_factor_bounded actualB2811AdjointMatrixReadCLM actualB2811AdjointMatrixReadCLM_apply from
  KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap
open private actualCapConnection_smooth from
  KnotHolonomy.ProofExecution20261113.B2811NativeScaledStereographicSlabGeometry
open private su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

private theorem actualCapGaugeGU_has_true_L4_from_its_signed_B2811_row
    {C : ℝ} {p : S3} {B : IntrinsicOneFormCoefficients}
    (N : B2818OriginalCapRead C p B)
    (hB : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i)) (j : Fin 3) :
    MemLp (⇑(N.GU j)) 4 capVolume := by
  letI : IsFiniteMeasure capVolume := by
    change IsFiniteMeasure ((volume : Measure E₃).restrict (Metric.ball (0:E₃) (1/2)))
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall (0:E₃) (1/2)).measure_lt_top
  let U (x : E₃) := (N.U x : Matrix2)
  let G (x : E₃) := matrixRead (actualCapConnection p B j x)
  let b (x : E₃) := matrixRead (N.b j x)
  have hU : AEStronglyMeasurable U capVolume :=
    (continuous_subtype_val.measurable.comp N.Umeasurable).aestronglyMeasurable
  have hu : ∀ᵐ x ∂capVolume, ‖U x‖ ≤ 1 :=
    Eventually.of_forall fun x => su2_norm_le_one _
  have hGc : Continuous G := by
    have he : G = actualB2811AdjointMatrixReadCLM ∘ actualCapConnection p B j :=
      funext fun x => (actualB2811AdjointMatrixReadCLM_apply (actualCapConnection p B j x)).symm
    rw [he]
    exact actualB2811AdjointMatrixReadCLM.continuous.comp (actualCapConnection_smooth p B hB j).continuous
  have hFill : IsCompact (Metric.closedBall (0:E₃) (1/2)) := isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := hFill.exists_bound_of_continuousOn hGc.continuousOn
  have hA4 : MemLp G 4 capVolume := MemLp.of_bound hGc.aestronglyMeasurable (max M 0)
    (by filter_upwards [ae_restrict_mem (μ := (volume : Measure E₃)) Metric.isOpen_ball.measurableSet] with x hx
        exact (hM x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _))
  have hB₀ : MemLp (fun x => N.b j x) 4 capVolume :=
    (memLp_congr_ae (N.sameFourthRepresentatives j)).mp (Lp.memLp (N.b₄ j))
  have hbRead := actualB2811AdjointMatrixReadCLM.comp_memLp' hB₀
  have hB4 : MemLp b 4 capVolume := by
    have he : b = actualB2811AdjointMatrixReadCLM ∘ (fun x => N.b j x) :=
      funext fun x => (actualB2811AdjointMatrixReadCLM_apply (N.b j x)).symm
    rw [he]
    exact hbRead
  have hA := (actualNativeMatrixProduct_memLp_one_factor_bounded hA4 hU 1 zero_le_one hu).2
  have hB := (actualNativeMatrixProduct_memLp_one_factor_bounded hB4 hU 1 zero_le_one hu).1
  refine (memLp_congr_ae ?_).mpr (hA.sub hB)
  filter_upwards [N.originalSignedRows] with x hx
  exact hx j

/-- Real continuous left multiplication by the chosen same physical gauge. -/
private def actualB2827LeftMatrixCLM (h : Matrix2) : Matrix2 →L[ℝ] Matrix2 :=
  (show Matrix2 →ₗ[ℝ] Matrix2 from
   { toFun := fun m => h*m
     map_add' := fun a b => mul_add h a b
     map_smul' := fun r a => (mul_smul_comm r h a) }).mkContinuous
    (mulBoundConst*‖h‖) (fun m => norm_matrix_mul_le h m)

private theorem actualB2827LeftMatrixCLM_apply (h m : Matrix2) :
    actualB2827LeftMatrixCLM h m = h*m := rfl

/-- Set the left constant physical gauge once. First/second signed weak rows
are transported through this exact real linear reader, not by choosing any
new first derivatives from representatives. -/
private theorem actualB2811CapGaugeQuaternion_has_same_matrix_H2_rows
    {C : ℝ} {p : S3} {B : IntrinsicOneFormCoefficients}
    (N : B2818OriginalCapRead C p B) (hB : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i))
    (u : E₃ → SU2) (hu : u =ᵐ[capVolume] N.U) (h₀ : SU2) :
    let L := originalReadQuaternionCLM.comp
      (actualB2827LeftMatrixCLM (h₀:Matrix2))
    let f := fun x => L (u x : Matrix2)
    let D := fun i x => L (N.GU i x)
    let Q := fun i j x => L (N.HU i j x)
    MemLp f 4 capVolume ∧ (∀ i, MemLp (D i) 4 capVolume) ∧ (∀ i j, MemLp (Q i j) 2 capVolume) ∧
    (∀ i, _root_.KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap.OriginalWeakSpatialRowOn capBall f (D i) i) ∧
    (∀ i j, _root_.KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap.OriginalWeakSpatialRowOn capBall (D j) (Q i j) i) := by
  letI : IsFiniteMeasure capVolume := by
    change IsFiniteMeasure ((volume : Measure E₃).restrict (Metric.ball (0:E₃) (1/2)))
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall (0:E₃) (1/2)).measure_lt_top
  let L := originalReadQuaternionCLM.comp
    (actualB2827LeftMatrixCLM (h₀:Matrix2))
  let un := fun x => (N.U x : Matrix2)
  have hU : AEStronglyMeasurable un capVolume :=
    (continuous_subtype_val.measurable.comp N.Umeasurable).aestronglyMeasurable
  have hu4 : MemLp un 4 capVolume := MemLp.of_bound hU 1 (Eventually.of_forall fun x => su2_norm_le_one _)
  have hDu (i : Fin 3) := actualCapGaugeGU_has_true_L4_from_its_signed_B2811_row N hB i
  have huA : (L ∘ un) =ᵐ[capVolume] (fun x => L (u x : Matrix2)) :=
    hu.symm.mono fun x hx => by simp [un,hx]
  refine ⟨(memLp_congr_ae huA).mp (L.comp_memLp' hu4), fun i => L.comp_memLp' (hDu i),
    fun i j => L.comp_memLp' (Lp.memLp (N.HU i j)), ?_, ?_⟩
  · intro i
    have h : OriginalIntegrableWeakSpatialRowOn capBall un (⇑(N.GU i)) i :=
      ⟨hu4.mono_exponent (by norm_num),(hDu i).mono_exponent (by norm_num),N.actualFirst i⟩
    exact actualWeakSpatialRow_ae_congr_same_chart huA Filter.EventuallyEq.rfl
      (actualIntegralWeakRow_commutes_with_fixed_real_CLM L h).2.2
  · intro i j
    have h : OriginalIntegrableWeakSpatialRowOn capBall (⇑(N.GU j)) (⇑(N.HU i j)) i :=
      ⟨(hDu j).mono_exponent (by norm_num),(Lp.memLp (N.HU i j)).mono_exponent (by norm_num),N.actualSecond i j⟩
    exact (actualIntegralWeakRow_commutes_with_fixed_real_CLM L h).2.2



/-- Actual readQ has four coordinates, each of size at most the original
entrywise Matrix norm. The fixed factor 2 follows by summing four squares;
this uses no synthetic operator norm or extra matrix-class assumption. -/
theorem actualQuaternionRead_norm_le_twice_native_entrywise (M : Matrix2) :
    ‖originalReadQuaternionCLM M‖ ≤ 2 * ‖M‖ := by
  have hg (a b : Fin 2) : ‖M a b‖ ≤ ‖M‖ := Matrix.norm_entry_le_entrywise_sup_norm M
  have h (i : Fin 4) : ‖(originalReadQuaternionCLM M) i‖ ≤ ‖M‖ := by
    fin_cases i
    · change ‖(M 0 0).re‖ ≤ ‖M‖
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm (M 0 0)).trans (hg 0 0)
    · change ‖(M 0 0).im‖ ≤ ‖M‖
      rw [Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm (M 0 0)).trans (hg 0 0)
    · change ‖(M 0 1).re‖ ≤ ‖M‖
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm (M 0 1)).trans (hg 0 1)
    · change ‖(M 0 1).im‖ ≤ ‖M‖
      rw [Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm (M 0 1)).trans (hg 0 1)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (2:ℝ) * ‖M‖)).1
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin 4, ‖M‖ ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h i) _
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring

/-- Original alignment compares the same two true gauges with the one genuine
left unitary constant. The quaternion metric bound comes from the fixed actual
linear matrix read, without comparing two independently normalized gauges. -/
private theorem actualB2818SameBeltResidual_bounds_native_quaternion_difference
    (H U V h₀ : SU2) (s : ℝ) (hH : H = U * V⁻¹)
    (hSmall : ‖(↑(H * h₀⁻¹ : SU2) : Matrix2) - 1‖ ≤ s) :
    ‖originalReadQuaternionCLM (U : Matrix2) - originalReadQuaternionCLM (↑(h₀ * V : SU2) : Matrix2)‖ ≤
      (2:ℝ) * mulBoundConst * s := by
  let L : Matrix2 →L[ℝ] E4 := originalReadQuaternionCLM
  let T : Matrix2 := ↑(H * h₀⁻¹ : SU2)
  let W : Matrix2 := ↑(h₀ * V : SU2)
  have hMul : T * W = (U : Matrix2) := by
    have h : (H * h₀⁻¹) * (h₀ * V) = U := by
      rw [hH]
      group
    exact congrArg (fun q : SU2 => (q : Matrix2)) h
  have he : (T-1)*W = (U : Matrix2)-W := by rw [sub_mul,one_mul,hMul]
  have hW : ‖W‖ ≤ 1 := su2_norm_le_one (h₀*V)
  have hST : ‖T - 1‖ ≤ s := hSmall
  have hS : 0 ≤ s := (norm_nonneg _).trans hST
  change ‖L (U : Matrix2) - L W‖ ≤ 2 * mulBoundConst * s
  rw [← map_sub, ← he]
  calc
    _ ≤ 2 * ‖(T-1)*W‖ := actualQuaternionRead_norm_le_twice_native_entrywise _
    _ ≤ 2 * (mulBoundConst*‖T-1‖*‖W‖) :=
      mul_le_mul_of_nonneg_left (norm_matrix_mul_le _ _) (by norm_num)
    _ ≤ 2 * (mulBoundConst*s*1) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hST mulBoundConst_pos.le) hW
          (norm_nonneg _) (mul_nonneg mulBoundConst_pos.le hS)) (by norm_num)
    _ = _ := by ring

private theorem actualB2827_fixed_threshold_produces_half_quaternion_denominator
    (E C : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hE1 : E ≤ 1) (hSmall : E ≤ (4*(C+1))⁻¹ ^ 2) :
    C * (Real.sqrt E + E) ≤ (1/2:ℝ) := by
  have hS : 0 ≤ Real.sqrt E := Real.sqrt_nonneg _
  have eS : E ≤ Real.sqrt E := by
    have he := (Real.sqrt_le_sqrt hE1).trans_eq Real.sqrt_one
    nlinarith [Real.sq_sqrt hE,mul_le_mul_of_nonneg_right he hS]
  have hC' : 0 < 4*(C+1) := by positivity
  have h4 : Real.sqrt E ≤ (4*(C+1))⁻¹ := by
    have h := Real.sqrt_le_sqrt hSmall
    simpa only [Real.sqrt_sq_eq_abs,abs_of_pos (inv_pos.mpr hC')] using h
  calc
    _ ≤ (C+1)*(2*Real.sqrt E) := by nlinarith [mul_le_mul_of_nonneg_left eS hC]
    _ ≤ (C+1)*(2*((4*(C+1))⁻¹)) := by gcongr
    _ = _ := by field_simp [hC'.ne']; ring


private theorem actualTwoNativeWeightedWeakRows_add
    (f g : S3 → E4) (D E : Fin 3 → S3 → E4)
    (hf : MemLp f 2 σ) (hg : MemLp g 2 σ)
    (hD : ∀ i, MemLp (D i) 2 σ) (hE : ∀ i, MemLp (E i) 2 σ)
    (hwf : HasOriginalNativeGaugeRows f D) (hwg : HasOriginalNativeGaugeRows g E) :
    HasOriginalNativeGaugeRows (f+g) (fun i => D i+E i) := by
  intro i φ hφ
  let ψ (q : S3) := fderiv ℝ φ (q:E4) (X i q)
  have hφ₀ : Continuous (fun q : S3 => φ (q:E4)) := hφ.continuous.comp continuous_subtype_val
  have hψ₀ : Continuous ψ :=
    ((hφ.fderiv_right (m:=∞) (by simp)).continuous.comp continuous_subtype_val).clm_apply
      ((X i).continuous.comp continuous_subtype_val)
  change (∫ q : S3, φ q • (D i q+E i q) ∂σ) = -(∫ q : S3, ψ q • (f q+g q) ∂σ)
  simp only [smul_add]
  rw [integral_add (finiteSphereContinuousMul_is_actual_integrable _ hφ₀ _ (hD i))
    (finiteSphereContinuousMul_is_actual_integrable _ hφ₀ _ (hE i)),
    integral_add (finiteSphereContinuousMul_is_actual_integrable _ hψ₀ _ hf)
      (finiteSphereContinuousMul_is_actual_integrable _ hψ₀ _ hg),
    hwf i φ hφ, hwg i φ hφ]
  abel

/-- Actual continuous raw quaternion blend and its two weak rows. The local
analytic inputs are the genuine N and S returned by B2818 on the same sphere;
native transitions and cutoff derivatives are retained in the actual dR. -/
private theorem actualB2827AlignedB2811Caps_give_the_same_true_raw_patch_rows
    {C K : ℝ} {B : IntrinsicOneFormCoefficients}
    (hK : 0 ≤ K) (N : B2818OriginalCapRead C north B) (S : B2818OriginalCapRead C south B)
    (hB : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B j))
    (hPair : HasItsActualAlignedCapOverlap K C B N S)
    (hE1 : (actualRoundCurvatureMass B).toReal ≤ 1)
    (hEcut : (actualRoundCurvatureMass B).toReal ≤
       (4*((2:ℝ)*mulBoundConst*K+1))⁻¹^2) :
    ∃ (UN US : E₃ → SU2) (h₀ : SU2)
      (Q : Fin 3 → Fin 3 → S3 → E4),
    let U (p : S3) := originalReadQuaternionCLM (UN (actualCapInverse north p) : Matrix2)
    let W (p : S3) := originalReadQuaternionCLM (↑(h₀ * US (actualCapInverse south p) : SU2) : Matrix2)
    let R (p : S3) := originalNorthPatchWeight p • U p + originalSouthPatchWeight p • W p
    let dN := fun i z => originalReadQuaternionCLM (N.GU i z)
    let dS := fun i z => originalReadQuaternionCLM ((h₀ : Matrix2)*S.GU i z)
    let DU := actualWeightedNativeSphereJet north originalNorthPatchWeight
        (actualNativeWeightXRow actualB2827NorthAmbientWeight)
        (fun z => originalReadQuaternionCLM (UN z : Matrix2)) dN
    let DW := actualWeightedNativeSphereJet south originalSouthPatchWeight
        (actualNativeWeightXRow actualB2827SouthAmbientWeight)
        (fun z => originalReadQuaternionCLM (↑(h₀ * US z : SU2) : Matrix2)) dS
    let D := fun i => DU i+DW i
    Measurable UN ∧ Measurable US ∧ UN =ᵐ[capVolume] N.U ∧ US =ᵐ[capVolume] S.U ∧
    Continuous R ∧ (∀ q, (1/2:ℝ) ≤ ‖R q‖) ∧
    (∀ i, MemLp (D i) 4 σ) ∧ (∀ i j, MemLp (Q i j) 2 σ) ∧
    HasOriginalNativeGaugeRows R D ∧
    (∀ j, HasOriginalNativeGaugeRows (D j) (fun i => Q i j)) ∧
    (∀ p : S3, |originalNorthHeight p| < (1/8:ℝ) →
       ‖U p-W p‖ ≤ ((2:ℝ)*mulBoundConst*K) *
         (Real.sqrt (actualRoundCurvatureMass B).toReal + (actualRoundCurvatureMass B).toReal)) := by
  obtain ⟨WN,WS,UN,US,H,h₀,hWNo,hWSo,hWNs,hWSs,hUNM,hUSM,hUNC,hUSC,hUNA,hUSA,hEq,hClose⟩ :=
    actualB2818Overlap_relative_agrees_for_its_original_continuous_cap_reads N S hPair
  obtain ⟨hNW,hSW,hNread,hSread⟩ := actualB2827NativeWeights_have_exact_smooth_reads
  let X (z : E₃) := originalReadQuaternionCLM (UN z : Matrix2)
  let Y (z : E₃) := originalReadQuaternionCLM (↑(h₀ * US z : SU2) : Matrix2)
  let U := fun p : S3 => X (actualCapInverse north p)
  let W := fun p : S3 => Y (actualCapInverse south p)
  let R := fun p : S3 => originalNorthPatchWeight p • U p + originalSouthPatchWeight p • W p
  let Cg := (2:ℝ)*mulBoundConst*K
  have hCg : 0 ≤ Cg := mul_nonneg (mul_nonneg (by norm_num) mulBoundConst_pos.le) hK
  have hNCont : ContinuousOn X WN :=
    originalReadQuaternionCLM.continuous.comp_continuousOn (continuous_subtype_val.comp_continuousOn hUNC)
  have hSCont : ContinuousOn Y WS :=
    originalReadQuaternionCLM.continuous.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn (continuousOn_const.mul hUSC))
  have hNC := actualNativeWeightedRead_continuous_across_its_original_zero_plateau
    north originalNorthPatchWeight (hNW.continuous.comp continuous_subtype_val)
    originalNorthPatchWeight_remains_on_its_actual_cap WN hWNo hWNs X hNCont
  have hSC := actualNativeWeightedRead_continuous_across_its_original_zero_plateau
    south originalSouthPatchWeight (hSW.continuous.comp continuous_subtype_val)
    originalSouthPatchWeight_remains_on_its_actual_cap WS hWSo hWSs Y hSCont
  have hR : Continuous R := hNC.add hSC
  let e := (actualRoundCurvatureMass B).toReal
  let s := Real.sqrt e + e
  have he : 0 ≤ e := ENNReal.toReal_nonneg
  have hs : Cg*s ≤ (1/2:ℝ) :=
    actualB2827_fixed_threshold_produces_half_quaternion_denominator e Cg hCg he hE1 hEcut
  have hUM (p : S3) : ‖U p‖ = 1 := by
    exact (OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume.2.2.1 _ (UN (actualCapInverse north p)).2).1
  have hWM (p : S3) : ‖W p‖ = 1 := by
    exact (OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume.2.2.1 _ (h₀*US (actualCapInverse south p)).2).1
  have hAligned (p : S3) (hp : |originalNorthHeight p| < (1/8:ℝ)) : ‖U p-W p‖ ≤ Cg*s := by
    let x := actualCapInverse north p
    have hRet : p ∈ actualRetainedPhysicalSide north := (le_abs_self _).trans (le_of_lt hp)
    obtain ⟨hNot,_⟩ := actualCapInverse_reads_on_its_own_retained_side north p hRet
    have hp' : actualCapChart north x = p := actualCapInverse_right north p hNot
    have hx : |originalNorthHeight (actualCapChart north x)| < (1/8:ℝ) := by rwa [hp']
    have hz : northToSouth x = actualCapInverse south p := by unfold northToSouth; rw [hp']
    have hH : H x = UN x * (US (actualCapInverse south p))⁻¹ := by
      simpa only [actualRelativeCapUnitary,hz] using hEq hx
    simpa only [Cg,s,mul_assoc] using actualB2818SameBeltResidual_bounds_native_quaternion_difference
      (H x) (UN x) (US (actualCapInverse south p)) h₀ (K*s) hH (hClose x hx)
  have hHalf (p : S3) : (1/2:ℝ) ≤ ‖R p‖ := by
    by_cases hp : |originalNorthHeight p| < (1/8:ℝ)
    · have ht : originalNorthPatchWeight p ∈ Icc (0:ℝ) 1 := by
        unfold originalNorthPatchWeight originalPatchWeight
        exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),sub_le_self _ (Real.smoothTransition.nonneg _)⟩
      change (1/2:ℝ) ≤ ‖originalNorthPatchWeight p • U p + originalSouthPatchWeight p • W p‖
      rw [show originalSouthPatchWeight p = 1-originalNorthPatchWeight p by
        unfold originalNorthPatchWeight originalSouthPatchWeight
        ring]
      apply actualOriginalConvexQuaternion_has_its_nonvanishing_bound (U p) (W p) _ ht (hWM p)
      exact (hAligned p hp).trans hs
    · have hZ : (1/8:ℝ) ≤ |originalNorthHeight p| := le_of_not_gt hp
      rcases (le_abs.mp hZ).symm with hLeft|hRight
      · have hOuter : originalNorthHeight p ≤ -(1/16:ℝ) := by linarith
        obtain ⟨_,_,_,_,_,_,_,hWeight,_,_,_,_⟩ := the_two_B2811_caps_have_their_actual_same_sphere_overlap_transition
        have hw := hWeight p hOuter
        norm_num [R,originalNorthPatchWeight,originalSouthPatchWeight,hw,hUM]
      · have hOuter : (1/16:ℝ) ≤ originalNorthHeight p := by linarith
        obtain ⟨_,_,_,_,_,_,_,_,hWeight,_,_,_⟩ := the_two_B2811_caps_have_their_actual_same_sphere_overlap_transition
        have hw := hWeight p hOuter
        norm_num [R,originalNorthPatchWeight,originalSouthPatchWeight,hw,hWM]
  obtain ⟨hfN,hDN,hQN,hwN,hzN⟩ :=
    actualB2811CapGaugeQuaternion_has_same_matrix_H2_rows N hB UN hUNA 1
  obtain ⟨hfS,hDS,hQS,hwS,hzS⟩ :=
    actualB2811CapGaugeQuaternion_has_same_matrix_H2_rows S hB US hUSA h₀
  -- Exact weights read by definitions on both sides; this preserves the original ordered jets.
  have hRowsN := actualWeightedCapPatch_has_its_two_native_ordered_weak_rows north
    actualB2827NorthAmbientWeight hNW originalNorthPatchWeight_remains_on_its_actual_cap _ _ _ hfN hDN hQN hwN hzN
  have hRowsS := actualWeightedCapPatch_has_its_two_native_ordered_weak_rows south
    actualB2827SouthAmbientWeight hSW originalSouthPatchWeight_remains_on_its_actual_cap _ _ _ hfS hDS hQS hwS hzS
  obtain ⟨hfn,hdn,hwn,qn,hqn,hwn₂⟩ := hRowsN
  obtain ⟨hfs,hds,hws,qs,hqs,hws₂⟩ := hRowsS
  -- The left matrix map at 1 is the identity; one exact rewrite suffices for
  -- each north weak derivative read. The south map is the same fixed h₀.
  have hOne : ((1 : SU2) : Matrix2) = (1 : Matrix2) := rfl
  have hWN : (fun q : S3 => actualB2827NorthAmbientWeight (q:E4)) = originalNorthPatchWeight :=
    funext hNread
  have hWS : (fun q : S3 => actualB2827SouthAmbientWeight (q:E4)) = originalSouthPatchWeight :=
    funext hSread
  have hYS : (fun z : E₃ => originalReadQuaternionCLM ((h₀ : Matrix2) * (US z : Matrix2))) =
      (fun z : E₃ => originalReadQuaternionCLM ((h₀ * US z : SU2) : Matrix2)) := rfl
  simp only [ContinuousLinearMap.comp_apply,actualB2827LeftMatrixCLM_apply,hOne,one_mul,hWN]
    at hfn hdn hwn hwn₂
  simp only [ContinuousLinearMap.comp_apply,actualB2827LeftMatrixCLM_apply,hYS,hWS]
    at hfs hds hws hws₂
  have hp24 : (2:ℝ≥0∞) ≤ 4 := by norm_num
  refine ⟨UN,US,h₀,fun i j => qn i j + qs i j,hUNM,hUSM,hUNA,hUSA,hR,hHalf,
    fun i => (hdn i).add (hds i),fun i j => (hqn i j).add (hqs i j),?_,?_,hAligned⟩
  · exact actualTwoNativeWeightedWeakRows_add _ _ _ _
      (hfn.mono_exponent hp24) (hfs.mono_exponent hp24)
      (fun i => (hdn i).mono_exponent hp24) (fun i => (hds i).mono_exponent hp24) hwn hws
  · intro j
    exact actualTwoNativeWeightedWeakRows_add _ _ _ _
      ((hdn j).mono_exponent hp24) ((hds j).mono_exponent hp24)
      (fun i => hqn i j) (fun i => hqs i j) (hwn₂ j) (hws₂ j)



/-- The cap and its left constant contribute exactly the same original physical
connection. Only the real transformed cap b and derivatives of the ACTUAL
weight remain. This uses the actual inverse angular c, not a rotated label. -/
private theorem actualNativeCap_original_signed_weighted_row_identity_at
    (p q : S3) (w : E4 → ℝ) (i : Fin 3) (B : IntrinsicOneFormCoefficients)
    (u : E₃ → SU2) (b : Fin 3 → E₃ → V) (GU : Fin 3 → E₃ → Matrix2) (h : SU2)
    (hRet : q ∈ actualRetainedPhysicalSide p)
    (hGU : ∀ j, GU j (actualCapInverse p q) =
      (u (actualCapInverse p q) : Matrix2) * matrixRead (actualCapConnection p B j (actualCapInverse p q)) -
        matrixRead (b j (actualCapInverse p q)) * (u (actualCapInverse p q) : Matrix2)) :
    let x := actualCapInverse p q
    let m := (↑(h * u x : SU2) : Matrix2)
    let a := matrixRead (B i q)
    let R₀ : Fin 3 → Matrix2 := fun j => (h : Matrix2) * (matrixRead (b j x) * (u x : Matrix2))
    let f : E₃ → E4 := fun z => originalReadQuaternionCLM (↑(h * u z : SU2) : Matrix2)
    let D : Fin 3 → E₃ → E4 := fun j z => originalReadQuaternionCLM ((h : Matrix2) * GU j z)
    actualWeightedNativeSphereJet p (fun q => w (q:E4)) (actualNativeWeightXRow w) f D i q =
      originalReadQuaternionCLM
        (actualNativeWeightXRow w i q • m + w (q:E4) • (m * a -
          ∑ j : Fin 3, actualInverseAngularCoefficient p i j x • R₀ j)) := by
  intro x m a R₀ f D
  obtain ⟨hp,_⟩ := actualCapInverse_reads_on_its_own_retained_side p q hRet
  have hq : actualCapChart p x = q := actualCapInverse_right p q hp
  have hA := actualPhysicalCapAngularPull_recovers_original_covector p B i x
  rw [hq] at hA
  have hM : ∑ j : Fin 3, actualInverseAngularCoefficient p i j x • matrixRead (actualCapConnection p B j x) = a := by
    calc
      _ = actualB2811AdjointMatrixReadCLM
          (∑ j : Fin 3, actualInverseAngularCoefficient p i j x • actualCapConnection p B j x) := by
        simp only [map_sum,map_smul,actualB2811AdjointMatrixReadCLM_apply]
      _ = a := by rw [hA]; exact actualB2811AdjointMatrixReadCLM_apply _
  have hP (j : Fin 3) :
      (h : Matrix2) * GU j x = m*matrixRead (actualCapConnection p B j x) - R₀ j := by
    rw [hGU j,mul_sub]
    change _ - _ = ((h : Matrix2) * (u x : Matrix2)) * matrixRead (actualCapConnection p B j x) - _
    rw [mul_assoc]
  have hSum :
      (∑ j : Fin 3, actualInverseAngularCoefficient p i j x • ((h : Matrix2) * GU j x)) =
        m*a - ∑ j : Fin 3, actualInverseAngularCoefficient p i j x • R₀ j := by
    simp only [hP,smul_sub,Finset.sum_sub_distrib,←mul_smul_comm,←Matrix.mul_sum,hM]
  change actualNativeWeightXRow w i q • originalReadQuaternionCLM m +
    w (q:E4) • ∑ j : Fin 3, actualInverseAngularCoefficient p i j x • originalReadQuaternionCLM ((h:Matrix2) * GU j x) = _
  simp only [←map_smul,←map_sum,←map_add,hSum]


private theorem actualSameRetainedCap_reads_native_ae_signed_chart_evidence
    (p : S3) {P : E₃ → Prop} (hP : ∀ᵐ x ∂capVolume, P x) :
    ∀ᵐ q ∂σ, q ∈ actualRetainedPhysicalSide p → P (actualCapInverse p q) := by
  let K := actualRetainedPhysicalSide p
  let μ := (σ).restrict K
  let ψ := actualCapInverse p
  have hψ : MeasurePreserving ψ μ (Measure.map ψ μ) :=
    ⟨actualNativeCapInverse_measurable p,rfl⟩
  have hd : Measure.map ψ μ ≤ (125:ℝ≥0∞) • capVolume :=
    actualRetainedCap_pullback_has_its_fixed_lp_domination p
  have hA : Measure.map ψ μ ≪ capVolume := Measure.absolutelyContinuous_of_le_smul hd
  have hE : P =ᵐ[capVolume] (fun _ => True) := hP.mono (fun _ hx => propext (iff_true_intro hx))
  have hPull := hψ.quasiMeasurePreserving.ae_eq_comp (hA.ae_eq hE)
  have hr : ∀ᵐ q ∂σ, q ∈ K → P (ψ q) = True :=
    (ae_restrict_iff' (actualRetainedPhysicalSide_isClosed p).measurableSet).mp hPull
  exact hr.mono fun q hq hK => Eq.mpr (hq hK) True.intro

private theorem actualCapAdjustedRep_same_signed_GU_in_original_cap
    {C : ℝ} {p : S3} {B : IntrinsicOneFormCoefficients}
    (N : B2818OriginalCapRead C p B) (U : E₃ → SU2) (hU : U =ᵐ[capVolume] N.U) :
    ∀ᵐ q ∂σ, ∀ h : q ∈ actualRetainedPhysicalSide p, ∀ j,
    N.GU j (actualCapInverse p q) =
      (U (actualCapInverse p q) : Matrix2) * matrixRead (actualCapConnection p B j (actualCapInverse p q)) -
      matrixRead (N.b j (actualCapInverse p q)) * (U (actualCapInverse p q) : Matrix2) := by
  let P (x : E₃) : Prop := ∀ j : Fin 3,
    N.GU j x = (U x : Matrix2) * matrixRead (actualCapConnection p B j x) -
               matrixRead (N.b j x) * (U x : Matrix2)
  have hp : ∀ᵐ x ∂capVolume, P x := by
    filter_upwards [hU,N.originalSignedRows] with x hx hr
    intro j
    simpa only [hx] using hr j
  exact actualSameRetainedCap_reads_native_ae_signed_chart_evidence p (P:=P) hp


private def actualNativeWeightedCapTransformedMatrices
    (p : S3) (w : S3 → ℝ) (u : E₃ → SU2) (h : SU2)
    (b : Fin 3 → E₃ → V) (i : Fin 3) (q : S3) : Matrix2 :=
  let x := actualCapInverse p q
  w q • ∑ j : Fin 3, actualInverseAngularCoefficient p i j x •
    ((h : Matrix2) * (matrixRead (b j x) * (u x : Matrix2)))

private theorem actualB2811WeightedCorrectedGaugeJet_is_ae_native_affine_row
    {C : ℝ} {p : S3} {B : IntrinsicOneFormCoefficients}
    (N : B2818OriginalCapRead C p B) (u : E₃ → SU2)
    (hu : u =ᵐ[capVolume] N.U) (h : SU2)
    (w : E4 → ℝ) (hw : ContDiff ℝ ∞ w)
    (hwK : tsupport (fun q : S3 => w (q:E4)) ⊆ actualRetainedPhysicalSide p)
    (i : Fin 3) :
    let W := fun q : S3 => w (q:E4)
    let M := fun q : S3 => (↑(h * u (actualCapInverse p q) : SU2) : Matrix2)
    let U := fun x : E₃ => originalReadQuaternionCLM (↑(h*u x : SU2) : Matrix2)
    let GU := fun j x => originalReadQuaternionCLM ((h:Matrix2)*N.GU j x)
    let T := actualNativeWeightedCapTransformedMatrices p W u h (fun j x => N.b j x) i
    (fun q => actualWeightedNativeSphereJet p W (actualNativeWeightXRow w) U GU i q) =ᵐ[σ]
      fun q => originalReadQuaternionCLM
        (actualNativeWeightXRow w i q • M q + (W q • M q) * matrixRead (B i q) - T q) := by
  intro W M U GU T
  have hN := actualCapAdjustedRep_same_signed_GU_in_original_cap N u hu
  filter_upwards [hN] with q hq
  by_cases hK : q ∈ actualRetainedPhysicalSide p
  · have H := actualNativeCap_original_signed_weighted_row_identity_at p q w i B u
      (fun j x => N.b j x) (fun j x => N.GU j x) h hK (hq hK)
    refine H.trans ?_
    congr 1
    simp only [T,actualNativeWeightedCapTransformedMatrices,W,M,smul_sub,smul_mul_assoc]
    abel
  · have hz : W q = 0 := by
      by_contra hh
      exact hK (hwK (subset_tsupport W hh))
    have hd : actualNativeWeightXRow w i q = 0 := by
      by_contra hh
      exact hK (actualNativeWeightXRow_support p w hw hwK i hh)
    have hZero : originalReadQuaternionCLM (0 : Matrix2) = 0 := map_zero _
    simp only [actualWeightedNativeSphereJet,hz,hd,T,actualNativeWeightedCapTransformedMatrices,
      zero_smul,zero_mul,zero_add,sub_zero,hZero]

private theorem actualOriginalNativePatchDeriv_two_cutoffs_add_to_zero
    (i : Fin 3) (q : S3) :
    actualNativeWeightXRow actualB2827SouthAmbientWeight i q =
      -actualNativeWeightXRow actualB2827NorthAmbientWeight i q := by
  have hs := actualB2827NativeWeights_have_exact_smooth_reads.2.1
  have hn : actualB2827NorthAmbientWeight =
      (fun _ : E4 => (1:ℝ))-actualB2827SouthAmbientWeight := rfl
  have hd := ((differentiableAt_const (1:ℝ) : DifferentiableAt ℝ (fun _ : E4 => (1:ℝ)) (q:E4)).hasFDerivAt.sub
      ((hs.differentiable (by simp) (q:E4)).hasFDerivAt)).fderiv
  unfold actualNativeWeightXRow
  simp [hn,hd,ContinuousLinearMap.sub_apply]

/-- The true native global gauged derivative has this signed residual.  Both
cap estimates use the *same* B, actual physical ordered Xi, and original h₀. -/
private theorem actualB2818SameOriginalRawPatch_signed_affine_native_derivative
    {C : ℝ} {B : IntrinsicOneFormCoefficients}
    (N : B2818OriginalCapRead C north B) (S : B2818OriginalCapRead C south B)
    (UN US : E₃ → SU2) (h₀ : SU2)
    (hUN : UN =ᵐ[capVolume] N.U) (hUS : US =ᵐ[capVolume] S.U)
    (i : Fin 3) :
    let U (q : S3) := (UN (actualCapInverse north q) : Matrix2)
    let W (q : S3) := (↑(h₀ * US (actualCapInverse south q) : SU2) : Matrix2)
    let M (q : S3) := originalNorthPatchWeight q • U q + originalSouthPatchWeight q • W q
    let R (q : S3) := originalNorthPatchWeight q • originalReadQuaternionCLM (U q) +
      originalSouthPatchWeight q • originalReadQuaternionCLM (W q)
    let DN := actualWeightedNativeSphereJet north originalNorthPatchWeight
      (actualNativeWeightXRow actualB2827NorthAmbientWeight)
      (fun x => originalReadQuaternionCLM (UN x : Matrix2)) (fun j x => originalReadQuaternionCLM (N.GU j x)) i
    let DS := actualWeightedNativeSphereJet south originalSouthPatchWeight
      (actualNativeWeightXRow actualB2827SouthAmbientWeight)
      (fun x => originalReadQuaternionCLM (↑(h₀ * US x : SU2) : Matrix2))
      (fun j x => originalReadQuaternionCLM ((h₀:Matrix2) * S.GU j x)) i
    let T (q : S3) :=
      actualNativeWeightedCapTransformedMatrices north originalNorthPatchWeight UN 1 (fun j x => N.b j x) i q +
      actualNativeWeightedCapTransformedMatrices south originalSouthPatchWeight US h₀ (fun j x => S.b j x) i q -
      actualNativeWeightXRow actualB2827NorthAmbientWeight i q • (U q-W q)
    (DN+DS) =ᵐ[σ]
      fun q => originalReadQuaternionCLM (originalEncodeQuaternionCLM (R q) * matrixRead (B i q) - T q) := by
  intro U W M R DN DS T
  obtain ⟨hN,hS,hNread,hSread⟩ := actualB2827NativeWeights_have_exact_smooth_reads
  have hOne : ((1 : SU2) : Matrix2) = (1 : Matrix2) := rfl
  have hNW : (fun q : S3 => actualB2827NorthAmbientWeight (q:E4)) = originalNorthPatchWeight :=
    funext hNread
  have hSW : (fun q : S3 => actualB2827SouthAmbientWeight (q:E4)) = originalSouthPatchWeight :=
    funext hSread
  have ha := actualB2811WeightedCorrectedGaugeJet_is_ae_native_affine_row N UN hUN 1
    actualB2827NorthAmbientWeight hN originalNorthPatchWeight_remains_on_its_actual_cap i
  have hb := actualB2811WeightedCorrectedGaugeJet_is_ae_native_affine_row S US hUS h₀
    actualB2827SouthAmbientWeight hS originalSouthPatchWeight_remains_on_its_actual_cap i
  have hEnc (q : S3) : originalEncodeQuaternionCLM (R q) = M q := by
    have h := OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume
    have hU : originalEncodeQuaternionCLM (originalReadQuaternionCLM (U q)) = U q :=
      (h.2.2.1 _ (UN (actualCapInverse north q)).2).2
    have hW : originalEncodeQuaternionCLM (originalReadQuaternionCLM (W q)) = W q :=
      (h.2.2.1 _ (h₀ * US (actualCapInverse south q)).2).2
    simp only [R,M,map_add,map_smul,hU,hW]
  filter_upwards [ha,hb] with q hqN hqS
  simp only [one_mul,hOne,hNW,hSW,hNread,hSread] at hqN hqS
  change DN q = _ at hqN
  change DS q = _ at hqS
  change DN q + DS q = _
  rw [hqN,hqS,hEnc,←map_add]
  congr 1
  simp only [M,T,U,W,actualOriginalNativePatchDeriv_two_cutoffs_add_to_zero,add_mul,smul_sub,neg_smul]
  abel


/-- A finite linear estimate for the already published actual adjoint matrix
read. Only continuity of its true real linear map at zero is used; the
chosen norm remains the native entrywise matrix norm. -/
private theorem actualOriginalAdjointMatrixRead_has_finite_native_norm_factor :
    ∃ k : ℝ, 0 < k ∧ ∀ v : V, ‖matrixRead v‖ ≤ k * ‖v‖ := by
  let L := actualB2811AdjointMatrixReadCLM
  have hL : ContinuousAt L (0 : V) := L.continuous.continuousAt
  obtain ⟨δ,hδ,hn⟩ := Metric.continuousAt_iff.mp hL 1 zero_lt_one
  let s : ℝ := δ / 2
  have hs : 0 < s := div_pos hδ (by norm_num)
  refine ⟨s⁻¹,inv_pos.mpr hs,?_⟩
  intro v
  have hV (w : V) : L w = matrixRead w := actualB2811AdjointMatrixReadCLM_apply w
  have hL0 : L (0 : V) = (0 : Matrix2) := map_zero L
  by_cases hvn : v = 0
  · have h0 : matrixRead (0 : V) = (0 : Matrix2) := (hV 0).symm.trans hL0
    calc
      ‖matrixRead v‖ = 0 := by simpa only [hvn,h0] using (norm_zero : ‖(0 : Matrix2)‖ = 0)
      _ ≤ s⁻¹ * ‖v‖ := mul_nonneg (inv_nonneg.mpr hs.le) (norm_nonneg v)
  · have hv : 0 < ‖v‖ := norm_pos_iff.mpr hvn
    let n : ℝ := ‖v‖
    let t : ℝ := s / n
    have ht : 0 < t := div_pos hs hv
    have ht' : t * n = s := div_mul_cancel₀ s hv.ne'
    have hd0 : dist (t • v) (0 : V) = t * n := calc
      _ = ‖t • v‖ := dist_zero_right _
      _ = ‖t‖ * n := norm_smul t v
      _ = _ := congrArg (fun a : ℝ => a*n) (Real.norm_of_nonneg ht.le)
    have hd : dist (t • v) (0 : V) < δ :=
      hd0.trans_lt (ht'.trans_lt (half_lt_self hδ))
    have hp : t*‖L v‖ < 1 := by
      have hi := hn hd
      have hLs : L (t • v) = t • L v := map_smul L t v
      rw [hL0,dist_zero_right,hLs,norm_smul,Real.norm_of_nonneg ht.le] at hi
      exact hi
    have hc : t*(s⁻¹*n) = 1 := calc
      _ = (t*n)*s⁻¹ := by ring
      _ = s*s⁻¹ := congrArg (fun a : ℝ => a*s⁻¹) ht'
      _ = 1 := mul_inv_cancel₀ hs.ne'
    have hBound : ‖L v‖ < s⁻¹*n := by
      apply lt_of_not_ge
      intro hBad
      have hMul : t*(s⁻¹*n) ≤ t*‖L v‖ := mul_le_mul_of_nonneg_left hBad ht.le
      rw [hc] at hMul
      exact (not_le_of_gt hp) hMul
    rw [←hV]
    exact hBound.le

private theorem actualL4_toReal_norm_bound_of_native_pointwise_domination
    {X Y Z : Type} [MeasurableSpace X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    {μ : Measure X} {f : X → Y} {g : X → Z}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g 4 μ)
    {k : ℝ} (hk : 0 ≤ k) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ k * ‖g x‖) :
    MemLp f 4 μ ∧ (eLpNorm f 4 μ).toReal ≤ k * (eLpNorm g 4 μ).toReal := by
  have hb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf h 4
  have ht : ENNReal.ofReal k * eLpNorm g 4 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top
  have hm : MemLp f 4 μ := hg.of_le_mul hf h
  refine ⟨hm,?_⟩
  have hR := ENNReal.toReal_mono ht hb
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hk] at hR

open private actualB2811_cap_mass_controls_each_real_physical_slot from
  KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap

/-- Same actual transformed row on the actual stereographic half-ball.
Use the supplied b4 representative only via its original a.e. equality,
and the true unitary values on both sides. No operator-norm instance,
nor smallness of the untransformed connection, is assumed. -/
private theorem actualCapMatrixProduct_keeps_its_original_quartic_mass_rate :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ {C : ℝ} (hC : 0 ≤ C) {p : S3} {B : IntrinsicOneFormCoefficients}
        (N : B2818OriginalCapRead C p B) (u : E₃ → SU2) (hu : Measurable u)
        (h : SU2) (j : Fin 3),
      let f := fun x => (h : Matrix2) * (matrixRead (N.b j x) * (u x : Matrix2))
      MemLp f 4 capVolume ∧ (eLpNorm f 4 capVolume).toReal ≤
        (L * C) * Real.sqrt (actualRoundCurvatureMass B).toReal := by
  obtain ⟨K,hK,hRead⟩ := actualOriginalAdjointMatrixRead_has_finite_native_norm_factor
  let L := mulBoundConst^2 * K
  have hL : 0 ≤ L := mul_nonneg (sq_nonneg _) hK.le
  refine ⟨L,hL,?_⟩
  intro C hC p B N u hu h j f
  let b : E₃ → V := N.b j
  let a : E₃ → Matrix2 := fun x => matrixRead (b x)
  let U : E₃ → Matrix2 := fun x => (u x : Matrix2)
  let H : E₃ → Matrix2 := fun _ => (h : Matrix2)
  have hb : MemLp b 4 capVolume :=
    (memLp_congr_ae (N.sameFourthRepresentatives j)).mp (Lp.memLp (N.b₄ j))
  have hbe : (eLpNorm b 4 capVolume).toReal = ‖N.b₄ j‖ := by
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (N.sameFourthRepresentatives j)).symm
  have ha : MemLp a 4 capVolume := by
    have he : a = actualB2811AdjointMatrixReadCLM ∘ b :=
      funext fun x => (actualB2811AdjointMatrixReadCLM_apply (b x)).symm
    rw [he]
    exact actualB2811AdjointMatrixReadCLM.comp_memLp' hb
  have huA : AEStronglyMeasurable U capVolume :=
    (continuous_subtype_val.measurable.comp hu).aestronglyMeasurable
  have huB : ∀ᵐ x ∂capVolume, ‖U x‖ ≤ 1 := Eventually.of_forall fun _ => su2_norm_le_one _
  have hHA : AEStronglyMeasurable H capVolume := aestronglyMeasurable_const
  have hHB : ∀ᵐ x ∂capVolume, ‖H x‖ ≤ 1 := Eventually.of_forall fun _ => su2_norm_le_one _
  have hAU := (actualNativeMatrixProduct_memLp_one_factor_bounded ha huA 1 zero_le_one huB).1
  have hF : MemLp f 4 capVolume :=
    (actualNativeMatrixProduct_memLp_one_factor_bounded hAU hHA 1 zero_le_one hHB).2
  have point (x : E₃) : ‖f x‖ ≤ L*‖b x‖ := by
    have hm := mulBoundConst_pos.le
    have hu₁ : ‖U x‖ ≤ 1 := su2_norm_le_one (u x)
    have hh₁ : ‖H x‖ ≤ 1 := su2_norm_le_one h
    have hR : ‖a x * U x‖ ≤ mulBoundConst*‖a x‖ := by
      have h := mul_le_mul_of_nonneg_left hu₁ (mul_nonneg hm (norm_nonneg (a x)))
      rw [mul_one] at h
      exact (norm_matrix_mul_le _ _).trans h
    have hL' : ‖H x * (a x * U x)‖ ≤ mulBoundConst*‖a x * U x‖ := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh₁ hm)
        (norm_nonneg (a x * U x))
      rw [mul_one] at h
      exact (norm_matrix_mul_le _ _).trans h
    change ‖H x * (a x * U x)‖ ≤ _
    calc
      _ ≤ mulBoundConst*(mulBoundConst*‖a x‖) :=
        hL'.trans (mul_le_mul_of_nonneg_left hR hm)
      _ ≤ mulBoundConst*(mulBoundConst*(K*‖b x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hRead (b x)) hm) hm
      _ = _ := by dsimp only [L]; ring
  have hn := (actualL4_toReal_norm_bound_of_native_pointwise_domination hF.aestronglyMeasurable
    hb hL (Eventually.of_forall point)).2
  have hc₄ := (actualB2811_cap_mass_controls_each_real_physical_slot hC N).2.2 j
  refine ⟨hF,?_⟩
  calc
    _ ≤ L * (eLpNorm b 4 capVolume).toReal := hn
    _ = L * ‖N.b₄ j‖ := by rw [hbe]
    _ ≤ L * (C*Real.sqrt (actualRoundCurvatureMass B).toReal) :=
      mul_le_mul_of_nonneg_left hc₄ hL
    _ = _ := by ring


private theorem actualRoundL4_sum_norm_of_true_fixed_finite_family
    {ι Y : Type} [Countable ι] [NormedAddCommGroup Y]
    (s : Finset ι) (f : ι → S3 → Y) (hf : ∀ j, MemLp (f j) 4 σ) :
    MemLp (∑ j ∈ s, f j) 4 σ ∧
      (eLpNorm (∑ j ∈ s, f j) 4 σ).toReal ≤ ∑ j ∈ s, (eLpNorm (f j) 4 σ).toReal := by
  letI : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
  have he : (fun q => ∑ j ∈ s, f j q) =ᵐ[σ] (∑ j ∈ s, f j) :=
    Eventually.of_forall fun q => by simp only [Finset.sum_apply]
  have hsum : MemLp (∑ j ∈ s, f j) 4 σ :=
    (memLp_congr_ae he).mp (originalRoundMemLp_finite_real_sum s 4 f (fun j _ => hf j))
  have hlp : hsum.toLp (∑ j ∈ s, f j) = ∑ j ∈ s, (hf j).toLp (f j) := by
    apply Lp.ext
    filter_upwards [hsum.coeFn_toLp,Lp.coeFn_finsetSum s (fun j => (hf j).toLp (f j)),
      ae_all_iff.2 (fun j => (hf j).coeFn_toLp)] with q hq hg hrep
    rw [hq,hg]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => (hrep j).symm
  refine ⟨hsum,?_⟩
  calc
    _ = ‖hsum.toLp (∑ j ∈ s, f j)‖ := (Lp.norm_toLp _ _).symm
    _ ≤ ∑ j ∈ s, ‖(hf j).toLp (f j)‖ := by rw [hlp]; exact norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun j _ => Lp.norm_toLp _ _

/-- The L4 estimate now transports the bona fide signed cap term from
the cap measure to the same native sigma, with the fixed continuous
retained weights and quantified finite slot sum. -/
private theorem actualCapWeightedOriginalDefect_has_its_quartic_mass_rate
    {C : ℝ} (hC : 0 ≤ C) (p : S3) (w : S3 → ℝ) (hw : Continuous w)
    (hSupp : tsupport w ⊆ actualRetainedPhysicalSide p) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ {B : IntrinsicOneFormCoefficients} (N : B2818OriginalCapRead C p B)
        (u : E₃ → SU2) (hu : Measurable u) (h : SU2) (i : Fin 3),
      let T := actualNativeWeightedCapTransformedMatrices p w u h (fun j x => N.b j x) i
      MemLp T 4 σ ∧ (eLpNorm T 4 σ).toReal ≤ M * Real.sqrt (actualRoundCurvatureMass B).toReal := by
  letI : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨Cc,hCc,hpull⟩ := actualWeightedNativeRepresentative_memLp_of_chart (Y:=Matrix2) p 4
  obtain ⟨L,hL,hCap⟩ := actualCapMatrixProduct_keeps_its_original_quartic_mass_rate
  let W (i j : Fin 3) (q : S3) :=
    w q * actualInverseAngularCoefficient p i j (actualCapInverse p q)
  have hW (i j : Fin 3) :
      Continuous (W i j) ∧ tsupport (W i j) ⊆ actualRetainedPhysicalSide p :=
    actualAngularFixedWeights_live_on_same_retained_cap p i j w hw hSupp
  let A (i j : Fin 3) := Cc * ‖(⟨W i j,(hW i j).1⟩ : C(S3,ℝ))‖
  have hA (i j : Fin 3) : 0 ≤ A i j := mul_nonneg hCc.le (norm_nonneg _)
  let D (i j : Fin 3) := A i j * (L*C)
  have hD (i j : Fin 3) : 0 ≤ D i j := mul_nonneg (hA i j) (mul_nonneg hL hC)
  let M := ∑ i : Fin 3, ∑ j : Fin 3, D i j
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hD i j
  refine ⟨M,hM,?_⟩
  intro B N u hu h i
  let f (j : Fin 3) (x : E₃) := (h:Matrix2) * (matrixRead (N.b j x) * (u x:Matrix2))
  let t (j : Fin 3) := actualWeightedNativeSphereRead p (W i j) (f j)
  let e := (actualRoundCurvatureMass B).toReal
  have hterm j : MemLp (t j) 4 σ ∧ (eLpNorm (t j) 4 σ).toReal ≤ D i j * Real.sqrt e := by
    have hs : Function.support (W i j) ⊆ actualRetainedPhysicalSide p :=
      (subset_tsupport _).trans (hW i j).2
    obtain ⟨hf,hfN⟩ := hCap hC N u hu h j
    obtain ⟨hm,hn⟩ := hpull (W i j) (hW i j).1 hs (f j) hf
    refine ⟨hm,?_⟩
    calc
      _ ≤ A i j * (eLpNorm (f j) 4 capVolume).toReal := hn
      _ ≤ A i j * ((L*C)*Real.sqrt e) := mul_le_mul_of_nonneg_left hfN (hA i j)
      _ = _ := by dsimp only [D]; ring
  let T := actualNativeWeightedCapTransformedMatrices p w u h (fun j x => N.b j x) i
  have hT : T = ∑ j : Fin 3, t j := by
    funext q
    simp only [T,t,W,f,actualNativeWeightedCapTransformedMatrices,actualWeightedNativeSphereRead,
      Finset.sum_apply,Finset.smul_sum,smul_smul]
  change MemLp T 4 σ ∧ (eLpNorm T 4 σ).toReal ≤ M*Real.sqrt e
  rw [hT]
  obtain ⟨hLp,hn⟩ := actualRoundL4_sum_norm_of_true_fixed_finite_family Finset.univ t (fun j => (hterm j).1)
  refine ⟨hLp,hn.trans ?_⟩
  calc
    _ ≤ ∑ j : Fin 3, D i j * Real.sqrt e := Finset.sum_le_sum fun j _ => (hterm j).2
    _ = (∑ j : Fin 3, D i j)*Real.sqrt e := (Finset.sum_mul ..).symm
    _ ≤ M*Real.sqrt e := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f:=fun k : Fin 3 => ∑ j : Fin 3, D k j)
        (fun k _ => Finset.sum_nonneg fun j _ => hD k j) (Finset.mem_univ i)) (Real.sqrt_nonneg e)


private theorem actualRoundL4_add_norm_le
    {Y : Type} [NormedAddCommGroup Y] {f g : S3 → Y}
    (hf : MemLp f 4 σ) (hg : MemLp g 4 σ) :
    (eLpNorm (f+g) 4 σ).toReal ≤ (eLpNorm f 4 σ).toReal + (eLpNorm g 4 σ).toReal := by
  have ht : eLpNorm (f+g) 4 σ ≤ eLpNorm f 4 σ + eLpNorm g 4 σ :=
    eLpNorm_add_le (μ:=σ) (f:=f) (g:=g) (by norm_num : (1:ℝ≥0∞) ≤ 4)
  have hz := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩) ht
  rwa [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at hz

private theorem actualRoundOriginalCutoffTransition_has_quartic_rate
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) (UN US : E₃ → SU2) (h₀ : SU2)
        (hUN : Measurable UN) (hUS : Measurable US)
        (hBand : ∀ q : S3, |originalNorthHeight q| < (1/8:ℝ) →
          ‖originalReadQuaternionCLM (UN (actualCapInverse north q) : Matrix2) -
            originalReadQuaternionCLM ((h₀ * US (actualCapInverse south q):SU2):Matrix2)‖ ≤
            K * (Real.sqrt e + e))
        (i : Fin 3),
      let U (q : S3) := (UN (actualCapInverse north q) : Matrix2)
      let W (q : S3) := ((h₀ * US (actualCapInverse south q):SU2):Matrix2)
      let b := fun q => actualNativeWeightXRow actualB2827NorthAmbientWeight i q • (U q-W q)
      MemLp b 4 σ ∧ (eLpNorm b 4 σ).toReal ≤ C * Real.sqrt e := by
  have hs := actualB2827NativeWeights_have_exact_smooth_reads.1
  have hdx (i : Fin 3) : Continuous (actualNativeWeightXRow actualB2827NorthAmbientWeight i) :=
    ((hs.fderiv_right (m:=∞) (by simp)).continuous.comp continuous_subtype_val).clm_apply
      ((X i).continuous.comp continuous_subtype_val)
  obtain ⟨W,hW⟩ : ∃ W : ℝ, ∀ (i : Fin 3) (q : S3),
      ‖actualNativeWeightXRow actualB2827NorthAmbientWeight i q‖ ≤ W := by
    have hi (i : Fin 3) :=
      (isCompact_univ : IsCompact (univ : Set S3)).exists_bound_of_continuousOn (hdx i).continuousOn
    choose W hW using hi
    refine ⟨∑ i : Fin 3, max (W i) 0, ?_⟩
    intro i q
    exact ((hW i q (mem_univ q)).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (f:=fun j : Fin 3 => max (W j) 0)
        (fun j _ => le_max_right _ _) (Finset.mem_univ i))
  let EN : E4 →L[ℝ] Matrix2 := originalEncodeQuaternionCLM
  let A := (W * 2) * (2*K)
  have hW₀ : 0 ≤ W := (norm_nonneg _).trans (hW 0 north)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let z : S3 → ℝ := fun _ => 1
  have hz : MemLp z 4 σ := memLp_const 1
  refine ⟨A*(eLpNorm z 4 σ).toReal,mul_nonneg hA ENNReal.toReal_nonneg,?_⟩
  intro e he he1 UN US h₀ hUN hUS hBand i U Wm b
  have he' : e ≤ Real.sqrt e := by
    have hs := (Real.sqrt_le_sqrt he1).trans_eq Real.sqrt_one
    nlinarith [Real.sq_sqrt he,mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg e)]
  have hU : AEStronglyMeasurable U σ :=
    (continuous_subtype_val.measurable.comp (hUN.comp (actualNativeCapInverse_measurable north))).aestronglyMeasurable
  have hUₛ : AEStronglyMeasurable (fun q : S3 => (US (actualCapInverse south q) : Matrix2)) σ :=
    (continuous_subtype_val.measurable.comp
      (hUS.comp (actualNativeCapInverse_measurable south))).aestronglyMeasurable
  have hWm : AEStronglyMeasurable Wm σ := by
    have he : Wm = fun q => actualB2827LeftMatrixCLM (h₀:Matrix2)
        (US (actualCapInverse south q) : Matrix2) := rfl
    rw [he]
    exact (actualB2827LeftMatrixCLM (h₀:Matrix2)).continuous.comp_aestronglyMeasurable hUₛ
  have hB : ∀ q, ‖b q‖ ≤ A * Real.sqrt e := by
    intro q
    by_cases hq : |originalNorthHeight q| < (1/8:ℝ)
    · let L : Matrix2 →L[ℝ] E4 := originalReadQuaternionCLM
      have h := OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume
      have hEq : EN (L (U q)-L (Wm q)) = U q-Wm q := by
        have h₁ : EN (L (U q)) = U q := (h.2.2.1 _ (UN (actualCapInverse north q)).2).2
        have h₂ : EN (L (Wm q)) = Wm q := (h.2.2.1 _ (h₀ * US (actualCapInverse south q)).2).2
        rw [map_sub,h₁,h₂]
      have hNW : ‖U q-Wm q‖ ≤ 2 * (K*(Real.sqrt e + e)) := by
        rw [←hEq]
        exact (B2827QuaternionOriginalSignedCancellation.actualQuaternionEncode_native_entrywise_norm_le_twice _).trans
          (mul_le_mul_of_nonneg_left (hBand q hq) (by norm_num))
      calc
        ‖b q‖ = ‖actualNativeWeightXRow actualB2827NorthAmbientWeight i q‖ * ‖U q-Wm q‖ := norm_smul _ _
        _ ≤ W * (2*(K*(Real.sqrt e+e))) :=
          mul_le_mul (hW i q) hNW (norm_nonneg _) hW₀
        _ ≤ W * (2*(K*(2*Real.sqrt e))) := by
          have hh : Real.sqrt e + e ≤ 2*Real.sqrt e := by linarith
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hK) (by norm_num)) hW₀
        _ = A * Real.sqrt e := by dsimp [A]; ring
    · have hf := (actualB2827OriginalPatchDerivative_supports_only_the_active_band i q hq).1
      simpa only [b,hf,zero_smul,norm_zero] using (mul_nonneg hA (Real.sqrt_nonneg e))
  have hb : MemLp b 4 σ := MemLp.of_bound ((hdx i).aestronglyMeasurable.smul (hU.sub hWm))
    (A * Real.sqrt e) (Eventually.of_forall hB)
  have hdom : ∀ᵐ q ∂σ, ‖b q‖ ≤ (A*Real.sqrt e)*‖z q‖ :=
    Eventually.of_forall fun q => by simpa [z] using hB q
  have hbm := (actualL4_toReal_norm_bound_of_native_pointwise_domination hb.aestronglyMeasurable hz
    (mul_nonneg hA (Real.sqrt_nonneg e)) hdom).2
  exact ⟨hb,hbm.trans_eq (by ring)⟩


private theorem actualRoundL4_three_term_sub_bound
    {Y : Type} [NormedAddCommGroup Y]
    (f g h : S3 → Y) (hf : MemLp f 4 σ) (hg : MemLp g 4 σ) (hh : MemLp h 4 σ)
    {A B C ρ : ℝ} (bf : (eLpNorm f 4 σ).toReal ≤ A*ρ)
    (bg : (eLpNorm g 4 σ).toReal ≤ B*ρ) (bh : (eLpNorm h 4 σ).toReal ≤ C*ρ) :
    MemLp (f+g-h) 4 σ ∧ (eLpNorm (f+g-h) 4 σ).toReal ≤ (A+B+C)*ρ := by
  have hmid : MemLp (f+g) 4 σ := hf.add hg
  have he : f+g-h = (f+g)+(-h) := sub_eq_add_neg _ _
  refine ⟨hmid.sub hh,?_⟩
  rw [he]
  calc
    _ ≤ (eLpNorm (f+g) 4 σ).toReal + (eLpNorm (-h) 4 σ).toReal :=
      actualRoundL4_add_norm_le hmid hh.neg
    _ = (eLpNorm (f+g) 4 σ).toReal + (eLpNorm h 4 σ).toReal := by rw [eLpNorm_neg]
    _ ≤ ((eLpNorm f 4 σ).toReal + (eLpNorm g 4 σ).toReal) + (eLpNorm h 4 σ).toReal :=
      add_le_add (actualRoundL4_add_norm_le hf hg) (le_refl (eLpNorm h 4 σ).toReal)
    _ ≤ (A*ρ+B*ρ)+C*ρ := add_le_add (add_le_add bf bg) bh
    _ = _ := by ring

/-- The two raw signed traces and their true derivative cutoff are combined
on exactly the same native Haar sphere. In particular this does not bound
the original, untransformed connection or either local gauge derivative. -/
private theorem actualB2818RawOriginalThreeDefects_have_same_native_quartic_bound
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ {B : IntrinsicOneFormCoefficients}
        (N : B2818OriginalCapRead C north B) (S : B2818OriginalCapRead C south B)
        (UN US : E₃ → SU2) (h₀ : SU2) (hUN : Measurable UN) (hUS : Measurable US)
        (he1 : (actualRoundCurvatureMass B).toReal ≤ 1)
        (hBand : ∀ q : S3, |originalNorthHeight q| < (1/8:ℝ) →
          ‖originalReadQuaternionCLM (UN (actualCapInverse north q) : Matrix2) -
            originalReadQuaternionCLM ((h₀ * US (actualCapInverse south q):SU2):Matrix2)‖ ≤
            K * (Real.sqrt (actualRoundCurvatureMass B).toReal + (actualRoundCurvatureMass B).toReal)),
      ∀ i : Fin 3,
      let U (q : S3) := (UN (actualCapInverse north q) : Matrix2)
      let W (q : S3) := ((h₀ * US (actualCapInverse south q):SU2):Matrix2)
      let T₁ := actualNativeWeightedCapTransformedMatrices north originalNorthPatchWeight UN 1
        (fun j x => N.b j x) i
      let T₂ := actualNativeWeightedCapTransformedMatrices south originalSouthPatchWeight US h₀
        (fun j x => S.b j x) i
      let T₃ := fun q => actualNativeWeightXRow actualB2827NorthAmbientWeight i q • (U q-W q)
      let T := T₁ + T₂ - T₃
      MemLp T 4 σ ∧
        (eLpNorm T 4 σ).toReal ≤ M * Real.sqrt (actualRoundCurvatureMass B).toReal := by
  have hNw : Continuous originalNorthPatchWeight :=
    actualB2827NativeWeights_have_exact_smooth_reads.1.continuous.comp continuous_subtype_val
  have hSw : Continuous originalSouthPatchWeight :=
    actualB2827NativeWeights_have_exact_smooth_reads.2.1.continuous.comp continuous_subtype_val
  obtain ⟨M₁,hM₁,hN⟩ := actualCapWeightedOriginalDefect_has_its_quartic_mass_rate
    hC north originalNorthPatchWeight hNw originalNorthPatchWeight_remains_on_its_actual_cap
  obtain ⟨M₂,hM₂,hS⟩ := actualCapWeightedOriginalDefect_has_its_quartic_mass_rate
    hC south originalSouthPatchWeight hSw originalSouthPatchWeight_remains_on_its_actual_cap
  obtain ⟨M₃,hM₃,hCut⟩ := actualRoundOriginalCutoffTransition_has_quartic_rate K hK
  refine ⟨M₁+M₂+M₃,add_nonneg (add_nonneg hM₁ hM₂) hM₃,?_⟩
  intro B N S UN US h₀ hUN hUS he1 hBand i
  let e := (actualRoundCurvatureMass B).toReal
  let T₁ : S3 → Matrix2 := actualNativeWeightedCapTransformedMatrices north originalNorthPatchWeight UN 1
    (fun j x => N.b j x) i
  let T₂ : S3 → Matrix2 := actualNativeWeightedCapTransformedMatrices south originalSouthPatchWeight US h₀
    (fun j x => S.b j x) i
  let T₃ : S3 → Matrix2 := fun q => actualNativeWeightXRow actualB2827NorthAmbientWeight i q •
    ((UN (actualCapInverse north q):Matrix2) - ((h₀ * US (actualCapInverse south q):SU2):Matrix2))
  have hn : MemLp T₁ 4 σ ∧ (eLpNorm T₁ 4 σ).toReal ≤ M₁ * Real.sqrt e := hN N UN hUN 1 i
  have hs : MemLp T₂ 4 σ ∧ (eLpNorm T₂ 4 σ).toReal ≤ M₂ * Real.sqrt e := hS S US hUS h₀ i
  have hc : MemLp T₃ 4 σ ∧ (eLpNorm T₃ 4 σ).toReal ≤ M₃ * Real.sqrt e :=
    hCut e ENNReal.toReal_nonneg he1 UN US h₀ hUN hUS hBand i
  exact actualRoundL4_three_term_sub_bound (Y:=Matrix2) T₁ T₂ T₃ hn.1 hs.1 hc.1 hn.2 hs.2 hc.2



open _root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra (Mat weakMixedTangentCurvature)
open _root_.KnotHolonomy.ProofExecution20261113.B2812NativeWeakCSAnalysis (nativeConnectionEnvelope nativeCurvatureEnvelope)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature (row3 trace3)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate (nativeNonlinearCurvatureDensity)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree (atPhysical)
open _root_.KnotHolonomy.ProofExecution20261113.B2827QuaternionOriginalSignedCancellation (actualOriginalWeakCSCurvature_is_conjugate_of_the_same_B2757_row)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPhysicalSpherePullbackHasItsActualNonabelianCurvature
  (actualNativePulledOneForm the_same_physical_sphere_pullback_has_its_actual_nonabelian_curvature_and_energy_rhs)
open private native_integrable_of_continuous native_curvatureDensity_continuous from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate

open private memLp_natural_power_as_actual_lintegral from
  KnotHolonomy.ProofExecution20261113.OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges

private theorem actualRoundNonnegativeLp_moment_is_exact_norm_power
    (n : ℕ) (hn : n ≠ 0) (u : S3 → ℝ) (hu₀ : ∀ q, 0 ≤ u q)
    (hu : MemLp u (n:ℝ≥0∞) σ) :
    Integrable (fun q => u q^n) σ ∧
      (∫ q, u q^n ∂σ) = (eLpNorm u n σ).toReal^n := by
  have h0 := memLp_natural_power_as_actual_lintegral n hn hu
  rw [Lp.norm_toLp] at h0
  have heq (q : S3) : ‖u q^n‖ₑ = ‖u q‖ₑ ^ n := by
    simp only [← ofReal_norm, Real.norm_of_nonneg (hu₀ q), Real.norm_of_nonneg (pow_nonneg (hu₀ q) _),
      ENNReal.ofReal_pow (hu₀ q)]
  have hm : Integrable (fun q => u q^n) σ := by
    have hpow : Continuous (fun x : ℝ => x^n) := continuous_id.pow n
    have ham : AEStronglyMeasurable (fun q => u q^n) σ :=
      hpow.comp_aestronglyMeasurable hu.aestronglyMeasurable
    refine ⟨ham,?_⟩
    show (∫⁻ q, ‖u q^n‖ₑ ∂σ) < ⊤
    simp only [heq,← h0]
    exact ENNReal.ofReal_lt_top
  have h1 : ENNReal.ofReal (∫ q, u q^n ∂σ) = ∫⁻ q, ‖u q‖ₑ ^ n ∂σ := by
    simpa only [Real.norm_of_nonneg (pow_nonneg (hu₀ _) _),heq] using
      ofReal_integral_norm_eq_lintegral_enorm hm
  refine ⟨hm,?_⟩
  have hh := congrArg ENNReal.toReal (h1.trans h0.symm)
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (fun q => pow_nonneg (hu₀ q) _)),
    ENNReal.toReal_ofReal (pow_nonneg ENNReal.toReal_nonneg _)] using hh

private theorem actualRoundLp4_same_sigma_controls_two_and_three
    (u : S3 → ℝ) (hu : MemLp u 4 σ) (C e : ℝ) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hb : (eLpNorm u 4 σ).toReal ≤ C * Real.sqrt e) :
    let c₂ : ℝ := (σ Set.univ ^ (1/(2:ℝ) - 1/4)).toReal
    let c₃ : ℝ := (σ Set.univ ^ (1/(3:ℝ) - 1/4)).toReal
    (eLpNorm u 2 σ).toReal ≤ (c₂*C) * Real.sqrt e ∧
      (eLpNorm u 3 σ).toReal ≤ (c₃*C) * Real.sqrt e := by
  dsimp only
  have hq (n : ℕ) (hn : n ≤ 4) (hnz : n ≠ 0) :
      (eLpNorm u n σ).toReal ≤ ((σ Set.univ ^ (1/(n:ℝ) - 1/4)).toReal*C)*Real.sqrt e := by
    have hn4 : (n:ℝ≥0∞) ≤ 4 := by exact_mod_cast hn
    have hDom := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p:=(n:ℝ≥0∞)) (q:=4) hn4 hu.aestronglyMeasurable
    rw [ENNReal.toReal_natCast, show (4:ℝ≥0∞).toReal = 4 by norm_num] at hDom
    have hc : σ Set.univ ^ (1/(n:ℝ) - 1/4) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by
        have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hnz
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hp (by exact_mod_cast hn))) (measure_ne_top _ _)
    have hM := ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_ne_top hc) hDom
    rw [ENNReal.toReal_mul] at hM
    calc
      _ ≤ _ := hM
      _ ≤ (C * Real.sqrt e) * (σ Set.univ ^ (1/(n:ℝ) - 1/4)).toReal :=
        mul_le_mul_of_nonneg_right hb ENNReal.toReal_nonneg
      _ = _ := by ring
  exact ⟨hq 2 (by norm_num) (by norm_num),hq 3 (by norm_num) (by norm_num)⟩


/-- The two actual sphere tangent slots retain the same signed curvature and
fixed Hilbert metric. The matrix entrywise norm is controlled by the genuine
continuous linear read, rather than asserted conjugation invariant. -/
private theorem originalPhysicalWeakCurvatureEnvelope_bound_point
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : ℝ) (f : Fin 3 → Fin 3 → Y) (F : Fin 3 → Fin 3 → V)
    (hf : ∀ i j, ‖F i j‖ ≤ K * ‖f i j‖) :
    (∑ i : Fin 3, ∑ j : Fin 3, ‖F i j‖)^2 ≤
      (18*K^2)*((1/2:ℝ)*∑ i : Fin 3, ∑ j : Fin 3, ‖f i j‖^2) := by
  classical
  let a (i : Fin 3) := ∑ j : Fin 3, ‖f i j‖
  have hg (b : Fin 3 → ℝ) : (∑ i, b i)^2 ≤ 3 * ∑ i, b i^2 := by
    simpa only [one_mul,one_pow, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat,mul_one] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 => (1:ℝ)) b)
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ‖F i j‖ ≤ K * ∑ i : Fin 3, a i := by
    simpa only [a, Finset.mul_sum] using
      (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hf i j)))
  have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖F i j‖ := by positivity
  have hsq : (∑ i, a i)^2 ≤ 9 * ∑ i : Fin 3, ∑ j : Fin 3, ‖f i j‖^2 := by
    calc
      _ ≤ 3 * ∑ i, (a i)^2 := hg a
      _ ≤ 3 * ∑ i : Fin 3, 3 * ∑ j : Fin 3, ‖f i j‖^2 := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun i _ => hg (fun j => ‖f i j‖))) (by norm_num)
      _ = _ := by rw [← Finset.mul_sum]; ring
  calc
    _ ≤ (K * ∑ i, a i)^2 := pow_le_pow_left₀ hnn hsum _
    _ = K^2 * (∑ i, a i)^2 := mul_pow _ _ _
    _ ≤ K^2 * (9 * ∑ i : Fin 3, ∑ j : Fin 3, ‖f i j‖^2) :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = _ := by ring

private theorem originalPhysicalNativeEnvelopeIntegral_is_same_mass
    (c : E4) (r : ℝ) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (hρ : ∀ p : S3, nativeNonlinearCurvatureDensity (actualNativePulledOneForm c r A) p =
      trace3 c A J r p)
    (hI : Integrable (nativeNonlinearCurvatureDensity (actualNativePulledOneForm c r A)) σ) :
    (∫ p, trace3 c A J r p ∂σ) = (actualRoundCurvatureMass (actualNativePulledOneForm c r A)).toReal := by
  let d := nativeNonlinearCurvatureDensity (actualNativePulledOneForm c r A)
  have he : d = trace3 c A J r := funext hρ
  have hnn (p : S3) : 0 ≤ d p := by rw [he]; unfold trace3; positivity
  have hs : 0 ≤ (∫ p, d p ∂σ) := integral_nonneg hnn
  have hdI : Integrable d σ := hI
  have hAbs (p : S3) : ‖d p‖ = d p := Real.norm_of_nonneg (hnn p)
  have hOf :
      ENNReal.ofReal (∫ p, d p ∂σ) = ∫⁻ p, ENNReal.ofReal (d p) ∂σ := by
    simpa only [← ofReal_norm, hAbs] using ofReal_integral_norm_eq_lintegral_enorm hdI
  change _ = (∫⁻ p, ENNReal.ofReal (d p) ∂σ).toReal
  rw [← hOf, ENNReal.toReal_ofReal hs,he]

end KnotHolonomy.ProofExecution20261113.B2827SameCapActualRoundWeakRows


noncomputable section
open Set Filter MeasureTheory Matrix Manifold DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SphereIntegration (E4 sphereSurfaceMeasure radialDirection radialDirection_pos_smul)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree (atPhysical encodeQ readQ gaugeRead)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree (HasOriginalNativeGaugeRows)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod (ambientConnNativeRead)
open _root_.KnotHolonomy.ProofExecution20261113.B2812ActualWeakMixedSphereAlgebra (Mat weakMixedTangentConnection weakMixedTangentCurvature weakMixedCSDensity)
open _root_.KnotHolonomy.ProofExecution20261113.B2812NativeWeakCSAnalysis (nativeConnectionEnvelope nativeCurvatureEnvelope)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakNativeSphereHasItsActualMixedChernSimonsDegree
  (OriginalSmoothShellConnection the_same_original_weak_sphere_gauge_has_its_actual_mixed_cs_degree_and_bound)
open _root_.KnotHolonomy.ProofExecution20261113.B2827OriginalNativeRoundQuaternionNormalization
open scoped ContDiff Manifold ENNReal NNReal BigOperators Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.B2827ActualPhysicalQuaternionSignedConsumer

local notation "σ" => (sphereSurfaceMeasure : Measure S3)
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

open private offOrigin native_radial_retraction_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity

/-- One original sphere, not a global off-sphere derivative assertion. -/
def actualPatchedGaugeOnPhysicalSphere (c : E4) (R : S3 → E4) (x : E4) : Mat :=
  encodeQ (smoothOriginalNormalization (R (radialDirection (x-c))))

theorem actualPatchedGauge_reads_the_same_round_original_sphere
    (c : E4) {r : ℝ} (hr : 0 < r) (R : S3 → E4) (p : S3) :
    actualPatchedGaugeOnPhysicalSphere c R (atPhysical c r (p:E4)) =
      encodeQ (smoothOriginalNormalization (R p)) := by
  rw [actualPatchedGaugeOnPhysicalSphere, atPhysical, add_sub_cancel_left,radialDirection_pos_smul r hr]

private theorem actualPatchedGauge_continuousOn_same_original_sphere
    (c : E4) {r : ℝ} (hr : 0 < r) (R : S3 → E4) (hR : Continuous R) :
    ContinuousOn (actualPatchedGaugeOnPhysicalSphere c R)
      ((atPhysical c r) '' (Metric.sphere (0:E4) 1)) := by
  have hRad : ContinuousOn radialDirection (offOrigin : Set E4) :=
    continuousOn_iff_continuous_restrict.2 native_radial_retraction_smooth.continuous
  have hm : MapsTo (fun x : E4 => x-c) ((atPhysical c r) '' (Metric.sphere (0:E4) 1)) (offOrigin : Set E4) := by
    rintro _ ⟨x,hx,rfl⟩
    change (atPhysical c r x)-c ≠ 0
    rw [atPhysical,add_sub_cancel_left]
    have hNx : ‖x‖ = 1 := by simpa only [dist_zero_right] using Metric.mem_sphere.mp hx
    exact smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (by rw [hNx]; exact one_ne_zero))
  have hqr := hRad.comp (continuous_id.sub continuous_const).continuousOn hm
  have hEnc := OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume
  exact (hEnc.2.2.2.1.continuous.comp (smoothOriginalNormalization_smooth.continuous.comp hR)).comp_continuousOn hqr

/-- Exact binary composition intended inside the final fixed-data B2827: the
same physical quaternion from A's two actual weak rows enters B2812's full
native signed degree receiver. The raw partitions and SMALL P bounds are
proved separately for the actual two original B2818 cap gauges. -/
theorem actualNormalizedOriginalRawField_has_its_same_physical_signed_degree
    (c : E4) (r : ℝ) (hr : 0 < r) (O : Set E4) (M : Fin 4 → E4 → Mat)
    (hShell : OriginalSmoothShellConnection c r O M)
    (R : S3 → E4) (D : Fin 3 → S3 → E4) (Q : Fin 3 → Fin 3 → S3 → E4)
    (hR : Continuous R) (hBound : ∀ p, (1/2:ℝ) ≤ ‖R p‖)
    (hD : ∀ i, MemLp (D i) 4 σ) (hQ : ∀ i j, MemLp (Q i j) 2 σ)
    (hW : HasOriginalNativeGaugeRows R D)
    (hW2 : ∀ j, HasOriginalNativeGaugeRows (D j) (fun i => Q i j)) :
    let g := actualPatchedGaugeOnPhysicalSphere c R
    let d := actualNormalizeFirst R D
    let q := actualNormalizeSecond R D Q
    ContinuousOn g ((atPhysical c r) '' (Metric.sphere (0:E4) 1)) ∧
    (∀ p : S3, g (atPhysical c r (p:E4)) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ i, MemLp (d i) 4 σ) ∧ (∀ i j, MemLp (q i j) 2 σ) ∧
    HasOriginalNativeGaugeRows (fun p => gaugeRead c r g p) d ∧
    (∀ j, HasOriginalNativeGaugeRows (d j) (fun i => q i j)) ∧
    ∃ (f : C(S3,S3)) (k : ℤ),
      (∀ p : S3, (f p:E4) = gaugeRead c r g p) ∧
      integralSingularHomologyMap 3 f = k •
        (LinearMap.id : integralSingularHomology 3 S3 →ₗ[ℤ] integralSingularHomology 3 S3) ∧
      let P := weakMixedTangentConnection c r M g d
      let F := weakMixedTangentCurvature c r M g
      let U := nativeConnectionEnvelope P
      let W := nativeCurvatureEnvelope F
      (∀ i, MemLp (P i) 3 σ) ∧
      Integrable (weakMixedCSDensity P F) σ ∧ (∀ i j, MemLp (F i j) 2 σ) ∧
      (∫ p : S3, weakMixedCSDensity P F p ∂σ) - ambientConnNativeRead c r M = -(k:ℝ) ∧
      |ambientConnNativeRead c r M - (k:ℝ)| ≤
        (12*(Real.sqrt (∫ p, U p^2 ∂σ)*Real.sqrt (∫ p,W p^2 ∂σ))+
          16*(∫ p,U p^3 ∂σ))/(8*Real.pi^2) := by
  obtain ⟨hContNorm,hUnit,hD4,hQ2,hG1,hG2⟩ :=
    the_same_native_round_quaternion_normalization_has_its_actual_two_weak_rows R D Q hR hBound hD hQ hW hW2
  let g := actualPatchedGaugeOnPhysicalSphere c R
  let d := actualNormalizeFirst R D
  have hCont : ContinuousOn g ((atPhysical c r) '' (Metric.sphere (0:E4) 1)) :=
    actualPatchedGauge_continuousOn_same_original_sphere c hr R hR
  have hEnc := OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume
  have hGread (p : S3) : gaugeRead c r g p = smoothOriginalNormalization (R p) := by
    change readQ (actualPatchedGaugeOnPhysicalSphere c R (atPhysical c r (p:E4))) = _
    rw [actualPatchedGauge_reads_the_same_round_original_sphere c hr R p]
    exact (hEnc.1 _).1
  have hSU (p : S3) : g (atPhysical c r (p:E4)) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    change actualPatchedGaugeOnPhysicalSphere c R (atPhysical c r (p:E4)) ∈ _
    rw [actualPatchedGauge_reads_the_same_round_original_sphere c hr R p]
    exact hEnc.2.1 _ (hUnit p)
  have hD3 (i : Fin 3) : MemLp (d i) 3 σ := (hD4 i).mono_exponent (by norm_num)
  have hw : HasOriginalNativeGaugeRows (fun p => gaugeRead c r g p) d := by
    rw [show (fun p : S3 => gaugeRead c r g p) = (fun p : S3 => smoothOriginalNormalization (R p)) from funext hGread]
    exact hG1
  obtain ⟨f,G,W,fₙ,k,hf,_,_,_,hDeg,_,hMass,_⟩ :=
    the_same_original_weak_sphere_gauge_has_its_actual_mixed_cs_degree_and_bound c r g d hr hCont hSU hD3 hw
  obtain ⟨hP3,hCurv,hI,_,hSigned,hScaled⟩ := hMass O M hShell
  exact ⟨hCont,hSU,hD4,hQ2,hw,hG2,f,k,hf,hDeg,hP3,hI,hCurv,hSigned,hScaled⟩

end KnotHolonomy.ProofExecution20261113.B2827ActualPhysicalQuaternionSignedConsumer

namespace KnotHolonomy.ProofExecution20261113.B2827QuaternionOriginalSignedCancellation

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open private unitRadial from
  KnotHolonomy.ProofExecution20261113.OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree

open private norm_matrix_mul_le su2_norm_le_one mulBoundConst mulBoundConst_pos su2_inv_eq_star from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge


/-- Because the raw derivative is readQ(encodeQ R · A − T), right
multiplication by the actual skew-adjoint row is tangent to the level sphere
of R. Its normalized derivative contributes exactly G·A and cancels from P.
The remaining matrix bound only uses the proved coordinatewise factors 2. -/
theorem originalQuaternionSignedResidual_controls_the_same_normalized_matrix_row
    (x S : E4) (v : V) (T : Matrix2) (hx : (1/2:ℝ) ≤ ‖x‖)
    (hS : S = _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.readQ
       (_root_.KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree.encodeQ x *
          matrixRead v - T)) :
    let A := matrixRead v
    let G := originalEncodeQuaternionCLM (unitRadial x)
    let D := originalEncodeQuaternionCLM (fderiv ℝ unitRadial x S)
    ‖G * A * G.conjTranspose - D * G.conjTranspose‖ ≤ (16*mulBoundConst)*‖T‖ := by
  let A := matrixRead v
  let G := originalEncodeQuaternionCLM (unitRadial x)
  let L := fderiv ℝ unitRadial x
  let U := originalReadQuaternionCLM
  let Q := originalEncodeQuaternionCLM
  have h0 : x ≠ 0 := norm_ne_zero_iff.mp (((by norm_num : (0:ℝ) < 1/2).trans_le hx).ne')
  have hUnit : ‖unitRadial x‖ = 1 := by
    unfold unitRadial
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)
  have hSU : G ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    exact (OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume).2.1 _ hUnit
  let g : _root_.KnotHolonomy.Analysis.SU2BoundaryPlane.SU2 := ⟨G,hSU⟩
  have hGstar : ‖G.conjTranspose‖ ≤ 1 := by
    rw [show G.conjTranspose = (↑(g⁻¹ : _root_.KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : Matrix2) from (su2_inv_eq_star g).symm]
    exact su2_norm_le_one _
  have hCanceled : Q (L S) = G * A - Q (L (U T)) := by
    change S = U (Q x * A - T) at hS
    rw [hS,map_sub,map_sub,map_sub]
    congr 1
    exact originalQuaternionNormalization_cancels_original_signed_A x h0 v
  have hExact : G*A*G.conjTranspose - Q (L S)*G.conjTranspose =
      Q (L (U T))*G.conjTranspose := by
    rw [hCanceled,sub_mul,sub_sub_cancel]
  change ‖G*A*G.conjTranspose - Q (L S)*G.conjTranspose‖ ≤ (16*mulBoundConst)*‖T‖
  rw [hExact]
  have h1 := actualQuaternionEncode_native_entrywise_norm_le_twice (L (U T))
  have h2 := originalQuaternionNormalization_derivative_norm_bound x (U T) hx
  have h3 := _root_.KnotHolonomy.ProofExecution20261113.B2827SameCapActualRoundWeakRows.actualQuaternionRead_norm_le_twice_native_entrywise T
  calc
    _ ≤ mulBoundConst * ‖Q (L (U T))‖ * ‖G.conjTranspose‖ := norm_matrix_mul_le _ _
    _ ≤ mulBoundConst * ‖Q (L (U T))‖ * 1 :=
      mul_le_mul_of_nonneg_left hGstar (mul_nonneg mulBoundConst_pos.le (norm_nonneg _))
    _ = mulBoundConst * ‖Q (L (U T))‖ := mul_one _
    _ ≤ mulBoundConst * (2*‖L (U T)‖) := mul_le_mul_of_nonneg_left h1 mulBoundConst_pos.le
    _ ≤ mulBoundConst * (2*(4*‖U T‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num)) mulBoundConst_pos.le
    _ ≤ mulBoundConst * (2*(4*(2*‖T‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3
        (by norm_num)) (by norm_num)) mulBoundConst_pos.le
    _ = _ := by ring

end KnotHolonomy.ProofExecution20261113.B2827QuaternionOriginalSignedCancellation


namespace KnotHolonomy.ProofExecution20261113.B2827ActualPhysicalQuaternionSignedConsumer

open _root_.KnotHolonomy.ProofExecution20261113.B2827SameCapActualRoundWeakRows
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges (actualRoundCurvatureMass)
local notation "σ" => (sphereSurfaceMeasure : Measure S3)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature (row3 trace3)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate (nativeNonlinearCurvatureDensity)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)


open _root_.KnotHolonomy.ProofExecution20261113.OriginalPhysicalSpherePullbackHasItsActualNonabelianCurvature
  (actualNativePulledOneForm)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalSelectedAnnularSpheresHaveTheirActualSmallDegreeError
  (originalPositiveFrame)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod
  (sameSmoothTangentConnectionRows ambientConnNativeRead)
open _root_.KnotHolonomy.ProofExecution20261113.B2827QuaternionOriginalSignedCancellation
open _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open private connEval scaledFrameVec from
  KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod
open private unitRadial from
  KnotHolonomy.ProofExecution20261113.OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree
open private mulBoundConst mulBoundConst_pos from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

private theorem actualB2812_ambient_shell_is_same_original_read
    (c : E4) (r : ℝ) (O : Set E4) (A : Fin 4 → E4 → V)
    (hO : IsOpen O) (hp : ∀ p : S3, atPhysical c r (p:E4) ∈ O)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) O) :
    OriginalSmoothShellConnection c r O (fun j x => matrixRead (A j x)) := by
  refine ⟨hO,hp,?_⟩
  intro j
  obtain ⟨L,_,hL,_,_,_⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hEq : (fun x => matrixRead (A j x)) = L ∘ A j := funext fun x => (hL _).symm
  change ContDiffOn ℝ ∞ (fun x => matrixRead (A j x)) O
  rw [hEq]
  exact L.contDiff.comp_contDiffOn (hA j)

private theorem actualB2812_connection_row_is_same_original_B2757
    (c : E4) (r : ℝ) (A : Fin 4 → E4 → V) (i : Fin 3) (q : S3) :
    sameSmoothTangentConnectionRows originalPositiveFrame c r (fun j x => matrixRead (A j x)) i q =
      matrixRead (actualNativePulledOneForm c r A i q) := by
  obtain ⟨L,_,hL,_,_,_⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  simp only [sameSmoothTangentConnectionRows, connEval, scaledFrameVec, originalPositiveFrame,
    actualNativePulledOneForm, OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.frame3,
    ←hL,map_sum,map_smul]
  rfl

private theorem actualB2827_quartic_normalized_P_from_true_same_signed_defect
    (c : E4) (r : ℝ) (hr : 0 < r) (A : Fin 4 → E4 → V)
    (R : S3 → E4) (D : Fin 3 → S3 → E4) (T : Fin 3 → S3 → Mat)
    (hR : ∀ q, (1/2:ℝ) ≤ ‖R q‖)
    (hT : ∀ i, MemLp (T i) 4 σ)
    (hSigned : ∀ i, D i =ᵐ[σ] fun q => originalReadQuaternionCLM
      (originalEncodeQuaternionCLM (R q) * matrixRead (actualNativePulledOneForm c r A i q)-T i q))
    (e M : ℝ) (hM : 0 ≤ M)
    (hB : ∀ i, (eLpNorm (T i) 4 σ).toReal ≤ M * Real.sqrt e)
    (hPreMeas : ∀ i, AEStronglyMeasurable
      (weakMixedTangentConnection c r (fun j x => matrixRead (A j x))
        (actualPatchedGaugeOnPhysicalSphere c R) (actualNormalizeFirst R D) i) σ) :
    let P := weakMixedTangentConnection c r (fun j x => matrixRead (A j x))
        (actualPatchedGaugeOnPhysicalSphere c R) (actualNormalizeFirst R D)
    let K := 16*mulBoundConst
    (∀ i, MemLp (P i) 4 σ) ∧
      ∀ i, (eLpNorm (P i) 4 σ).toReal ≤ (K*M)*Real.sqrt e := by
  intro P K
  have hK : 0 ≤ K := mul_nonneg (by norm_num) mulBoundConst_pos.le
  have hP (i : Fin 3) : ∀ᵐ q ∂σ, ‖P i q‖ ≤ K * ‖T i q‖ := by
    filter_upwards [hSigned i] with q hq
    have hQ : (1/4:ℝ) < ‖R q‖ := (by norm_num : (1/4:ℝ) < 1/2).trans_le (hR q)
    have hN := smoothOriginalNormalization_derivative_is_original hQ
    have hV := smoothOriginalNormalization_is_original hQ
    have hB0 := actualB2812_connection_row_is_same_original_B2757 c r A i q
    simp only [P,weakMixedTangentConnection,actualNormalizeFirst,
      actualPatchedGauge_reads_the_same_round_original_sphere c hr R q,hB0,hV,hN]
    exact originalQuaternionSignedResidual_controls_the_same_normalized_matrix_row (R q) (D i q)
      (actualNativePulledOneForm c r A i q) (T i q) (hR q) hq
  have hh (i : Fin 3) := B2827SameCapActualRoundWeakRows.actualL4_toReal_norm_bound_of_native_pointwise_domination
    (hPreMeas i) (hT i) hK (hP i)
  refine ⟨fun i => (hh i).1,?_⟩
  intro i
  exact (((hh i).2).trans (mul_le_mul_of_nonneg_left (hB i) hK)).trans_eq (by ring)


private theorem actualOriginalMatrixRowsQuartic_envelope_on_same_sigma
    (P : Fin 3 → S3 → Mat) (hP : ∀ i, MemLp (P i) 4 σ)
    (e C : ℝ) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hPb : ∀ i, (eLpNorm (P i) 4 σ).toReal ≤ C * Real.sqrt e) :
    let U := nativeConnectionEnvelope P
    let c₂ : ℝ := (σ Set.univ ^ (1/(2:ℝ) - 1/4)).toReal
    let c₃ : ℝ := (σ Set.univ ^ (1/(3:ℝ) - 1/4)).toReal
    Real.sqrt (∫ q, U q ^ 2 ∂σ) ≤ c₂*(3*C)*Real.sqrt e ∧
      (∫ q, U q ^ 3 ∂σ) ≤ (c₃*(3*C))^3 * (Real.sqrt e)^3 := by
  intro U c₂ c₃
  let d (i : Fin 3) (q : S3) := ‖P i q‖
  have hd (i : Fin 3) : MemLp (d i) 4 σ := (hP i).norm
  have hU : U = ∑ i : Fin 3, d i := by funext q; simp [U,d,nativeConnectionEnvelope, Finset.sum_apply]
  have hU4 : MemLp U 4 σ := by
    rw [hU]
    exact (actualRoundL4_sum_norm_of_true_fixed_finite_family Finset.univ d hd).1
  have hUn : ∀ q, 0 ≤ U q := fun q => Finset.sum_nonneg (fun i _ => norm_nonneg (P i q))
  have hUb : (eLpNorm U 4 σ).toReal ≤ (3*C) * Real.sqrt e := by
    rw [hU]
    refine ((actualRoundL4_sum_norm_of_true_fixed_finite_family Finset.univ d hd).2).trans ?_
    have hSlot (i : Fin 3) : (eLpNorm (d i) 4 σ).toReal ≤ C * Real.sqrt e := by
      change (eLpNorm (fun q => ‖P i q‖) 4 σ).toReal ≤ _
      rw [eLpNorm_norm _ (hP i).aestronglyMeasurable]
      exact hPb i
    calc
      _ ≤ ∑ i : Fin 3, C * Real.sqrt e := by
        simp only [Fin.sum_univ_three]
        linarith only [hSlot 0,hSlot 1,hSlot 2]
      _ = _ := by simp [mul_assoc]
  obtain ⟨h₂,h₃⟩ := actualRoundLp4_same_sigma_controls_two_and_three U hU4 (3*C) e (by positivity) he hUb
  obtain ⟨_,hm₂⟩ := actualRoundNonnegativeLp_moment_is_exact_norm_power 2 (by decide) U hUn
    (hU4.mono_exponent (by norm_num))
  obtain ⟨_,hm₃⟩ := actualRoundNonnegativeLp_moment_is_exact_norm_power 3 (by decide) U hUn
    (hU4.mono_exponent (by norm_num))
  constructor
  · rw [hm₂,Real.sqrt_sq ENNReal.toReal_nonneg]
    exact h₂
  · rw [hm₃, ←mul_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg h₃ _

/-- The exact curvature-envelope bound coming from nine original ordered
curvature rows on the same radius. The Yang–Mills density still has its half. -/
private theorem actualOriginalMatrixRows_L2_envelope_from_physical_curvature
    (c : E4) (r : ℝ) (O : Set E4) (A : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V)
    (K : ℝ) (hK : 0 ≤ K) (hRead : ∀ v : V, ‖matrixRead v‖ ≤ K * ‖v‖)
    (hO : IsOpen O) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O)
    (hp : ∀ p : S3, atPhysical c r (p:E4) ∈ O)
    (hJ : ∀ p : S3, ∀ i j : Fin 4, J i j (atPhysical c r (p:E4)) =
      fderiv ℝ (A j) (atPhysical c r (p:E4)) (S4StereographicMetric.basis i))
    (g : E4 → Mat) (hSU : ∀ p : S3,
      g (atPhysical c r (p:E4)) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hρ : ∀ p : S3, nativeNonlinearCurvatureDensity (actualNativePulledOneForm c r A) p = trace3 c A J r p)
    (hI : Integrable (nativeNonlinearCurvatureDensity (actualNativePulledOneForm c r A)) σ)
    (hF : ∀ i j, MemLp (weakMixedTangentCurvature c r (fun a x => matrixRead (A a x)) g i j) 2 σ) :
    let F := weakMixedTangentCurvature c r (fun a x => matrixRead (A a x)) g
    let W := nativeCurvatureEnvelope F
    Real.sqrt (∫ p, W p ^ 2 ∂σ) ≤ (Real.sqrt 18 * K) *
      Real.sqrt (actualRoundCurvatureMass (actualNativePulledOneForm c r A)).toReal := by
  intro F W
  have hRow (q : S3) (i j : Fin 3) :
      ‖F i j q‖ ≤ K * ‖row3 c A J r q i j‖ := by
    have h := actualOriginalWeakCSCurvature_is_conjugate_of_the_same_B2757_row c r O hO A J hA q
      (hp q) (hJ q) g (hSU q) i j
    change F i j q = _ at h
    rw [h]
    let U : SU2 := ⟨g (atPhysical c r (q:E4)),hSU q⟩
    have hd := hRead (actualAd U (row3 c A J r q i j))
    exact hd.trans_eq (by rw [(actualAd U).norm_map])
  have hPt (q : S3) : W q ^ 2 ≤ (18*K^2)*trace3 c A J r q := by
    exact originalPhysicalWeakCurvatureEnvelope_bound_point K (fun i j => row3 c A J r q i j)
      (fun i j => F i j q) (hRow q)
  have ha (i : Fin 3) : MemLp (fun q => ∑ j : Fin 3, ‖F i j q‖) 2 σ :=
    originalRoundMemLp_finite_real_sum Finset.univ 2 (fun j q => ‖F i j q‖) (fun j _ => (hF i j).norm)
  have hW : MemLp W 2 σ :=
    originalRoundMemLp_finite_real_sum Finset.univ 2 (fun i q => ∑ j : Fin 3, ‖F i j q‖) (fun i _ => ha i)
  have hWn (q : S3) : 0 ≤ W q := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  obtain ⟨hW2,_⟩ := actualRoundNonnegativeLp_moment_is_exact_norm_power 2 (by decide) W hWn hW
  have hρi : Integrable (trace3 c A J r) σ := (funext hρ) ▸ hI
  have hb := integral_mono hW2 (hρi.const_mul (18*K^2)) hPt
  have hEq := originalPhysicalNativeEnvelopeIntegral_is_same_mass c r A J hρ hI
  rw [integral_const_mul,hEq] at hb
  calc
    _ ≤ Real.sqrt ((18*K^2)*(actualRoundCurvatureMass (actualNativePulledOneForm c r A)).toReal) :=
      Real.sqrt_le_sqrt hb
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (18:ℝ)*K^2),Real.sqrt_mul (by norm_num : 0 ≤ (18:ℝ)),
        Real.sqrt_sq hK]

end KnotHolonomy.ProofExecution20261113.B2827ActualPhysicalQuaternionSignedConsumer


namespace KnotHolonomy.ProofExecution20261113.OriginalFixedRoundSphereSmallCurvatureHasItsTrueGlobalGaugeAndSignedChernSimons

open _root_.KnotHolonomy.ProofExecution20261113.B2827SameCapActualRoundWeakRows
open _root_.KnotHolonomy.ProofExecution20261113.B2827ActualPhysicalQuaternionSignedConsumer
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open _root_.KnotHolonomy.ProofExecution20261113.B2827OriginalNativeRoundQuaternionNormalization
  (actualNormalizeFirst actualNormalizeSecond)
open _root_.KnotHolonomy.ProofExecution20261113.B2827QuaternionOriginalSignedCancellation
  (originalEncodeQuaternionCLM originalReadQuaternionCLM actualOriginalSignedErrorBoundLinearInMass)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPhysicalSpherePullbackHasItsActualNonabelianCurvature
  (the_same_physical_sphere_pullback_has_its_actual_nonabelian_curvature_and_energy_rhs)
open private native_integrable_of_continuous native_curvatureDensity_continuous from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate
open private mulBoundConst mulBoundConst_pos from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

local notation "σ" => (sphereSurfaceMeasure : Measure S3)

theorem the_same_actual_small_curvature_sphere_has_its_global_weak_h2_gauge_and_signed_cs :
    ExpectedWholeB2827 := by
  obtain ⟨ε₀,C₀,K,hε₀,hC₀,hK,chooseGauges⟩ :=
    _root_.KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap.the_same_original_B2811_caps_supply_their_actual_aligned_relative_overlap
  let K₀ := (2:ℝ) * mulBoundConst * K
  have hK₀ : 0 ≤ K₀ := mul_nonneg (mul_nonneg (by norm_num) mulBoundConst_pos.le) hK.le
  let τ := (4*(K₀+1))⁻¹
  have hτ : 0 < τ := inv_pos.mpr (by positivity)
  let ε := min (ε₀/2) (min 1 τ)
  have hε : 0 < ε := lt_min (half_pos hε₀) (lt_min zero_lt_one hτ)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hετ : ε ≤ τ := (min_le_right _ _).trans (min_le_right _ _)
  have hε₀' : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  obtain ⟨H,hH,defectBound⟩ := actualB2818RawOriginalThreeDefects_have_same_native_quartic_bound hC₀.le hK₀
  let KP := (16*mulBoundConst)*H
  let c₂ : ℝ := (σ Set.univ ^ (1/(2:ℝ) - 1/4)).toReal
  let c₃ : ℝ := (σ Set.univ ^ (1/(3:ℝ) - 1/4)).toReal
  let C₂ := c₂*(3*KP)
  let C₃ := (c₃*(3*KP))^3
  obtain ⟨KF,hKF,hReadF⟩ := actualOriginalAdjointMatrixRead_has_finite_native_norm_factor
  let CF := Real.sqrt 18 * KF
  let CE := (12*C₂*CF+16*C₃)/(8*Real.pi^2)
  have hKP : 0 ≤ KP := mul_nonneg (mul_nonneg (by norm_num) mulBoundConst_pos.le) hH
  have h₂ : 0 ≤ C₂ := by dsimp only [C₂,c₂]; positivity
  have h₃ : 0 ≤ C₃ := by dsimp only [C₃,c₃]; positivity
  have hF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCE : 0 ≤ CE := by dsimp [CE]; positivity
  let C := 1+C₂+C₃+CF+CE
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨ε,C,hε,hC,?_⟩
  intro c r O A J hr hO hSphere hA hJ B E hE
  have hE' : E < ENNReal.ofReal (ε₀^2) := hE.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε₀)).2
      (pow_lt_pow_left₀ hε₀' hε.le (by norm_num : 2 ≠ 0)))
  have he : 0 ≤ E.toReal := ENNReal.toReal_nonneg
  have heε : E.toReal ≤ ε^2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
    rwa [ENNReal.toReal_ofReal (sq_nonneg ε)] at h
  have he1 : E.toReal ≤ 1 := heε.trans (by simpa only [one_pow] using pow_le_pow_left₀ hε.le hε1 2)
  have heτ : E.toReal ≤ τ^2 := heε.trans (pow_le_pow_left₀ hε.le hετ _)
  obtain ⟨_,_,_,_,h2757⟩ :=
    the_same_physical_sphere_pullback_has_its_actual_nonabelian_curvature_and_energy_rhs
  obtain ⟨hB,_,hρ,_,_⟩ := h2757 c r O A J hr hO hSphere hA hJ
  have hI := native_integrable_of_continuous (native_curvatureDensity_continuous B hB)
  have hShell := actualB2812_ambient_shell_is_same_original_read c r O A hO hSphere hA
  obtain ⟨N,S,hNS⟩ := chooseGauges B hB hE'
  obtain ⟨UN,US,h₀,Q,hUN,hUS,haUN,haUS,hR,hHalf,hD,hQ,hrow,hrow₂,hover⟩ :=
    actualB2827AlignedB2811Caps_give_the_same_true_raw_patch_rows hK.le N S hB hNS he1 heτ
  let U (p : S3) := (UN (actualCapInverse north p) : Matrix2)
  let W (p : S3) := ((h₀ * US (actualCapInverse south p):SU2):Matrix2)
  let R (p : S3) := originalNorthPatchWeight p • originalReadQuaternionCLM (U p) +
    originalSouthPatchWeight p • originalReadQuaternionCLM (W p)
  let DN := actualWeightedNativeSphereJet north originalNorthPatchWeight
    (actualNativeWeightXRow actualB2827NorthAmbientWeight)
    (fun z => originalReadQuaternionCLM (UN z : Matrix2))
    (fun j x => originalReadQuaternionCLM (N.GU j x))
  let DS := actualWeightedNativeSphereJet south originalSouthPatchWeight
    (actualNativeWeightXRow actualB2827SouthAmbientWeight)
    (fun z => originalReadQuaternionCLM ((h₀*US z:SU2):Matrix2))
    (fun j x => originalReadQuaternionCLM ((h₀:Matrix2) * S.GU j x))
  let D := fun i => DN i + DS i
  let T (i : Fin 3) (p : S3) :=
    actualNativeWeightedCapTransformedMatrices north originalNorthPatchWeight UN 1 (fun j x => N.b j x) i p +
    actualNativeWeightedCapTransformedMatrices south originalSouthPatchWeight US h₀ (fun j x => S.b j x) i p -
    actualNativeWeightXRow actualB2827NorthAmbientWeight i p • (U p-W p)
  have hSigned (i : Fin 3) : D i =ᵐ[σ] fun p => originalReadQuaternionCLM
      (originalEncodeQuaternionCLM (R p) * matrixRead (B i p) - T i p) :=
    actualB2818SameOriginalRawPatch_signed_affine_native_derivative N S UN US h₀ haUN haUS i
  have hT (i : Fin 3) : MemLp (T i) 4 σ ∧ (eLpNorm (T i) 4 σ).toReal ≤ H * Real.sqrt E.toReal :=
    defectBound N S UN US h₀ hUN hUS he1 hover i
  obtain ⟨hg,hSU,hD4,hQ2,hw₁,hw₂,f,k,hf,hdeg,hP3,hint,hFlp,hCS,hloss⟩ :=
    actualNormalizedOriginalRawField_has_its_same_physical_signed_degree c r hr O
      (fun j x => matrixRead (A j x)) hShell R D Q hR hHalf hD hQ hrow hrow₂
  let g := actualPatchedGaugeOnPhysicalSphere c R
  let d := actualNormalizeFirst R D
  let q := actualNormalizeSecond R D Q
  let P := weakMixedTangentConnection c r (fun j x => matrixRead (A j x)) g d
  let F := weakMixedTangentCurvature c r (fun j x => matrixRead (A j x)) g
  let CSp := fun (k : ℤ) => ambientConnNativeRead c r (fun j x => matrixRead (A j x)) - (k:ℝ)
  obtain ⟨hP4,hPn⟩ := actualB2827_quartic_normalized_P_from_true_same_signed_defect c r hr A R D T hHalf
    (fun i => (hT i).1) hSigned E.toReal H hH (fun i => (hT i).2) (fun i => (hP3 i).aestronglyMeasurable)
  obtain ⟨hU₂,hU₃⟩ := actualOriginalMatrixRowsQuartic_envelope_on_same_sigma P hP4 E.toReal KP hKP he hPn
  have hV₂ := actualOriginalMatrixRows_L2_envelope_from_physical_curvature c r O A J KF hKF.le hReadF
    hO hA hSphere hJ g hSU hρ hI hFlp
  have hlin : |CSp k| ≤ CE * E.toReal :=
    actualOriginalSignedErrorBoundLinearInMass h₂ h₃ hF he he1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      hU₂ hU₃ hV₂ hloss
  have hC₂ : C₂ ≤ C := by
    calc
      C₂ ≤ 1 + C₂ := le_add_of_nonneg_left (by norm_num)
      _ ≤ 1 + C₂ + C₃ := le_add_of_nonneg_right h₃
      _ ≤ 1 + C₂ + C₃ + CF := le_add_of_nonneg_right hF
      _ ≤ C := le_add_of_nonneg_right hCE
  have hC₃ : C₃ ≤ C := by
    calc
      C₃ ≤ 1 + C₂ + C₃ := le_add_of_nonneg_left (add_nonneg (by norm_num) h₂)
      _ ≤ 1 + C₂ + C₃ + CF := le_add_of_nonneg_right hF
      _ ≤ C := le_add_of_nonneg_right hCE
  refine ⟨g,d,q,f,k,hg,hSU,hD4,hQ2,hw₁,hw₂,hf,hdeg,hP4,hFlp,hint,?_,?_,?_,hCS,?_⟩
  · exact hU₂.trans (mul_le_mul_of_nonneg_right hC₂ (Real.sqrt_nonneg _))
  · exact hU₃.trans (mul_le_mul_of_nonneg_right hC₃ (pow_nonneg (Real.sqrt_nonneg _) _))
  · exact hV₂.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.sqrt_nonneg _))
  · exact hlin.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) he)

end KnotHolonomy.ProofExecution20261113.OriginalFixedRoundSphereSmallCurvatureHasItsTrueGlobalGaugeAndSignedChernSimons
