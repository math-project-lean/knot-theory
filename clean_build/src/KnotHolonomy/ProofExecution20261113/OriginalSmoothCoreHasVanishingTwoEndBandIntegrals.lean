import KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasItsActualUncutSpatialDifference
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Set Filter Function Bundle MeasureTheory Manifold
open scoped _root_.Topology ENNReal BigOperators ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalPerturbationGradientBochnerBridge
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open Pro002Resume.OriginalEndSmoothMap

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDRegularSourcePRO002NativeEndTensorFrameNorm
open OriginalASDRegularSourcePRO002NativeEndSpatialTangent
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDPerturbedCoreHasItsActualEndRestrictions
open Pro002Resume.OriginalEndJointRankOneCoefficients


open OriginalSmoothCoreHasItsActualUncutSpatialDifference
open private uncut_signed_curvature_transport from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasVanishingTwoEndBandIntegrals

universe u

private theorem vanishing_bands {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 1) volume) :
    Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), g s) atTop (𝓝 0) := by
  let f := (Ioi (1 : ℝ)).indicator g
  let F := fun (r : ℝ) => (Ioc r (r+1)).indicator f
  have hf : Integrable f volume := hg.integrable_indicator measurableSet_Ioi
  have hlim : Tendsto (fun r : ℝ => ∫ s, F r s) atTop (𝓝 (∫ _s : ℝ, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun s => ‖f s‖)
    · exact Eventually.of_forall fun r => (hf.indicator measurableSet_Ioc).aestronglyMeasurable
    · refine Eventually.of_forall fun r => Eventually.of_forall fun s => ?_
      by_cases h : s ∈ Ioc r (r+1) <;> simp [F,h]
    · exact hf.norm
    · refine Eventually.of_forall fun s => ?_
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop s] with r hr
      exact (indicator_of_notMem (show s ∉ Ioc r (r+1) from fun hs => hr.not_gt hs.1) f).symm
  rw [integral_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  unfold F
  rw [integral_indicator measurableSet_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  exact indicator_of_mem (show s ∈ Ioi (1 : ℝ) from hr.trans_lt hs.1) g

theorem the_actual_smooth_core_has_vanishing_joint_curvature_and_baseline_unit_bands :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (bd : ASDReference.BoundaryConnections (K := K)), S.boundary = bd →
    ∀ (a : ActualCore S) (R : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a))
      (A : ASDConfiguration.SmoothSU2Connection S.bundle) (F : ASDClosedGraph.TwoForm S.bundle),
    sameNativeSmoothPrototype S a A F →
    ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) →
      let β := fun e (q : ℝ × EndBase K e) =>
        if ht : 1 < q.1 then
          formRows ν (R.connection e ⟨q.1,zero_lt_one.trans ht⟩ ht) q.2 -
            formRows ν (bd e) q.2
        else 0
      let density := fun e (q : ℝ × EndBase K e) =>
        ‖readOriginalFullCurvature S F (c e (endTimeCylinder K e q)).val‖^2 / (2 : ℝ)
      let D := fun e (s : ℝ) =>
        ∫ y, density e (s,y) + ‖β e (s,y)‖^2 ∂endBaseVolume K ν e
      (∀ e, Integrable (density e) (uncutRealTimeProduct K ν e) ∧
        MemLp (β e) 2 (uncutRealTimeProduct K ν e) ∧
        IntegrableOn (D e) (Ioi 1) volume ∧
        Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D e s) atTop (𝓝 0)) ∧
      Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D false s + D true s) atTop (𝓝 0) := by
  intro K disk ν omega S hG hNormal hFlat hFrames bd hbd a R A F hA c hc β density D
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  obtain ⟨raw, _, _, _, _, hRead⟩ :=
    actual_continuous_reads S hG.metric.1 hG hNormal hFlat hFrames
  have hF : MemLp (readOriginalFullCurvature S F) 2 S.measure :=
    MemLp.ae_eq (hRead (actualCoreOf S a) F hA.2.2).1 (Lp.memLp (raw (actualCoreOf S a)))
  let d := fun q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
  have hd : Integrable d S.measure :=
    ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF).div_const 2
  have hi (e : Bool) : Integrable (density e) (uncutRealTimeProduct K ν e) :=
    (uncut_signed_curvature_transport S e (c e) (hc e) d hd).1
  have hb (e : Bool) : MemLp (β e) 2 (uncutRealTimeProduct K ν e) := by
    have he := (the_same_actual_smooth_core_has_its_uncut_spatial_L2_difference
      S hG a R e (c e) (hc e)).1
    simpa only [β,hbd] using he
  have hD (e : Bool) : IntegrableOn (D e) (Ioi 1) volume := by
    let _ : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
    have hβ := (memLp_two_iff_integrable_sq_norm (hb e).aestronglyMeasurable).mp (hb e)
    have hs := (hi e).add hβ
    unfold uncutRealTimeProduct at hs
    exact hs.integral_prod_left
  exact ⟨fun e => ⟨hi e,hb e,hD e,vanishing_bands (hD e)⟩,
    vanishing_bands ((hD false).add (hD true))⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (bd : ASDReference.BoundaryConnections (K := K)), S.boundary = bd →
    ∀ (a : ActualCore S) (R : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a))
      (A : ASDConfiguration.SmoothSU2Connection S.bundle) (F : ASDClosedGraph.TwoForm S.bundle),
    sameNativeSmoothPrototype S a A F →
    ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) →
      let β := fun e (q : ℝ × EndBase K e) =>
        if ht : 1 < q.1 then
          formRows ν (R.connection e ⟨q.1,zero_lt_one.trans ht⟩ ht) q.2 -
            formRows ν (bd e) q.2
        else 0
      let density := fun e (q : ℝ × EndBase K e) =>
        ‖readOriginalFullCurvature S F (c e (endTimeCylinder K e q)).val‖^2 / (2 : ℝ)
      let D := fun e (s : ℝ) =>
        ∫ y, density e (s,y) + ‖β e (s,y)‖^2 ∂endBaseVolume K ν e
      (∀ e, Integrable (density e) (uncutRealTimeProduct K ν e) ∧
        MemLp (β e) 2 (uncutRealTimeProduct K ν e) ∧
        IntegrableOn (D e) (Ioi 1) volume ∧
        Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D e s) atTop (𝓝 0)) ∧
      Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D false s + D true s) atTop (𝓝 0) := the_actual_smooth_core_has_vanishing_joint_curvature_and_baseline_unit_bands.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasVanishingTwoEndBandIntegrals
