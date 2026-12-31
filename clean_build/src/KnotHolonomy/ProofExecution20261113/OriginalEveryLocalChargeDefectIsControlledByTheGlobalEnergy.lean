import KnotHolonomy.ProofExecution20261113.OriginalEveryRegionReadsItsActualSignedChargeAndEnergy
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle TopologicalSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts
open OriginalOrdinaryCoulombSlicesSupplyTheirFullGaugeRealCharts
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 650000
open KnotHolonomy.ProofExecution20261113.OriginalEveryRegionReadsItsActualSignedChargeAndEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryLocalChargeDefectIsControlledByTheGlobalEnergy

universe u

theorem the_original_charge_defect_on_every_region_is_bounded_by_the_global_error :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (x : S.Configuration) (F : ASDClosedGraph.TwoForm S.bundle),
      sameNativeWeakCurvature S x F →
      let μ := S.measure
      let κ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F
      let A := fun q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
      let B := fun q => ‖readOriginalFullCurvature S
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F) q‖^2 / (2 : ℝ)
      ∀ (f : PhysicalBodyRead S) (v γ b : ℝ),
        ((fun q => f q) =ᵐ[μ] readOriginalFullCurvature S F) →
        nativeKappa S x v →
        (1 - γ^2) * (‖f‖^2 / 2) ≤ 4 * Real.pi^2 * v + 2 * (1/2 : ℝ)^2 * b^2 →
        let Y := ‖f‖^2 / 2
        let T := fun s : Set (NativeP S) => ∫ q in s, ‖f q‖^2 / 2 ∂μ
        let Q := fun s : Set (NativeP S) => 4 * Real.pi^2 * (∫ q in s, κ q ∂μ)
        (∫ q, κ q ∂μ) = v ∧ (∫ q, A q ∂μ) = Y ∧
        (∀ s, T s = ∫ q in s, A q ∂μ) ∧ Monotone T ∧
        (∀ s, 0 ≤ T s ∧ T s ≤ Y ∧ T s - Q s = 2 * (∫ q in s, B q ∂μ) ∧
          0 ≤ T s - Q s ∧ T s - Q s ≤ Y - 4 * Real.pi^2 * v ∧
          T s - Q s ≤ γ^2 * Y + 2 * (1/2 : ℝ)^2 * b^2) := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hGeom hNormal hFlat hFrames x F hRepr
  intro μ κ A B f v γ b hf hv hbound Y T Q
  obtain ⟨hA,hB,_,hRel,_,hRegion⟩ :=
    the_same_original_weak_curvature_has_its_signed_energy_on_every_region
      S hν hGeom hNormal hFlat hFrames x F hRepr
  have hUniq :=
    (OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy.the_same_original_curvature_supplies_its_kappa_energy_and_integral_limits
      S hν hGeom).1
  have hκ : (∫ q, κ q ∂μ) = v := hUniq x _ v hRel hv
  have hY : (∫ q, A q ∂μ) = Y := by
    unfold A Y
    rw [integral_div, read_integral_sq f _ hf]
  have hT (s : Set (NativeP S)) : T s = ∫ q in s, A q ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := s) hf] with q hq
    change ‖f q‖^2 / (2 : ℝ) = ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
    change f q = readOriginalFullCurvature S F q at hq
    rw [hq]
  have ha (q : NativeP S) : 0 ≤ A q := div_nonneg (sq_nonneg _) (by norm_num)
  have hb (q : NativeP S) : 0 ≤ B q := div_nonneg (sq_nonneg _) (by norm_num)
  have hMono : Monotone T := by
    intro s t hst
    rw [hT s,hT t]
    exact setIntegral_mono_set (hA.restrict (s := t)) (Filter.Eventually.of_forall ha)
      (Filter.Eventually.of_forall (fun _ h => hst h))
  have hTotal : (∫ q in Set.univ, A q ∂μ) =
      4 * Real.pi^2 * (∫ q in Set.univ, κ q ∂μ) + 2 * (∫ q in Set.univ, B q ∂μ) :=
    (hRegion Set.univ).1
  rw [Measure.restrict_univ,hY,hκ] at hTotal
  change (1 - γ^2) * Y ≤ 4 * Real.pi^2 * v + 2 * (1/2 : ℝ)^2 * b^2 at hbound
  refine ⟨hκ,hY,hT,hMono,?_⟩
  intro s
  have hDefect : T s - Q s = 2 * (∫ q in s, B q ∂μ) := by
    rw [hT s]
    unfold Q
    rw [(hRegion s).1,add_sub_cancel_left]
  have hUpper : T s - Q s ≤ Y - 4 * Real.pi^2 * v := by
    rw [hDefect,hTotal,add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hB
      (Filter.Eventually.of_forall hb)) (by norm_num)
  refine ⟨?_,?_,hDefect,?_,hUpper,?_⟩
  · rw [hT s]
    exact integral_nonneg ha
  · rw [hT s]
    exact (hRegion s).2.2.1.trans_eq hY
  · rw [hDefect]
    exact mul_nonneg (by norm_num) (integral_nonneg hb)
  · exact hUpper.trans (by linarith only [hbound])

end KnotHolonomy.ProofExecution20261113.OriginalEveryLocalChargeDefectIsControlledByTheGlobalEnergy
