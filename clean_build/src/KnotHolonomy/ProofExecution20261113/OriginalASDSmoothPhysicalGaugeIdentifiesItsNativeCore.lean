import KnotHolonomy.ProofExecution20261113.OriginalASDGeometricGaugeHasItsActualWeakWitnessAndInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndReceivesItsOriginalSmoothGaugeCore

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalGaugeIdentifiesItsNativeCore

universe u

open private NativeEndChartReadEq native_end_weak_step_unique
  native_end_chart_coefficients_determine_ae native_weighted_readout_eq_of_ae from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
open private weightedEndJet_eq_weightedTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndReceivesItsOriginalSmoothGaugeCore

/-- The smooth native End step has the original local L² coefficients and satisfies
the original scalar compactly supported tests. -/
private theorem smooth_end_step_is_weak
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDWeightedGauge.NativeEndConnection E H A) {p : ℕ}
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T),
      CovariantWeakSobolev.WeakCovariantDerivative ASDWeightedGauge.EndModel g D.val
        ASDWeightedGauge.endCoefficientBasis T (EndHigherCovariantJets.endFirstTensor E H g D.val T hT) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro g A D p T hT
  let b := ASDWeightedGauge.endCoefficientBasis
  let dT := EndHigherCovariantJets.endFirstTensor E H g D.val T hT
  have hdT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel dT :=
    EndHigherCovariantJets.endFirstTensor_smooth E H g D.val T hT
      (EndHigherCovariantJets.nativeEndConnection_contMDiffOn E H A D)
  refine ⟨?_, ?_, EndTensorChartWeakGreen.smoothEndTensor_native_weakPartial_ibp E H g A D b T hT⟩
  · intro a β l C hC hSub
    exact PositiveWeakJetLimits.continuousOn_compact_memLp C hC _
      ((EndTensorChartWeakGreen.tensorCoefficient_contDiffOn E H b T hT a β l).continuousOn.mono hSub)
  · intro a β l C hC hSub
    exact PositiveWeakJetLimits.continuousOn_compact_memLp C hC _
      ((EndTensorChartWeakGreen.tensorCoefficient_contDiffOn E H b dT hdT a β l).continuousOn.mono hSub)

/-- A smooth orbifold gauge already in the original closed graph has finite original
positive jets and its genuine core row is the same stored graph element. -/
theorem the_same_smooth_physical_gauge_identifies_its_actual_native_core :

    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.endGeometry.fiberBundle
    letI := S.endGeometry.vectorBundle
    letI := S.endGeometry.smoothBundle
    letI : MeasurableSpace P := borel P
    S.GeometryConditions →
    ∀ (v : ASDConfiguration.SmoothGauge S.bundle),
      let V := ASDWeightedGauge.gaugeTensor S.bundle (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle v)
      ASDWeightedGauge.OrbifoldSmoothGauge S.bundle S.atlas v →
      CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel V →
      ∀ u : S.Gauge, u.val.1 = ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle v →
        ∃ c : ASDWeightedGauge.SmoothCore S.bundle S.endGeometry S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeEnd S.order,
          c.val = v ∧
          u.val = ASDWeightedGauge.coreGraphMap S.bundle S.endGeometry S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeEnd S.order c := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let E := S.bundle
  let H := S.endGeometry
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro hGeom v V hOrb hSmooth u hPhysical
  let F := ASDWeightedGauge.EndModel
  let W := ASDWeightedGauge.EndFiber E
  let A := S.reference.val.val
  let g := S.metricData.metric
  let μ := S.measure
  let D := S.nativeEnd
  let m := S.order
  let b := ASDWeightedGauge.endCoefficientBasis
  obtain ⟨T, hT⟩ :=
    (OriginalASDGeometricGaugeHasItsActualWeakWitnessAndInverse.the_original_geometric_gauge_has_its_weak_witness_faithfulness_identity_and_inverse
      S hGeom).1 u.val.1 u.val.2 u.property
  let smooth (j : ℕ) := EndHigherCovariantJets.smoothEndJetTensor E H g A D V hSmooth j
  have hBase : T 0 = V := by
    change T 0 = ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v)
    rw [hT.1, hPhysical]
  have hStep (j : Fin m) :
      CovariantWeakSobolev.WeakCovariantDerivative F g D.val b
        (smooth j.castSucc.val) (smooth j.succ.val) := by
    change CovariantWeakSobolev.WeakCovariantDerivative F g D.val b (smooth j.val)
      (EndHigherCovariantJets.smoothEndJetTensor E H g A D V hSmooth (j.val + 1))
    rw [EndHigherCovariantJets.smoothEndJetTensor_succ]
    exact smooth_end_step_is_weak E H g A D (smooth j.val)
      (EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D V hSmooth j.val)
  have hChart (a : P) (j : Fin (m + 1)) : NativeEndChartReadEq S a (T j) (smooth j.val) := by
    induction j using Fin.induction with
    | zero =>
      change NativeEndChartReadEq S a (T 0) (EndHigherCovariantJets.smoothEndJetTensor E H g A D V hSmooth 0)
      rw [hBase, EndHigherCovariantJets.smoothEndJetTensor_zero]
      exact fun _ _ => Eventually.of_forall (fun _ _ => rfl)
    | succ j ih =>
      exact @native_end_weak_step_unique K disk ν omega S (tensorRank 0 j.val) a
        (T j.castSucc) (smooth j.castSucc.val) (T j.succ) (smooth j.succ.val)
        (hT.2.1 j) (hStep j) ih

  let jet (j : Fin m) := CovariantSobolev.weightedJet F g D.val b (fun _ => 1) V (j.val + 1)
  have hRead (j : Fin m) : jet j =ᵐ[μ] (fun q => u.val.2.ofLp j q) := by
    have hAE : ∀ᵐ q ∂μ, T j.succ q = smooth (j.val + 1) q :=
      @native_end_chart_coefficients_determine_ae K disk ν omega S hGeom
        (tensorRank 0 (j.val + 1)) (T j.succ) (smooth (j.val + 1)) (fun a => hChart a j.succ)
    let _ : ∀ q : P, InnerProductSpace ℝ (W q) := fun q =>
      inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.FrobeniusEnd (E.Fiber q)))
    have hSameRead :=
      native_weighted_readout_eq_of_ae (V := W) F g b μ (T j.succ) (smooth (j.val + 1)) hAE
    change CovariantSobolev.weightedJet F g D.val b (fun _ => 1) V (j.val + 1) =ᵐ[μ] _
    rw [weightedEndJet_eq_weightedTensor E H g A D V hSmooth (j.val + 1)]
    exact hSameRead.symm.trans (hT.2.2 j)
  have hMem (j : Fin m) : MemLp (jet j) 2 μ :=
    MemLp.ae_eq (hRead j).symm (Lp.memLp (u.val.2.ofLp j))
  let c : ASDWeightedGauge.SmoothCore E H S.atlas g μ A D m :=
    ⟨v, hOrb, hSmooth, hMem⟩
  refine ⟨c, rfl, Prod.ext hPhysical ?_⟩
  change u.val.2 = ASDWeightedGauge.positiveJetMap E H S.atlas g μ A D m c
  apply WithLp.ofLp_injective
  funext j
  apply Lp.ext
  have hc : (fun q => (ASDWeightedGauge.positiveJetMap E H S.atlas g μ A D m c).ofLp j q) =ᵐ[μ]
      jet j := (hMem j).coeFn_toLp
  exact (hRead j).symm.trans hc.symm

#print axioms the_same_smooth_physical_gauge_identifies_its_actual_native_core

end KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalGaugeIdentifiesItsNativeCore

