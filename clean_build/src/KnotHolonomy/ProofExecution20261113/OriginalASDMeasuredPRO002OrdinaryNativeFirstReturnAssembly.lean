import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeNormIntegration
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeLimitTools
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryRankOneTensorReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineHomRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomMetricRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeakEquationBridge
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisTranslation
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineSmoothOrderedReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeHomAssembly

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
open OriginalASDMeasuredPRO002CompactSmoothNativeReturn
open OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds
open OriginalASDRegularSourcePRO002HigherVanishingJets
open OriginalASDRegularSourcePRO002HigherNativeVanishingJets
open scoped Topology ContDiff Manifold ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds
open OriginalASDMeasuredPRO002OrdinaryUniformCoreBounds
open OriginalASDRegularSourcePRO002HigherNativeLimitTools
open scoped Topology ContDiff Manifold ENNReal BigOperators

open private core_add core_smul jetMap_add jetMap_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private eLpNorm_eq_of_lp_read ofReal_ordered_norm_sum from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002OrdinaryRankOneTensorReturn
open OriginalASDMeasuredPRO002OrdinaryRankOneTensorReturn
open OriginalASDMeasuredPRO002CompactSmoothNativeReturn
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open OriginalASDRegularSourcePRO002OrdinaryHomMetricRead
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open scoped Topology ContDiff Manifold ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeZeroReturn

universe u

local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace

open private ae_eq_from_two_lp_limits from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompletedFullCoverReadIdentifiesItsActualPhysicalZeroJet
open OriginalASDRegularSourcePRO002HigherFullAxisNativeLimitSupport

/-- The exact ordinary chart coordinate on its compact physical support has
one measurable representative and is nonsingular for the actual restricted
native measure and the same restricted flat coordinate measure. -/
theorem same_compact_ordinary_coordinate_is_nonsingular_for_its_original_measure
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (anchor : P) (L : Set (Model 4)), IsCompact L →
      L ⊆ (extChartAt (𝓡 4) anchor).target →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' L
    let flat := (volume : Measure (Model 4)).restrict L
    IsCompact V ∧ ∃ eLocal : P → Model 4,
      (eLocal =ᵐ[S.measure.restrict V] e) ∧
      Measure.QuasiMeasurePreserving eLocal (S.measure.restrict V) flat := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro anchor L hL hLt e V flat
  have hVEq : V = e.symm '' L := by
    ext q
    constructor
    · intro h
      exact ⟨e q,h.2,e.left_inv h.1⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨e.map_target (hLt hz),?_⟩
      simpa only [Set.mem_preimage,e.right_inv (hLt hz)] using hz
  have hV : IsCompact V := by
    rw [hVEq]
    exact hL.image_of_continuousOn ((continuousOn_extChartAt_symm anchor).mono hLt)
  let eLocal := V.piecewise e (fun _ => (0 : Model 4))
  have hLocal : Measurable eLocal :=
    ((continuousOn_extChartAt anchor).mono Set.inter_subset_left).measurable_piecewise
      continuous_const.continuousOn hV.measurableSet
  have hLocalEq : eLocal =ᵐ[S.measure.restrict V] e :=
    (ae_restrict_mem hV.measurableSet).mono fun q hq => Set.piecewise_eq_of_mem _ _ _ hq
  let μL := PhysicalChartL2Comparison.chartWeighted S.completion S.metricData.metric anchor L
  have hMap : Measure.map e (S.measure.restrict V) = μL :=
    PhysicalChartL2Comparison.metricVolume_map_restrict_compact
      S.metricData.metric anchor S.measure hGeom.volume L hL hLt
  obtain ⟨lo,hi,_hlo,_hhi,_hDensity,_hLower,hUpper⟩ :=
    PhysicalChartL2Comparison.compact_measure_bounds S.metricData.metric anchor L hL hLt
  refine ⟨hV,eLocal,hLocalEq,hLocal,?_⟩
  rw [Measure.map_congr hLocalEq,hMap]
  exact Measure.absolutelyContinuous_of_le_smul hUpper

/-- At each actual ordinary point, the same anchored Hom inverse followed
by the original CFC zero read is a continuous linear map of the given Hom
value. No measurable family of replacement frames is selected. -/
theorem same_cutoff_hom_coordinates_have_the_original_pointwise_zero_return
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    let J0 := CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 0
    ∀ (anchor : P) (χ : P → ℝ), ∃ ret : P → BodyHom →L[ℝ] J0,
      (∀ (q : P) (H : BodyHom), ret q H =
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis
          (tensorOfActualHom S.completion S.bundle
            (fun p => χ p • actualHomChartReturn S.completion S.bundle S.adjoint anchor
              (fun _ => H) p) q)) ∧
      (∀ (q : P) (H : BodyHom), χ q = 0 → ret q H = 0) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P J0 anchor χ
  let returnAt := fun (q : P) (H : BodyHom) =>
    tensorOfActualHom S.completion S.bundle
      (fun p => χ p • actualHomChartReturn S.completion S.bundle S.adjoint anchor
        (fun _ => H) p) q
  have hAdd (q : P) (H K : BodyHom) : returnAt q (H+K) = returnAt q H + returnAt q K := by
    apply ContinuousMultilinearMap.ext
    intro v
    change χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor
      (fun _ => H+K) q (v 0) =
      χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor (fun _ => H) q (v 0) +
      χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor (fun _ => K) q (v 0)
    unfold actualHomChartReturn
    rw [map_add,ContinuousLinearMap.add_apply,smul_add]
  have hSmul (q : P) (c : ℝ) (H : BodyHom) : returnAt q (c • H) = c • returnAt q H := by
    apply ContinuousMultilinearMap.ext
    intro v
    change χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor
      (fun _ => c • H) q (v 0) =
      c • (χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor (fun _ => H) q (v 0))
    unfold actualHomChartReturn
    rw [map_smul,ContinuousLinearMap.smul_apply]
    exact smul_comm (χ q) c _
  let ret : P → BodyHom →L[ℝ] J0 := fun q => LinearMap.toContinuousLinearMap
    { toFun := fun H => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (returnAt q H)
      map_add' := by
        intro H K
        rw [hAdd,map_add]
      map_smul' := by
        intro c H
        simp only [hSmul,map_smul,RingHom.id_apply] }
  refine ⟨ret,(fun _ _ => rfl),?_⟩
  intro q H hχ
  have hZero : returnAt q H = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    change χ q • (actualHomChartReturn S.completion S.bundle S.adjoint anchor
      (fun _ => H) q (v 0)) = 0
    rw [hχ,zero_smul]
  change CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
    ASDDomains.coefficientBasis (returnAt q H) = 0
  rw [hZero,map_zero]

/-- Applying the actual anchored Hom read and its actual inverse at the
same physical point leaves the original CFC zero read, multiplied by exactly
the supplied physical cutoff. The fiber and chart are unchanged. -/
theorem same_cutoff_hom_return_recovers_the_original_pointwise_zero
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    let TV := actualTangentFamily S.completion
    let AV := ASDAdjoint.Fiber S.bundle
    let J0 := CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 0
    ∀ (anchor : P) (χ : P → ℝ) (ret : P → BodyHom →L[ℝ] J0),
      (∀ (q : P) (H : BodyHom), ret q H =
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis
          (tensorOfActualHom S.completion S.bundle
            (fun p => χ p • actualHomChartReturn S.completion S.bundle S.adjoint anchor
              (fun _ => H) p) q)) →
    ∀ (q : P), q ∈ (trivializationAt BodyHom (fun p : P => TV p →L[ℝ] AV p) anchor).baseSet →
    ∀ H : TV q →L[ℝ] AV q,
      ret q (actualHomChartRead S.completion S.bundle S.adjoint anchor q H) =
        χ q • CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis
          (ContinuousMultilinearMap.ofSubsingleton ℝ (TV q) (AV q) (0 : Fin 1) H) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P TV AV J0 anchor χ ret hRet q hq H
  rw [hRet]
  have hTensor : tensorOfActualHom S.completion S.bundle
      (fun p => χ p • actualHomChartReturn S.completion S.bundle S.adjoint anchor
        (fun _ => actualHomChartRead S.completion S.bundle S.adjoint anchor q H) p) q =
      χ q • ContinuousMultilinearMap.ofSubsingleton ℝ (TV q) (AV q) (0 : Fin 1) H := by
    apply ContinuousMultilinearMap.ext
    intro v
    change χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor
      (fun _ => actualHomChartRead S.completion S.bundle S.adjoint anchor q H) q (v 0) =
      χ q • H (v 0)
    rw [actual_hom_chart_return_recovers_the_same_native_hom S.completion S.bundle
      S.adjoint anchor q hq H]
  rw [hTensor,map_smul]

/-- The completed original native zero slot is the literal cutoff Hom return
of the same coordinate Lp limit. The original native support of every slot
is retained, so this is a global equality on the original physical measure. -/
theorem same_original_native_limit_of_cutoff_hom_cores_has_its_same_global_zero
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let J0 := CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 0
    ∀ (k : ℕ) (anchor : P) (L : Set (Model 4)), IsCompact L →
      L ⊆ (extChartAt (𝓡 4) anchor).target →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' L
    let flat := (volume : Measure (Model 4)).restrict L
    ∀ (χ : P → ℝ), tsupport χ ⊆ V →
    ∀ (ret : P → BodyHom →L[ℝ] J0),
      (∀ (q : P) (H : BodyHom), ret q H =
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis
          (tensorOfActualHom S.completion S.bundle
            (fun p => χ p • actualHomChartReturn S.completion S.bundle S.adjoint anchor
              (fun _ => H) p) q)) →
      (∀ (q : P) (H : BodyHom), χ q = 0 → ret q H = 0) →
    ∀ (a : ℕ → ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k)
      (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k)
      (theta : ℕ → Model 4 → BodyHom),
      (∀ n, (a n).val.val = tensorOfActualHom S.completion S.bundle
        (fun q => χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor
          (fun q => theta n (e q)) q)) →
      Tendsto (fun n => ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k (a n)) atTop (𝓝 x) →
    ∀ (f : ℕ → Lp BodyHom 2 flat) (f0 : Lp BodyHom 2 flat),
      (∀ n, (fun z => f n z) =ᵐ[flat] theta n) → Tendsto f atTop (𝓝 f0) →
      ((fun q => (x : ASDDomains.JetSpace S.measure 1 k) 0 q) =ᵐ[S.measure]
        fun q => ret q (f0 (e q))) ∧
      (∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ tsupport χ →
        (x : ASDDomains.JetSpace S.measure 1 k) j q = 0) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro J0 k anchor L hL hLt e V flat χ hχV ret hRet hRetZero a x theta hSame hLim f f0 hF hFLim
  obtain ⟨hV,eLocal,hLocalEq,hCoordinate⟩ :=
    same_compact_ordinary_coordinate_is_nonsingular_for_its_original_measure
      S hGeom anchor L hL hLt
  have hIdentity : Measure.QuasiMeasurePreserving (id : P → P)
      (S.measure.restrict V) S.measure := by
    refine ⟨measurable_id,?_⟩
    rw [Measure.map_id]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  let native := fun n => (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 k (a n)) (0 : Fin (k+1))
  have hProjection : Continuous (fun v : ASDDomains.JetSpace S.measure 1 k =>
      v (0 : Fin (k+1))) := PiLp.continuous_apply 2 _ (0 : Fin (k+1))
  have hNativeLim : Tendsto native atTop (𝓝 (x.val (0 : Fin (k+1)))) :=
    hProjection.continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp hLim)
  have hCompare (n : ℕ) :
      (fun q : P => native n q) =ᵐ[S.measure.restrict V] fun q => ret q (f n (eLocal q)) := by
    have hNativeRead : (fun q => native n q) =ᵐ[S.measure]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) (a n).val.val 0 :=
      ((a n).val.property.2 (0 : Fin (k+1))).coeFn_toLp
    filter_upwards [hIdentity.ae hNativeRead,hCoordinate.ae (hF n),hLocalEq] with q hn hf he
    change native n q = CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) (a n).val.val 0 q at hn
    change eLocal q = e q at he
    change native n q = ret q (f n (eLocal q))
    rw [hn,hf,he,hRet,actual_original_native_zero_jet_readout S 1 (a n).val.val,hSame n]
    apply congrArg (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis)
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [tensorOfActualHom_apply]
    unfold actualHomChartReturn
    rfl
  have hLocalLimit := ae_eq_from_two_lp_limits hIdentity hCoordinate id (fun q => ret q)
    continuous_id (fun q => (ret q).continuous) hNativeLim hFLim hCompare
  have hInside : (fun q => (x : ASDDomains.JetSpace S.measure 1 k) 0 q) =ᵐ[
      S.measure.restrict V] fun q => ret q (f0 (e q)) := by
    filter_upwards [hLocalLimit,hLocalEq] with q hq he
    change (x.val (0 : Fin (k+1))) q = ret q (f0 (eLocal q)) at hq
    change eLocal q = e q at he
    exact hq.trans (congrArg (ret q) (congrArg (fun z => f0 z) he))
  have hSupport : ∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ tsupport χ →
      (x : ASDDomains.JetSpace S.measure 1 k) j q = 0 := by
    apply same_original_native_core_limit_retains_every_supported_slot S 1 k (tsupport χ)
      (isClosed_tsupport χ).measurableSet a x hLim
    intro n j q hq
    have hZero : ∀ y ∉ tsupport χ, (a n).val.val y = 0 := by
      intro y hy
      rw [hSame n]
      apply ContinuousMultilinearMap.ext
      intro v
      rw [tensorOfActualHom_apply]
      change χ y • (actualHomChartReturn S.completion S.bundle S.adjoint anchor
        (fun q => theta n (e q)) y (v 0)) = 0
      rw [image_eq_zero_of_notMem_tsupport hy]
      exact zero_smul ℝ _
    exact actual_native_weighted_jet_zero_off_closed_support ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      (a n).val.val (tsupport χ) (isClosed_tsupport χ) hZero j.val q hq
  refine ⟨?_,hSupport⟩
  filter_upwards [(ae_restrict_iff' hV.measurableSet).mp hInside,hSupport 0] with q hin hout
  by_cases hq : q ∈ V
  · exact hin hq
  · have hqχ : q ∉ tsupport χ := fun h => hq (hχV h)
    rw [hout hqχ,hRetZero q (f0 (e q)) (image_eq_zero_of_notMem_tsupport hqχ)]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeZeroReturn


namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeWeakReturn

universe u
open OriginalASDMeasuredPRO002OrdinaryCompactHomCompletion
open OriginalASDMeasuredPRO002OrdinaryNativeZeroReturn

local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace

/-- Every actual compact smooth Hom approximation with convergent given
ordered coordinate jets returns to the original native Sobolev space, with
its exact global zero slot and original support. The same actual frames are
used for admission; the coordinates and cutoff remain the supplied ones. -/
def SameCompactOrdinaryWeakApproximationExpected
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) : Prop :=
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let J0 := CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 0
    ∀ (k : ℕ) (anchor : P) (L : Set (Model 4)), IsCompact L →
      L ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' L
    let flat := (volume : Measure (Model 4)).restrict L
    ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → tsupport χ ⊆ V →
    ∃ (D : ℝ) (ret : P → BodyHom →L[ℝ] J0),
      (∀ (q : P) (H : BodyHom), ret q H =
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis
          (tensorOfActualHom S.completion S.bundle
            (fun p => χ p • actualHomChartReturn S.completion S.bundle S.adjoint anchor
              (fun _ => H) p) q)) ∧
      (∀ (q : P) (H : BodyHom), χ q = 0 → ret q H = 0) ∧
      ∀ (theta : ℕ → Model 4 → BodyHom),
        (∀ n, ContDiff ℝ ∞ (theta n)) →
      ∀ (approx : List (Fin 4) → ℕ → Lp BodyHom 2 flat)
        (jets : List (Fin 4) → Lp BodyHom 2 flat),
        (∀ word, word.length ≤ k → ∀ n,
          (fun z => approx word n z) =ᵐ[flat] sameOrdinaryWord word (theta n)) →
        (∀ word, word.length ≤ k → Tendsto (approx word) atTop (𝓝 (jets word))) →
        ∃ x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 1 k,
          ((fun q => (x : ASDDomains.JetSpace S.measure 1 k) 0 q) =ᵐ[S.measure]
            fun q => ret q (jets [] (e q))) ∧
          (∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ tsupport χ →
            (x : ASDDomains.JetSpace S.measure 1 k) j q = 0) ∧
          ‖(x : ASDDomains.JetSpace S.measure 1 k)‖ ≤
            D * ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4, ‖jets (List.ofFn word)‖

private theorem sameCompactOrdinaryWeakApproximationProof
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
    SameCompactOrdinaryWeakApproximationExpected S hFrame hGeom hν := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  let J0 := CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 1 0
  intro k anchor L hL hLU e V flat χ hχ hχV
  obtain ⟨ret,hRet,hRetZero⟩ :=
    same_cutoff_hom_coordinates_have_the_original_pointwise_zero_return S anchor χ
  obtain ⟨D,hComplete⟩ :=
    actual_source_frames_complete_the_same_cutoff_hom_coordinate_approximations
      S hFrame hGeom hν k anchor L hL hLU χ hχ hχV
  refine ⟨D,ret,hRet,hRetZero,?_⟩
  intro theta hTheta approx jets hRead hLim
  obtain ⟨a,hSame,x,hNativeLim,hNorm⟩ := hComplete theta hTheta approx jets hRead hLim
  have hReadZero (n : ℕ) : (fun z => approx [] n z) =ᵐ[flat] theta n := by
    simpa only [sameOrdinaryWord,List.foldr_nil] using hRead [] (by simp) n
  obtain ⟨hZero,hSupport⟩ :=
    same_original_native_limit_of_cutoff_hom_cores_has_its_same_global_zero
      S hGeom k anchor L hL (fun z hz => (hLU hz).1) χ hχV ret hRet hRetZero
      a x theta hSame hNativeLim (approx []) (jets []) hReadZero (hLim [] (by simp))
  exact ⟨x,hZero,hSupport,hNorm⟩


theorem actual_source_frames_return_the_same_compact_ordinary_weak_approximation
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
    SameCompactOrdinaryWeakApproximationExpected S hFrame hGeom hν := by
  exact sameCompactOrdinaryWeakApproximationProof S hFrame hGeom hν

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeWeakReturn
