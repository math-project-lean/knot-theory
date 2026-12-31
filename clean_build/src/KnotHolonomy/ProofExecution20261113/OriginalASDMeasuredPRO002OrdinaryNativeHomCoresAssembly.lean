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
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeClosureAssembly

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryCompactHomCores

universe u

local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (BodyHom →L[ℝ] ActualHomMetricCoordinates) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (BodyHom →L[ℝ] ActualHomMetricCoordinates) :=
  ContinuousLinearMap.toNormedSpace

/-- The original twelve-entry Hom read and its original reconstruction
form one continuous linear equivalence. This preserves every given entry. -/
def actualOriginalHomBodyCoordinates : BodyHom ≃L[ℝ] BodyValue where
  toFun := bodyHomRead
  invFun := bodyHomReturn
  left_inv := same_body_hom_return_recovers_the_whole_rank_one_map
  right_inv := same_body_hom_read_recovers_all_twelve_values
  map_add' := bodyHomRead.map_add
  map_smul' := bodyHomRead.map_smul
  continuous_toFun := bodyHomRead.continuous
  continuous_invFun := bodyHomReturn.continuous

/-- The fixed finite-index permutation of those same twelve coordinates,
as required by the existing all-order weak smoothing parent. -/
def actualOriginalHomFiniteCoordinates : BodyHom ≃L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  actualOriginalHomBodyCoordinates.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12)).toContinuousLinearEquiv

/-- The actual affine tangent matrix stays in all four covector slots. -/
def actualAffineHomBodyCoordinates (L : Model 4 ≃L[ℝ] Model 4) :
    BodyHom ≃L[ℝ] BodyValue where
  toFun := affineBodyHomRead L
  invFun := affineBodyHomReturn L
  left_inv := (same_affine_twelve_read_and_return_are_mutual_inverses L).1
  right_inv := (same_affine_twelve_read_and_return_are_mutual_inverses L).2
  map_add' := (affineBodyHomRead L).map_add
  map_smul' := (affineBodyHomRead L).map_smul
  continuous_toFun := (affineBodyHomRead L).continuous
  continuous_invFun := (affineBodyHomReturn L).continuous

def actualAffineHomFiniteCoordinates (L : Model 4 ≃L[ℝ] Model 4) :
    BodyHom ≃L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  (actualAffineHomBodyCoordinates L).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12)).toContinuousLinearEquiv

theorem same_affine_hom_finite_return_keeps_the_original_covector_slots
    (L : Model 4 ≃L[ℝ] Model 4) (v : BodyValue) :
    (actualAffineHomFiniteCoordinates L).symm
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12)) v) = affineBodyHomReturn L v := by
  change (actualAffineHomBodyCoordinates L).symm
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12)).symm
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12)) v)) = affineBodyHomReturn L v
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem actual_original_hom_finite_coordinate_return_keeps_the_same_twelve_values
    (v : BodyValue) :
    actualOriginalHomFiniteCoordinates.symm
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12)) v) = bodyHomReturn v := by
  change actualOriginalHomBodyCoordinates.symm
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12)).symm
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin 12)) v)) = bodyHomReturn v
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- The original anchored Hom read of any original tensor is the actual
Hom bundle read at that same original chart point. Smoothness is not needed
for this literal algebraic identity. -/
theorem same_original_anchored_hom_read_is_its_actual_hom_bundle_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (anchor : P) (T : ASDAdjoint.CovariantTensor S.bundle 1) (z : Model 4),
      z ∈ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    let q := (extChartAt (𝓡 4) anchor).symm z
    let H := (ContinuousMultilinearMap.ofSubsingleton ℝ
      (actualTangentFamily S.completion q) (ASDAdjoint.Fiber S.bundle q) (0 : Fin 1)).symm (T q)
    anchoredHomRead ASDAdjoint.AdjointModel anchor T z =
      actualHomChartRead S.completion S.bundle S.adjoint anchor q H := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P anchor T z hz q H
  let TV := actualTangentFamily S.completion
  let AV := ASDAdjoint.Fiber S.bundle
  let HV := fun q : P => TV q →L[ℝ] AV q
  let th := trivializationAt BodyHom HV anchor
  have hq : q ∈ th.baseSet := by
    rw [hom_trivializationAt_baseSet]
    refine ⟨?_,hz.2⟩
    simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source,q]
      using (extChartAt (𝓡 4) anchor).map_target hz.1
  unfold actualHomChartRead
  change ((trivializationAt ASDAdjoint.AdjointModel AV anchor).continuousLinearMapAt ℝ q).comp
    (H.comp ((trivializationAt (Model 4) TV anchor).symmL ℝ q)) =
      th.continuousLinearMapAt ℝ q H
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
    (F := BodyHom) (E := HV) ℝ th hq H]
  rw [hom_trivializationAt_apply]
  rfl

/-- The existing anchored native Hom read and the actual Hom bundle read
agree on the same original ordinary chart. Thus the native return retains
the literal coordinate value together with the original physical cutoff. -/
theorem same_compact_hom_return_has_its_literal_original_ordinary_chart_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (anchor : P) (χ : P → ℝ) (f : P → Model 4 →L[ℝ] ASDAdjoint.AdjointModel)
      (z : Model 4), z ∈ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
      anchoredHomRead ASDAdjoint.AdjointModel anchor
        (tensorOfActualHom S.completion S.bundle
          (fun q => χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor f q)) z =
        χ ((extChartAt (𝓡 4) anchor).symm z) • f ((extChartAt (𝓡 4) anchor).symm z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P anchor χ f z hz
  let q := (extChartAt (𝓡 4) anchor).symm z
  let TV := actualTangentFamily S.completion
  let AV := ASDAdjoint.Fiber S.bundle
  let HV := fun q : P => TV q →L[ℝ] AV q
  let th := trivializationAt (Model 4 →L[ℝ] ASDAdjoint.AdjointModel) HV anchor
  have hq : q ∈ th.baseSet := by
    rw [hom_trivializationAt_baseSet]
    refine ⟨?_,hz.2⟩
    simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source,q]
      using (extChartAt (𝓡 4) anchor).map_target hz.1
  let H := fun q => χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor f q
  have hHom : anchoredHomRead ASDAdjoint.AdjointModel anchor
      (tensorOfActualHom S.completion S.bundle H) z =
      actualHomChartRead S.completion S.bundle S.adjoint anchor q (H q) := by
    unfold actualHomChartRead
    change ((trivializationAt ASDAdjoint.AdjointModel AV anchor).continuousLinearMapAt ℝ q).comp
      (((ContinuousMultilinearMap.ofSubsingleton ℝ (TV q) (AV q) (0 : Fin 1)).symm
        ((ContinuousMultilinearMap.ofSubsingleton ℝ (TV q) (AV q) (0 : Fin 1)) (H q))).comp
          ((trivializationAt (Model 4) TV anchor).symmL ℝ q)) =
      th.continuousLinearMapAt ℝ q (H q)
    rw [Equiv.symm_apply_apply,
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
        (F := Model 4 →L[ℝ] ASDAdjoint.AdjointModel) (E := HV) ℝ th hq]
    rw [hom_trivializationAt_apply]
    rfl
  change anchoredHomRead ASDAdjoint.AdjointModel anchor
    (tensorOfActualHom S.completion S.bundle H) z = _
  rw [hHom]
  unfold actualHomChartRead
  change th.continuousLinearMapAt ℝ q
    (χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor f q) = χ q • f q
  rw [map_smul]
  simpa only [actualHomChartRead] using congrArg (fun v => χ q • v)
    (actual_hom_chart_read_returns_the_same_value S.completion S.bundle S.adjoint
      anchor q hq f)

/-- The initial coefficient in the native covariant recurrence is the
actual smooth metric read multiplied by the same physical cutoff. Its
literal formula holds for every proposed Hom field, before completion. -/
theorem same_actual_hom_return_has_its_given_smooth_metric_factor
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (anchor : P) (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
    let U := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor
    let e := extChartAt (𝓡 4) anchor
    ∃ M : Model 4 → BodyHom →L[ℝ] ActualHomMetricCoordinates,
      ContDiffOn ℝ ∞ M U ∧
      (∀ z, M z = χ (e.symm z) •
        actualHomMetricRead S.completion S.metricData.metric anchor z) ∧
      ∀ (f : P → BodyHom) (z : Model 4), z ∈ U →
        AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric anchor
          (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel)
          (tensorOfActualHom S.completion S.bundle
            (fun q => χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor f q)) z =
          M z (f (e.symm z)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P anchor χ hχ U e
  let M : Model 4 → BodyHom →L[ℝ] ActualHomMetricCoordinates := fun z =>
    χ (e.symm z) • actualHomMetricRead S.completion S.metricData.metric anchor z
  have hχCoord : ContDiffOn ℝ ∞ (fun z => χ (e.symm z)) U := by
    exact ((hχ.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓡 4)
      (n := ∞) anchor)).contDiffOn).mono (fun _ hz => hz.1)
  have hM : ContDiffOn ℝ ∞ M U :=
    hχCoord.smul ((actualHomMetricRead_smooth S.completion S.metricData.metric anchor).mono
      (fun _ hz => hz.1))
  refine ⟨M,hM,(fun _ => rfl),?_⟩
  intro f z hz
  let T := tensorOfActualHom S.completion S.bundle
    (fun q => χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor f q)
  have hFormula := same_original_rank_one_metric_read_has_its_actual_hom_formula
    S.completion S.bundle S.adjoint S.metricData.metric anchor T z hz
  have hAnchored :
      (((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor).continuousLinearMapAt ℝ (e.symm z)).comp
        (((continuousMultilinearCurryFin1 ℝ (Model 4) (ASDAdjoint.Fiber S.bundle (e.symm z)))
          (T (e.symm z))).comp
          ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) anchor).symmL ℝ (e.symm z)))) =
      anchoredHomRead ASDAdjoint.AdjointModel anchor T z := by
    ext v : 1
    rfl
  have hFormula' :
      AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric anchor
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) T z =
      actualHomMetricRead S.completion S.metricData.metric anchor z
        (anchoredHomRead ASDAdjoint.AdjointModel anchor T z) :=
    hFormula.trans (congrArg (actualHomMetricRead S.completion S.metricData.metric anchor z)
      hAnchored)
  change AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric anchor
    (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) T z = _
  rw [hFormula']
  rw [same_compact_hom_return_has_its_literal_original_ordinary_chart_read
    S anchor χ f z hz,map_smul]
  rfl

/-- In the same affine ordinary normalization all twelve covector entries
survive the actual native return, with the same physical scalar cutoff. -/
theorem same_compact_affine_hom_return_has_the_original_twelve_physical_values
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (anchor : P) (L : Model 4 ≃L[ℝ] Model 4) (χ : P → ℝ) (f : P → BodyValue)
      (z : Model 4), z ∈ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
      affineBodyHomRead L (anchoredHomRead ASDAdjoint.AdjointModel anchor
        (tensorOfActualHom S.completion S.bundle
          (fun q => χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor
            (fun q => affineBodyHomReturn L (f q)) q)) z) =
        χ ((extChartAt (𝓡 4) anchor).symm z) • f ((extChartAt (𝓡 4) anchor).symm z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P anchor L χ f z hz
  rw [same_compact_hom_return_has_its_literal_original_ordinary_chart_read S anchor χ
    (fun q => affineBodyHomReturn L (f q)) z hz,map_smul,
    (same_affine_twelve_read_and_return_are_mutual_inverses L).2]

/-- A genuine ordinary inverse Hom field, multiplied by its actual compact
physical cutoff, belongs to every original rank-one core. The returned tensor
and every original tangent evaluation are unchanged. -/
theorem actual_source_frames_return_the_same_compact_ordinary_hom_field_to_every_native_core
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let Ad := ASDAdjoint.AdjointModel
    let TV := actualTangentFamily S.completion
    let AV := ASDAdjoint.Fiber S.bundle
    let HV := fun q : P => TV q →L[ℝ] AV q
    ∀ (anchor : P) (U : Set P), IsOpen U →
      U ⊆ (trivializationAt (Model 4 →L[ℝ] Ad) HV anchor).baseSet →
    ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      HasCompactSupport χ → tsupport χ ⊆ U →
    ∀ (f : P → Model 4 →L[ℝ] Ad),
      ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4 →L[ℝ] Ad) ∞ f U →
    ∀ k : ℕ, ∃ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k,
      b.val.val = tensorOfActualHom S.completion S.bundle
        (fun q => χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor f q) ∧
      (∀ (q : P) (v : Fin 1 → TV q), b.val.val q v =
        χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor f q (v 0)) ∧
      (∀ q ∉ tsupport χ, b.val.val q = 0) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro Ad TV AV HV anchor U hU hUb χ hχ hχComp hχU f hf k
  let T := tensorOfActualHom S.completion S.bundle
    (fun q => χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor f q)
  have hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T :=
    actual_compact_chart_hom_return_is_original_smooth S.completion S.bundle S.adjoint
      anchor U hU hUb χ hχ hχU f hf
  have hZero : ∀ q ∉ tsupport χ, T q = 0 := by
    intro q hq
    apply ContinuousMultilinearMap.ext
    intro v
    rw [tensorOfActualHom_apply]
    change χ q • (actualHomChartReturn S.completion S.bundle S.adjoint anchor f q (v 0)) = 0
    rw [image_eq_zero_of_notMem_tsupport hq]
    exact zero_smul ℝ _
  obtain ⟨b,hb⟩ := actual_source_frames_return_every_same_compact_smooth_native_tensor
    S hFrame hGeom hν 1 k T hT (tsupport χ) hχComp.isCompact hZero
  refine ⟨b,hb,?_,?_⟩
  · intro q v
    rw [hb,tensorOfActualHom_apply]
    rfl
  · intro q hq
    rw [hb]
    exact hZero q hq

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryCompactHomCores


