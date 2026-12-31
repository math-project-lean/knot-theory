import KnotHolonomy.ProofExecution20261113.OriginalDenseSupportedCoresHaveTheirSingleTensorAtEveryOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

open KnotHolonomy.ProofExecution20261113.OriginalDenseSupportedCoresHaveTheirSingleTensorAtEveryOrder
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherWeightCore

namespace KnotHolonomy.ProofExecution20261113.OriginalOneDenseSupportedBackgroundHasItsWeightedHigherCore

universe u

/-- The higher core for the weighted background is supported in the same
ambient compact set as its original unweighted representative. -/
theorem one_dense_supported_background_has_its_weighted_higher_core :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  0 < ν → S.GeometryConditions →
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let Z := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := Z →L[ℝ] Z
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan q).symmL ℝ q))) →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := d) e z ∉ Set.range (Completion.surfaceMap d)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (_hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ m : ℕ, ∀ X : ∀ k : ℕ, Submodule ℝ (ASDDomains.JetSpace μ 1 k),
    (∀ k : ℕ, (X k : Set (ASDDomains.JetSpace μ 1 k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D 1 k) →
    let C := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D 1 k
    let jet := fun k => ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 k
    Dense {x : X m | ∃ (a : C m) (Q : Set (Completion.Ambient d)) (b : C (m + 2)),
      x.val = jet m a ∧ IsCompact Q ∧ (∀ q : P, q.val ∉ Q → a.val.val q = 0) ∧
      b.val.val = (fun q => S.weight q • a.val.val q) ∧
      (∀ q : P, q.val ∉ Q → b.val.val q = 0)} := by
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hν hGeom _F _W _Z _Tan _FiberMap _TangentMap hFrames
    isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead m X hX C jet
  have hDense := dense_supported_cores_have_their_single_tensor_at_every_order
    S hν hGeom hFrames 1 m X hX
  refine Dense.mono ?_ hDense
  rintro x ⟨a, Q, hx, hQ, hSupp, hAll⟩
  obtain ⟨c, hc⟩ := hAll (m + 2)
  obtain ⟨b, hb, _⟩ := same_regular_weight_multiplies_every_original_rank_one_core
    S hGeom isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead (m + 2) c
  have hWeight : b.val.val = (fun q => S.weight q • a.val.val q) := by
    rw [hb, hc]
  refine ⟨a, Q, b, hx, hQ, hSupp, hWeight, ?_⟩
  intro q hq
  simp only [hWeight, hSupp q hq]
  exact smul_zero (A := ContinuousMultilinearMap ℝ
    (fun _ : Fin 1 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q)) (S.weight q)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  0 < ν → S.GeometryConditions →
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let Z := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := Z →L[ℝ] Z
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan q).symmL ℝ q))) →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := d) e z ∉ Set.range (Completion.surfaceMap d)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (_hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ m : ℕ, ∀ X : ∀ k : ℕ, Submodule ℝ (ASDDomains.JetSpace μ 1 k),
    (∀ k : ℕ, (X k : Set (ASDDomains.JetSpace μ 1 k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D 1 k) →
    let C := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D 1 k
    let jet := fun k => ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 k
    Dense {x : X m | ∃ (a : C m) (Q : Set (Completion.Ambient d)) (b : C (m + 2)),
      x.val = jet m a ∧ IsCompact Q ∧ (∀ q : P, q.val ∉ Q → a.val.val q = 0) ∧
      b.val.val = (fun q => S.weight q • a.val.val q) ∧
      (∀ q : P, q.val ∉ Q → b.val.val q = 0)} := one_dense_supported_background_has_its_weighted_higher_core.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneDenseSupportedBackgroundHasItsWeightedHigherCore
