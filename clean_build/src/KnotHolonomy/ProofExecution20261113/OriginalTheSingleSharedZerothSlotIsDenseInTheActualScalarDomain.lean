import KnotHolonomy.ProofExecution20261113.OriginalOneCutoffOfEachCoreHasTheSameZerothRowAtAllOrders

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

open KnotHolonomy.ProofExecution20261113.OriginalOneCutoffOfEachCoreHasTheSameZerothRowAtAllOrders

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSingleSharedZerothSlotIsDenseInTheActualScalarDomain

universe u

/-- Density in the given submodule follows from approximation of each
original core jet by elements sharing a single row at every order. -/
theorem the_single_shared_zeroth_slot_is_dense_in_the_actual_scalar_domain :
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
  ∀ p h : ℕ, ∀ X : ∀ k : ℕ, Submodule ℝ (ASDDomains.JetSpace μ p k),
    (∀ k : ℕ, (X k : Set (ASDDomains.JetSpace μ p k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D p k) →
    Dense {x : X h | ∀ k : ℕ, ∃ y : X k, y.val 0 = x.val 0} := by
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hν hGeom _F _W _Z _Tan _FiberMap _TangentMap hFrames p h X hX
  let V := fun k => ASDDomains.Sobolev E J S.atlas g μ A.val.val D p k
  let j := ASDDomains.jetMap E J S.atlas g μ A.val.val D p h
  let commonRows : Set (X h) := {x | ∀ k : ℕ, ∃ y : X k, y.val 0 = x.val 0}
  let incl : X h → ASDDomains.JetSpace μ p h := fun x => x.val
  -- Only the carrier proof changes when passing to X. In particular
  -- both the ambient jet and its zeroth coordinate are preserved.
  let pack (k : ℕ) (v : V k) : X k := ⟨v.val, by
    change v.val ∈ (X k : Set (ASDDomains.JetSpace μ p k))
    rw [hX k]
    exact v.property⟩
  have hCore : Set.range j ⊆ closure (incl '' commonRows) := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨x, hLimit, hRow⟩ :=
      one_cutoff_of_each_core_has_the_same_zeroth_row_at_all_orders S hν hGeom hFrames p h u
    have hAmbient : Tendsto (fun n => (x n).val) atTop (𝓝 (j u)) :=
      tendsto_subtype_rng.mp hLimit
    apply mem_closure_of_tendsto hAmbient
    apply Eventually.of_forall
    intro n
    refine ⟨pack h (x n), ?_, rfl⟩
    intro k
    obtain ⟨b, hb⟩ := hRow n k
    exact ⟨pack k (ASDDomains.ofCore E J S.atlas g μ A.val.val D p k b), hb⟩
  have hAll : closure (Set.range j) ⊆ closure (incl '' commonRows) :=
    closure_minimal hCore isClosed_closure
  intro x
  change x ∈ closure commonRows
  apply closure_subtype.mpr
  have hx : x.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D p h := by
    rw [← hX h]
    exact x.property
  exact hAll hx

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
  ∀ p h : ℕ, ∀ X : ∀ k : ℕ, Submodule ℝ (ASDDomains.JetSpace μ p k),
    (∀ k : ℕ, (X k : Set (ASDDomains.JetSpace μ p k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D p k) →
    Dense {x : X h | ∀ k : ℕ, ∃ y : X k, y.val 0 = x.val 0} := the_single_shared_zeroth_slot_is_dense_in_the_actual_scalar_domain.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSingleSharedZerothSlotIsDenseInTheActualScalarDomain
