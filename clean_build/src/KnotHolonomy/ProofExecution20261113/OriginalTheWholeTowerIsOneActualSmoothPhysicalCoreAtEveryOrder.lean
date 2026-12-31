import KnotHolonomy.ProofExecution20261113.OriginalTheSameZerothSlotAtEveryOrderHasOneGenuineSmoothTensor
import KnotHolonomy.ProofExecution20261113.OriginalTheOneSmoothPhysicalTensorIsEveryNativeJetInItsTower

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalASDRegularSourcePRO002RealizationDifferentialRows (NativeCoordinate)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalTheSameZerothSlotAtEveryOrderHasOneGenuineSmoothTensor
open OriginalTheOneSmoothPhysicalTensorIsEveryNativeJetInItsTower
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules

namespace KnotHolonomy.ProofExecution20261113.OriginalTheWholeTowerIsOneActualSmoothPhysicalCoreAtEveryOrder

universe u

theorem the_whole_tower_is_one_actual_smooth_physical_core_at_every_order :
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
  let X := originalNativeSobolevSubmodule S
  ∀ (_q₀ : P) (m : ℕ) (_hm : 4 ≤ m) (x : X 1 m),
    (∀ k : ℕ, m ≤ k → ∃ y : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 k,
      y.val 0 = x.val 0) →
    let C (T : ASDAdjoint.CovariantTensor E 1) (q : P) : NativeCoordinate 1 :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
    ∃ H : ASDAdjoint.CovariantTensor E 1,
      (C H =ᵐ[μ] ⇑(x.val 0)) ∧
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel H ∧
      (∀ k : ℕ, ∀ y : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 k,
        y.val 0 = x.val 0 →
        ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 k (fun _ => 1) y H) ∧
      ∀ k : ℕ, ∀ y : X 1 k, y.val 0 = x.val 0 →
        let row := fun j : ℕ =>
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
            ASDDomains.coefficientBasis (fun _ => 1) H j
        (∀ i : Fin (k + 1), (⇑(y.val i) =ᵐ[μ] row i.val) ∧ MemLp (row i.val) 2 μ) ∧
        ∃ b : ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D 1 k,
          b.val.val = H ∧ ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 k b = y.val := by
  intro K d ν omega S G P E J g A D μ
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro hν hGeom _F _W _Z _Tan _FiberMap _TangentMap hBorel X q₀ m hm x htower C
  obtain ⟨H, heq, hsmooth, hphys, hhigh⟩ :=
    the_same_zeroth_slot_at_every_order_has_one_genuine_smooth_tensor
      S hν hGeom (fun a => (hBorel a).1) (fun a => (hBorel a).2.2.2)
        q₀ m hm x htower
  refine ⟨H, heq, hsmooth, hphys, ?_⟩
  intro k y hy
  have hyH : ⇑(y.val 0) =ᵐ[μ] C H := by
    rw [hy]
    exact heq.symm
  exact the_one_smooth_physical_tensor_is_every_native_jet_in_its_tower
    S hν hGeom hBorel q₀ m hm H hsmooth hhigh k (X 1 k)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k) y hyH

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
  let X := originalNativeSobolevSubmodule S
  ∀ (_q₀ : P) (m : ℕ) (_hm : 4 ≤ m) (x : X 1 m),
    (∀ k : ℕ, m ≤ k → ∃ y : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 k,
      y.val 0 = x.val 0) →
    let C (T : ASDAdjoint.CovariantTensor E 1) (q : P) : NativeCoordinate 1 :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
    ∃ H : ASDAdjoint.CovariantTensor E 1,
      (C H =ᵐ[μ] ⇑(x.val 0)) ∧
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel H ∧
      (∀ k : ℕ, ∀ y : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 k,
        y.val 0 = x.val 0 →
        ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 k (fun _ => 1) y H) ∧
      ∀ k : ℕ, ∀ y : X 1 k, y.val 0 = x.val 0 →
        let row := fun j : ℕ =>
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
            ASDDomains.coefficientBasis (fun _ => 1) H j
        (∀ i : Fin (k + 1), (⇑(y.val i) =ᵐ[μ] row i.val) ∧ MemLp (row i.val) 2 μ) ∧
        ∃ b : ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D 1 k,
          b.val.val = H ∧ ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 k b = y.val := the_whole_tower_is_one_actual_smooth_physical_core_at_every_order.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheWholeTowerIsOneActualSmoothPhysicalCoreAtEveryOrder
