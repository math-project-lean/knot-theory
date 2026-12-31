import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothPhysicalTensorReturnsAtEveryPointOfTheAxis
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalValueDeterminesTheWholeGlobalSmoothCoreJet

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
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalOneSmoothPhysicalTensorReturnsAtEveryPointOfTheAxis
open OriginalOnePhysicalValueDeterminesTheWholeGlobalSmoothCoreJet

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOneSmoothPhysicalTensorIsEveryNativeJetInItsTower

universe u

/-- The physical tower supplies the chart extensions. Once these belong
to T, equality of a single value slot gives the actual core and every
row even at orders below the start of the tower. -/
theorem the_one_smooth_physical_tensor_is_every_native_jet_in_its_tower :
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
  ∀ (_q₀ : P) (m : ℕ), 4 ≤ m → ∀ (T : ASDAdjoint.CovariantTensor E 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    (∀ j : ℕ, m ≤ j →
      ∃ y : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 j,
        ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 j (fun _ => 1) y T) →
    let val := fun q : P =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
    let row := fun j : ℕ =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) T j
    ∀ (k : ℕ) (SX : Submodule ℝ (ASDLinearization.SourceSpace μ k)),
      (SX : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D k →
      ∀ x : SX, (⇑(x.val 0) =ᵐ[μ] val) →
        (∀ i : Fin (k + 1), (⇑(x.val i) =ᵐ[μ] row i.val) ∧ MemLp (row i.val) 2 μ) ∧
        ∃ b : ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D 1 k,
          b.val.val = T ∧ ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 k b = x.val := by
  intro K d ν omega S G P E J g A D μ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro hν hGeom _F _W _Z _Tan _FiberMap _TangentMap hBorel q₀ m hm T hT horders
    val row k SX hSX x hx
  have hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T :=
    one_smooth_physical_tensor_returns_at_every_point_of_the_axis
      S hGeom hν m hm T horders q₀ hT
  exact one_physical_value_determines_the_whole_global_smooth_core_jet
    S hν hGeom hBorel T hT hOrb k SX hSX x hx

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
  ∀ (_q₀ : P) (m : ℕ), 4 ≤ m → ∀ (T : ASDAdjoint.CovariantTensor E 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    (∀ j : ℕ, m ≤ j →
      ∃ y : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 j,
        ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 j (fun _ => 1) y T) →
    let val := fun q : P =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
    let row := fun j : ℕ =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) T j
    ∀ (k : ℕ) (SX : Submodule ℝ (ASDLinearization.SourceSpace μ k)),
      (SX : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D k →
      ∀ x : SX, (⇑(x.val 0) =ᵐ[μ] val) →
        (∀ i : Fin (k + 1), (⇑(x.val i) =ᵐ[μ] row i.val) ∧ MemLp (row i.val) 2 μ) ∧
        ∃ b : ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D 1 k,
          b.val.val = T ∧ ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 k b = x.val := the_one_smooth_physical_tensor_is_every_native_jet_in_its_tower.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOneSmoothPhysicalTensorIsEveryNativeJetInItsTower
