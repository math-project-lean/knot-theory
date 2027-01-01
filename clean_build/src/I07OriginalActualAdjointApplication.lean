import I07OriginalNativeAdjointReadback
import I07OriginalWeightedAdjointReadback
import I07OriginalLocalAdjoint
import I07OriginalLocalMetric
import I07OriginalCoverWeight

/-! Actual application of the physical-adjoint readback. The local atlas,
adjoint colour data, reference connection, metric and weight are all supplied
by the original S. There are no metric or operator identification premises. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalActualAdjointApplication
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.ActualOrdinaryChartCoefficients
open I07OriginalLocalAtlas I07OriginalCoverTransportReadback
open I07OriginalAdjointContraction I07OriginalNativeAdjointReadback
open I07OriginalWeightedAdjointReadback I07NativeCovariantCoefficients
open I07OriginalPhysicalAdjoint

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualContraction_physical_readback
    (q₀ : ASDGeometry.Complement S.completion)
    (f0 : CovariantTensor S.bundle 0) (F : CovariantTensor S.bundle 2)
    (u : Model 4 → RawTarget 4 AdjointModel)
    (hf : ContDiffOn ℝ ∞ (fun y => scalarTensor (u y)) ((atlas S s).domain ()))
    (hU : ContDiffOn ℝ ∞ (fun y => formTensor (u y)) ((atlas S s).domain ()))
    (hflift : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      scalarTensor (u z.val) = coverTensorReadout S s f0 z)
    (hFlift : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      formTensor (u z.val) = coverTensorReadout S s F z)
    (hf0 : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel f0)
    (hF : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel F)
    (i : (atlas S s).Chart)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
    nativeContraction (I07OriginalLocalAdjoint.adjoint S s) (referenceConnection S s hS)
      (I07OriginalLocalMetric.metric S s hS) i u z.val =
      coverTensorReadout S s
        (intrinsicContraction S
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val f0 hf0)
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val F hF)) z := by
  exact nativeContraction_physical_readback S hS s
    (I07OriginalLocalAdjoint.adjoint S s) (I07OriginalLocalMetric.metric S s hS)
    q₀ f0 F u hf hU hflift hFlift hf0 hF i z
    (I07OriginalLocalMetric.gram_original S s hS i z.val)

/-- Intrinsic tensor spelling of the existing original weighted adjoint.
The next theorem proves its equality to that original ordinary expression. -/
def originalWeightedAdjointTensor
    (f0 : CovariantTensor S.bundle 0) (F : CovariantTensor S.bundle 2)
    (hf0 : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel (fun x => (S.weight x)⁻¹ • f0 x))
    (hF : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel (fun x => (S.weight x)⁻¹ • F x)) :
    CovariantTensor S.bundle 1 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  exact fun x => S.weight x • intrinsicContraction S
    (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      (fun y => (S.weight y)⁻¹ • f0 y) hf0)
    (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      (fun y => (S.weight y)⁻¹ • F y) hF) x

theorem originalWeightedAdjointTensor_ordinary
    (q : ASDGeometry.Complement S.completion)
    (f0 : CovariantTensor S.bundle 0) (F : CovariantTensor S.bundle 2)
    (hf0 : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel (fun x => (S.weight x)⁻¹ • f0 x))
    (hF : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel (fun x => (S.weight x)⁻¹ • F x))
    (z : Model 4)
    (hz : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) (e : Fin 4) :
    let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
    weightedReferenceAdjoint S q (ordinaryTensorCoefficient S q f0 Fin.elim0)
      (fun c d => ordinaryTensorCoefficient S q F ![c,d]) z e =
      ordinaryTensorCoefficient S q (originalWeightedAdjointTensor S f0 F hf0 hF)
        (fun _ => e) z :=
  weightedReferenceAdjoint_eq_intrinsicContraction S q f0 F hf0 hF z hz e

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

/-- Direct actual weighted application: CP5's native contraction with the
literal full-cover lift of S.weight is the original weighted formal adjoint,
in its original fibre/tangent transport. All metric and colour data are supplied. -/
theorem actualWeightedContraction_physical_readback
    (q₀ : ASDGeometry.Complement S.completion)
    (f0 : CovariantTensor S.bundle 0) (F : CovariantTensor S.bundle 2)
    (u : Model 4 → RawTarget 4 AdjointModel)
    (hf : ContDiffOn ℝ ∞ (fun y => scalarTensor (u y)) ((atlas S s).domain ()))
    (hU : ContDiffOn ℝ ∞ (fun y => formTensor (u y)) ((atlas S s).domain ()))
    (hflift : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      scalarTensor (u z.val) = coverTensorReadout S s f0 z)
    (hFlift : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      formTensor (u z.val) = coverTensorReadout S s F z)
    (hf0 : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel (fun x => (S.weight x)⁻¹ • f0 x))
    (hF : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel (fun x => (S.weight x)⁻¹ • F x))
    (i : (atlas S s).Chart)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    I07OriginalCoverWeight.weight S hphi s z.val •
      nativeContraction (I07OriginalLocalAdjoint.adjoint S s) (referenceConnection S s hS)
        (I07OriginalLocalMetric.metric S s hS) i
        (fun y => (I07OriginalCoverWeight.weight S hphi s y)⁻¹ • u y) z.val =
      coverTensorReadout S s (originalWeightedAdjointTensor S f0 F hf0 hF) z := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let phi := I07OriginalCoverWeight.weight S hphi s
  have hphiInv : ContDiffOn ℝ ∞ (fun y => (phi y)⁻¹) ((atlas S s).domain ()) :=
    (I07OriginalCoverWeight.weight_contDiffOn S hphi s).inv
      (fun y hy => I07OriginalCoverWeight.weight_ne_zero S hphi s y hy)
  have hf' : ContDiffOn ℝ ∞ (fun y => scalarTensor ((phi y)⁻¹ • u y))
      ((atlas S s).domain ()) := by
    simpa only [map_smul, Pi.smul_def'] using hphiInv.smul hf
  have hU' : ContDiffOn ℝ ∞ (fun y => formTensor ((phi y)⁻¹ • u y))
      ((atlas S s).domain ()) := by
    simpa only [map_smul, Pi.smul_def'] using hphiInv.smul hU
  have hflift' (y : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
      scalarTensor ((phi y.val)⁻¹ • u y.val) =
        coverTensorReadout S s (fun x => (S.weight x)⁻¹ • f0 x) y := by
    rw [map_smul, hflift y, coverTensorReadout_function_smul]
    exact congrArg (fun r : ℝ => r • coverTensorReadout S s f0 y)
      (I07OriginalCoverWeight.inverseWeight_readback S hphi s y)
  have hFlift' (y : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
      formTensor ((phi y.val)⁻¹ • u y.val) =
        coverTensorReadout S s (fun x => (S.weight x)⁻¹ • F x) y := by
    rw [map_smul, hFlift y, coverTensorReadout_function_smul]
    exact congrArg (fun r : ℝ => r • coverTensorReadout S s F y)
      (I07OriginalCoverWeight.inverseWeight_readback S hphi s y)
  have h := actualContraction_physical_readback S hS s q₀
    (fun x => (S.weight x)⁻¹ • f0 x) (fun x => (S.weight x)⁻¹ • F x)
    (fun y => (phi y)⁻¹ • u y) hf' hU' hflift' hFlift' hf0 hF i z
  let D := intrinsicContraction S
    (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      (fun x => (S.weight x)⁻¹ • f0 x) hf0)
    (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      (fun x => (S.weight x)⁻¹ • F x) hF)
  calc
    _ = phi z.val • coverTensorReadout S s D z :=
      congrArg (fun T : NativeOrdered 4 1 AdjointModel => phi z.val • T) h
    _ = S.weight (coverPoint nu (S.atlas.charts s).chart z) • coverTensorReadout S s D z :=
      congrArg (fun r : ℝ => r • coverTensorReadout S s D z)
        (I07OriginalCoverWeight.weight_readback S hphi s z)
    _ = coverTensorReadout S s (fun x => S.weight x • D x) z :=
      (coverTensorReadout_function_smul S s S.weight D z).symm
    _ = _ := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalActualAdjointApplication
