import I07OriginalAdjointContraction

/-! Readback of the original S.weight conjugation. The input tensor is
multiplied by the reciprocal of the same physical weight before taking the
original native covariant derivative, so every weight derivative is kept. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalWeightedAdjointReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261029.ActualOrdinaryChartCoefficients
open I07OriginalPhysicalAdjoint I07OriginalAdjointContraction I07OriginalCoverTransportReadback

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- The actual chart readout is fibrewise linear, including outside the
ordinary chart domain where its original continuous-linear-map convention applies. -/
theorem ordinaryTensorCoefficient_function_smul {p : ℕ}
    (q : ASDGeometry.Complement S.completion)
    (r : ASDGeometry.Complement S.completion → ℝ) (T : CovariantTensor S.bundle p)
    (index : Fin p → Fin 4) (z : Model 4) :
    let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
    ordinaryTensorCoefficient S q (fun x => r x • T x) index z =
      r ((extChartAt (𝓡 4) q).symm z) • ordinaryTensorCoefficient S q T index z := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let x := (extChartAt (𝓡 4) q).symm z
  let I := (trivializationAt AdjointModel (Fiber S.bundle) q).continuousLinearMapAt ℝ x
  let v : Fin p → TangentSpace (𝓡 4) x := fun j =>
    (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ x
      (EuclideanSpace.basisFun (Fin 4) ℝ (index j))
  change I (r x • T x v) = r x • I (T x v)
  exact map_smul I (r x) (T x v)

theorem coverTensorReadout_function_smul {p : ℕ} (s : Completion.Surface disk)
    (r : ASDGeometry.Complement S.completion → ℝ) (T : CovariantTensor S.bundle p)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    coverTensorReadout S s (fun x => r x • T x) z =
      r (coverPoint nu (S.atlas.charts s).chart z) • coverTensorReadout S s T z := by
  ext v
  simp only [coverTensorReadout_apply, smul_apply, map_smul]

/-- The existing original weighted formal adjoint is the actual physical
weight times the intrinsic contraction of derivatives of the weighted tests.
No logarithmic-weight or frame derivative is dropped. -/
theorem weightedReferenceAdjoint_eq_intrinsicContraction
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
      ordinaryTensorCoefficient S q
        (fun x => S.weight x • intrinsicContraction S
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
            (fun y => (S.weight y)⁻¹ • f0 y) hf0)
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
            (fun y => (S.weight y)⁻¹ • F y) hF) x)
        (fun _ => e) z := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  have hs : (fun y => (physicalWeight S q y)⁻¹ •
      ordinaryTensorCoefficient S q f0 Fin.elim0 y) =
      ordinaryTensorCoefficient S q (fun x => (S.weight x)⁻¹ • f0 x) Fin.elim0 := by
    funext y
    exact (ordinaryTensorCoefficient_function_smul S q (fun x => (S.weight x)⁻¹) f0 Fin.elim0 y).symm
  have ht : (fun c d y => (physicalWeight S q y)⁻¹ •
      ordinaryTensorCoefficient S q F ![c,d] y) =
      (fun c d => ordinaryTensorCoefficient S q (fun x => (S.weight x)⁻¹ • F x) ![c,d]) := by
    funext c d y
    exact (ordinaryTensorCoefficient_function_smul S q (fun x => (S.weight x)⁻¹) F ![c,d] y).symm
  rw [weightedReferenceAdjoint, hs, ht,
    referenceAdjoint_eq_intrinsicContraction S q _ _ hf0 hF z hz e,
    ordinaryTensorCoefficient_function_smul]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalWeightedAdjointReadback
