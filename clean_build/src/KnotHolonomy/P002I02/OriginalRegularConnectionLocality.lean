import KnotHolonomy.P002I02.OriginalRegularSectionExtension
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-! Local smoothness of the same original native adjoint derivative follows
from its supplied global smoothness and its proved germ locality. This is the
regular-chart localization step; no local-connection regularity is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

/-- The derivative of a locally smooth original section is locally smooth.
The proof globalizes its germ and then uses the actual `S.nativeAdjoint`.
-/
theorem originalRegularNativeDerivative_smoothOn
    (σ : ASDAdjoint.Section S.bundle)
    (U : Set (ASDGeometry.Complement S.completion)) (hU : IsOpen U)
    (hσ : letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun y => (⟨y, σ y⟩ : TotalSpace ASDAdjoint.AdjointModel
          (ASDAdjoint.Fiber S.bundle))) U) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] ASDAdjoint.AdjointModel)) ∞
      (fun y => (⟨y, S.nativeAdjoint.val σ y⟩ :
        TotalSpace (Model 4 →L[ℝ] ASDAdjoint.AdjointModel)
          (fun y => TangentSpace (𝓡 4) y →L[ℝ] ASDAdjoint.Fiber S.bundle y))) U := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro q hq
  obtain ⟨T, hT, heq⟩ := exists_originalRegularSmoothSection_germ S σ U hU q hq hσ
  have hT' : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun y => (⟨y, T y⟩ : TotalSpace ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber S.bundle))) := hT
  have hDT : ContMDiff (𝓡 4)
      ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] ASDAdjoint.AdjointModel)) ∞
      (fun y => (⟨y, S.nativeAdjoint.val T y⟩ :
        TotalSpace (Model 4 →L[ℝ] ASDAdjoint.AdjointModel)
          (fun y => TangentSpace (𝓡 4) y →L[ℝ] ASDAdjoint.Fiber S.bundle y))) := by
    apply contMDiffOn_univ.mp
    exact S.nativeAdjoint.property.1.contMDiff.contMDiff (by simpa using hT'.contMDiffOn)
  have heqD :
      (fun y => (⟨y, S.nativeAdjoint.val T y⟩ :
        TotalSpace (Model 4 →L[ℝ] ASDAdjoint.AdjointModel)
          (fun y => TangentSpace (𝓡 4) y →L[ℝ] ASDAdjoint.Fiber S.bundle y))) =ᶠ[𝓝 q]
      (fun y => (⟨y, S.nativeAdjoint.val σ y⟩ :
        TotalSpace (Model 4 →L[ℝ] ASDAdjoint.AdjointModel)
          (fun y => TangentSpace (𝓡 4) y →L[ℝ] ASDAdjoint.Fiber S.bundle y))) := by
    filter_upwards [heq.eventually_nhds, hU.mem_nhds hq] with y hy hyU
    have hD := S.nativeAdjoint.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hT' y).mdifferentiableAt (by simp))
      ((hσ.contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp)) univ_mem hy
    exact congrArg (fun L => (⟨y, L⟩ :
      TotalSpace (Model 4 →L[ℝ] ASDAdjoint.AdjointModel)
        (fun y => TangentSpace (𝓡 4) y →L[ℝ] ASDAdjoint.Fiber S.bundle y))) hD
  exact ((hDT q).congr_of_eventuallyEq heqD.symm).contMDiffWithinAt

/-- The global native regularity in `S` supplies the stock local regularity
predicate on every open original patch; it is an output of localization. -/
theorem originalRegularNativeConnection_smoothOn
    (U : Set (ASDGeometry.Complement S.completion)) (hU : IsOpen U) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ContMDiffCovariantDerivativeOn (F := ASDAdjoint.AdjointModel) ∞
      S.nativeAdjoint.val.toFun U := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  refine ⟨?_⟩
  intro σ hσ
  exact originalRegularNativeDerivative_smoothOn S σ U hU (by simpa using hσ)

#print axioms originalRegularNativeDerivative_smoothOn
#print axioms originalRegularNativeConnection_smoothOn

end KnotHolonomy.P002I02
