import KnotHolonomy.P002I02.OriginalRegularConnectionLocality
import KnotHolonomy.P002I02.OriginalRegularChartCoefficientTools
import KnotHolonomy.P002I02.OriginalNativeCharts

/-! Coefficients on the literal original regular chart and adjoint frame.
The only connection is `S.nativeAdjoint`; its local smoothness is derived by
germ extension. The readback also reaches the original reference connection's
commutator action, without a new identification or regularity hypothesis. -/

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

theorem originalRegularPoint_smoothOn (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (originalRegularPoint S a)
      (originalRegularDomain S a) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  apply (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a).mono
  intro x hx
  simpa only [mfld_simps] using hx.1

def originalRegularTangent (a : ASDGeometry.Complement S.completion) (x : Model 4) :
    Model 4 →L[ℝ] TangentSpace (𝓡 4) (originalRegularPoint S a x) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  exact regularChartTangent (𝓡 4) (originalRegularPoint S a) x

def originalRegularReadout (a : ASDGeometry.Complement S.completion)
    (T : ASDAdjoint.Section S.bundle) (x : Model 4) : ASDAdjoint.AdjointModel := by
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  exact regularFrameReadout
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a)
    T (originalRegularPoint S a x)

def originalRegularCoefficient (a : ASDGeometry.Complement S.completion)
    (x : Model 4) : Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  exact regularChartCoefficient (𝓡 4) S.nativeAdjoint.val
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a)
    (originalRegularPoint S a) x

def originalRegularNativeDerivativeReadout (a : ASDGeometry.Complement S.completion)
    (T : ASDAdjoint.Section S.bundle) (x v : Model 4) : ASDAdjoint.AdjointModel := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  exact (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).continuousLinearMapAt
    ℝ (originalRegularPoint S a x)
      (S.nativeAdjoint.val T (originalRegularPoint S a x) (originalRegularTangent S a x v))

theorem originalRegularCoefficient_smooth (a : ASDGeometry.Complement S.completion) :
    ContDiffOn ℝ ∞ (originalRegularCoefficient S a) (originalRegularDomain S a) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  exact regularChartCoefficient_smoothOn (𝓡 4) S.nativeAdjoint.val
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a)
    (originalRegularPoint S a)
    (originalRegularNativeConnection_smoothOn S (originalRegularFrameBase S a)
      (originalRegularFrameBase_open S a))
    (originalRegularDomain_open S a) (originalRegularPoint_smoothOn S a)
    (fun _ hx => hx.2)

theorem originalRegularReadout_smooth (a : ASDGeometry.Complement S.completion)
    (T : ASDAdjoint.Section S.bundle) (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T) :
    ContDiffOn ℝ ∞ (originalRegularReadout S a T) (originalRegularDomain S a) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
  have hT' : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun y => (⟨y, T y⟩ : TotalSpace ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber S.bundle))) := hT
  have hread : ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞
      (regularFrameReadout e T) e.baseSet := by
    apply (e.contMDiffOn_section_baseSet_iff.mp hT'.contMDiffOn).congr
    intro q hq
    exact e.continuousLinearMapAt_apply_of_mem ℝ hq (T q)
  exact (hread.comp (originalRegularPoint_smoothOn S a) (fun _ hx => hx.2)).contDiffOn

theorem originalRegularCoefficient_readback (a : ASDGeometry.Complement S.completion)
    (T : ASDAdjoint.Section S.bundle) (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (x : Model 4) (hx : x ∈ originalRegularDomain S a) (v : Model 4) :
    fderiv ℝ (originalRegularReadout S a T) x v +
      originalRegularCoefficient S a x v (originalRegularReadout S a T x) =
      originalRegularNativeDerivativeReadout S a T x v := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  have hT' : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun y => (⟨y, T y⟩ : TotalSpace ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber S.bundle))) := hT
  exact regularChartCoefficient_readback (𝓡 4) S.nativeAdjoint.val
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a)
    (originalRegularPoint S a) hx.2 ((hT' _).mdifferentiableAt (by simp))
    (((originalRegularPoint_smoothOn S a).contMDiffAt
      ((originalRegularDomain_open S a).mem_nhds hx)).mdifferentiableAt (by simp)) v

theorem originalRegularCoefficient_commutator (a : ASDGeometry.Complement S.completion)
    (T : ASDAdjoint.Section S.bundle) (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (s : ASDAdjoint.OriginalSection S.bundle) (hs : ASDAdjoint.SmoothOriginalSection S.bundle s)
    (x : Model 4) (hx : x ∈ originalRegularDomain S a) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ASDAdjoint.AdjointFiber.toEnd _
      ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).symmL
        ℝ (originalRegularPoint S a x)
        (fderiv ℝ (originalRegularReadout S a T) x v +
          originalRegularCoefficient S a x v (originalRegularReadout S a T x)))
      (s (originalRegularPoint S a x)) =
      ASDAdjoint.derivativeAction S.bundle S.reference.val.val T s
        (originalRegularPoint S a x) (originalRegularTangent S a x v) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  rw [originalRegularCoefficient_readback S a T hT x hx v]
  let q := originalRegularPoint S a x
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
  have he := e.symmL_continuousLinearMapAt (R := ℝ)
    (originalRegularPoint_mem_frame S a x hx)
    (S.nativeAdjoint.val T q (originalRegularTangent S a x v))
  exact (congrArg (fun b : ASDAdjoint.Fiber S.bundle q =>
    ASDAdjoint.AdjointFiber.toEnd _ b (s q)) he).trans
      (S.nativeAdjoint.property.2 T s hT hs q (originalRegularTangent S a x v))

#print axioms originalRegularPoint_smoothOn
#print axioms originalRegularTangent
#print axioms originalRegularReadout
#print axioms originalRegularCoefficient
#print axioms originalRegularNativeDerivativeReadout
#print axioms originalRegularCoefficient_smooth
#print axioms originalRegularReadout_smooth
#print axioms originalRegularCoefficient_readback
#print axioms originalRegularCoefficient_commutator

end KnotHolonomy.P002I02
