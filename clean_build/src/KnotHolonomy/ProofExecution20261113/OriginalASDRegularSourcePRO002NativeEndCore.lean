import KnotHolonomy.ProofExecution20261113.OriginalASDBoundarySmoothFieldsEnterTheActualMaximalHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LocalAtlas

noncomputable section
open Set Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LocalAtlas
open scoped Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndCore
universe u

/-- An arbitrary smooth scalar plus one-form on the same original boundary
enters its original minimal Hessian graph as soon as the field and its actual
native Hessian output are L2. The original self-adjoint spectral input closes
the passage from the maximal weak graph. -/
theorem same_original_native_smooth_boundary_field_enters_its_same_minimal_hessian
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < (ν : ℝ))
    (zEnd : Bool → Circle) (e : Bool) :
    let Kb := ASDGeometry.endKnot (K := K) e;
    let T := minimalHessian Kb hν (zEnd e) (S.boundary e).val
      (S.boundary e).property.1 (S.boundary e).property.2;
    T.adjoint = T →
    let B := KnotHolonomy.Dots.Development.SphereIntegration.nativeConeExtendedHessian
      Kb hν.ne' (zEnd e) (S.boundary e).val
        (S.boundary e).property.1 (S.boundary e).property.2;
    let V := smoothNativeField Kb;
    let L2 := NativeMemL2 Kb (ν : ℝ) (zEnd e);
    ∀ (f : SmoothExtended Kb) (hf : L2 (V f)) (hBf : L2 (V (B f))),
      (toH Kb (ν : ℝ) (zEnd e) (V f) hf,
        toH Kb (ν : ℝ) (zEnd e) (V (B f)) hBf) ∈ T.graph := by
  intro Kb T hSelf B V L2 f hf hBf
  have hGraph :=
    OriginalASDBoundarySmoothFieldsEnterTheActualMaximalHessian.same_original_smooth_boundary_field_with_L2_native_output_enters_maximal_graph
      S e hν (zEnd e) f hf hBf
  have hSame :=
    (same_original_end_minimal_hessian_has_its_actual_maximal_weak_graph S hν zEnd e hSelf).1
  rwa [hSame] at hGraph

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndCore
