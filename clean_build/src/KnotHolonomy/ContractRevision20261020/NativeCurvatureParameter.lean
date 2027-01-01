import KnotHolonomy.ContractRevision20261020.NativeOriginalSectionCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Exact parameter differentiation of the ORIGINAL Cartan curvature of a
native connection plus an original adjoint one-form. Regularity assumptions
refer only to the actual sections used by the native connection; the next
bridge supplies them from the fixed original SmoothTensor hypotheses. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G)

/-- The literal first variation before rewriting it as the original jet.
Every term uses the same original connection, one-form and test sections. -/
def nativeConnectionVariationAction (B : E.NativeConnection)
    (b : ASDAdjoint.CovariantTensor E 1)
    (X Y : ASDConfiguration.VectorField (G := G))
    (s : ASDAdjoint.OriginalSection E) (q : ASDGeometry.Complement G) : E.Fiber q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    B (fun p => ASDAdjoint.AdjointFiber.toEnd _ (b p (fun _ => Y p)) (s p)) q (X q) -
      B (fun p => ASDAdjoint.AdjointFiber.toEnd _ (b p (fun _ => X p)) (s p)) q (Y q) +
      ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => X q)) (B s q (Y q)) -
      ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => Y q)) (B s q (X q)) -
      ASDAdjoint.AdjointFiber.toEnd _
        (b q (fun _ => _root_.VectorField.mlieBracket (𝓡 4) X Y q)) (s q)

theorem nativeAdd_scaled_apply (B : E.NativeConnection)
    (b : ASDAdjoint.CovariantTensor E 1) (t : ℝ)
    (s : ASDAdjoint.OriginalSection E) (q : ASDGeometry.Complement G)
    (v : TangentSpace (𝓡 4) q) :
    ASDAdjoint.addToConnection E B (fun p => t • b p) s q v =
      B s q v + t • ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => v)) (s q) := by
  rw [ASDAdjoint.addToConnection_apply]
  simp only [ContinuousMultilinearMap.smul_apply, originalAdjointEnd_smul_apply]

/-- Exact quadratic expansion of the ACTUAL native Cartan curvature.
The constant, linear and quadratic terms are all original fiber expressions. -/
theorem nativeCurvature_scaled_polynomial (B : E.NativeConnection)
    (b : ASDAdjoint.CovariantTensor E 1)
    (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E)
    (hBX : ASDAdjoint.SmoothOriginalSection E (fun p => B s p (X p)))
    (hBY : ASDAdjoint.SmoothOriginalSection E (fun p => B s p (Y p)))
    (hbX : ASDAdjoint.SmoothOriginalSection E
      (fun p => ASDAdjoint.AdjointFiber.toEnd _ (b p (fun _ => X p)) (s p)))
    (hbY : ASDAdjoint.SmoothOriginalSection E
      (fun p => ASDAdjoint.AdjointFiber.toEnd _ (b p (fun _ => Y p)) (s p)))
    (q : ASDGeometry.Complement G) (t : ℝ) :
    ASDClosedGraph.nativeCurvatureAction E
        (ASDAdjoint.addToConnection E B (fun p => t • b p)) X Y s q =
      ASDClosedGraph.nativeCurvatureAction E B X Y s q +
        t • nativeConnectionVariationAction E B b X Y s q +
        (t * t) •
          (ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => X q))
            (ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => Y q)) (s q)) -
           ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => Y q))
            (ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => X q)) (s q))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hxadd := originalConnection_add_apply E B
    (fun p => B s p (X p))
    (fun p => t • ASDAdjoint.AdjointFiber.toEnd _ (b p (fun _ => X p)) (s p))
    hBX (ContMDiff.const_smul_section hbX) q (Y q)
  have hyadd := originalConnection_add_apply E B
    (fun p => B s p (Y p))
    (fun p => t • ASDAdjoint.AdjointFiber.toEnd _ (b p (fun _ => Y p)) (s p))
    hBY (ContMDiff.const_smul_section hbY) q (X q)
  have hxsmul := originalConnection_smul_apply E B t
    (fun p => ASDAdjoint.AdjointFiber.toEnd _ (b p (fun _ => X p)) (s p)) hbX q (Y q)
  have hysmul := originalConnection_smul_apply E B t
    (fun p => ASDAdjoint.AdjointFiber.toEnd _ (b p (fun _ => Y p)) (s p)) hbY q (X q)
  simp only [ASDClosedGraph.nativeCurvatureAction, nativeAdd_scaled_apply,
    nativeConnectionVariationAction]
  rw [hyadd, hxadd, hysmul, hxsmul]
  simp only [map_add, originalAdjointEnd_apply_smul]
  module

/-- The derivative at zero of the same original curvature family is the
literal native first-variation expression; no limit exchange is assumed. -/
theorem nativeCurvature_scaled_hasDerivAt (B : E.NativeConnection)
    (b : ASDAdjoint.CovariantTensor E 1)
    (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E)
    (hBX : ASDAdjoint.SmoothOriginalSection E (fun p => B s p (X p)))
    (hBY : ASDAdjoint.SmoothOriginalSection E (fun p => B s p (Y p)))
    (hbX : ASDAdjoint.SmoothOriginalSection E
      (fun p => ASDAdjoint.AdjointFiber.toEnd _ (b p (fun _ => X p)) (s p)))
    (hbY : ASDAdjoint.SmoothOriginalSection E
      (fun p => ASDAdjoint.AdjointFiber.toEnd _ (b p (fun _ => Y p)) (s p)))
    (q : ASDGeometry.Complement G) :
    HasDerivAt
      (fun t : ℝ => ASDClosedGraph.nativeCurvatureAction E
        (ASDAdjoint.addToConnection E B (fun p => t • b p)) X Y s q)
      (nativeConnectionVariationAction E B b X Y s q) 0 := by
  have heq : (fun t : ℝ => ASDClosedGraph.nativeCurvatureAction E
      (ASDAdjoint.addToConnection E B (fun p => t • b p)) X Y s q) =
      (fun t : ℝ => ASDClosedGraph.nativeCurvatureAction E B X Y s q +
        t • nativeConnectionVariationAction E B b X Y s q +
        (t * t) •
          (ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => X q))
            (ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => Y q)) (s q)) -
           ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => Y q))
            (ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => X q)) (s q)))) :=
    funext (nativeCurvature_scaled_polynomial E B b X Y s hBX hBY hbX hbY q)
  rw [heq]
  have hid := hasDerivAt_id (0 : ℝ)
  have hconstant := hasDerivAt_const (0 : ℝ) (ASDClosedGraph.nativeCurvatureAction E B X Y s q)
  have hlinear := hid.smul_const (nativeConnectionVariationAction E B b X Y s q)
  have hquadratic := (hid.mul hid).smul_const
    (ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => X q))
      (ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => Y q)) (s q)) -
     ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => Y q))
      (ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => X q)) (s q)))
  convert (hconstant.add hlinear).add hquadratic using 1 <;>
    first | rfl | simp only [id_eq, one_smul, zero_mul, mul_zero, one_mul, mul_one,
      add_zero, zero_add, zero_smul]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
