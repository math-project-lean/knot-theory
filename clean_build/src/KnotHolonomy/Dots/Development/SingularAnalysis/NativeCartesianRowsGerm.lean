import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCoveredCartesianRows

/-! Literal germ locality of the actual covered connection rows. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Equality on a genuine neighborhood identifies the actual derivative and
connection action in all four rows; no regularity is inferred from totalization. -/
theorem nativeCartesianRows_congr_germ (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K)) (hC : ∀ p v, C p v ∈ su2)
    (f g : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K)
    (he : f =ᶠ[𝓝 x] g) : nativeCartesianRows K C hC f x = nativeCartesianRows K C hC g x := by
  rw [nativeCartesianRows,nativeCartesianRows]
  congr 1
  funext i j
  have hj : (fun y => f y j) =ᶠ[𝓝 x] (fun y => g y j) :=
    he.mono (fun y hy => congrArg (fun v : RealForm => v j) hy)
  have hd : mvfderiv sourceModel (fun y => f y j) x =
      mvfderiv sourceModel (fun y => g y j) x := by
    unfold mvfderiv
    rw [hj.mfderiv_eq]
    ext v
    rfl
  rw [hilbertNativeAdjointConnection_apply,hilbertNativeAdjointConnection_apply,hd,hj.eq_of_nhds]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
