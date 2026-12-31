import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceRestriction

/-! Literal actual coefficient restriction on a compatible collar. The local
identity retains its strict radius premise and all genuine differentiability. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- All four actual native regularized rows restrict to the full-source beta-H
expression, with a supplied literal collar identity and rational compatibility. -/
theorem nativeRegularRows_restriction (K : Representative) (n ell : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (q : ℚ) (hcompat : (n : ℝ) * (q : ℝ) = (ell : ℝ))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (S : ℝ)
    (hcollar : NativeCollarNormalForm K A (q : ℝ) beta S)
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < S) :
    nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA)
      (fun y => F (y : Source)) x = regularSourceRows K beta F (x : Source) := by
  unfold nativeCartesianRows regularSourceRows
  congr 1
  funext i j
  have hj : MDifferentiableAt sourceModel 𝓘(ℝ,HilbertSU2) (fun y => F y j) (x : Source) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) j).contDiff.contMDiff.comp hF).mdifferentiable (by simp) _
  exact nativeRegularDerivative_of_germ K n ell A hA (q : ℝ) hcompat beta S hcollar
    (fun y => F y j) (fun y => F (y : Source) j) x hx hj Filter.EventuallyEq.rfl i

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
