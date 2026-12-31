import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceRows

/-! Actual restriction and germ identification for the regular source operator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane

/-- The actual transformed native derivative of a local extension equals its
genuine full-source covariant derivative, through the literal inclusion and frame. -/
theorem nativeRegularDerivative_of_germ (K : Representative) (n ell : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (q : ℝ) (hcompat : (n : ℝ) * q = (ell : ℝ))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ)
    (hcollar : NativeCollarNormalForm K A q beta R)
    (F : Source → HilbertSU2) (f : nativeTubeSourceOpen K → HilbertSU2)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < R)
    (hF : MDifferentiableAt sourceModel 𝓘(ℝ, HilbertSU2) F (x : Source))
    (he : (fun y : nativeTubeSourceOpen K => F (y : Source)) =ᶠ[𝓝 x] f) (i : Fin 3) :
    hilbertNativeAdjointConnection sourceModel (nativeRegularMatrix K n ell A)
      (nativeRegularMatrix_su2 K n ell A hA) f x (nativeTubeCartesianFrame K x i) =
      regularSourceDerivative K beta F (x : Source) i := by
  let inc : nativeTubeSourceOpen K → Source := fun y => (y : Source)
  have hi : MDifferentiableAt sourceModel sourceModel inc x :=
    (show ContMDiff sourceModel sourceModel ∞ inc from contMDiff_subtype_val).mdifferentiableAt (by simp)
  have hd : mvfderiv sourceModel f x = mvfderiv sourceModel (F ∘ inc) x := by
    unfold mvfderiv
    rw [he.symm.mfderiv_eq]
    ext v
    rfl
  have hc : tangentFormToSU2 sourceModel (nativeRegularMatrix K n ell A)
      (nativeRegularMatrix_su2 K n ell A hA) x (nativeTubeCartesianFrame K x i) =
      tangentFormToSU2 sourceModel (regularLongitudeMatrix beta) (regularLongitudeMatrix_su2 beta)
        (x : Source) (tubeCartesianSourceFrame K (x : Source) i) := by
    apply Subtype.ext
    change nativeRegularMatrix K n ell A x (nativeTubeCartesianFrame K x i) =
      regularLongitudeMatrix beta (x : Source) (tubeCartesianSourceFrame K (x : Source) i)
    rw [nativeRegularMatrix_collar_compatible K n ell A q hcompat beta R hcollar x hx,
      regularLongitudeMatrix_apply, nativeTubeCartesianFrame_inclusion]
  rw [hilbertNativeAdjointConnection_apply, hd, mvfderiv_comp x hF hi,
    hc, ← he.eq_of_nhds, regularSourceDerivative, hilbertNativeAdjointConnection_apply]
  congr 1
  change mvfderiv sourceModel F (x : Source)
    (nativeTubeSourceDerivativeEquiv K x (nativeTubeCartesianFrame K x i)) = _
  rw [nativeTubeCartesianFrame_inclusion]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
