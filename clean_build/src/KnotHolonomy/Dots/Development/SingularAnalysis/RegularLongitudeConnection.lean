import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCollarResidual

/-! A genuine smooth connection on the complete regular source, including the
normal axis, retaining the original arbitrary longitudinal covector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SU2HilbertTrace SU2OneForm CompatibleCover NormalCone
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
attribute [local instance] LieRing.ofAssociativeRing

/-- The literal pullback of the actual longitudinal Circle covector to the
complete source Circle times E2; its period is unrestricted. -/
def regularLongitudeMatrix
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) :
    TangentMatrixForm sourceModel (M := Source) :=
  manifoldPullback sourceModel (𝓡 1)
    (fun s => (beta s).smulRight KnotHolonomy.Analysis.SU2AngularConnection.H) Prod.fst

theorem regularLongitudeMatrix_apply
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (x : Source) (v : TangentSpace sourceModel x) :
    regularLongitudeMatrix beta x v = beta x.1 v.1 • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  rw [regularLongitudeMatrix, manifoldPullback_apply, mfderiv_fst]
  rfl

theorem regularLongitudeMatrix_su2
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (x : Source) (v : TangentSpace sourceModel x) : regularLongitudeMatrix beta x v ∈ su2 := by
  rw [regularLongitudeMatrix_apply]
  exact su2.smul_mem _ H_mem_su2

/-- Genuine native tangent-evaluation smoothness holds on the full source,
including every normal-axis point, because beta is actually smooth on Circle. -/
theorem regularLongitudeMatrix_contMDiff
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2)) :
    ContMDiff sourceModel.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle sourceModel Source => regularLongitudeMatrix beta z.proj z.2) := by
  have hT := (show ContMDiff sourceModel (𝓡 1) ∞ (Prod.fst : Source → Circle) from
    contMDiff_fst).contMDiff_tangentMap (m := ∞) (by simp)
  have he : (fun z : TangentBundle sourceModel Source => regularLongitudeMatrix beta z.proj z.2) =
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2 • KnotHolonomy.Analysis.SU2AngularConnection.H) ∘
        tangentMap sourceModel (𝓡 1) (Prod.fst : Source → Circle) := rfl
  rw [he]
  exact (hbeta.smul contMDiff_const).comp hT

/-- The compatible transformed actual original A is exactly the restriction
of this constructed smooth full-source connection on the stated collar. -/
theorem nativeRegularMatrix_eq_longitude_restriction (K : Representative) (n ell : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (q : ℝ)
    (hcompat : (n : ℝ) * q = (ell : ℝ))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ)
    (hcollar : NativeCollarNormalForm K A q beta R)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < R) :
    nativeRegularMatrix K n ell A x =
      manifoldPullback sourceModel sourceModel (regularLongitudeMatrix beta)
        (fun y : nativeTubeSourceOpen K => (y : Source)) x := by
  ext v
  rw [nativeRegularMatrix_collar_compatible K n ell A q hcompat beta R hcollar x hx v,
    manifoldPullback_apply, regularLongitudeMatrix_apply]
  rfl

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
