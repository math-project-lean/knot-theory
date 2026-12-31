import KnotHolonomy.Geometry.SurfaceLocalGeometry
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
set_option autoImplicit false
open scoped ContDiff

namespace KnotHolonomy.ProofExecution20261021.Task0304EuclideanImmersionLocalLeftInverse

open KnotHolonomy.Geometry.SurfaceLocalGeometry

/-- A smooth ambient left-inverse germ for an injective actual differential. -/
theorem plane_e4_local_ambient_left_inverse_germ
    (phi : Plane → (EuclideanSpace ℝ (Fin 4))) (p : Plane)
    (hphi : ContDiffAt ℝ ∞ phi p)
    (hinj : Function.Injective (fderiv ℝ phi p)) :
    ∃ L : (EuclideanSpace ℝ (Fin 4)) → Plane,
      ContDiffAt ℝ ∞ L (phi p) ∧
      Filter.Eventually (fun x : Plane => L (phi x) = x) (nhds p) := by
  classical
  let D : Plane →L[ℝ] (EuclideanSpace ℝ (Fin 4)) := fderiv ℝ phi p
  have hker : LinearMap.ker D.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot_of_injective hinj
  let P : (EuclideanSpace ℝ (Fin 4)) →L[ℝ] Plane :=
    LinearMap.toContinuousLinearMap (LinearMap.leftInverse D.toLinearMap)
  have hPD : P.comp D = ContinuousLinearMap.id ℝ Plane := by
    apply ContinuousLinearMap.ext
    intro v
    change (LinearMap.leftInverse D.toLinearMap) (D.toLinearMap v) = v
    exact LinearMap.leftInverse_apply_of_inj hker v
  let F : Plane → Plane := fun x => P (phi x)
  have hF : ContDiffAt ℝ ∞ F p :=
    P.contDiff.contDiffAt.comp p hphi
  have hphiD : HasFDerivAt phi D p :=
    (hphi.differentiableAt (by simp)).hasFDerivAt
  have hFD : HasFDerivAt F
      (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) p := by
    change HasFDerivAt (fun x => P (phi x)) (ContinuousLinearMap.id ℝ Plane) p
    rw [← hPD]
    exact P.hasFDerivAt.comp p hphiD
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let L : (EuclideanSpace ℝ (Fin 4)) → Plane := fun y =>
    hF.localInverse (f' := ContinuousLinearEquiv.refl ℝ Plane) hFD hn (P y)
  refine ⟨L, ?_, ?_⟩
  · exact (hF.to_localInverse (f' := ContinuousLinearEquiv.refl ℝ Plane) hFD hn).comp
      (phi p) P.contDiff.contDiffAt
  · exact (hF.hasStrictFDerivAt' hFD hn).eventually_left_inverse
      (f' := ContinuousLinearEquiv.refl ℝ Plane)

end KnotHolonomy.ProofExecution20261021.Task0304EuclideanImmersionLocalLeftInverse
