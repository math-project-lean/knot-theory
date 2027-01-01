import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalSmooth
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry ASDNormalConventions
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveAxisPoint
open KnotHolonomy.Family.KnotTubeMap
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (anchor : Circle)


theorem nativeTwoPlane_expansion (v : Model 2) :
    v = v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 + v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

theorem nativeTwoPlane_positive_det_injective (A : Model 2 →L[ℝ] Model 2)
    (hdet : 0 < (A (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0 * (A (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 1 -
      (A (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 * (A (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 0) :
    Function.Injective A := by
  have hk (v : Model 2) (hv : A v=0) : v=0 := by
    have he := nativeTwoPlane_expansion v
    have hA : A v = v 0 • A (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
        v 1 • A (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
      conv_lhs => rw [he]
      rw [map_add,map_smul,map_smul]
    rw [hA] at hv
    have hx := congrArg (fun w : Model 2 => w 0) hv
    have hy := congrArg (fun w : Model 2 => w 1) hv
    let a := (A (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0
    let b := (A (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 0
    let c := (A (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1
    let d := (A (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 1
    change v 0*a+v 1*b=0 at hx
    change v 0*c+v 1*d=0 at hy
    have h0 : (a*d-c*b)*v 0=0 := by linear_combination d*hx-b*hy
    have h1 : (a*d-c*b)*v 1=0 := by linear_combination a*hy-c*hx
    have hn : a*d-c*b ≠ 0 := ne_of_gt hdet
    have hv0 := (mul_eq_zero.mp h0).resolve_left hn
    have hv1 := (mul_eq_zero.mp h1).resolve_left hn
    ext i
    fin_cases i <;> assumption
  intro u v h
  have hh : A (u-v)=0 := by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (hk _ hh)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison.nativeTwoPlane_positive_det_injective
