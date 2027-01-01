import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingHomology
import Mathlib.Analysis.Complex.Basic
noncomputable section
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
abbrev NativeNormal := EuclideanSpace ℝ (Fin 2)
def complexToNative : ℂ ≃L[ℝ] NativeNormal := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

def nativeComplexMap (F : NativeNormal → NativeNormal) (z : ℂ) : ℂ :=
  complexToNative.symm (F (complexToNative z))
def nativeComplexDerivative (A : NativeNormal ≃L[ℝ] NativeNormal) : ℂ ≃L[ℝ] ℂ :=
  (complexToNative.trans A).trans complexToNative.symm

theorem nativeComplexMap_zero (F : NativeNormal → NativeNormal) (hF : F 0=0) :
    nativeComplexMap F 0=0 := by simp [nativeComplexMap,hF]

theorem nativeComplexMap_deriv (F : NativeNormal → NativeNormal)
    (A : NativeNormal ≃L[ℝ] NativeNormal) (hF : F 0=0)
    (hD : HasFDerivAt F A.toContinuousLinearMap 0) :
    HasFDerivAt (nativeComplexMap F) (nativeComplexDerivative A).toContinuousLinearMap 0 := by
  have hD' : HasFDerivAt F A.toContinuousLinearMap (complexToNative 0) := by simpa using hD
  have h := complexToNative.symm.hasFDerivAt.comp 0
    (hD'.comp 0 complexToNative.hasFDerivAt)
  change HasFDerivAt (nativeComplexMap F) (nativeComplexDerivative A).toContinuousLinearMap 0 at h
  exact h

theorem complexToNative_coord (z : ℂ) (i : Fin 2) :
    complexToNative z i=(![z.re,z.im] : Fin 2 → ℝ) i := by
  exact congrFun (Complex.orthonormalBasisOneI_repr_apply z) i

theorem nativeToComplex_re (v : NativeNormal) : (complexToNative.symm v).re=v 0 := by
  have h := complexToNative_coord (complexToNative.symm v) 0
  rw [complexToNative.apply_symm_apply] at h
  simpa using h.symm

theorem nativeToComplex_im (v : NativeNormal) : (complexToNative.symm v).im=v 1 := by
  have h := complexToNative_coord (complexToNative.symm v) 1
  rw [complexToNative.apply_symm_apply] at h
  simpa using h.symm

theorem complexToNative_one : complexToNative 1=WithLp.toLp 2 (![1,0] : Fin 2 → ℝ) := by
  ext i
  fin_cases i <;> simp [complexToNative_coord]

theorem complexToNative_I : complexToNative Complex.I=WithLp.toLp 2 (![0,1] : Fin 2 → ℝ) := by
  ext i
  fin_cases i <;> simp [complexToNative_coord]

theorem nativeComplexDerivative_det (A : NativeNormal ≃L[ℝ] NativeNormal) :
    normalDet (nativeComplexDerivative A).toContinuousLinearMap =
      (A (WithLp.toLp 2 (![1,0] : Fin 2 → ℝ))) 0 *
        (A (WithLp.toLp 2 (![0,1] : Fin 2 → ℝ))) 1 -
      (A (WithLp.toLp 2 (![1,0] : Fin 2 → ℝ))) 1 *
        (A (WithLp.toLp 2 (![0,1] : Fin 2 → ℝ))) 0 := by
  change (complexToNative.symm (A (complexToNative 1))).re *
      (complexToNative.symm (A (complexToNative Complex.I))).im -
      (complexToNative.symm (A (complexToNative 1))).im *
      (complexToNative.symm (A (complexToNative Complex.I))).re = _
  rw [nativeToComplex_re,nativeToComplex_im,nativeToComplex_im,nativeToComplex_re,
    complexToNative_one,complexToNative_I]

#print axioms nativeComplexMap_deriv
#print axioms nativeComplexDerivative_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
