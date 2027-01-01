import KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
import KnotHolonomy.ContractRevision20261110.SourceNativeComplexCover

/-! Exact split-coordinate readback of the ORIGINAL four-dimensional
uniformizing map. The native normal radius and original base coordinates
are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceNativeLiftCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceNativeComplexCover

theorem normalFirstSplit_symm_normal (v b : Model 2) :
    normalProjection (normalFirstSplit.symm (v,b))=v := by
  have h := normalFirstSplit.apply_symm_apply (v,b)
  rw [normalFirstSplit_apply] at h
  exact congrArg Prod.fst h

theorem normalFirstSplit_symm_base (v b : Model 2) :
    baseCoordinates (normalFirstSplit.symm (v,b))=b := by
  have h := normalFirstSplit.apply_symm_apply (v,b)
  rw [normalFirstSplit_apply] at h
  exact congrArg Prod.snd h

theorem originalBaseCoordinates_smooth : ContDiff ℝ ∞ baseCoordinates := by
  have h : ContDiff ℝ ∞ (fun z : Model 4 => (normalFirstSplit z).2) :=
    contDiff_snd.comp normalFirstSplit.contDiff
  simpa only [Function.comp_def,normalFirstSplit_apply] using h

theorem tangentialProjection_eq_axis_base (z : Model 4) :
    tangentialProjection z=axisCoordinates (baseCoordinates z) := by
  ext i
  fin_cases i <;>
    simp [tangentialProjection,axisCoordinates,baseCoordinates,
      EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]

theorem normalUniformizingCoordinates_split (n : ℕ) (v b : Model 2) :
    normalUniformizingCoordinates n (normalFirstSplit.symm (v,b))=
      normalFirstSplit.symm (coverMap n v,b) := by
  rw [normalUniformizingCoordinates,tangentialProjection_eq_axis_base,
    normalFirstSplit_symm_base,normalFirstSplit_symm_normal,normalFirstSplit_symm_apply]

theorem originalNormalCover_complex_readback (n : ℕ) (w : ℂ) :
    coverMap n (Complex.orthonormalBasisOneI.repr w)=
      Complex.orthonormalBasisOneI.repr (nativeComplexCover n w) :=
  (Complex.orthonormalBasisOneI.repr.apply_symm_apply _).symm

end KnotHolonomy.ContractRevision20261110.SourceNativeLiftCoordinates
