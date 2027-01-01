import Original782ActualBoxSequence
import ChartCostAtoms
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.Native782
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GG02 GG25Canonical GG06
set_option allowUnsafeReducibility true in
attribute [local reducible] axisPlane
theorem native790_axis_finrank : Module.finrank ℝ axisPlane=2 := by
  have h := originalSplitE4.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at h
  omega
def native790AxisEquiv : E2 ≃L[ℝ] axisPlane :=
  (LinearEquiv.ofFinrankEq E2 axisPlane (by rw [finrank_euclideanSpace_fin,native790_axis_finrank])).toContinuousLinearEquiv
def native790ActualF : AxisNormalBox ≃L[ℝ] Model 4 :=
  (native790AxisEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ E2)).trans originalSplitE4
theorem native790_normal_F (z : AxisNormalBox) : normalProjection (native790ActualF z)=z.2 := by
  change normalProjection (axisBoxJoin (native790AxisEquiv z.1,z.2))=z.2
  exact join_normproj _
theorem native790_original_axis (z : Model 4) :
    native790ActualF.symm z∉normalAxis ↔ normalProjection z≠0 := by
  change (native790ActualF.symm z).2≠0 ↔ normalProjection z≠0
  have h := native790_normal_F (native790ActualF.symm z)
  rw [native790ActualF.apply_symm_apply] at h
  rw [h]
#print axioms native790ActualF
#print axioms native790_original_axis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.Native782
