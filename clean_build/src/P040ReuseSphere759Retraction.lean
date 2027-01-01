import P040ReuseSphere754CoefficientLocal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere759
open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open Sphere754

theorem originalRetraction_equator
    (q : subspaceIntersection manuscriptA manuscriptB) (z : Circle)
    (hq : q.val.val.val = (northEquatorCircleHomeomorphZ z).val.val) :
    originalEquatorRetraction q = z := by
  let w := northEquatorCircleHomeomorphZ z
  have hi : inner ℝ (-standardNorthPoleZ.val) w.val.val = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.val.property
  have hip : inner ℝ standardNorthPoleZ.val w.val.val = 0 := by
    simpa only [inner_neg_left,neg_eq_zero] using hi
  have hs : (sphereDoublePunctureHomeomorph standardNorthPoleZ q).val = (2:ℝ) • w.val := by
    change stereoToFun (-standardNorthPoleZ.val) q.val.val.val = _
    rw [hq]
    change stereoToFun (-standardNorthPoleZ.val) w.val.val = _
    simp [stereoToFun,hip]
  have hw : ‖w.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  have hn : (spherePoleIntersectionHomotopyEquiv standardNorthPoleZ).toFun q = w := by
    apply Subtype.ext
    change (1:ℝ) • ‖(sphereDoublePunctureHomeomorph standardNorthPoleZ q).val‖⁻¹ •
      (sphereDoublePunctureHomeomorph standardNorthPoleZ q).val = w.val
    rw [hs,norm_smul,hw]
    norm_num [smul_smul]
  change northEquatorCircleHomeomorphZ.symm
    ((spherePoleIntersectionHomotopyEquiv standardNorthPoleZ).toFun q) = z
  rw [hn]
  exact northEquatorCircleHomeomorphZ.symm_apply_apply z
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere759
