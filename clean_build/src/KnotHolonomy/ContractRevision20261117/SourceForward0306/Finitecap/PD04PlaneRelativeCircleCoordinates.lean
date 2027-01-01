import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04IntegralSupportRank
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Metric Set Function CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011 IntegralHurewiczCircle IntegralSingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
abbrev OrderedPlane := EuclideanSpace ℝ (Fin 2)
def orderedSphereCircle : sphere (0:OrderedPlane) 1 ≃ₜ Circle where
  toFun q := ⟨Complex.orthonormalBasisOneI.repr.symm q.val,by
    change Complex.orthonormalBasisOneI.repr.symm q.val ∈ sphere (0:ℂ) 1
    exact mem_sphere_zero_iff_norm.mpr ((LinearIsometryEquiv.norm_map _ _).trans (mem_sphere_zero_iff_norm.mp q.property))⟩
  invFun z := ⟨Complex.orthonormalBasisOneI.repr (z:ℂ),by simp [mem_sphere_zero_iff_norm]⟩
  left_inv q := Subtype.ext (LinearIsometryEquiv.apply_symm_apply _ _)
  right_inv z := Subtype.ext (LinearIsometryEquiv.symm_apply_apply _ _)
  continuous_toFun := by apply Continuous.subtype_mk; exact (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val)
  continuous_invFun := by apply Continuous.subtype_mk; exact (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val)
def planeRelativeCircle : integralRelativeHomology 2 ({(0:OrderedPlane)}ᶜ) ≃ₗ[ℤ] integralSingularHomology 1 Circle :=
  ((integralRelativeConnectingEquivOfContractible 1 (by omega) ({(0:OrderedPlane)}ᶜ)).trans
   (integralPuncturedSpaceSphereHomologyEquiv OrderedPlane 1)).trans
   (homotopyEquivHnZLinearEquiv 1 orderedSphereCircle.toHomotopyEquiv)
def planeRelativeClock := planeRelativeCircle.trans circleH1CoordinatesZ
theorem actual_clock_inverse_positive : planeRelativeClock (planeRelativeCircle.symm (loopClassZ positiveLoop)) = 1 := by
  change circleH1CoordinatesZ (planeRelativeCircle _) = 1
  exact (congrArg circleH1CoordinatesZ (planeRelativeCircle.apply_symm_apply _)).trans circleH1CoordinatesZ_positive
#print axioms actual_clock_inverse_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
