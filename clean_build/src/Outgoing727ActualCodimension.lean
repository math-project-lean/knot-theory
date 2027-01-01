import Outgoing727AxisPlaneVolume
noncomputable section
set_option autoImplicit false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109.SourceCapHalfspaceModel
theorem outgoing727_axis_linear_injective : Injective outgoing727AxisLinear := by
  intro a b h
  have eq : nativeCapModelCoordinates (a,0)=nativeCapModelCoordinates (b,0) := h
  exact congrArg Prod.fst (nativeCapModelCoordinates.injective eq)
theorem outgoing727_axis_plane_as_submodule :
    outgoing727AxisPlane=(outgoing727AxisLinear.toLinearMap.range : Set E4) := rfl
theorem outgoing727_axis_rank_two :
    Module.finrank ℝ outgoing727AxisLinear.toLinearMap.range=2 := by
  simpa using LinearMap.finrank_range_of_inj outgoing727_axis_linear_injective
theorem outgoing727_axis_codimension_two :
    Module.finrank ℝ E4-Module.finrank ℝ outgoing727AxisLinear.toLinearMap.range=2 := by
  rw [outgoing727_axis_rank_two]
  norm_num
#print axioms outgoing727_axis_rank_two
#print axioms outgoing727_axis_codimension_two
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
