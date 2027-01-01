import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! A linear map preserving the norm on a neighbourhood of zero preserves
it everywhere. Equal finite dimension then supplies the actual inverse;
surjectivity or invertibility is not an additional geometric premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter
open scoped Topology

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalLinearIsometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_map_of_local (L : E →L[ℝ] F) (U : Set E)
    (hU : U ∈ 𝓝 (0 : E)) (hlocal : ∀ z ∈ U, ‖L z‖ = ‖z‖) (z : E) :
    ‖L z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨epsilon,hepsilon,hball⟩ := Metric.mem_nhds_iff.mp hU
  let r : ℝ := epsilon / (2 * ‖z‖)
  have hr : 0 < r := div_pos hepsilon (mul_pos (by norm_num) hzpos)
  have hscale : r * ‖z‖ = epsilon / 2 := by
    dsimp [r]
    field_simp
  have hmem : r • z ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, hscale]
    linarith
  have he := hlocal (r • z) hmem
  rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg hr.le] at he
  exact (mul_left_cancel₀ hr.ne') he

def linearIsometryOfLocal (L : E →L[ℝ] F) (U : Set E)
    (hU : U ∈ 𝓝 (0 : E)) (hlocal : ∀ z ∈ U, ‖L z‖ = ‖z‖) : E →ₗᵢ[ℝ] F where
  toLinearMap := L.toLinearMap
  norm_map' := norm_map_of_local L U hU hlocal

@[simp] theorem linearIsometryOfLocal_apply (L : E →L[ℝ] F) (U : Set E)
    (hU : U ∈ 𝓝 (0 : E)) (hlocal : ∀ z ∈ U, ‖L z‖ = ‖z‖) (z : E) :
    linearIsometryOfLocal L U hU hlocal z = L z := rfl

/-- The same linear map, promoted using finite-dimensional injectivity.
For the original normal plane both spaces are E2 and hd is rfl. -/
def linearIsometryEquivOfLocal [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) (U : Set E) (hU : U ∈ 𝓝 (0 : E))
    (hlocal : ∀ z ∈ U, ‖L z‖ = ‖z‖)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) : E ≃ₗᵢ[ℝ] F :=
  (linearIsometryOfLocal L U hU hlocal).toLinearIsometryEquiv hd

@[simp] theorem linearIsometryEquivOfLocal_apply
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) (U : Set E) (hU : U ∈ 𝓝 (0 : E))
    (hlocal : ∀ z ∈ U, ‖L z‖ = ‖z‖)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) (z : E) :
    linearIsometryEquivOfLocal L U hU hlocal hd z = L z := rfl

theorem linearIsometryEquivOfLocal_toContinuousLinearMap
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) (U : Set E) (hU : U ∈ 𝓝 (0 : E))
    (hlocal : ∀ z ∈ U, ‖L z‖ = ‖z‖)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) :
    (linearIsometryEquivOfLocal L U hU hlocal hd).toContinuousLinearEquiv.toContinuousLinearMap = L := by
  ext z
  rfl

#print axioms norm_map_of_local
#print axioms linearIsometryEquivOfLocal

end KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalLinearIsometry
