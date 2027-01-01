import Meridian036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2640000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 10500

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapNormalCharts SourceActualCapInteriorModel
open SourceCapFullDiskTransition SourceCapFilledProjectionNeighborhood SourceActualCapLocalNativeTube
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.Repair809

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)


open Registry809 Geometry.GG02.NormalizedFamily809
open SourceActualTwoCapGluing001
universe u v

variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion


theorem family_order (β : ℝ) (i : Normalized809Index x d n S) :
    (normalized809Family x d n S hn β i).order = n ∨
      (normalized809Family x d n S hn β i).order = 1 := by
  rcases i with ⟨e|p,hp⟩|q
  · right; rfl
  · left; rfl
  · rcases q with q|q
    · left; rfl
    · rcases q with q|q
      · left; rfl
      · right; rfl

theorem nonreal_generator {N : ℕ} (hN : 2 < N) :
    Real.sin (turnAngle N 1) ≠ 0 := by
  letI : NeZero N := ⟨by omega⟩
  have ht : (2:ℝ) < N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  have h₁ : (1:ZMod N).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hθ : turnAngle N 1 = 2 * Real.pi / N := by simp [turnAngle,h₁]
  rw [hθ]
  have hlt : 2 * Real.pi / (N:ℝ) < Real.pi := by
    rw [div_lt_iff₀ hn,mul_comm (2:ℝ)]
    exact mul_lt_mul_of_pos_left ht Real.pi_pos
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt).ne'

#print axioms family_order
#print axioms nonreal_generator
end Knot036.Chart
end
