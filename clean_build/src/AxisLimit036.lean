import AxisPoint036
import AxisDom036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ}
  {A : FirstMatrix} {B : ZeroMatrix} {α : ℝ} {δ : TangentMat}
  {C D : FibreConn} {H Z : ZeroMatrix} {σ τ : Fin 4 → FlatOp}

variable {r : GaussianAtlas U R b A B} {e : Plane → Plane}

theorem AxisInput.limit (d : AxisInput r α e δ C D H Z) :
    Tendsto (r.sector e H Z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ p, offLimit R b α δ C D H Z p)) := by
  obtain ⟨M,B₀,c,hc,hBound⟩ := d.dominate
  have hlim := split_domination (offEntry r e H Z) (offLimit R b α δ C D H Z) M B₀ c hc
    (fun h hh => (d.integrable h hh.1).1.aestronglyMeasurable) hBound d.point
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (d.integrable h hh).2.symm

#print axioms AxisInput.limit
end Knot036.Chart
end
