import MetricDen036
import TopLocal036
import MetricCover036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry


open SC01
open Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)

theorem reading_sign (h : positive_coords C ρ) (a : NRaw M 4)
    (c : Patch M) (z : Plane) (hz : z ∈ c.target)
    (i : ι) (y : Plane) (hy : y ∈ (C i).target)
    (L : Plane →L[ℝ] Plane) (hl : L y = z)
    (he : ⇑(C i).symm = c.symm ∘ L) :
    ρ i y * top_reading C ρ a (c.symm z) = L.det * (coord c a z unit).re := by
  have hv : (C i).symm y = c.symm z := by rw [he,comp_apply,hl]
  have hf : MDifferentiableAt (eu) (eu) c.symm (L y) := by
    rw [hl]
    exact c.symm.contMDiffOn.mdifferentiableOn (by simp) _ hz |>.mdifferentiableAt
      (c.open_target.mem_nhds hz)
  have hc : coord (C i) a y unit = L.det • (coord c a z unit) := by
    change face (C i).symm a y unit = _
    rw [he,face_comp _ _ _ _ hf L.differentiableAt,L.fderiv,hl]
    exact top_transform (coord c a z) L unit
  rw [← hv,top_read_chart C ρ h _ i _ hy,hc,Complex.smul_re,smul_eq_mul,mul_div_cancel₀]
  exact (h.2.2.1 i y hy).ne'

#print axioms reading_sign
end Knot036.Tail
end
