import AxisTime036
import PulseForm036
import HeightSmooth036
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
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "yv" => 𝓘(ℝ,V)
local notation "tr" => 𝓘(ℝ,ℝ)
local notation "yvP" => (yv).prod (tr)

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)
variable [CompactSpace Y] [T2Space M]
def axial (H : M → ℝ) (i : ι) (z : Plane) : Plane :=
  ∑ j, gradient C R H i z j • frameVector (R i z) j

theorem axis_velocity (h : collared e γ r) (hs : straight_end C R e)
    (H : M → ℝ) (he : ∀ p, 0 < r p → H p = r p)
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) (hp : 0 < r ((C i).symm z))
    (s : ℝ) (ht : 0 < r ((C i).symm z)+s) :
    vel (eu) (eu) (walk e γ s) ((C i).symm z)
      (vel (eu) (eu) (C i).symm z (axial C R H i z)) = timeVel e γ ((C i).symm z) s := by
  let p := (C i).symm z
  have hw : 0 < r (walk e γ s p) := (walk_height e r h s p hp ht.le).symm ▸ ht
  have hh := (collar_target e r h _ hw).1
  have hi : Injective (vel (eu) (yvP) e.symm (walk e γ s p)) :=
    LeftInverse.injective (g:=vel (yvP) (eu) e (e.symm (walk e γ s p))) (vel_right (yvP) (eu) e hh)
  apply hi
  rw [walk_vel e r h s p hp ht]
  exact (axis_gradient C R e r h hs H he i z hz hp).2.trans (time_post e r h p s hp ht).symm

theorem pulse_axis (h : collared e γ r) (hs : straight_end C R e)
    (H : M → ℝ) (he : ∀ p, 0 < r p → H p = r p) (a : NForm M 1)
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) (hp : 0 < r ((C i).symm z))
    (s : ℝ) (ht : 0 < r ((C i).symm z)+s) :
    signal (pulseForm e r h a s) ((C i).symm z) =
      coord (C i) (moved e r h s a).val z ![axial C R H i z] := by
  apply congrArg (a.val (walk e γ s ((C i).symm z)))
  funext j
  fin_cases j
  exact (axis_velocity C R e r h hs H he i z hz hp s ht).symm

theorem pulse_two (h : collared e γ r) (hs : straight_end C R e)
    (H : M → ℝ) (he : ∀ p, 0 < r p → H p = r p) (a : NForm M 2)
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) (hp : 0 < r ((C i).symm z))
    (s : ℝ) (ht : 0 < r ((C i).symm z)+s) (v : Plane) :
    side (sweep (travel e γ) (C i).symm) a.val (z,s) ![(0,1),(v,0)] =
      coord (C i) (moved e r h s a).val z ![axial C R H i z,v] := by
  apply congrArg (a.val (walk e γ s ((C i).symm z)))
  funext j
  fin_cases j
  · exact (edge_time e r h (C i) z hz s).trans (axis_velocity C R e r h hs H he i z hz hp s ht).symm
  · exact edge_space e r h (C i) z hz s v

theorem axis_deriv (h : collared e γ r) (hs : straight_end C R e)
    (H : M → ℝ) (he : ∀ p, 0 < r p → H p = r p) (a : NForm M 1)
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) (hp : 0 < r ((C i).symm z))
    (s : ℝ) (ht : 0 < r ((C i).symm z)+s) (v : Plane) :
    HasDerivAt (fun t => coord (C i) (moved e r h t a).val z ![v])
      (coord (C i) (dForm (pulseForm e r h a s)).val z ![v] +
        coord (C i) (moved e r h s (dForm a)).val z ![axial C R H i z,v]) s := by
  rw [← pulse_two C R e r h hs H he (dForm a) i z hz hp s ht v]
  exact moving_deriv e r h _ _ _ hz _ _
#print axioms axial
#print axioms axis_velocity
#print axioms pulse_axis
#print axioms pulse_two
#print axioms axis_deriv
end Knot036.Tail
end
