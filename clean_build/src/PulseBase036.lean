import CartanTime036
import PrismDifferential036
import SidePull036
import MovedPair036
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
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "yv" => 𝓘(ℝ,V)
local notation "tr" => 𝓘(ℝ,ℝ)
local notation "yvP" => (yv).prod (tr)
local notation "Dr" => PartialDiffeomorph (yvP) (eu) (Y × ℝ) M ∞

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)
local notation "metricV" => (V →L[ℝ] V →L[ℝ] ℝ)
variable [CompactSpace Y] [T2Space M]
def timeVel (e : Dr) (γ : ℝ) (p : M) (s : ℝ) : Plane :=
  vel (tr) (eu) (fun t => walk e γ t p) s 1

def pulse (e : Dr) (γ : ℝ) (a : NForm M 1) (s : ℝ) (p : M) : ℂ :=
  a.val (walk e γ s p) ![timeVel e γ p s]

theorem sweep_patch (h : collared e γ r) (c : Patch M) (q : PS) (hq : q.1 ∈ c.target) :
    ContMDiffAt (euS) (eu) ∞ (sweep (travel e γ) c.symm) q :=
  (travel_smooth e r h).contMDiffAt.comp q
    (((c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds hq)).comp q
      contDiff_fst.contMDiff.contMDiffAt).prodMk contDiff_snd.contMDiff.contMDiffAt)

theorem side_patch (h : collared e γ r) (c : Patch M) (a : NForm M k)
    (q : PS) (hq : q.1 ∈ c.target) :
    ContDiffAt ℝ ∞ (side (sweep (travel e γ) c.symm) a.val) q := by
  let f := sweep (travel e γ) c.symm
  let d := mainPatch (f q)
  have hx : f q ∈ d.source := mem_chart_source _ _
  have hp : IsOpen ((Prod.fst : PS → Plane) ⁻¹' c.target) := c.open_target.preimage continuous_fst
  have hs : ContMDiffOn (euS) (eu) ∞ f (Prod.fst ⁻¹' c.target) :=
    fun z hz => (sweep_patch e r h c z hz).contMDiffWithinAt
  have hd := side_moving d f a.val _ hp hs (coord_smooth a d)
  exact hd.contDiffAt (inter_mem (hp.mem_nhds hq)
    ((sweep_patch e r h c q hq).continuousAt (d.open_source.mem_nhds hx)))

theorem edge_time (h : collared e γ r) (c : Patch M) (z : Plane) (hz : z ∈ c.target) (s : ℝ) :
    vel (euS) (eu) (sweep (travel e γ) c.symm) (z,s) (0,1) =
      timeVel e γ (c.symm z) s := by
  let g := fun t : ℝ => (z,t)
  have hg : HasFDerivAt g (ContinuousLinearMap.inr ℝ Plane ℝ) s :=
    (hasFDerivAt_const z s).prodMk (hasFDerivAt_id s)
  have he := vel_comp (tr) (euS) (eu) (f:=g) (x:=s)
    ((sweep_patch e r h c (z,s) hz).mdifferentiableAt (by simp))
    (mdifferentiableAt_iff_differentiableAt.mpr hg.differentiableAt)
  rw [vel_space,hg.fderiv] at he
  exact (DFunLike.congr_fun he 1).symm

theorem edge_space (h : collared e γ r) (c : Patch M) (z : Plane) (hz : z ∈ c.target)
    (s : ℝ) (v : Plane) :
    vel (euS) (eu) (sweep (travel e γ) c.symm) (z,s) (v,0) =
    vel (eu) (eu) (walk e γ s) (c.symm z) (vel (eu) (eu) c.symm z v) := by
  let g := fun x : Plane => (x,s)
  have hg : HasFDerivAt g (ContinuousLinearMap.inl ℝ Plane ℝ) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const s z)
  have he := vel_comp (eu) (euS) (eu) (f:=g) (x:=z)
    ((sweep_patch e r h c (z,s) hz).mdifferentiableAt (by simp))
    (mdifferentiableAt_iff_differentiableAt.mpr hg.differentiableAt)
  rw [vel_space,hg.fderiv] at he
  have hw := vel_comp (eu) (eu) (eu) (f:=(c.symm : Plane → M)) (x:=z)
    ((walk_smooth e r h s).mdifferentiable (by simp) (c.symm z))
    (c.symm.mdifferentiableAt (by simp) hz)
  exact (DFunLike.congr_fun he v).symm.trans (DFunLike.congr_fun hw v)

theorem pulse_chart (h : collared e γ r) (c : Patch M) (a : NForm M 1)
    (z : Plane) (hz : z ∈ c.target) (s : ℝ) :
    pulse e γ a s (c.symm z) = side (sweep (travel e γ) c.symm) a.val (z,s) ![(0,1)] := by
  apply congrArg (a.val (walk e γ s (c.symm z)))
  funext i
  fin_cases i
  exact (edge_time e r h c z hz s).symm

theorem moving_slot (h : collared e γ r) (c : Patch M) (a : NForm M 1)
    (z : Plane) (hz : z ∈ c.target) (s : ℝ) (v : Plane) :
    coord c (moved e r h s a).val z ![v] =
    side (sweep (travel e γ) c.symm) a.val (z,s) ![(v,0)] := by
  apply congrArg (a.val (walk e γ s (c.symm z)))
  funext i
  fin_cases i
  exact (edge_space e r h c z hz s v).symm
#print axioms timeVel
#print axioms pulse
#print axioms sweep_patch
#print axioms side_patch
#print axioms edge_time
#print axioms edge_space
#print axioms pulse_chart
#print axioms moving_slot
end Knot036.Tail
end
