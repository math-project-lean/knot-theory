import PathChart036
import ReadTop036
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

variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)
local notation "metricV" => (V →L[ℝ] V →L[ℝ] ℝ)
variable [CompactSpace Y] [T2Space M]
theorem moving_chart (h : collared e γ r) (s : ℝ) (c d : Patch M) (z : Plane)
    (hz : z ∈ c.target) (hy : walk e γ s (c.symm z) ∈ d.source) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun t => pathChart e γ t c d)) (s,z) := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × Plane) (eu) ∞ (fun q : ℝ × Plane => c.symm q.2) (s,z) :=
    (c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds hz)).comp (s,z)
      (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × Plane) (tr) ∞ Prod.fst (s,z) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  apply contMDiffAt_iff_contDiffAt.mp
  exact (d.contMDiffOn.contMDiffAt (d.open_source.mem_nhds hy)).comp (s,z)
    ((travel_smooth e r h).contMDiffAt.comp (s,z) (h1.prodMk h2))

theorem walk_det_cont (h : collared e γ r) (s : ℝ) (c d : Patch M) (z : Plane)
    (hz : z ∈ c.target) (hy : walk e γ s (c.symm z) ∈ d.source) :
    ContinuousAt (fun t => (fderiv ℝ (pathChart e γ t c d) z).det) s := by
  have hh : ContDiffAt ℝ ∞ (fun t => fderiv ℝ (pathChart e γ t c d) z) s :=
    (moving_chart e r h s c d z hz hy).fderiv (g:=fun _ => z) contDiffAt_const (by simp)
  exact ContinuousLinearMap.continuous_det.continuousAt.comp hh.continuousAt

theorem walk_det_change (h : collared e γ r) (hc : positive_coords C ρ)
    (s : ℝ) (c : Patch M) (j k : ι) (z : Plane) (hz : z ∈ c.target)
    (hj : walk e γ s (c.symm z) ∈ (C j).source)
    (hk : walk e γ s (c.symm z) ∈ (C k).source) :
    0 < (fderiv ℝ (pathChart e γ s c (C j)) z).det ↔
      0 < (fderiv ℝ (pathChart e γ s c (C k)) z).det := by
  let a := (C j).symm.trans (C k)
  let b := pathChart e γ s c (C j)
  have he : (C j).symm (b z) = walk e γ s (c.symm z) := (C j).toPartialEquiv.left_inv hj
  have hz' : b z ∈ a.source := ⟨(C j).toPartialEquiv.map_source hj,by change (C j).symm (b z) ∈ (C k).source; rw [he]; exact hk⟩
  have hab := hc.2.2.2 j k (b z) hz'
  have ha : 0 < (fderiv ℝ a (b z)).det := by
    have h1 : 0 < ρ j (b z) := hc.2.2.1 _ _ hz'.1
    rw [hab] at h1
    exact pos_of_mul_pos_left h1 (hc.2.2.1 k (a (b z)) ((C k).toPartialEquiv.map_source hz'.2)).le
  have hb := (path_smooth e r h s c (C j) z hz hj).differentiableAt (by simp)
  have hda : DifferentiableAt ℝ a (b z) :=
    (contMDiffAt_iff_contDiffAt.mp (a.contMDiffOn.contMDiffAt
      (a.open_source.mem_nhds hz'))).differentiableAt (by simp)
  have hg : pathChart e γ s c (C k) =ᶠ[𝓝 z] (a : Plane → Plane) ∘ b := by
    have hq := ((walk_smooth e r h s).continuous.continuousAt.comp
      (c.symm.contMDiffOn.continuousOn.continuousAt (c.open_target.mem_nhds hz)))
    filter_upwards [hq.eventually ((C j).open_source.mem_nhds hj)] with x hx
    exact congrArg (fun y => (C k) y) ((C j).toPartialEquiv.left_inv hx).symm
  rw [hg.fderiv_eq,fderiv_comp z hda hb]
  change 0 < (fderiv ℝ b z).det ↔
    0 < LinearMap.det ((fderiv ℝ a (b z)).toLinearMap.comp (fderiv ℝ b z).toLinearMap)
  rw [LinearMap.det_comp]
  exact (mul_pos_iff_of_pos_left ha).symm
#print axioms moving_chart
#print axioms walk_det_cont
#print axioms walk_det_change
end Knot036.Tail
end
