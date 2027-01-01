import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06OriginalPhysicalWindow
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open GC01 SC01 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
local notation "Jb" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "JF" => 𝓡∂ 4
local notation "JE" => 𝓘(ℝ,E4)
variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace Y] [ChartedSpace H Y] (J : ModelWithCorners ℝ E H)
theorem smooth_into_originalBoundary (f : Y → Bc)
    (hf : letI := capFilledChartedSpace x d n hn; ContMDiff J JF ∞ (fun y => (f y).val)) :
    letI := actualBoundaryChartedSpace x d n hn; ContMDiff J Jb ∞ f := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  have hf' : Continuous f := continuous_induced_rng.mpr hf.continuous
  intro y
  let p := f y
  let ep := actualBoundaryPartialChart x d n hn p
  let e := extChartAt JF p.val
  let g : Y → Fin 3 → ℝ := fun z => tangentialProjectCLM4 (e (f z).val)
  have hcoord (z : Y) (hz : f z ∈ ep.source) : ep (f z) = g z := by
    funext i; exact actualBoundaryPartialChart_forward x d n hn p (f z) hz i
  have hsource : f y ∈ ep.source := actualBoundaryPartialChart_center x d n hn p
  have he : ContMDiffAt JF JE ∞ e p.val :=
    (contMDiffOn_extChartAt (I:=JF) (n:=∞) (x:=p.val) _ (mem_chart_source _ _)).contMDiffAt
      ((chartAt (EuclideanHalfSpace 4) p.val).open_source.mem_nhds (mem_chart_source _ _))
  have hg : ContMDiffAt J Jb ∞ g y :=
    tangentialProjectCLM4.contDiff.contMDiff.contMDiffAt.comp y (he.comp y (hf y))
  have htar : g y ∈ ep.target := hcoord y hsource ▸ ep.map_source hsource
  have hi : ContMDiffOn Jb Jb ∞ ep.symm ep.target := contMDiffOn_chart_symm (I:=Jb) (n:=∞) (x:=p)
  have h := ((hi _ htar).contMDiffAt (ep.open_target.mem_nhds htar)).comp y hg
  apply h.congr_of_eventuallyEq
  filter_upwards [hf'.continuousAt (ep.open_source.mem_nhds hsource)] with z hz
  change f z = ep.symm (g z)
  rw [← hcoord z hz,ep.left_inv hz]
#print axioms smooth_into_originalBoundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
