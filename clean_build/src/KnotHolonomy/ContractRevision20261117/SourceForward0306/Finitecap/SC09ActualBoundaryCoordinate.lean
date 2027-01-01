import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => (actualBoundary x d n hn : Type)
local notation "IF" => 𝓡∂ 4
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)

theorem boundaryCoordinate_domain (p : Bc) :
    letI := capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    mapDomain IF IB (Subtype.val : Bc → Fc) p p.val = (extChartAt IB p).target := by
  letI := capFilledChartedSpace x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  let e := extChartAt IB p
  ext u
  constructor
  · exact fun h => h.1
  · intro hu
    have hy : e.symm u ∈ (actualBoundaryPartialChart x d n hn p).source := by
      have h := e.map_target hu
      change e.symm u ∈ (extChartAt IB p).source at h
      rw [extChartAt_source] at h
      exact h
    have hv := hy
    rw [actualBoundaryPartialChart_source] at hv
    refine ⟨hu, ?_⟩
    change (e.symm u).val ∈ (extChartAt IF p.val).source
    rw [extChartAt_source]
    exact hv

theorem boundaryCoordinate_eq (p : Bc) (u : Fin 3 → ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    u ∈ (extChartAt IB p).target →
    coordMap IF IB (Subtype.val : Bc → Fc) p p.val u = tangentialInsertCLM4 u := by
  letI := capFilledChartedSpace x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  intro hu
  let e := extChartAt IB p
  have hy : e.symm u ∈ (actualBoundaryPartialChart x d n hn p).source := by
    have h := e.map_target hu
    change e.symm u ∈ (extChartAt IB p).source at h
    rw [extChartAt_source] at h
    exact h
  have h := actualBoundaryPartialChart_forward_insert x d n hn p (e.symm u) hy
  have hRight : (actualBoundaryPartialChart x d n hn p) (e.symm u) = u := e.right_inv hu
  rw [hRight] at h
  exact h.symm

#print axioms boundaryCoordinate_domain
#print axioms boundaryCoordinate_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
