import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualCommonCut
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09SC02FilledChartRestriction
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
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01 SC02
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Mc" => ActualCapInterior x d n hn
local notation "Mset" => (capInteriorOpen x d n hn : Set Fc)
local notation "IF" => 𝓡∂ 4

def interiorCutCover (p : Mc) : Set Fc := by
  letI := capFilledChartedSpace x d n hn
  exact (extChartAt IF p.val).source ∩ Mset

theorem compactInteriorCut_exists (K : Set Fc) (hK : IsCompact K) (hKM : K ⊆ Mset) :
    letI := capFilledChartedSpace x d n hn
    ∃ s : Finset Mc, Nonempty (FiniteSmoothCut IF K (interiorCutCover x d n hn) s) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : SecondCountableTopology (EuclideanHalfSpace 4) := by
    unfold EuclideanHalfSpace
    infer_instance
  letI : SecondCountableTopology Fc := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) Fc
  letI : LocallyCompactSpace Fc := inferInstance
  have ho (p : Mc) : IsOpen (interiorCutCover x d n hn p) :=
    (isOpen_extChartAt_source p.val).inter (capInteriorOpen x d n hn).isOpen
  have hc : K ⊆ ⋃ p, interiorCutCover x d n hn p := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hKM hp⟩,mem_extChartAt_source p,hKM hp⟩
  exact exists_finiteSmoothCut IF K hK (interiorCutCover x d n hn) ho hc

#print axioms compactInteriorCut_exists
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
