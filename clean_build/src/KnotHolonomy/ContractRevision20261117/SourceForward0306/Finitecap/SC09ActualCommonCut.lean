import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09FiniteSmoothCut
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
open GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => (actualBoundary x d n hn : Type)
local notation "Mset" => ((capInteriorOpen x d n hn) : Set Fc)
local notation "IF" => 𝓡∂ 4

abbrev CommonLabel := Bc ⊕ Fc

def actualCutCover (a : CommonLabel x d n hn) : Set Fc := by
  letI := capFilledChartedSpace x d n hn
  exact a.elim (fun b => (chartAt (EuclideanHalfSpace 4) b.val).source)
    (fun p => (chartAt (EuclideanHalfSpace 4) p).source ∩ Mset)

theorem actualCutCover_open (a : CommonLabel x d n hn) : IsOpen (actualCutCover x d n hn a) := by
  letI := capFilledChartedSpace x d n hn
  cases a with
  | inl b => exact (chartAt (EuclideanHalfSpace 4) b.val).open_source
  | inr p => exact (chartAt (EuclideanHalfSpace 4) p).open_source.inter (capInteriorOpen x d n hn).isOpen

theorem actualCutCover_covers : (univ : Set Fc) ⊆ ⋃ a, actualCutCover x d n hn a := by
  letI := capFilledChartedSpace x d n hn
  intro p _
  by_cases h : p ∈ Mset
  · exact mem_iUnion.mpr ⟨Sum.inr p,mem_chart_source (EuclideanHalfSpace 4) p,h⟩
  · have hb : p ∈ actualBoundary x d n hn := h
    exact mem_iUnion.mpr ⟨Sum.inl ⟨p,hb⟩,mem_chart_source (EuclideanHalfSpace 4) p⟩

theorem actualCommonCut_exists :
    letI := capFilledChartedSpace x d n hn
    ∃ s : Finset (CommonLabel x d n hn),
      Nonempty (FiniteSmoothCut IF univ (actualCutCover x d n hn) s) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : SecondCountableTopology (EuclideanHalfSpace 4) := by
    unfold EuclideanHalfSpace
    infer_instance
  letI : SecondCountableTopology Fc := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) Fc
  letI : LocallyCompactSpace Fc := inferInstance
  exact exists_finiteSmoothCut IF univ isCompact_univ (actualCutCover x d n hn)
    (actualCutCover_open x d n hn) (actualCutCover_covers x d n hn)

#print axioms actualCutCover_covers
#print axioms actualCommonCut_exists
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
