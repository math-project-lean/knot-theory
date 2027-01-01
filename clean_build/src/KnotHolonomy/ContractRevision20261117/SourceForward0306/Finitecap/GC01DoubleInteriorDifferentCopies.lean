import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleInteriorChart
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Distinct original-copy INTERIOR charts have disjoint domains. This is
proved from the literal gluing relation, not from an assumed atlas theorem. -/
theorem actualDoubleInteriorChart_different_disjoint (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side other : Bool) (hside : side ≠ other) (p q : CapFilledCarrier x d n) :
    Disjoint (actualDoubleInteriorChart x d n hn side p).source
      (actualDoubleInteriorChart x d n hn other q).source := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  apply Set.disjoint_left.mpr
  intro z hz hw
  rw [actualDoubleInteriorChart_source] at hz hw
  obtain ⟨b,hb,hbz⟩ := hz
  obtain ⟨c,hc,hcz⟩ := hw
  have he := (inclusion_eq_iff (actualBoundary x d n hn) side other b c).mp
    (hbz.trans hcz.symm)
  exact he.2.elim hside hb.2

theorem actualDoubleInteriorChart_different_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side other : Bool) (hside : side ≠ other) (p q : CapFilledCarrier x d n) :
    let C := actualDoubleInteriorChart x d n hn side p
    let D := actualDoubleInteriorChart x d n hn other q
    ContDiffOn ℝ ∞ (fun u => D (C.symm u)) (C.target ∩ C.symm ⁻¹' D.source) := by
  let C := actualDoubleInteriorChart x d n hn side p
  let D := actualDoubleInteriorChart x d n hn other q
  have hd := Set.disjoint_left.mp (actualDoubleInteriorChart_different_disjoint x d n hn side other hside p q)
  dsimp only
  intro u hu
  exact False.elim (hd (C.map_target hu.1) hu.2)

#print axioms actualDoubleInteriorChart_different_disjoint
#print axioms actualDoubleInteriorChart_different_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
