import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06UniformPositiveWindow
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualData
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel SourceCapBranchedCarrier SourceCapFilledChartedSpace
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => CapFilledCarrier x d n
local notation "B" => actualBoundary x d n hn
/-- The same actual A1 collar works for every open boundary neighborhood;
a single positive normal interval is chosen before choosing a boundary point. -/
theorem actualUniformBoundaryNeighborhood :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : F × ℝ → F,
      (∀ b : B, γ (b.val,0) = b.val) ∧
      (∀ U : Set F, IsOpen U → B ⊆ U → ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
        ∀ b : B, ∀ t ∈ Ico 0 δ, γ (b.val,t) ∈ U) := by
  letI := capFilledChartedSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  obtain ⟨ε,hε,γ,H,hH,hU,hf,hi,hz,_,_⟩ := actualBoundary_bismooth_collar x d n hn
  refine ⟨ε,hε,γ,fun b => hz b.val b.property,?_⟩
  intro U hO hB
  let j : B × ↥(Ico 0 ε) → ↥(B ×ˢ Ico 0 ε) :=
    fun z => ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst |>.prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  let g : C(B × ↥(Ico 0 ε), F) := ⟨fun z => (H (j z)).val,
    continuous_subtype_val.comp (H.continuous.comp hj)⟩
  have he (b : B) (t : ↥(Ico 0 ε)) : g (b,t) = γ (b.val,t.val) := hH (j (b,t))
  obtain ⟨δ,hδ,hδ',hmem⟩ := uniform_collar_window hε g U hO (fun b => by
    rw [he,hz b.val b.property]; exact hB b.property)
  refine ⟨δ,hδ,hδ',?_⟩
  intro b t ht
  let q : ↥(Ico 0 ε) := ⟨t,ht.1,ht.2.trans hδ'⟩
  exact (he b q) ▸ hmem b q ht.2
#print axioms actualUniformBoundaryNeighborhood
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
