import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualFiniteFlowCover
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

/-- A single positive time makes every pair of the actual finite native
flow patches agree on their compact closed overlap. ODE uniqueness, compactness
and a finite minimum construct this time; no overlap law is assumed. -/
theorem actualBoundary_finite_flow_compatible (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ∀ (P : actualBoundary x d n hn → NativeBoundaryFlowPatch (actualBoundary x d n hn)
        (actualNormalizedInwardVector x d n hn) (actualBoundaryDefiningCandidate x d n hn))
      (t : Finset (actualBoundary x d n hn))
      (L : actualBoundary x d n hn → Set (CapFilledCarrier x d n)),
      (∀ i, IsClosed (L i)) → (∀ i, L i ⊆ (P i).domain) →
      ∃ a : ℝ, 0 < a ∧ (∀ i ∈ t, a ≤ (P i).time) ∧
        ∀ i ∈ t, ∀ j ∈ t, ∀ b ∈ actualBoundary x d n hn ∩ L i ∩ L j,
        ∀ s ∈ Set.Ico 0 a, (P i).flow (b,s) = (P j).flow (b,s) := by
  classical
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  intro P t L hL hLP
  have hpair (ij : actualBoundary x d n hn × actualBoundary x d n hn) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ actualBoundary x d n hn ∩ L ij.1 ∩ L ij.2,
        ∀ s ∈ Set.Ico 0 δ, (P ij.1).flow (b,s) = (P ij.2).flow (b,s) := by
    let S := actualBoundary x d n hn ∩ L ij.1 ∩ L ij.2
    let a := min (P ij.1).time (P ij.2).time
    have ha : 0 < a := lt_min (P ij.1).time_pos (P ij.2).time_pos
    have htime1 : Set.Ico 0 a ⊆ Set.Ico 0 (P ij.1).time :=
      fun s hs => ⟨hs.1,lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have htime2 : Set.Ico 0 a ⊆ Set.Ico 0 (P ij.2).time :=
      fun s hs => ⟨hs.1,lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
    have hbase1 : S ⊆ (P ij.1).domain ∩ actualBoundary x d n hn :=
      fun b hb => ⟨hLP ij.1 hb.1.2,hb.1.1⟩
    have hbase2 : S ⊆ (P ij.2).domain ∩ actualBoundary x d n hn :=
      fun b hb => ⟨hLP ij.2 hb.2,hb.1.1⟩
    obtain ⟨δ,hδ,hδa,heq⟩ := actualNative_compact_boundary_overlap x d n hn S
      (((actualBoundary_compact x d n hn).inter_right (hL ij.1)).inter_right (hL ij.2))
      (fun b hb => hb.1.1) (P ij.1).flow (P ij.2).flow a ha
      ((P ij.1).continuous.mono (fun z hz => ⟨hbase1 hz.1,htime1 hz.2⟩))
      ((P ij.2).continuous.mono (fun z hz => ⟨hbase2 hz.1,htime2 hz.2⟩))
      (fun b hb => (P ij.1).initial b (hbase1 hb))
      (fun b hb => (P ij.2).initial b (hbase2 hb))
      (fun b hb s hs => ((P ij.1).derivative b (hbase1 hb) s (htime1 hs)).mono htime1)
      (fun b hb s hs => ((P ij.2).derivative b (hbase2 hb) s (htime2 hs)).mono htime2)
    exact ⟨δ,hδ,heq⟩
  choose δ hδ heq using hpair
  obtain ⟨a,ha,hat⟩ := finite_positive_common_bound t (fun i => (P i).time)
    (fun i _ => (P i).time_pos)
  obtain ⟨b,hb,hbt⟩ := finite_positive_common_bound (t.product t) δ (fun ij _ => hδ ij)
  refine ⟨min a b,lt_min ha hb,fun i hi => le_trans (min_le_left _ _) (hat i hi),?_⟩
  intro i hi j hj z hz s hs
  exact heq (i,j) z hz s ⟨hs.1,lt_of_lt_of_le hs.2
    (le_trans (min_le_right _ _) (hbt (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩)))⟩

#print axioms actualBoundary_finite_flow_compatible
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
