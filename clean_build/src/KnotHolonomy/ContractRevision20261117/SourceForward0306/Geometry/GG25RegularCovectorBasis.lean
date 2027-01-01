import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PhysicalAnchorCovectorChart
noncomputable section
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
theorem choose_basis_in_open {m : ℕ} (T : Set (Coord m)) (ot : IsOpen T) (nt : T.Nonempty) :
    ∃ B : Module.Basis (Fin m) ℝ (Coord m), ∀ i, B i ∈ T := by
  classical
  let V := Submodule.span ℝ T
  have sp : ⊤ ≤ V := (V.eq_top_of_nonempty_interior'
    (nt.mono (ot.subset_interior_iff.mpr (show T ⊆ (V:Set (Coord m)) from Submodule.subset_span)))).ge
  let b := Module.Basis.ofSpan sp
  letI := b.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℝ _)
  let r := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b).symm.trans (Module.finrank_fin_fun ℝ))
  exact ⟨b.reindex r,fun i => by rw [Module.Basis.reindex_apply]; exact Module.Basis.ofSpan_subset sp ⟨_,rfl⟩⟩
theorem regular_anchor_basis {m : ℕ} {F : Phase m → ℝ} {c : Coord m}
    (H : OpenPartialHomeomorph (Coord m) (Coord m)) (ef : (H : Coord m → Coord m)=anchorCov F c) (hc : c∈H.source)
    (N R : Set (Coord m)) (oN : IsOpen N) (cN : c∈N) (oR : IsOpen R) (dR : Dense R) :
    ∃ (a : Fin m → Coord m) (B : Module.Basis (Fin m) ℝ (Coord m)),
    ∀ i, a i∈N ∩ R ∧ anchorCov F c (a i)=B i := by
  let T := (H.source ∩ N) ∩ R
  have ot : IsOpen T := (H.open_source.inter oN).inter oR
  have nT : T.Nonempty := dR.inter_open_nonempty _ (H.open_source.inter oN) ⟨c,hc,cN⟩
  obtain ⟨B,b⟩ := choose_basis_in_open (H '' T) (H.isOpen_image_of_subset_source ot (fun _ h => h.1.1)) (nT.image H)
  choose a ha eq using b
  exact ⟨a,B,fun i => ⟨⟨(ha i).1.2,(ha i).2⟩,ef ▸ eq i⟩⟩
#print axioms regular_anchor_basis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
