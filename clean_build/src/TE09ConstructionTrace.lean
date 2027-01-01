import TE09SectionZeros

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold IsManifold
open scoped Topology ContDiff Manifold Classical

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold 𝓘(ℝ, Plane) ∞ M] [T2Space M] [CompactSpace M]
  {E : M → Type v} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]

namespace OrientedBundleAtlas

/-- A literal finite construction from zero by the prescribed supported section translations.
Each step records a positive budget, the actual small parameter, regularity of the new compact
piece, and regularity preservation on every previous compact piece for every smaller parameter. -/
inductive Built (A : OrientedBundleAtlas.{u,v,w} E) (P : PlateauCover A.openCover) :
    Finset P.Index → (∀ y, E y) → Prop where
  | zero : Built A P ∅ (fun _ => 0)
  | step {t : Finset P.Index} {s : ∀ y, E y}
      (j : P.Index) (v : Plane) (ε : ℝ)
      (previous : Built A P t s) (new_index : j ∉ t)
      (positive_budget : 0 < ε) (small_parameter : ‖v‖ < ε)
      (preserve_previous : ∀ z : Plane, ‖z‖ < ε → ∀ i ∈ t,
        A.PieceRegular P i ((A.pieceChart P j).translate (P.cutoff j) z s))
      (regular_new : A.PieceRegular P j
        ((A.pieceChart P j).translate (P.cutoff j) v s)) :
      Built A P (insert j t) ((A.pieceChart P j).translate (P.cutoff j) v s)

variable (A : OrientedBundleAtlas.{u,v,w} E) (P : PlateauCover A.openCover)

/-- Strengthening of `finite_regular_section` that retains the actual construction trace. -/
theorem constructed_regular_section (t : Finset P.Index) :
    ∃ s : ∀ y, E y, A.Smooth s ∧ A.Built P t s ∧ ∀ i ∈ t, A.PieceRegular P i s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, A.smooth_zero, Built.zero, by simp⟩
  | @insert j t hj ih =>
    obtain ⟨s, hs, hbuilt, hreg⟩ := ih
    obtain ⟨ε, hε, hpres⟩ := P018.TE09.finite_uniform_ball t
      (fun i v => A.PieceRegular P i ((A.pieceChart P j).translate (P.cutoff j) v s))
      (fun i hi => A.preserve_piece P hs i j (hreg i hi))
    obtain ⟨v, hv, hnew⟩ := A.regularize_piece P hs j ε hε
    refine ⟨(A.pieceChart P j).translate (P.cutoff j) v s, ?_, ?_, ?_⟩
    · exact A.smooth_translate hs (P.partition.index (P.weightLabel j))
        (P.cutoff j) (P.cutoff_smooth j) (P.support_subordinate j) v
    · exact Built.step j v ε hbuilt hj hε hv hpres hnew
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hnew
      · exact hpres v hv i hi

/-- The actual final section has a full finite translation trace, finitely many actual zeros,
and invertible actual coefficient derivatives at every actual zero. -/
theorem exists_finite_regular_section_with_trace :
    ∃ P : PlateauCover A.openCover, ∃ s : ∀ y, E y,
      A.Smooth s ∧ A.Built P (@Finset.univ P.Index P.finiteIndex) s ∧
      (A.ZeroSet s).Finite ∧
      ∀ y, s y = 0 → ∃ i : A.Index, y ∈ (A.chart i).base.source ∧
        Bijective (fderiv ℝ ((A.chart i).coefficient s) ((A.chart i).base y)) := by
  classical
  obtain ⟨P⟩ := plateauCover_exists A.openCover
  let : Fintype P.Index := P.finiteIndex
  obtain ⟨s, hs, hbuilt, hr⟩ := A.constructed_regular_section P Finset.univ
  have hactual : ∀ y, s y = 0 → ∃ i : A.Index, y ∈ (A.chart i).base.source ∧
      Bijective (fderiv ℝ ((A.chart i).coefficient s) ((A.chart i).base y)) := by
    intro y hy
    obtain ⟨j, hj⟩ := P.exists_piece y
    have hys := A.piece_in_source P j hj
    refine ⟨P.partition.index (P.weightLabel j), hys, ?_⟩
    apply hr j (Finset.mem_univ j) ((A.pieceChart P j).base y) ⟨y, hj, rfl⟩
    exact ((A.pieceChart P j).coefficient_zero_iff s hys).mpr hy
  exact ⟨P, s, hs, hbuilt, A.zeroSet_finite hs hactual, hactual⟩

#print axioms constructed_regular_section
#print axioms exists_finite_regular_section_with_trace

end OrientedBundleAtlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
