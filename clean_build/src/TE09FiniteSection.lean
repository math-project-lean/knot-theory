import TE09BundlePerturbation
import TE09AffineFamily

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold IsManifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold 𝓘(ℝ, Plane) ∞ M] [T2Space M] [CompactSpace M]
  {E : M → Type v} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]

namespace OrientedBundleAtlas
variable (A : OrientedBundleAtlas.{u,v,w} E) (P : PlateauCover A.openCover)

def pieceChart (i : P.Index) : BundleChart E :=
  A.chart (P.partition.index (P.weightLabel i))

def coordinatePiece (i : P.Index) : Set Plane :=
  (A.pieceChart P i).base '' P.piece i

theorem piece_in_source (i : P.Index) : P.piece i ⊆ (A.pieceChart P i).base.source :=
  P.piece_subordinate i

theorem coordinatePiece_compact (i : P.Index) : IsCompact (A.coordinatePiece P i) :=
  (P.piece_compact i).image_of_continuousOn
    ((A.pieceChart P i).base.continuousOn.mono (A.piece_in_source P i))

theorem coordinatePiece_in_target (i : P.Index) :
    A.coordinatePiece P i ⊆ (A.pieceChart P i).base.target := by
  rintro u ⟨y, hy, rfl⟩
  exact (A.pieceChart P i).base.map_source (A.piece_in_source P i hy)

def PieceRegular (i : P.Index) (s : ∀ y, E y) : Prop :=
  ∀ u ∈ A.coordinatePiece P i, (A.pieceChart P i).coefficient s u = 0 →
    Bijective (fderiv ℝ ((A.pieceChart P i).coefficient s) u)

/-- Existing compact pieces admit a budget for the actual supported translation. -/
theorem preserve_piece {s : ∀ y, E y} (hs : A.Smooth s)
    (i j : P.Index) (hi : A.PieceRegular P i s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : Plane, ‖v‖ < ε →
      A.PieceRegular P i ((A.pieceChart P j).translate (P.cutoff j) v s) := by
  have hA := A.perturbationCoefficient_smooth
    (P.partition.index (P.weightLabel i)) (P.partition.index (P.weightLabel j))
    (P.cutoff j) (P.cutoff_smooth j) (P.support_subordinate j)
  obtain ⟨ε, hε, he⟩ := P018.TE09.compact_affineFamily_regular_stability
    (A.pieceChart P i).base.open_target (A.coordinatePiece_compact P i)
    (A.coordinatePiece_in_target P i) (hs (P.partition.index (P.weightLabel i))) hA hi
  refine ⟨ε, hε, ?_⟩
  intro v hv u hu hz
  rw [BundleChart.coefficient_translate] at hz ⊢
  exact he v hv u hu hz

/-- DG09 is applied to the actual current coefficient; the chosen parameter
then regularizes the next compact piece of the very same translated section. -/
theorem regularize_piece {s : ∀ y, E y} (hs : A.Smooth s)
    (j : P.Index) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Plane, ‖v‖ < ε ∧
      A.PieceRegular P j ((A.pieceChart P j).translate (P.cutoff j) v s) := by
  let a := A.pieceChart P j
  have hplateau : ∀ u ∈ A.coordinatePiece P j,
      ((P.cutoff j : M → ℝ) ∘ a.base.symm) =ᶠ[𝓝 u] fun _ => 1 := by
    rintro u ⟨y, hy, rfl⟩
    have hys := A.piece_in_source P j hy
    have hyT := a.base.map_source hys
    have heq := (a.base.symm.continuousAt hyT).tendsto.eventually
      (show ∀ᶠ z in 𝓝 (a.base.symm (a.base y)), (P.cutoff j : M → ℝ) z = 1 by
        rw [a.base.left_inv hys]
        exact P.plateau j y hy)
    exact heq
  obtain ⟨v, hv, hreg⟩ := TE09LocalAnalysis.exists_small_plateau_perturbation
    (a.coefficient s) a.base.target (A.coordinatePiece P j) a.base.open_target
    ((hs (P.partition.index (P.weightLabel j))).of_le (by simp))
    (A.coordinatePiece_in_target P j) ((P.cutoff j : M → ℝ) ∘ a.base.symm)
    hplateau ε hε
  refine ⟨v, hv, ?_⟩
  intro u hu hz
  rw [BundleChart.coefficient_own_translate] at hz ⊢
  exact hreg u hu hz

/-- Finite construction in the actual dependent section space. Every step
preserves all previously treated compact pieces by a derived positive budget. -/
theorem finite_regular_section (t : Finset P.Index) :
    ∃ s : ∀ y, E y, A.Smooth s ∧ ∀ i ∈ t, A.PieceRegular P i s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun y => 0, A.smooth_zero, by simp⟩
  | @insert j t hj ih =>
    obtain ⟨s, hs, hreg⟩ := ih
    obtain ⟨ε, hε, hpres⟩ := P018.TE09.finite_uniform_ball t
      (fun i v => A.PieceRegular P i ((A.pieceChart P j).translate (P.cutoff j) v s))
      (fun i hi => A.preserve_piece P hs i j (hreg i hi))
    obtain ⟨v, hv, hnew⟩ := A.regularize_piece P hs j ε hε
    refine ⟨(A.pieceChart P j).translate (P.cutoff j) v s, ?_, ?_⟩
    · exact A.smooth_translate hs (P.partition.index (P.weightLabel j))
        (P.cutoff j) (P.cutoff_smooth j) (P.support_subordinate j) v
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hnew
      · exact hpres v hv i hi

/-- A smooth section with invertible actual coefficient derivative at every
actual zero, constructed from the atlas and admitted GC10/DG09 producers. -/
theorem exists_regular_section :
    ∃ s : ∀ y, E y, A.Smooth s ∧
      ∀ y, s y = 0 → ∃ i : A.Index, y ∈ (A.chart i).base.source ∧
        Bijective (fderiv ℝ ((A.chart i).coefficient s) ((A.chart i).base y)) := by
  classical
  obtain ⟨P⟩ := plateauCover_exists A.openCover
  letI : Fintype P.Index := P.finiteIndex
  obtain ⟨s, hs, hr⟩ := A.finite_regular_section P Finset.univ
  refine ⟨s, hs, ?_⟩
  intro y hy
  obtain ⟨j, hj⟩ := P.exists_piece y
  have hys := A.piece_in_source P j hj
  refine ⟨P.partition.index (P.weightLabel j), hys, ?_⟩
  apply hr j (Finset.mem_univ j) ((A.pieceChart P j).base y) ⟨y, hj, rfl⟩
  have hleft : (A.pieceChart P j).base.symm ((A.pieceChart P j).base y) = y :=
    (A.pieceChart P j).base.left_inv hys
  change (A.pieceChart P j).frame
    ((A.pieceChart P j).base.symm ((A.pieceChart P j).base y))
    (s ((A.pieceChart P j).base.symm ((A.pieceChart P j).base y))) = 0
  rw [hleft, hy]
  exact (A.pieceChart P j).frame y |>.map_zero

#print axioms preserve_piece
#print axioms regularize_piece
#print axioms finite_regular_section
#print axioms exists_regular_section
end OrientedBundleAtlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
