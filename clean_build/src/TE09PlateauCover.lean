import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC10
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold
open scoped Topology ContDiff BigOperators Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09

universe u v
abbrev Plane := EuclideanSpace ℝ (Fin 2)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold 𝓘(ℝ, Plane) ∞ M] [T2Space M] [CompactSpace M]
  {ι : Type v}

/-- A finite plateau refinement constructed inside the positive supports of
the original GC10 partition. The partition's own weights are not assumed
to have any plateau. -/
structure PlateauCover (C : GC10Shared1082.OpenCover M univ ι) where
  partition : GC10Data univ ι C.region (ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞)
  Index : Type u
  finiteIndex : Fintype Index
  center : Index → M
  cutoff : ∀ j, SmoothBumpFunction 𝓘(ℝ, Plane) (center j)
  weightLabel : Index → partition.labels
  support_positive : ∀ j, tsupport (cutoff j) ⊆
    {y | 0 < partition.weight (weightLabel j).val y}
  piece : Index → Set M
  piece_compact : ∀ j, IsCompact (piece j)
  piece_cover : univ ⊆ ⋃ j, piece j
  plateau : ∀ j y, y ∈ piece j → (cutoff j : M → ℝ) =ᶠ[𝓝 y] 1

namespace PlateauCover
variable {C : GC10Shared1082.OpenCover M univ ι} (P : PlateauCover C)
attribute [instance] finiteIndex

theorem support_subordinate (j : P.Index) :
    tsupport (P.cutoff j) ⊆ C.region (P.partition.index (P.weightLabel j)) := by
  intro y hy
  apply P.partition.subordinate (P.weightLabel j)
  apply subset_closure
  exact ne_of_gt (P.support_positive j hy)

theorem piece_subordinate (j : P.Index) :
    P.piece j ⊆ C.region (P.partition.index (P.weightLabel j)) := by
  intro y hy
  apply P.support_subordinate j
  apply subset_closure
  change (P.cutoff j : M → ℝ) y ≠ 0
  rw [(P.plateau j y hy).eq_of_nhds]
  exact one_ne_zero

theorem cutoff_smooth (j : P.Index) :
    ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (P.cutoff j : M → ℝ) :=
  (P.cutoff j).contMDiff

theorem exists_piece (y : M) : ∃ j, y ∈ P.piece j :=
  mem_iUnion.mp (P.piece_cover (mem_univ y))

end PlateauCover

/-- Material construction from the admitted ordinary open cover, using the
admitted GC10 producer and new bump functions with smaller compact pieces. -/
theorem plateauCover_exists (C : GC10Shared1082.OpenCover M univ ι) :
    Nonempty (PlateauCover C) := by
  classical
  obtain ⟨D⟩ := GC10Data.ofOrdinary (E := Plane) C isClosed_univ
  have positive : ∀ y : M, ∃ p : D.labels, 0 < D.weight p.val y := by
    intro y
    have nz : (∑ p ∈ D.labels, D.weight p y) ≠ 0 := by
      rw [D.unity y (mem_univ y)]
      exact one_ne_zero
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    exact ⟨⟨p, hp⟩, lt_of_le_of_ne (D.nonnegative ⟨p,hp⟩ y) (Ne.symm hne)⟩
  choose label hlabel using positive
  let U : M → Set M := fun y => {z | 0 < D.weight (label y).val z}
  have Uopen : ∀ y, IsOpen (U y) := fun y =>
    isOpen_lt continuous_const (D.continuous (label y))
  obtain ⟨κ, f, hf⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ, Plane)
    (s := (univ : Set M)) (U := U) isClosed_univ
    (fun y _ => (Uopen y).mem_nhds (hlabel y))
  letI : Fintype κ := f.fintype
  let W : κ → Set M := fun j => interior {y | (f j : M → ℝ) y = 1}
  have covers : (univ : Set M) ⊆ ⋃ j, W j := by
    intro y hy
    obtain ⟨j, hj⟩ := f.eventuallyEq_one' y hy
    exact mem_iUnion.mpr ⟨j, mem_interior_iff_mem_nhds.mpr hj⟩
  obtain ⟨K, hKcover, hKclosed, hKW⟩ := exists_subset_iUnion_closed_subset
    isClosed_univ (fun j => isOpen_interior (s := {y | (f j : M → ℝ) y = 1}))
    (fun y _ => Set.toFinite {j | y ∈ W j}) covers
  refine ⟨{ partition := D
            Index := κ
            finiteIndex := inferInstance
            center := f.c
            cutoff := fun j => f j
            weightLabel := fun j => label (f.c j)
            support_positive := hf
            piece := K
            piece_compact := fun j => (hKclosed j).isCompact
            piece_cover := hKcover
            plateau := ?_ }⟩
  intro j y hy
  exact mem_interior_iff_mem_nhds.mp (hKW j hy)

#print axioms plateauCover_exists
#print axioms PlateauCover.support_subordinate
#print axioms PlateauCover.piece_subordinate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
