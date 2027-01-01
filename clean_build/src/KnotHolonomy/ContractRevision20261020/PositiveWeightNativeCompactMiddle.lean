import KnotHolonomy.ContractRevision20261020.PositiveWeightActualTime

/-!
The literal completion has a compact ambient middle and exactly its two
specified cylindrical tails. This is proved from the actual quotient and
already verified compact blow-up and exhaustive original boundary collars.
The complement of the surface in that middle is not asserted compact: the
surface is handled by the actual orbifold charts in subsequent estimates.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open PositiveWeightSupply

variable {K : Representative} (d : ImmersedDisk K)

def nativeClosedEndSlab (R : ℝ) (side : Bool)
    (p : UnitS3 × Set.Icc (0 : ℝ) R) : Completion.Ambient d :=
  if side then Completion.outerEnd d (p.1, ⟨p.2.val, p.2.property.1⟩)
  else Completion.innerEndMap d (p.1, ⟨p.2.val, p.2.property.1⟩)

/-- The maps are the original quotient attachment maps on closed time slabs. -/
theorem nativeClosedEndSlab_continuous (R : ℝ) (side : Bool) :
    Continuous (nativeClosedEndSlab d R side) := by
  have houter : Continuous (Completion.outerBoundary d) := by
    apply Continuous.subtype_mk
    exact (globalOuterCollar_isOpenEmbedding d).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hinner : Continuous (Completion.innerBoundary d) := by
    apply Continuous.subtype_mk
    exact (globalInnerCollar_isOpenEmbedding d).continuous.comp
      (continuous_id.prodMk continuous_const)
  have htime : Continuous (fun p : UnitS3 × Set.Icc (0 : ℝ) R =>
      (⟨p.2.val, p.2.property.1⟩ : Completion.EndTime)) :=
    continuous_snd.subtype_val.subtype_mk _
  cases side with
  | false =>
      exact (Completion.endMap_continuous (Completion.AmbientBoundary d)).comp
        ((hinner.comp continuous_fst).prodMk htime)
  | true =>
      exact (Completion.endMap_continuous (Completion.AmbientBoundary d)).comp
        ((houter.comp continuous_fst).prodMk htime)

theorem nativeClosedEndSlab_range_isCompact (R : ℝ) (side : Bool) :
    IsCompact (range (nativeClosedEndSlab d R side)) :=
  isCompact_range (nativeClosedEndSlab_continuous d R side)

/-- No additional noncompact part can be attached behind the two named ends:
the bounded-time portion is compact in the literal ambient completion. -/
theorem nativeAttachedTime_sublevel_isCompact (R : ℝ) :
    IsCompact {q : Completion.Ambient d | actualAttachedTime d q ≤ R} := by
  have hclosed : IsClosed {q : Completion.Ambient d | actualAttachedTime d q ≤ R} :=
    isClosed_le (actualAttachedTime_continuous d) continuous_const
  have hc : IsCompact (range (Completion.ambientCore d)) :=
    isCompact_range (Completion.core_continuous (Completion.AmbientBoundary d))
  have he : IsCompact (⋃ side : Bool, range (nativeClosedEndSlab d R side)) :=
    isCompact_iUnion (nativeClosedEndSlab_range_isCompact d R)
  apply (hc.union he).of_isClosed_subset hclosed
  intro q hq
  revert hq
  refine Quotient.inductionOn q ?_
  intro p
  cases p with
  | inl x =>
      intro _
      exact Or.inl ⟨x, rfl⟩
  | inr p =>
      intro ht
      change p.2.val ≤ R at ht
      rcases actualBoundary_cover d p.1 with ⟨x, hx⟩ | ⟨x, hx⟩
      · refine Or.inr (mem_iUnion.mpr ⟨true, ⟨(x, ⟨p.2.val, p.2.property, ht⟩), ?_⟩⟩)
        change Completion.ambientEnd d
          (Completion.outerBoundary d x, ⟨p.2.val, p.2.property⟩) = Completion.ambientEnd d p
        rw [← hx]
      · refine Or.inr (mem_iUnion.mpr ⟨false, ⟨(x, ⟨p.2.val, p.2.property, ht⟩), ?_⟩⟩)
        change Completion.ambientEnd d
          (Completion.innerBoundary d x, ⟨p.2.val, p.2.property⟩) = Completion.ambientEnd d p
        rw [← hx]

/-- The exact t>1 tails cover everything outside this same compact middle. -/
theorem nativeCompletion_middle_or_exact_tail (q : Completion.Ambient d) :
    actualAttachedTime d q ≤ 1 ∨
      ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
        1 < p.2.val ∧ ASDGeometry.openEndMap (d := d) side p = q := by
  by_cases ht : actualAttachedTime d q ≤ 1
  · exact Or.inl ht
  · have hgt : 1 < actualAttachedTime d q := lt_of_not_ge ht
    obtain ⟨side, p, hp⟩ := exists_actualOpenEnd_of_attachedTime_pos d q (by linarith)
    refine Or.inr ⟨side, p, ?_, hp⟩
    have htime := actualAttachedTime_openEnd_all d side p
    rw [hp] at htime
    linarith

variable {d} (G : Completion.Geometry d)

/-- The same exhaustive decomposition holds for each original physical point,
retaining the exact original complement witness and exact end time. -/
theorem nativeComplement_middle_or_exact_tail (q : ASDGeometry.Complement G) :
    actualAttachedTime d q.val ≤ 1 ∨
      ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
        (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
        q = ASDGeometry.endPoint G side p hp := by
  rcases nativeCompletion_middle_or_exact_tail d q.val with ht | ⟨side, p, ht, hq⟩
  · exact Or.inl ht
  · have hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d) := by
      rw [hq]
      exact q.property
    refine Or.inr ⟨side, p, ht, hp, ?_⟩
    exact Subtype.ext hq.symm

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
