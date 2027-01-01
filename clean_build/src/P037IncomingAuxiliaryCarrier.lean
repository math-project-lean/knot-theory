import P015IncomingProductSmooth

/-! The actual incoming native ball with its own full UnitS3 product end.
The point relation uses the original radial collar map, and its right clock is
the outward signed clock. No outgoing boundary or coarse sphere is substituted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingAuxiliary
open Geometry.GG41
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingBallNative001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def outwardTime : TopologicalSpace.Opens ℝ :=
  ⟨Ioi (-capAttachmentWidth x d), isOpen_Ioi⟩

abbrev ActualIncomingTail := UnitS3 × outwardTime x d

private def clockReflection : ℝ ≃ₜ ℝ where
  toFun := fun t => -t
  invFun := fun t => -t
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

def productLeg (p : IncomingNativeProduct x d) : ActualIncomingTail x d :=
  (p.1, ⟨-p.2.val, neg_lt_neg p.2.property.2⟩)

theorem productLeg_isOpenEmbedding : IsOpenEmbedding (productLeg x d) := by
  apply IsOpenEmbedding.of_comp (productLeg x d)
    (IsOpenEmbedding.id.prodMap (outwardTime x d).isOpen.isOpenEmbedding_subtypeVal)
  exact IsOpenEmbedding.id.prodMap
    (clockReflection.isOpenEmbedding.comp
      (capAttachmentTimeOpen x d).isOpen.isOpenEmbedding_subtypeVal)

theorem productLeg_range :
    range (productLeg x d) = {q : ActualIncomingTail x d | q.2.val < 0} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact neg_lt_zero.mpr p.2.property.1
  · intro hq
    change q.2.val < 0 at hq
    have hb : -q.2.val < capAttachmentWidth x d := by
      have h := q.2.property
      change -capAttachmentWidth x d < q.2.val at h
      linarith
    refine ⟨(q.1, ⟨-q.2.val, neg_pos.mpr hq, hb⟩), ?_⟩
    exact Prod.ext rfl (Subtype.ext (neg_neg q.2.val))

private theorem originalProduct_nonempty : Nonempty (IncomingNativeProduct x d) := by
  exact ⟨(⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by
      simp [UnitS3, mem_sphere_zero_iff_norm]⟩,
    ⟨capAttachmentWidth x d / 2, by
      have h := capAttachmentWidth_pos x d
      constructor <;> linarith⟩)⟩

/-- Exact original incoming cap map and the signed product map. -/
def incomingOverlap : OpenPartialHomeomorph incomingCapBall (ActualIncomingTail x d) := by
  letI := originalProduct_nonempty x d
  exact ((incomingAttachmentCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph
    (incomingAttachmentCapPoint x d)).symm.trans
      ((productLeg_isOpenEmbedding x d).toOpenPartialHomeomorph (productLeg x d))

theorem incomingOverlap_source :
    (incomingOverlap x d).source = range (incomingAttachmentCapPoint x d) := by
  simp only [incomingOverlap, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, preimage_univ, inter_univ]

theorem incomingOverlap_apply (p : IncomingNativeProduct x d) :
    incomingOverlap x d (incomingAttachmentCapPoint x d p) = productLeg x d p := by
  letI := originalProduct_nonempty x d
  change productLeg x d
    (((incomingAttachmentCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph
      (incomingAttachmentCapPoint x d)).symm (incomingAttachmentCapPoint x d p)) = _
  rw [(incomingAttachmentCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph_left_inv]

/-- Literal quotient attaching the original full native incoming boundary
and the unbounded outward half-line to the original filled native ball. -/
abbrev ActualIncomingNativeCap := GluedCollar (incomingOverlap x d)

def capPoint : incomingCapBall → ActualIncomingNativeCap x d :=
  leftInclusion (incomingOverlap x d)

def tailPoint : ActualIncomingTail x d → ActualIncomingNativeCap x d :=
  rightInclusion (incomingOverlap x d)

theorem capPoint_isOpenEmbedding : IsOpenEmbedding (capPoint x d) :=
  leftInclusion_isOpenEmbedding (incomingOverlap x d)

theorem tailPoint_isOpenEmbedding : IsOpenEmbedding (tailPoint x d) :=
  rightInclusion_isOpenEmbedding (incomingOverlap x d)

theorem cap_tail_exact (c : incomingCapBall) (t : ActualIncomingTail x d) :
    capPoint x d c = tailPoint x d t ↔
      ∃ p : IncomingNativeProduct x d,
        incomingAttachmentCapPoint x d p = c ∧ productLeg x d p = t := by
  change leftInclusion (incomingOverlap x d) c = rightInclusion (incomingOverlap x d) t ↔ _
  rw [left_right_eq_iff, incomingOverlap_source]
  constructor
  · rintro ⟨⟨p, rfl⟩, hp⟩
    exact ⟨p, rfl, (incomingOverlap_apply x d p).symm.trans hp⟩
  · rintro ⟨p, rfl, rfl⟩
    exact ⟨mem_range_self p, incomingOverlap_apply x d p⟩

theorem true_outward_not_cap (c : incomingCapBall) (t : ActualIncomingTail x d)
    (ht : 0 ≤ t.2.val) : capPoint x d c ≠ tailPoint x d t := by
  intro h
  obtain ⟨p, _, hp⟩ := (cap_tail_exact x d c t).mp h
  have hm : t ∈ range (productLeg x d) := ⟨p, hp⟩
  rw [productLeg_range] at hm
  exact (not_lt_of_ge ht) hm

theorem cap_tail_cover : range (capPoint x d) ∪ range (tailPoint x d) = univ := by
  ext p
  constructor
  · intro _
    exact mem_univ p
  · intro _
    obtain ⟨q, rfl⟩ := collarQuotient_surjective (incomingOverlap x d) p
    rcases q with c | t
    · exact Or.inl ⟨c, rfl⟩
    · exact Or.inr ⟨t, rfl⟩

/-- The original full incoming native graph is used on the same collar. -/
theorem actual_native_seam (n : ℕ) (p : IncomingNativeProduct x d) :
    capPoint x d (incomingAttachmentCapPoint x d p) =
      tailPoint x d (productLeg x d p) :=
  (cap_tail_exact x d _ _).mpr ⟨p, rfl, rfl⟩

#print axioms incomingOverlap
#print axioms cap_tail_exact
#print axioms true_outward_not_cap
#print axioms cap_tail_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingAuxiliary
