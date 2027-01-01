import GG40ActualOutgoingClosedCoreAndTail

/-!
C0306-039 / R-P037 GG40 CP010. Proper outward height on the literal original
outgoing native auxiliary cap. The core and tail are the exact CP008 images.
This does not assert smoothness of the clipped height at zero.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false

open Set Function Topology Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open Geometry Geometry.GG25Canonical Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open SourceCapBranchedTopology SourceCapFilledHausdorff SourceCapFilledCompact
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

private abbrev heightQuotient :=
  collarQuotient (outgoingActualNativeOverlap x d n hn)

private def heightOnRepresentatives
    (w : nativeAuxCapInterior x d n ⊕ OriginalOutgoingNativeTail x d n) : ℝ :=
  Sum.elim (fun _ => 0) (fun t => max 0 t.2.val) w

private theorem heightOnRepresentatives_continuous :
    Continuous (heightOnRepresentatives x d n) := by
  exact continuous_const.sumElim
    (continuous_const.max (continuous_subtype_val.comp continuous_snd))

private theorem height_mixed {a : nativeAuxCapInterior x d n}
    {t : OriginalOutgoingNativeTail x d n}
    (e : leftInclusion (outgoingActualNativeOverlap x d n hn) a =
      rightInclusion (outgoingActualNativeOverlap x d n hn) t) :
    max 0 t.2.val = 0 := by
  obtain ⟨p,_,hp⟩ := (outgoingActualNative_left_right_iff x d n hn a t).mp e
  have hmem : t ∈ range (outgoingActualNativeTailLeg x d n) := ⟨p,hp⟩
  rw [outgoingActualNativeTailLeg_range] at hmem
  have ht : t.2.val < 0 := hmem
  exact max_eq_left ht.le

private theorem heightOnRepresentatives_respects
    (u v : nativeAuxCapInterior x d n ⊕ OriginalOutgoingNativeTail x d n)
    (e : heightQuotient x d n hn u = heightQuotient x d n hn v) :
    heightOnRepresentatives x d n u = heightOnRepresentatives x d n v := by
  rcases u with a | t <;> rcases v with b | s
  · rfl
  · exact (height_mixed x d n hn e).symm
  · exact height_mixed x d n hn e.symm
  · have h : t = s := (rightInclusion_isOpenEmbedding
      (outgoingActualNativeOverlap x d n hn)).injective e
    cases h
    rfl

/-- Clip only the signed overlap part of the old, unbounded right clock. -/
def actualOutgoingNativeEndHeight (z : ActualOutgoingAuxiliaryNativeCap x d n hn) : ℝ :=
  heightOnRepresentatives x d n
    ((collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) z).choose)

private theorem actualOutgoingNativeEndHeight_on_sum
    (w : nativeAuxCapInterior x d n ⊕ OriginalOutgoingNativeTail x d n) :
    actualOutgoingNativeEndHeight x d n hn (heightQuotient x d n hn w) =
      heightOnRepresentatives x d n w :=
  heightOnRepresentatives_respects x d n hn _ _
    (collarQuotient_surjective (outgoingActualNativeOverlap x d n hn)
      (heightQuotient x d n hn w)).choose_spec

theorem actualOutgoingNativeEndHeight_continuous :
    Continuous (actualOutgoingNativeEndHeight x d n hn) := by
  apply (collarQuotient_isQuotientMap (outgoingActualNativeOverlap x d n hn)).continuous_iff.mpr
  change Continuous (actualOutgoingNativeEndHeight x d n hn ∘ heightQuotient x d n hn)
  rw [show actualOutgoingNativeEndHeight x d n hn ∘ heightQuotient x d n hn =
    heightOnRepresentatives x d n from funext (actualOutgoingNativeEndHeight_on_sum x d n hn)]
  exact heightOnRepresentatives_continuous x d n

theorem actualOutgoingNativeEndHeight_on_left (a : nativeAuxCapInterior x d n) :
    actualOutgoingNativeEndHeight x d n hn
      (leftInclusion (outgoingActualNativeOverlap x d n hn) a) = 0 :=
  actualOutgoingNativeEndHeight_on_sum x d n hn (.inl a)

theorem actualOutgoingNativeEndHeight_on_right (t : OriginalOutgoingNativeTail x d n) :
    actualOutgoingNativeEndHeight x d n hn
      (rightInclusion (outgoingActualNativeOverlap x d n hn) t) = max 0 t.2.val :=
  actualOutgoingNativeEndHeight_on_sum x d n hn (.inr t)

theorem actualOutgoingNativeEndHeight_nonneg (z : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    0 ≤ actualOutgoingNativeEndHeight x d n hn z := by
  obtain ⟨w,rfl⟩ := collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) z
  rcases w with a | t
  · change 0 ≤ actualOutgoingNativeEndHeight x d n hn
      (leftInclusion (outgoingActualNativeOverlap x d n hn) a)
    exact le_of_eq (actualOutgoingNativeEndHeight_on_left x d n hn a).symm
  · change 0 ≤ actualOutgoingNativeEndHeight x d n hn
      (rightInclusion (outgoingActualNativeOverlap x d n hn) t)
    simpa only [actualOutgoingNativeEndHeight_on_right] using (le_max_left (0:ℝ) t.2.val)

theorem actualOutgoingNativeEndHeight_on_closedCore (a : CapFilledCarrier x d n) :
    actualOutgoingNativeEndHeight x d n hn (actualOutgoingNativeClosedCoreMap x d n hn a) = 0 := by
  classical
  unfold actualOutgoingNativeClosedCoreMap
  by_cases ha : a ∈ nativeAuxCapInterior x d n
  · rw [dif_pos ha]
    exact actualOutgoingNativeEndHeight_on_left x d n hn ⟨a,ha⟩
  · rw [dif_neg ha,actualOutgoingNativeEndHeight_on_right]
    change max (0:ℝ) 0 = 0
    exact max_self 0

theorem actualOutgoingNativeEndHeight_on_closedTail (p : OriginalOutgoingNativeClosedTail x d n) :
    actualOutgoingNativeEndHeight x d n hn (actualOutgoingNativeClosedTailMap x d n hn p) =
      p.2.val := by
  unfold actualOutgoingNativeClosedTailMap
  rw [actualOutgoingNativeEndHeight_on_right]
  change max (0:ℝ) p.2.val = p.2.val
  exact max_eq_right p.2.property

/-- The exact compact interval maps to the genuine, not reparameterized, tail. -/
def actualOutgoingNativeTruncatedTailMap (R : ℝ)
    (p : originalFullBoundary x d n × Icc (0:ℝ) R) :
    ActualOutgoingAuxiliaryNativeCap x d n hn :=
  actualOutgoingNativeClosedTailMap x d n hn (p.1,⟨p.2.val,p.2.property.1⟩)

theorem actualOutgoingNativeTruncatedTailMap_continuous (R : ℝ) :
    Continuous (actualOutgoingNativeTruncatedTailMap x d n hn R) :=
  (actualOutgoingNativeClosedTailMap_isClosedEmbedding x d n hn).isEmbedding.continuous.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))

theorem actualOutgoingNativeTruncatedTailMap_compact (R : ℝ) :
    IsCompact (range (actualOutgoingNativeTruncatedTailMap x d n hn R)) := by
  letI : CompactSpace (originalFullBoundary x d n) := originalOutgoingNativeBoundary_compact x d n hn
  letI : CompactSpace (Icc (0:ℝ) R) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompact_range (actualOutgoingNativeTruncatedTailMap_continuous x d n hn R)

theorem actualOutgoingNativeEndHeight_sublevel (R : ℝ) (hR : 0 ≤ R) :
    (actualOutgoingNativeEndHeight x d n hn) ⁻¹' Iic R =
      range (actualOutgoingNativeClosedCoreMap x d n hn) ∪
      range (actualOutgoingNativeTruncatedTailMap x d n hn R) := by
  ext z
  constructor
  · intro hz
    change actualOutgoingNativeEndHeight x d n hn z ≤ R at hz
    have hcover : z ∈ range (actualOutgoingNativeClosedCoreMap x d n hn) ∪
        range (actualOutgoingNativeClosedTailMap x d n hn) := by
      rw [actualOutgoingNativeCore_closedTail_cover]
      exact mem_univ z
    rcases hcover with hcore | ⟨p,rfl⟩
    · exact Or.inl hcore
    · rw [actualOutgoingNativeEndHeight_on_closedTail] at hz
      exact Or.inr ⟨(p.1,⟨p.2.val,p.2.property,hz⟩),rfl⟩
  · rintro (⟨a,rfl⟩ | ⟨p,rfl⟩)
    · change actualOutgoingNativeEndHeight x d n hn
        (actualOutgoingNativeClosedCoreMap x d n hn a) ≤ R
      rw [actualOutgoingNativeEndHeight_on_closedCore]
      exact hR
    · change actualOutgoingNativeEndHeight x d n hn
        (actualOutgoingNativeTruncatedTailMap x d n hn R p) ≤ R
      unfold actualOutgoingNativeTruncatedTailMap
      rw [actualOutgoingNativeEndHeight_on_closedTail]
      exact p.2.property.2

theorem actualOutgoingNativeEndHeight_sublevel_compact (R : ℝ) :
    IsCompact ((actualOutgoingNativeEndHeight x d n hn) ⁻¹' Iic R) := by
  by_cases hR : 0 ≤ R
  · rw [actualOutgoingNativeEndHeight_sublevel x d n hn R hR]
    exact (actualOutgoingNativeClosedCore_compact x d n hn).union
      (actualOutgoingNativeTruncatedTailMap_compact x d n hn R)
  · have h : (actualOutgoingNativeEndHeight x d n hn) ⁻¹' Iic R = ∅ := by
      apply Set.Subset.antisymm
      · intro z hz
        change actualOutgoingNativeEndHeight x d n hn z ≤ R at hz
        exact False.elim (hR ((actualOutgoingNativeEndHeight_nonneg x d n hn z).trans hz))
      · exact empty_subset _
    rw [h]
    exact isCompact_empty

theorem actualOutgoingNativeEndHeight_zero :
    (actualOutgoingNativeEndHeight x d n hn) ⁻¹' ({0} : Set ℝ) =
      range (actualOutgoingNativeClosedCoreMap x d n hn) := by
  ext z
  constructor
  · intro hz
    have hh : actualOutgoingNativeEndHeight x d n hn z = 0 := mem_singleton_iff.mp hz
    have hcover : z ∈ range (actualOutgoingNativeClosedCoreMap x d n hn) ∪
        range (actualOutgoingNativeClosedTailMap x d n hn) := by
      rw [actualOutgoingNativeCore_closedTail_cover]
      exact mem_univ z
    rcases hcover with hcore | ⟨p,rfl⟩
    · exact hcore
    · rw [actualOutgoingNativeEndHeight_on_closedTail] at hh
      have e : actualOutgoingNativeClosedTailMap x d n hn p =
          actualOutgoingNativeBoundaryZero x d n hn p.1 := by
        unfold actualOutgoingNativeClosedTailMap actualOutgoingNativeBoundaryZero
        apply congrArg (rightInclusion (outgoingActualNativeOverlap x d n hn))
        exact Prod.ext rfl (Subtype.ext hh)
      exact ⟨p.1.val.1, (actualOutgoingNativeBoundaryZero_closedCore x d n hn p.1).trans e.symm⟩
  · rintro ⟨a,rfl⟩
    exact mem_singleton_iff.mpr (actualOutgoingNativeEndHeight_on_closedCore x d n hn a)

theorem actualOutgoingNativeEndHeight_superlevel (R : ℝ) (hR : 0 ≤ R) :
    (actualOutgoingNativeEndHeight x d n hn) ⁻¹' Ioi R =
      (actualOutgoingNativeClosedTailMap x d n hn) ''
        {p : OriginalOutgoingNativeClosedTail x d n | R < p.2.val} := by
  ext z
  constructor
  · intro hz
    change R < actualOutgoingNativeEndHeight x d n hn z at hz
    have hcover : z ∈ range (actualOutgoingNativeClosedCoreMap x d n hn) ∪
        range (actualOutgoingNativeClosedTailMap x d n hn) := by
      rw [actualOutgoingNativeCore_closedTail_cover]
      exact mem_univ z
    rcases hcover with ⟨a,rfl⟩ | ⟨p,rfl⟩
    · rw [actualOutgoingNativeEndHeight_on_closedCore] at hz
      exact False.elim (not_lt_of_ge hR hz)
    · rw [actualOutgoingNativeEndHeight_on_closedTail] at hz
      exact ⟨p,hz,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    change R < actualOutgoingNativeEndHeight x d n hn (actualOutgoingNativeClosedTailMap x d n hn p)
    rw [actualOutgoingNativeEndHeight_on_closedTail]
    exact hp

theorem actualOutgoingNativeEndHeight_isOpen_superlevel (R : ℝ) :
    IsOpen ((actualOutgoingNativeEndHeight x d n hn) ⁻¹' Ioi R) :=
  isOpen_Ioi.preimage (actualOutgoingNativeEndHeight_continuous x d n hn)

theorem actualOutgoingNativeEndHeight_compact_preimage (K : Set ℝ) (hK : IsCompact K) :
    IsCompact ((actualOutgoingNativeEndHeight x d n hn) ⁻¹' K) := by
  obtain ⟨R,hR⟩ := hK.bddAbove
  have hsub : (actualOutgoingNativeEndHeight x d n hn) ⁻¹' K ⊆
      (actualOutgoingNativeEndHeight x d n hn) ⁻¹' Iic R := by
    intro z hz
    exact hR hz
  have hclosed := hK.isClosed.preimage (actualOutgoingNativeEndHeight_continuous x d n hn)
  exact (actualOutgoingNativeEndHeight_sublevel_compact x d n hn R).of_isClosed_subset hclosed hsub

theorem actualOutgoingNativeEndHeight_positiveDeck (z : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    actualOutgoingNativeEndHeight x d n hn (outgoingActualPositiveDeck x d n hn z) =
      actualOutgoingNativeEndHeight x d n hn z := by
  obtain ⟨w,rfl⟩ := collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) z
  rcases w with a | t
  · change actualOutgoingNativeEndHeight x d n hn (outgoingActualPositiveDeck x d n hn
      (leftInclusion (outgoingActualNativeOverlap x d n hn) a)) =
        actualOutgoingNativeEndHeight x d n hn (leftInclusion (outgoingActualNativeOverlap x d n hn) a)
    rw [outgoingActualPositiveDeck_on_left,actualOutgoingNativeEndHeight_on_left,
      actualOutgoingNativeEndHeight_on_left]
  · change actualOutgoingNativeEndHeight x d n hn (outgoingActualPositiveDeck x d n hn
      (rightInclusion (outgoingActualNativeOverlap x d n hn) t)) =
        actualOutgoingNativeEndHeight x d n hn (rightInclusion (outgoingActualNativeOverlap x d n hn) t)
    rw [outgoingActualPositiveDeck_on_tail,actualOutgoingNativeEndHeight_on_right,
      actualOutgoingNativeEndHeight_on_right,outgoingActualPositiveDeckTail_time]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
