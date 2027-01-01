import KnotHolonomy.ContractRevision20261020.NativeEndPhysicalInverse
import KnotHolonomy.ContractRevision20261020.NativeTimeSlabCover

/-! Exact physical time and image identities for the SAME original
outward translations. The baseline [2,3] slab maps to [n,n+1], and the
baseline [1,4] energy window maps into the original enlarged slab.
One fixed actual end anchor is used for every n and every patch. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeEndTranslationSlabs
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeEndPhysicalInverse NativeEndTranslation NativeEndTranslationGeometry NativeTimeSlabCover

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem nativeEndBaseChart_symm_endSourcePoint (side : Bool)
    (anchor p : endSource (G := G) side) :
    (nativeEndBaseChart G side anchor).symm (endSourcePoint (G := G) side p) = p :=
  (nativeEndBaseChart G side anchor).left_inv (by rw [nativeEndBaseChart_source]; trivial)

theorem nativePhysicalEndTranslation_endSourcePoint (side : Bool)
    (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (p : endSource (G := G) side) :
    nativePhysicalEndTranslation G side anchor c hc (endSourcePoint (G := G) side p) =
      nativeEndPhysicalMap G side c hc p := by
  rw [nativePhysicalEndTranslation_apply,nativeEndBaseChart_symm_endSourcePoint]

theorem nativePhysicalEndTranslation_mem_end (side : Bool)
    (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement G) :
    (nativePhysicalEndTranslation G side anchor c hc q).val ∈ actualEndOpen G side :=
  ⟨nativeEndShift c hc ((nativeEndBaseChart G side anchor).symm q).val,rfl⟩

theorem nativePhysicalEndTranslation_time (side : Bool)
    (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    actualAttachedTime d (nativePhysicalEndTranslation G side anchor c hc q).val =
      actualAttachedTime d q.val+c := by
  rw [nativePhysicalEndTranslation_apply]
  change actualAttachedTime d (ASDGeometry.openEndMap (d := d) side
    (nativeEndShift c hc ((nativeEndBaseChart G side anchor).symm q).val)) = _
  rw [actualAttachedTime_openEnd_all]
  change ((nativeEndBaseChart G side anchor).symm q).val.2.val+c = _
  rw [nativeEndBaseChart_symm_eq_parameter G side anchor q hq]
  change (endParameter G side (nativeEndPhysicalAnchor G side anchor) q).2.val+c = _
  rw [endParameter_time G side (nativeEndPhysicalAnchor G side anchor) q hq]

/-- The inverse point is constructed from the original positive-time
parameter, keeping the same sphere point and the same complement proof. -/
theorem nativePhysicalEndTranslation_has_preimage (side : Bool)
    (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side)
    (hct : c < actualAttachedTime d q.val) :
    ∃ r : ASDGeometry.Complement G, r.val ∈ actualEndOpen G side ∧
      actualAttachedTime d r.val = actualAttachedTime d q.val-c ∧
      nativePhysicalEndTranslation G side anchor c hc r = q := by
  let p := nativeEndParameterLift G side anchor q
  have hpt : p.val.2.val = actualAttachedTime d q.val :=
    endParameter_time G side (nativeEndPhysicalAnchor G side anchor) q hq
  let rpar : UnitS3 × Completion.PositiveTime :=
    (p.val.1,⟨p.val.2.val-c,by rw [hpt]; exact sub_pos.mpr hct⟩)
  have hro : ASDGeometry.openEndMap (d := d) side rpar ∉ range (Completion.surfaceMap d) := by
    apply (nativeOpenEnd_offAxis_iff G side rpar).mpr
    exact (nativeOpenEnd_offAxis_iff G side p.val).mp p.property
  let rp : endSource (G := G) side := ⟨rpar,hro⟩
  have hshift : nativeEndShift c hc rpar = p.val := by
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext
      change (p.val.2.val-c)+c = p.val.2.val
      exact sub_add_cancel _ _
  refine ⟨endSourcePoint (G := G) side rp,⟨rpar,rfl⟩,?_,?_⟩
  · change actualAttachedTime d (ASDGeometry.openEndMap (d := d) side rpar) = _
    rw [actualAttachedTime_openEnd_all]
    change p.val.2.val-c = actualAttachedTime d q.val-c
    rw [hpt]
  · rw [nativePhysicalEndTranslation_endSourcePoint]
    apply Subtype.ext
    change ASDGeometry.openEndMap (d := d) side (nativeEndShift c hc rpar) = q.val
    rw [hshift]
    exact congrArg Subtype.val (nativeEndParameterLift_base G side anchor q hq)

def nativePhysicalEndTimeSlab (side : Bool) (a b : ℝ) : Set (ASDGeometry.Complement G) :=
  {q | q.val ∈ actualEndOpen G side ∧ actualAttachedTime d q.val ∈ Icc a b}

theorem nativePhysicalEndTranslation_timeSlab_image (side : Bool)
    (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (a b : ℝ) (ha : 0 < a) :
    nativePhysicalEndTranslation G side anchor c hc '' nativePhysicalEndTimeSlab G side a b =
      nativePhysicalEndTimeSlab G side (a+c) (b+c) := by
  ext q
  constructor
  · rintro ⟨r,hr,rfl⟩
    change r.val ∈ actualEndOpen G side ∧ a ≤ actualAttachedTime d r.val ∧
      actualAttachedTime d r.val ≤ b at hr
    change (nativePhysicalEndTranslation G side anchor c hc r).val ∈ actualEndOpen G side ∧
      a+c ≤ actualAttachedTime d (nativePhysicalEndTranslation G side anchor c hc r).val ∧
      actualAttachedTime d (nativePhysicalEndTranslation G side anchor c hc r).val ≤ b+c
    rw [nativePhysicalEndTranslation_time G side anchor c hc r hr.1]
    refine ⟨nativePhysicalEndTranslation_mem_end G side anchor c hc r,?_,?_⟩ <;>
      linarith [hr.2.1,hr.2.2]
  · intro hq
    change q.val ∈ actualEndOpen G side ∧ a+c ≤ actualAttachedTime d q.val ∧
      actualAttachedTime d q.val ≤ b+c at hq
    obtain ⟨r,hr,htr,hmap⟩ := nativePhysicalEndTranslation_has_preimage G side anchor c hc
      q hq.1 (by linarith [hq.2.1])
    refine ⟨r,⟨hr,?_,?_⟩,hmap⟩ <;> rw [htr] <;> linarith [hq.2.1,hq.2.2]

theorem nativeTailTranslationAmount_nonneg (n : ℕ) (hn : 2 ≤ n) : 0 ≤ (n : ℝ)-2 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact sub_nonneg.mpr h

theorem nativePhysicalEndTranslation_baseline_slab_image (side : Bool)
    (anchor : endSource (G := G) side) (n : ℕ) (hn : 2 ≤ n) :
    nativePhysicalEndTranslation G side anchor ((n : ℝ)-2) (nativeTailTranslationAmount_nonneg n hn) ''
      nativePhysicalEndTimeSlab G side 2 3 =
      {q : ASDGeometry.Complement G | q.val ∈ actualEndOpen G side ∧ q ∈ actualTimeSlab G n} := by
  rw [nativePhysicalEndTranslation_timeSlab_image G side anchor ((n : ℝ)-2)
    (nativeTailTranslationAmount_nonneg n hn) 2 3 (by norm_num),
    show (2 : ℝ)+((n : ℝ)-2) = (n : ℝ) by ring,
    show (3 : ℝ)+((n : ℝ)-2) = (n : ℝ)+1 by ring]
  rfl

theorem nativePhysicalEndTranslation_baseline_expanded_image_subset (side : Bool)
    (anchor : endSource (G := G) side) (n : ℕ) (hn : 2 ≤ n) :
    nativePhysicalEndTranslation G side anchor ((n : ℝ)-2) (nativeTailTranslationAmount_nonneg n hn) ''
      nativePhysicalEndTimeSlab G side 1 4 ⊆ actualExpandedTimeSlab G n := by
  rw [nativePhysicalEndTranslation_timeSlab_image G side anchor ((n : ℝ)-2)
    (nativeTailTranslationAmount_nonneg n hn) 1 4 (by norm_num),
    show (1 : ℝ)+((n : ℝ)-2) = (n : ℝ)-1 by ring,
    show (4 : ℝ)+((n : ℝ)-2) = (n : ℝ)+2 by ring]
  exact fun _ hq => hq.2

end KnotHolonomy.ContractRevision20261020.NativeEndTranslationSlabs
