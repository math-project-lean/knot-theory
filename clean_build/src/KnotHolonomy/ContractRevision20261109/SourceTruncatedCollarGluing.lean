import KnotHolonomy.ContractRevision20261109.SourceActualCollarIdentification
import KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing

/-!
Actual finite product-neck gluing on the original completed spaces.
For T > 1 both pieces are restricted to attached time < T+1.  The
overlap uses T-1 < t < T+1 and literal reflected time 2*T-t.  Its cross
graph is the restriction of the image of the COMPACT closed parameter
interval.  Thus its closedness, and hence Hausdorffness of the quotient,
are proved rather than postulated.

This is a local geometric building block with the actual original
divisors. It is not the actual Seifert cap, a full-cover bundle gluing,
or a completed Sobolev/operator transplantation theorem.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
open Set Function Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261109.SourceTruncatedCollarGluing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261109.SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing

variable {K : Representative} {d : ImmersedDisk K}

def cutOpen (G : Completion.Geometry d) (T : ℝ) :
    TopologicalSpace.Opens (Completion.Ambient d) :=
  ⟨{q | actualAttachedTime d q < T+1},
    isOpen_lt (actualAttachedTime_continuous d) continuous_const⟩

def neckTimeOpen (T : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (T-1) (T+1), isOpen_Ioo⟩

def neckTimePositive (T : ℝ) (hT : 1 < T) (t : neckTimeOpen T) :
    Completion.PositiveTime := ⟨t.val, by
  have ht : T-1 < t.val := t.property.1
  change 0 < t.val
  linarith⟩

theorem neckTimePositive_isOpenEmbedding (T : ℝ) (hT : 1 < T) :
    IsOpenEmbedding (neckTimePositive T hT) := by
  apply IsOpenEmbedding.of_comp (neckTimePositive T hT)
    Completion.positiveTimeOpen.isOpen.isOpenEmbedding_subtypeVal
  exact (neckTimeOpen T).isOpen.isOpenEmbedding_subtypeVal

def neckTimeReflect (T : ℝ) : neckTimeOpen T ≃ₜ neckTimeOpen T where
  toFun t := ⟨2*T-t.val, by
    have ht := t.property
    change T-1 < 2*T-t.val ∧ 2*T-t.val < T+1
    constructor <;> linarith [ht.1, ht.2]⟩
  invFun t := ⟨2*T-t.val, by
    have ht := t.property
    change T-1 < 2*T-t.val ∧ 2*T-t.val < T+1
    constructor <;> linarith [ht.1, ht.2]⟩
  left_inv t := by apply Subtype.ext; dsimp; ring
  right_inv t := by apply Subtype.ext; dsimp; ring
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

def neckInclusion (G : Completion.Geometry d) (side : Bool) (T : ℝ) (hT : 1 < T)
    (p : UnitS3 × neckTimeOpen T) : cutOpen G T :=
  ⟨(actualEndDiffeomorph G side (p.1, neckTimePositive T hT p.2)).val, by
    change actualAttachedTime d
      (ASDGeometry.openEndMap (d := d) side (p.1, neckTimePositive T hT p.2)) < T+1
    rw [actualAttachedTime_openEnd_all]
    exact p.2.property.2⟩

theorem neckInclusion_isOpenEmbedding (G : Completion.Geometry d)
    (side : Bool) (T : ℝ) (hT : 1 < T) :
    IsOpenEmbedding (neckInclusion G side T hT) := by
  apply IsOpenEmbedding.of_comp (neckInclusion G side T hT)
    (cutOpen G T).isOpen.isOpenEmbedding_subtypeVal
  exact (actualOpenEnd_isOpenEmbedding G side).comp
    (IsOpenEmbedding.id.prodMap (neckTimePositive_isOpenEmbedding T hT))

def reflectedNeckInclusion (G : Completion.Geometry d) (side : Bool) (T : ℝ) (hT : 1 < T)
    (p : UnitS3 × neckTimeOpen T) : cutOpen G T :=
  neckInclusion G side T hT (p.1, neckTimeReflect T p.2)

theorem reflectedNeckInclusion_isOpenEmbedding (G : Completion.Geometry d)
    (side : Bool) (T : ℝ) (hT : 1 < T) :
    IsOpenEmbedding (reflectedNeckInclusion G side T hT) :=
  (neckInclusion_isOpenEmbedding G side T hT).comp
    ((Homeomorph.refl UnitS3).prodCongr (neckTimeReflect T)).isOpenEmbedding

def neckAnchor (K : Representative) (T : ℝ) : UnitS3 × neckTimeOpen T :=
  ((KnotHolonomy.Family.KnotComplement.chosenPoint K).val,
    ⟨T, by change T-1 < T ∧ T < T+1; constructor <;> linarith⟩)

variable {d₁ d₂ : ImmersedDisk K}

def actualNeckOverlap (G₁ : Completion.Geometry d₁) (G₂ : Completion.Geometry d₂)
    (side : Bool) (T : ℝ) (hT : 1 < T) :
    OpenPartialHomeomorph (cutOpen G₁ T) (cutOpen G₂ T) := by
  letI : Nonempty (UnitS3 × neckTimeOpen T) := ⟨neckAnchor K T⟩
  exact ((neckInclusion_isOpenEmbedding G₁ side T hT).toOpenPartialHomeomorph
    (neckInclusion G₁ side T hT)).symm.trans
    ((reflectedNeckInclusion_isOpenEmbedding G₂ side T hT).toOpenPartialHomeomorph
      (reflectedNeckInclusion G₂ side T hT))

theorem actualNeckOverlap_source (G₁ : Completion.Geometry d₁) (G₂ : Completion.Geometry d₂)
    (side : Bool) (T : ℝ) (hT : 1 < T) :
    (actualNeckOverlap G₁ G₂ side T hT).source = range (neckInclusion G₁ side T hT) := by
  simp only [actualNeckOverlap, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, preimage_univ, inter_univ]

theorem actualNeckOverlap_on (G₁ : Completion.Geometry d₁) (G₂ : Completion.Geometry d₂)
    (side : Bool) (T : ℝ) (hT : 1 < T) (p : UnitS3 × neckTimeOpen T) :
    actualNeckOverlap G₁ G₂ side T hT (neckInclusion G₁ side T hT p) =
      reflectedNeckInclusion G₂ side T hT p := by
  letI : Nonempty (UnitS3 × neckTimeOpen T) := ⟨neckAnchor K T⟩
  change reflectedNeckInclusion G₂ side T hT
      (((neckInclusion_isOpenEmbedding G₁ side T hT).toOpenPartialHomeomorph
        (neckInclusion G₁ side T hT)).symm (neckInclusion G₁ side T hT p)) = _
  rw [(neckInclusion_isOpenEmbedding G₁ side T hT).toOpenPartialHomeomorph_left_inv]

def closedNeckTimePositive (T : ℝ) (hT : 1 < T) (t : Icc (T-1) (T+1)) :
    Completion.PositiveTime := ⟨t.val, by
  have ht := t.property.1
  change 0 < t.val
  linarith⟩

def closedNeckTimeReflected (T : ℝ) (hT : 1 < T) (t : Icc (T-1) (T+1)) :
    Completion.PositiveTime := ⟨2*T-t.val, by
  have ht := t.property.2
  change 0 < 2*T-t.val
  linarith⟩

def closedNeckPair (G₁ : Completion.Geometry d₁) (G₂ : Completion.Geometry d₂)
    (side : Bool) (T : ℝ) (hT : 1 < T) (p : UnitS3 × Icc (T-1) (T+1)) :
    Completion.Ambient d₁ × Completion.Ambient d₂ :=
  ((actualEndDiffeomorph G₁ side (p.1, closedNeckTimePositive T hT p.2)).val,
    (actualEndDiffeomorph G₂ side (p.1, closedNeckTimeReflected T hT p.2)).val)

theorem closedNeckPair_continuous (G₁ : Completion.Geometry d₁)
    (G₂ : Completion.Geometry d₂) (side : Bool) (T : ℝ) (hT : 1 < T) :
    Continuous (closedNeckPair G₁ G₂ side T hT) := by
  have hp : Continuous (closedNeckTimePositive T hT) := continuous_subtype_val.subtype_mk _
  have hr : Continuous (closedNeckTimeReflected T hT) :=
    (continuous_const.sub continuous_subtype_val).subtype_mk _
  exact ((actualOpenEnd_isOpenEmbedding G₁ side).continuous.comp
    (continuous_fst.prodMk (hp.comp continuous_snd))).prodMk
    ((actualOpenEnd_isOpenEmbedding G₂ side).continuous.comp
      (continuous_fst.prodMk (hr.comp continuous_snd)))

/-- A compact parameter image is used before any choice of Sobolev
domain, reference operator, or connection on a glued bundle. -/
theorem closedNeckPair_isCompact_range (G₁ : Completion.Geometry d₁)
    (G₂ : Completion.Geometry d₂) (side : Bool) (T : ℝ) (hT : 1 < T) :
    IsCompact (range (closedNeckPair G₁ G₂ side T hT)) :=
  isCompact_range (closedNeckPair_continuous G₁ G₂ side T hT)

theorem actualNeckOverlap_crossGraph (G₁ : Completion.Geometry d₁)
    (G₂ : Completion.Geometry d₂) (side : Bool) (T : ℝ) (hT : 1 < T) :
    crossGraph (actualNeckOverlap G₁ G₂ side T hT) =
      (Prod.map (Subtype.val : cutOpen G₁ T → Completion.Ambient d₁)
        (Subtype.val : cutOpen G₂ T → Completion.Ambient d₂)) ⁻¹'
          range (closedNeckPair G₁ G₂ side T hT) := by
  ext z
  constructor
  · rintro ⟨hx, hxy⟩
    rw [actualNeckOverlap_source] at hx
    obtain ⟨p, hp⟩ := hx
    have hy : reflectedNeckInclusion G₂ side T hT p = z.2 := by
      rw [← actualNeckOverlap_on G₁ G₂ side T hT p, hp]
      exact hxy
    refine ⟨(p.1, ⟨p.2.val, p.2.property.1.le, p.2.property.2.le⟩), ?_⟩
    exact Prod.ext (congrArg Subtype.val hp) (congrArg Subtype.val hy)
  · rintro ⟨p, hp⟩
    have hx : (closedNeckPair G₁ G₂ side T hT p).1 = z.1.val :=
      congrArg Prod.fst hp
    have hy : (closedNeckPair G₁ G₂ side T hT p).2 = z.2.val :=
      congrArg Prod.snd hp
    have hupper : p.2.val < T+1 := by
      have h := z.1.property
      change actualAttachedTime d₁ z.1.val < T+1 at h
      rw [← hx] at h
      change actualAttachedTime d₁
        (actualEndDiffeomorph G₁ side (p.1, closedNeckTimePositive T hT p.2)).val < T+1 at h
      rw [actualEndDiffeomorph_apply_val, actualAttachedTime_openEnd_all] at h
      exact h
    have hlower : T-1 < p.2.val := by
      have h := z.2.property
      change actualAttachedTime d₂ z.2.val < T+1 at h
      rw [← hy] at h
      change actualAttachedTime d₂
        (actualEndDiffeomorph G₂ side (p.1, closedNeckTimeReflected T hT p.2)).val < T+1 at h
      rw [actualEndDiffeomorph_apply_val, actualAttachedTime_openEnd_all] at h
      change 2*T-p.2.val < T+1 at h
      linarith
    let q : UnitS3 × neckTimeOpen T := (p.1, ⟨p.2.val, hlower, hupper⟩)
    have hq : neckInclusion G₁ side T hT q = z.1 := Subtype.ext hx
    have hr : reflectedNeckInclusion G₂ side T hT q = z.2 := Subtype.ext hy
    refine ⟨?_, ?_⟩
    · rw [actualNeckOverlap_source]
      exact ⟨q, hq⟩
    · rw [← hq, actualNeckOverlap_on]
      exact hr

/-- Endpoint exclusion in the actual truncated pieces makes the strict
cross graph closed.  Closedness is not an extra geometric assumption. -/
theorem actualNeckOverlap_crossGraph_isClosed (G₁ : Completion.Geometry d₁)
    (G₂ : Completion.Geometry d₂) (side : Bool) (T : ℝ) (hT : 1 < T) :
    IsClosed (crossGraph (actualNeckOverlap G₁ G₂ side T hT)) := by
  letI := G₁.ambientT2
  letI := G₂.ambientT2
  rw [actualNeckOverlap_crossGraph]
  exact (closedNeckPair_isCompact_range G₁ G₂ side T hT).isClosed.preimage
    (continuous_subtype_val.prodMap continuous_subtype_val)

/-- The actual quotient formed from these original truncated collars
is Hausdorff; all source and target spaces remain the literal quotients. -/
theorem actualTruncatedCollarGluing_t2Space (G₁ : Completion.Geometry d₁)
    (G₂ : Completion.Geometry d₂) (side : Bool) (T : ℝ) (hT : 1 < T) :
    T2Space (GluedCollar (actualNeckOverlap G₁ G₂ side T hT)) := by
  letI := G₁.ambientT2
  letI := G₂.ambientT2
  exact gluedCollar_t2Space_of_closedCrossGraph _
    (actualNeckOverlap_crossGraph_isClosed G₁ G₂ side T hT)

/-- The same boundary point remains on the same actual knot divisor,
also after the reflected-time transition between the pieces. -/
theorem reflectedNeck_divisor_iff (G₁ : Completion.Geometry d₁)
    (G₂ : Completion.Geometry d₂) (side : Bool) (T : ℝ) (hT : 1 < T)
    (p : UnitS3 × neckTimeOpen T) :
    (neckInclusion G₁ side T hT p).val ∈ range (Completion.surfaceMap d₁) ↔
      (reflectedNeckInclusion G₂ side T hT p).val ∈ range (Completion.surfaceMap d₂) :=
  (actualEndDiffeomorph_divisor_iff G₁ side (p.1, neckTimePositive T hT p.2)).trans
    (actualEndDiffeomorph_divisor_iff G₂ side
      (p.1, neckTimePositive T hT (neckTimeReflect T p.2))).symm

#print axioms neckTimePositive_isOpenEmbedding
#print axioms neckTimeReflect
#print axioms neckInclusion_isOpenEmbedding
#print axioms reflectedNeckInclusion_isOpenEmbedding
#print axioms actualNeckOverlap_source
#print axioms actualNeckOverlap_on
#print axioms closedNeckPair_continuous
#print axioms closedNeckPair_isCompact_range
#print axioms actualNeckOverlap_crossGraph
#print axioms actualNeckOverlap_crossGraph_isClosed
#print axioms actualTruncatedCollarGluing_t2Space
#print axioms reflectedNeck_divisor_iff

end KnotHolonomy.ContractRevision20261109.SourceTruncatedCollarGluing
