import GP031053Truncation
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualSourceRetainedClockSDR
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceEndpointContracts Completion SourceActualCapAttachment SourceTruncatedCollarGluing SourceActualTwoCapGluing001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047

private def clipCTClockAtSelectedCommonClock (L : ℝ) (hL : 0 ≤ L) (u : unitInterval) (t : EndTime) : EndTime :=
  ⟨(1-u.val)*t.val + u.val * min t.val L,
    add_nonneg (mul_nonneg (sub_nonneg.mpr u.property.2) t.property)
      (mul_nonneg u.property.1 (le_min t.property hL))⟩

private theorem clipCTClock_continuousAtSelectedCommonClock (L : ℝ) (hL : 0 ≤ L) :
    Continuous (fun p : EndTime × unitInterval => clipCTClockAtSelectedCommonClock L hL p.2 p.1) := by
  have a : Continuous (fun p : EndTime × unitInterval => p.2.val) := continuous_subtype_val.comp continuous_snd
  have b : Continuous (fun p : EndTime × unitInterval => p.1.val) := continuous_subtype_val.comp continuous_fst
  exact (((continuous_const.sub a).mul b).add (a.mul (b.min continuous_const))).subtype_mk _

private def ct01ClipPathsAtSelectedCommonClock {M : Type} [TopologicalSpace M] (A : Set M) (L : ℝ) (hL : 0 ≤ L) :
    M ⊕ (A × EndTime) → C(unitInterval,Attach M A) :=
  Sum.elim (fun p => ContinuousMap.const _ (core A p))
    (fun q => ⟨fun u => endMap A (q.1,clipCTClockAtSelectedCommonClock L hL u q.2),
      (continuous_quot_mk.comp continuous_inr).comp
        (continuous_const.prodMk ((clipCTClock_continuousAtSelectedCommonClock L hL).comp
          (continuous_const.prodMk continuous_id)))⟩)

private theorem ct01ClipPaths_continuousAtSelectedCommonClock
    {M : Type} [TopologicalSpace M] (A : Set M) (L : ℝ) (hL : 0 ≤ L) : Continuous (ct01ClipPathsAtSelectedCommonClock A L hL) := by
  apply Continuous.sumElim
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (core_continuous A).comp continuous_fst
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_quot_mk.comp continuous_inr).comp
      (continuous_fst.fst.prodMk ((clipCTClock_continuousAtSelectedCommonClock L hL).comp
        (continuous_fst.snd.prodMk continuous_snd)))

private theorem ct01ClipPaths_respectsAtSelectedCommonClock
    {M : Type} [TopologicalSpace M] (A : Set M) (L : ℝ) (hL : 0 ≤ L) {a b : M ⊕ (A × EndTime)}
    (e : Relation.EqvGen (seam A) a b) : ct01ClipPathsAtSelectedCommonClock A L hL a = ct01ClipPathsAtSelectedCommonClock A L hL b := by
  induction e with
  | rel a b ab =>
    obtain ⟨p,rfl,rfl⟩ := ab
    ext u
    have z : clipCTClockAtSelectedCommonClock L hL u endTimeZero = endTimeZero := Subtype.ext (by change (1-u.val)*0 + u.val*min 0 L = 0; simp [min_eq_left hL])
    change core A p.val = endMap A (p,clipCTClockAtSelectedCommonClock L hL u endTimeZero)
    rw [z,← core_eq_end_zero]
  | refl a => rfl
  | symm a b e he => exact he.symm
  | trans a b c e₁ e₂ he₁ he₂ => exact he₁.trans he₂

private def ct01AttachClipAtSelectedCommonClock {M : Type} [TopologicalSpace M] (A : Set M) (L : ℝ) (hL : 0 ≤ L) :
    C(Attach M A × unitInterval,Attach M A) :=
  (⟨Quotient.lift (ct01ClipPathsAtSelectedCommonClock A L hL) (fun _ _ e => ct01ClipPaths_respectsAtSelectedCommonClock A L hL e),
    (ct01ClipPaths_continuousAtSelectedCommonClock A L hL).quotient_lift
      (fun _ _ e => ct01ClipPaths_respectsAtSelectedCommonClock A L hL e)⟩ : C(Attach M A,C(unitInterval,Attach M A))).uncurry

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
variable (τ : capAttachmentTimeOpen x d)
local notation "M" => originalSurfacePortion x d G
def sourceClosedAtSameAmbientClock (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (τ : capAttachmentTimeOpen x d) : Set (Surface d.disk) :=
  {p | actualAttachedTime d.disk (surfaceMap d.disk p) ≤ 2+τ.val}
local notation "W" => ↥(sourceClosedAtSameAmbientClock x d τ)
local notation "L" => (2+τ.val)

private theorem sharedClock_nonneg : 0 ≤ L := by
  linarith [τ.property.1]

private def sourceClipAtSelectedCommonClock :
    C(Surface d.disk × unitInterval,Surface d.disk) :=
  ct01AttachClipAtSelectedCommonClock (SourceBoundary d.disk) L (sharedClock_nonneg x d τ)

private theorem sourceClip_clock_leAtSelectedCommonClock (p : Surface d.disk) (u : unitInterval) :
    actualAttachedTime d.disk (surfaceMap d.disk (sourceClipAtSelectedCommonClock x d τ (p,u))) ≤ actualAttachedTime d.disk (surfaceMap d.disk p) := by
  induction p using Quotient.inductionOn with
  | h a =>
    rcases a with p|⟨k,t⟩
    · exact le_rfl
    · change (1-u.val)*t.val + u.val * min t.val L ≤ t.val
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left t.val L) u.property.1]

private theorem sourceClip_end_memAtSelectedCommonClock (p : Surface d.disk) :
    sourceClipAtSelectedCommonClock x d τ (p,1) ∈ sourceClosedAtSameAmbientClock x d τ := by
  induction p using Quotient.inductionOn with
  | h a =>
    rcases a with p|⟨k,t⟩
    · exact sharedClock_nonneg x d τ
    · change (1-(1:ℝ))*t.val + (1:ℝ) * min t.val L ≤ L
      simpa only [sub_self,zero_mul,one_mul,zero_add] using min_le_right t.val L

private theorem sourceClip_zeroAtSelectedCommonClock (p : Surface d.disk) : sourceClipAtSelectedCommonClock x d τ (p,0) = p := by
  induction p using Quotient.inductionOn with
  | h a =>
    rcases a with p|⟨k,t⟩
    · rfl
    · change surfaceEnd d.disk (k,clipCTClockAtSelectedCommonClock L (sharedClock_nonneg x d τ) 0 t) = surfaceEnd d.disk (k,t)
      rw [show clipCTClockAtSelectedCommonClock L (sharedClock_nonneg x d τ) 0 t = t from Subtype.ext (by
        change (1-(0:ℝ))*t.val + (0:ℝ)* min t.val L = t.val; simp)]

private theorem sourceClip_fixes_coreAtSelectedCommonClock (p : Surface d.disk) (hp : p ∈ sourceClosedAtSameAmbientClock x d τ) (u : unitInterval) :
    sourceClipAtSelectedCommonClock x d τ (p,u) = p := by
  revert hp
  induction p using Quotient.inductionOn with
  | h a =>
    intro hp
    rcases a with p|⟨k,t⟩
    · rfl
    · have h : t.val ≤ L := hp
      change surfaceEnd d.disk (k,clipCTClockAtSelectedCommonClock L (sharedClock_nonneg x d τ) u t) = surfaceEnd d.disk (k,t)
      rw [show clipCTClockAtSelectedCommonClock L (sharedClock_nonneg x d τ) u t = t from Subtype.ext (by
        change (1-u.val)*t.val + u.val * min t.val L = t.val
        rw [min_eq_left h]; ring)]

/-- Literal inclusion of the closed actual truncation at the same
clock used by both compact cap subspaces. -/
def ct01_source_sharedClockRetainedInclusion :
    C(W,M) := by
  have inside (p : W) : p.val ∈ (M : Set (Surface d.disk)) := by
    change actualAttachedTime d.disk (surfaceMap d.disk p.val) < (1+capAttachmentWidth x d)+1
    have h := p.property
    change actualAttachedTime d.disk (surfaceMap d.disk p.val) ≤ 2+τ.val at h
    linarith [τ.property.2]
  exact ⟨fun p => ⟨p.val,inside p⟩,continuous_subtype_val.subtype_mk _⟩

/-- For the supplied physical clock, the literal original retained source
neighborhood strongly retracts onto its closed time truncation via the
original quotient end clock. This theorem does not select the clock. -/
theorem ct01_actual_source_retained_shared_clock_retraction :
    ∃ (r : C(M,W)) (H : C(unitInterval × M,M)),
      Function.LeftInverse r (ct01_source_sharedClockRetainedInclusion x d G τ) ∧
      (∀ p, H (0,p) = p) ∧
      (∀ p, H (1,p) = ct01_source_sharedClockRetainedInclusion x d G τ (r p)) ∧
      (∀ u p, H (u,ct01_source_sharedClockRetainedInclusion x d G τ p) = ct01_source_sharedClockRetainedInclusion x d G τ p) := by
  let f := sourceClipAtSelectedCommonClock x d τ
  have inM (u : unitInterval) (p : M) : f (p.val,u) ∈ (M : Set (Surface d.disk)) := by
    exact (sourceClip_clock_leAtSelectedCommonClock x d τ p.val u).trans_lt p.property
  let r : C(M,W) := ⟨fun p => ⟨f (p.val,1),sourceClip_end_memAtSelectedCommonClock x d τ p.val⟩,
    (f.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _⟩
  let H : C(unitInterval × M,M) := ⟨fun p => ⟨f (p.2.val,p.1),inM p.1 p.2⟩,
    (f.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).subtype_mk _⟩
  exact ⟨r,H,fun p => Subtype.ext (sourceClip_fixes_coreAtSelectedCommonClock x d τ p.val p.property 1),
    fun p => Subtype.ext (sourceClip_zeroAtSelectedCommonClock x d τ p.val),fun _ => rfl,
    fun u p => Subtype.ext (sourceClip_fixes_coreAtSelectedCommonClock x d τ p.val p.property u)⟩

#print axioms ct01_actual_source_retained_shared_clock_retraction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualSourceRetainedClockSDR
