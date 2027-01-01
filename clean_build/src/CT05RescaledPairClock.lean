import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT01
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05RescaledPairClock
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceEndpointContracts SourceActualCapAttachment SourceTruncatedCollarGluing SourceActualTwoCapGluing001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053

def clipCTClockAtSelectedCommonClock (L : ℝ) (hL : 0 ≤ L) (u : unitInterval) (t : EndTime) : EndTime :=
  ⟨(1-u.val)*t.val + u.val * min (L * t.val / 2) L,
    add_nonneg (mul_nonneg (sub_nonneg.mpr u.property.2) t.property)
      (mul_nonneg u.property.1 (le_min (div_nonneg (mul_nonneg hL t.property) (by norm_num)) hL))⟩

private theorem clipCTClock_continuousAtSelectedCommonClock (L : ℝ) (hL : 0 ≤ L) :
    Continuous (fun p : EndTime × unitInterval => clipCTClockAtSelectedCommonClock L hL p.2 p.1) := by
  have a : Continuous (fun p : EndTime × unitInterval => p.2.val) := continuous_subtype_val.comp continuous_snd
  have b : Continuous (fun p : EndTime × unitInterval => p.1.val) := continuous_subtype_val.comp continuous_fst
  exact (((continuous_const.sub a).mul b).add (a.mul ((((continuous_const : Continuous (fun _ : EndTime × unitInterval => L)).mul b).div_const 2).min continuous_const))).subtype_mk _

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
    have z : clipCTClockAtSelectedCommonClock L hL u endTimeZero = endTimeZero := Subtype.ext (by change (1-u.val)*0 + u.val*min (L * 0 / 2) L = 0; simp [min_eq_left hL])
    change core A p.val = endMap A (p,clipCTClockAtSelectedCommonClock L hL u endTimeZero)
    rw [z,← core_eq_end_zero]
  | refl a => rfl
  | symm a b e he => exact he.symm
  | trans a b c e₁ e₂ he₁ he₂ => exact he₁.trans he₂

def ct01AttachClipAtSelectedCommonClock {M : Type} [TopologicalSpace M] (A : Set M) (L : ℝ) (hL : 0 ≤ L) :
    C(Attach M A × unitInterval,Attach M A) :=
  (⟨Quotient.lift (ct01ClipPathsAtSelectedCommonClock A L hL) (fun _ _ e => ct01ClipPaths_respectsAtSelectedCommonClock A L hL e),
    (ct01ClipPaths_continuousAtSelectedCommonClock A L hL).quotient_lift
      (fun _ _ e => ct01ClipPaths_respectsAtSelectedCommonClock A L hL e)⟩ : C(Attach M A,C(unitInterval,Attach M A))).uncurry

theorem retained_clock_rescale_exact (L : ℝ) (hL : 2 < L) (s : EndTime) (u : unitInterval) :
    let F := clipCTClockAtSelectedCommonClock L (by linarith) u s
    (2 < s.val → 2 < F.val) ∧ (s.val ≤ L → F.val ≤ L) ∧
      (s.val = L → F.val = L) ∧ (u = 1 → F.val ≤ L) ∧
      (2 ≤ s.val → u = 1 → F.val = L) := by
  have hu := u.property
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hs
    change 2 < (1-u.val)*s.val + u.val * min (L*s.val/2) L
    have hh : 2 < min (L*s.val/2) L :=
      lt_min (by nlinarith [mul_pos (show 0 < L by linarith) (show 0 < s.val-2 by linarith)]) hL
    by_cases h : u.val = 0
    · simpa [h] using hs
    · have hp : 0 < u.val := lt_of_le_of_ne hu.1 (Ne.symm h)
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hs.le),
        mul_pos hp (show 0 < min (L*s.val/2) L - 2 by linarith)]
  · intro hs
    change (1-u.val)*s.val + u.val * min (L*s.val/2) L ≤ L
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hs),
      mul_nonneg hu.1 (sub_nonneg.mpr (min_le_right (L*s.val/2) L))]
  · intro hs
    change (1-u.val)*s.val + u.val * min (L*s.val/2) L = L
    rw [hs,min_eq_right (by nlinarith [mul_pos (show 0 < L by linarith) (show 0 < L-2 by linarith)])]
    ring
  · rintro rfl
    change (1-(1:ℝ))*s.val+(1:ℝ)*min (L*s.val/2) L ≤ L
    simpa only [sub_self,zero_mul,one_mul,zero_add] using min_le_right (L*s.val/2) L
  · intro hs h
    subst u
    change (1-(1:ℝ))*s.val + (1:ℝ)*min (L*s.val/2) L = L
    rw [min_eq_right (by nlinarith [mul_nonneg (show 0 ≤ L by linarith) (show 0 ≤ s.val-2 by linarith)])]
    ring

open CT01CurrentAmbientRetainedOpenSDR
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Clock" => capAttachmentTimeOpen x d
local notation "M" => capAttachmentOriginalPiece x d G

def actualRetainedPairClockMap (t : Clock) : C(Ambient d.disk × unitInterval, Ambient d.disk) :=
  ct01AttachClipAtSelectedCommonClock (AmbientBoundary d.disk) (2+t.val) (by linarith [t.property.1])

/-- Native same-clock homotopy on the quotient before transporting by the
actual retained-open chart. The high clock band remains high throughout,
the cut stays in the cut, and its seam is fixed. -/
theorem actualCT05RetainedPairClock (t : Clock) :
    let L := 2+t.val
    let D := actualRetainedPairClockMap x d t
    (∀ p u, p ∈ (M : Set (Ambient d.disk)) → D (p,u) ∈ (M : Set (Ambient d.disk))) ∧
    (∀ p u, 2 < actualAttachedTime d.disk p → 2 < actualAttachedTime d.disk (D (p,u))) ∧
    (∀ p u, actualAttachedTime d.disk p ≤ L → actualAttachedTime d.disk (D (p,u)) ≤ L) ∧
    (∀ p u, actualAttachedTime d.disk p = L → D (p,u) = p) ∧
    (∀ p, actualAttachedTime d.disk (D (p,1)) ≤ L) ∧
    (∀ p, 2 < actualAttachedTime d.disk p → actualAttachedTime d.disk (D (p,1)) = L) ∧
    (∀ p, D (p,0) = p) := by
  dsimp only
  have hL : 2 < 2+t.val := by linarith [t.property.1]
  have hbound : (2+t.val) < (1+capAttachmentWidth x d)+1 := by linarith [t.property.2]
  let K := fun u s => clipCTClockAtSelectedCommonClock (2+t.val) (by linarith [t.property.1]) u s
  have hres (s : EndTime) (u : unitInterval) :
      (2 < s.val → 2 < (K u s).val) ∧ (s.val ≤ 2+t.val → (K u s).val ≤ 2+t.val) ∧
      (s.val = 2+t.val → (K u s).val = 2+t.val) ∧ (u = 1 → (K u s).val ≤ 2+t.val) ∧
      (2 ≤ s.val → u = 1 → (K u s).val = 2+t.val) := retained_clock_rescale_exact (2+t.val) hL s u
  let D := actualRetainedPairClockMap x d t
  have hend (b : AmbientBoundary d.disk) (s : EndTime) (u : unitInterval) :
      D (ambientEnd d.disk (b,s),u) = ambientEnd d.disk (b,K u s) := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro p u
    induction p using Quotient.inductionOn with
    | h a =>
      rcases a with w|⟨b,s⟩
      · exact id
      · intro hs
        change s.val < (1+capAttachmentWidth x d)+1 at hs
        change (K u s).val < (1+capAttachmentWidth x d)+1
        change (1-u.val)*s.val + u.val*min ((2+t.val)*s.val/2) (2+t.val) < (1+capAttachmentWidth x d)+1
        have ht := u.property
        have hm := (min_le_right ((2+t.val)*s.val/2) (2+t.val)).trans_lt hbound
        by_cases h : u.val = 0
        · simpa [h] using hs
        · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.le),
            mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) (sub_pos.mpr hm)]
  · intro p u
    induction p using Quotient.inductionOn with
    | h a =>
      rcases a with w|⟨b,s⟩
      · intro h; change (2:ℝ) < 0 at h; linarith
      · exact (hres s u).1
  · intro p u
    induction p using Quotient.inductionOn with
    | h a =>
      rcases a with w|⟨b,s⟩
      · exact id
      · exact (hres s u).2.1
  · intro p u
    induction p using Quotient.inductionOn with
    | h a =>
      rcases a with w|⟨b,s⟩
      · intro _; rfl
      · intro hs
        change s.val = 2+t.val at hs
        change D (ambientEnd d.disk (b,s),u) = _
        rw [hend, show K u s = s from Subtype.ext (((hres s u).2.2.1 hs).trans hs.symm)]
        rfl
  · intro p
    induction p using Quotient.inductionOn with
    | h a =>
      rcases a with w|⟨b,s⟩
      · change (0:ℝ) ≤ 2+t.val; linarith
      · exact (hres s 1).2.2.2.1 rfl
  · intro p
    induction p using Quotient.inductionOn with
    | h a =>
      rcases a with w|⟨b,s⟩
      · intro h; change (2:ℝ) < 0 at h; linarith
      · intro h; exact (hres s 1).2.2.2.2 h.le rfl
  · intro p
    induction p using Quotient.inductionOn with
    | h a =>
      rcases a with w|⟨b,s⟩
      · rfl
      · change D (ambientEnd d.disk (b,s),0) = _
        rw [hend, show K 0 s = s from Subtype.ext (by
          change (1-(0:ℝ))*s.val+(0:ℝ)*min ((2+t.val)*s.val/2) (2+t.val) = s.val
          simp)]
        rfl
#print axioms retained_clock_rescale_exact
#print axioms actualCT05RetainedPairClock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05RescaledPairClock
