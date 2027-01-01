import GG39bOriginalBandLevels
import GG39bActualCoarseBoundary
import GG39bSeparatedEndExtension
import GG39bHeightGrid

/-! Exact same-band original tail prefactors and original open-end coordinates.
The raw attached clock is retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1500000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalTails
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open KnotHolonomy.ContractRevision20261025.NativeOriginalOpenEndMetric
open GG39bOriginalNative GG39bFixedGrid Geometry.GG41Original
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

def coordinates (side : Bool) : OpenPartialHomeomorph (Completion.Ambient d.disk)
    (UnitS3×Completion.PositiveTime) := (originalOpenEndHomeomorph S.completion side).symm

theorem coordinates_source (side : Bool) : (coordinates x d n S side).source=actualEndOpen S.completion side :=
  originalOpenEndHomeomorph_target S.completion side

theorem coordinates_posting (side : Bool) (p : UnitS3×Completion.PositiveTime) :
    coordinates x d n S side (openEndMap (d := d.disk) side p)=p := by
  rw [←originalOpenEndHomeomorph_apply S.completion side p]
  exact (originalOpenEndHomeomorph S.completion side).left_inv
    (by rw [originalOpenEndHomeomorph_source];exact mem_univ p)

theorem coordinates_clock (side : Bool) (a : Completion.Ambient d.disk)
    (ha : a∈actualEndOpen S.completion side) :
    ((coordinates x d n S side a).2 : ℝ)=actualAttachedTime d.disk a := by
  have hh := (originalOpenEndHomeomorph S.completion side).right_inv
    (show a∈(originalOpenEndHomeomorph S.completion side).target by
      rw [originalOpenEndHomeomorph_target];exact ha)
  rw [originalOpenEndHomeomorph_apply] at hh
  rw [←hh,actualAttachedTime_openEnd_all,coordinates_posting]

def cutoff : Completion.Ambient d.disk→ℝ :=
  originalCutoff x d n S hn B.D (sameBandLevels x d n S hn anchor B)
def tailWeight : Completion.Ambient d.disk→ℝ := GG39bPhase.tail ∘ cutoff x d n S hn anchor B
def tailGuard : Completion.Ambient d.disk→ℝ := GG39bPhase.tailGuard ∘ cutoff x d n S hn anchor B

theorem cutoff_continuous : Continuous (cutoff x d n S hn anchor B) := originalCutoff_continuous _ _ _ _ _ _ _
theorem tailWeight_continuous : Continuous (tailWeight x d n S hn anchor B) :=
  GG39bPhase.tail_smooth.continuous.comp (cutoff_continuous x d n S hn anchor B)
theorem tailGuard_continuous : Continuous (tailGuard x d n S hn anchor B) :=
  GG39bPhase.tailGuard_smooth.continuous.comp (cutoff_continuous x d n S hn anchor B)

theorem tailWeight_far_support : tsupport (tailWeight x d n S hn anchor B)⊆
    {a | (sameBandLevels x d n S hn anchor B).low<actualAttachedTime d.disk a} := by
  intro a ha
  have ht := GG39bPhase.tail_support _ (cutoff_continuous x d n S hn anchor B) ha
  change cutoff x d n S hn anchor B a≤(1/2 : ℝ) at ht
  by_contra h
  have hc := originalCutoff_one x d n S hn B.D (sameBandLevels x d n S hn anchor B) a (le_of_not_gt h)
  change cutoff x d n S hn anchor B a=1 at hc
  rw [hc] at ht
  norm_num at ht

theorem tailGuard_far_support : tsupport (tailGuard x d n S hn anchor B)⊆
    {a | (sameBandLevels x d n S hn anchor B).low<actualAttachedTime d.disk a} := by
  intro a ha
  have ht := GG39bPhase.tailGuard_support _ (cutoff_continuous x d n S hn anchor B) ha
  change cutoff x d n S hn anchor B a≤(7/8 : ℝ) at ht
  by_contra h
  have hc := originalCutoff_one x d n S hn B.D (sameBandLevels x d n S hn anchor B) a (le_of_not_gt h)
  change cutoff x d n S hn anchor B a=1 at hc
  rw [hc] at ht
  norm_num at ht

theorem tailWeight_end_support : tsupport (tailWeight x d n S hn anchor B)⊆GG39bOriginalCore.originalEnds x d n S := by
  intro a ha
  apply GG39bOriginalCore.originalEnds_far x d n S
  change 2<actualAttachedTime d.disk a
  exact (sameBandLevels_low_gt_two x d n S hn anchor B).trans (tailWeight_far_support x d n S hn anchor B ha)
theorem tailGuard_end_support : tsupport (tailGuard x d n S hn anchor B)⊆GG39bOriginalCore.originalEnds x d n S := by
  intro a ha
  apply GG39bOriginalCore.originalEnds_far x d n S
  change 2<actualAttachedTime d.disk a
  exact (sameBandLevels_low_gt_two x d n S hn anchor B).trans (tailGuard_far_support x d n S hn anchor B ha)

theorem tail_guard_one_nhds : ∀ᶠa in 𝓝ˢ (tsupport (tailWeight x d n S hn anchor B)),tailGuard x d n S hn anchor B a=1 :=
  GG39bPhase.tail_guard_one_nhds _ (cutoff_continuous x d n S hn anchor B)

theorem tailWeight_one_far (a : Completion.Ambient d.disk)
    (ha : (sameBandLevels x d n S hn anchor B).high≤actualAttachedTime d.disk a) :
    tailWeight x d n S hn anchor B a=1 := by
  have hc : cutoff x d n S hn anchor B a=0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hh := originalCutoff_support x d n S hn B.D (sameBandLevels x d n S hn anchor B) hs
    change actualAttachedTime d.disk a<(sameBandLevels x d n S hn anchor B).high at hh
    linarith
  change GG39bPhase.tail (cutoff x d n S hn anchor B a)=1
  rw [hc]
  exact GG39bPhase.tail_one (by norm_num)

#print axioms coordinates_posting
#print axioms tailWeight_far_support
#print axioms tailWeight_one_far
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalTails
