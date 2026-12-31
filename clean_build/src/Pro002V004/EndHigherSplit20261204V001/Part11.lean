import Pro002V004.OriginalActualBodyHigherAssembly
import Pro002V004.OriginalEndNativeTimeReferenceAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeakEquationBridge
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeLimitTools
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTupleBound
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrderedTensorProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Geometry.Manifold.BumpFunction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
import Pro002V004.OriginalCompactLocalReferenceAssembly
import Pro002V004.OriginalReferenceRealizedRowsWithoutTargetFrame
import Mathlib.Order.Interval.Finset.Nat
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeScalarCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedBodyAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Pro002V004.OriginalEndFiniteOverlapEnergy
import Pro002V004.OriginalEndNativeSourceAndLocalSlot
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenEndNonempty
import Pro002V004.EndHigherSplit20261204V001.Part10

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section EndHigherProofUnit11

noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open Pro002V004.OriginalEndShiftWindowMeasure
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace Pro002V004.OriginalEndTranslatedWindowGeometry
universe u v

/-- The ambient positive end window and the original complement end use
exactly the same points. -/
theorem same_actual_positive_end_window_lies_in_the_original_end_region
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool)
    (region : Set (ASDGeometry.Complement G))
    (hRegion : ∀ q,q ∈ region ↔
      ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G side z hz=q)
    (U : Set (Completion.Ambient disk))
    (hU : U ⊆ (ASDGeometry.openEndMap (d := disk) side) ''
      {z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime | 1 < z.2.val}) :
    (Subtype.val ⁻¹' U : Set (ASDGeometry.Complement G)) ⊆ region := by
  intro q hq
  obtain ⟨z,ht,hzq⟩ := hU hq
  have hz : ASDGeometry.openEndMap (d := disk) side z ∉
      Set.range (Completion.surfaceMap disk) := by rw [hzq]; exact q.property
  exact (hRegion q).mpr ⟨z,hz,ht,Subtype.ext hzq⟩

/-- Literal positive time translation carries every fixed open physical band
onto its translated physical band, including the complement condition. -/
theorem same_actual_positive_time_map_translates_each_fixed_open_band
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool) :
    let P := ASDGeometry.Complement G
    let Time := ↥Completion.PositiveTime
    let E := ASDGeometry.openEndMap (d := disk) side
    ∀ (a : ℝ) (ha : 0 ≤ a) (f : P → P),
      (∀ (z : ImmersedCobordism.UnitS3 × Time) (ht : 1 < z.2.val)
        (hz : E z ∉ Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint G side z hz)=ASDGeometry.endPoint G side
          (originalCylinderTimeShift a ha z)
          (original_actual_end_time_shift_preserves_complement G side z hz a ha)) →
    ∀ (lower upper : ℝ),1 < lower →
      f '' (Subtype.val ⁻¹' (E '' {z : ImmersedCobordism.UnitS3 × Time |
        z.2.val ∈ Ioo lower upper}) : Set P)=
      (Subtype.val ⁻¹' (E '' {z : ImmersedCobordism.UnitS3 × Time |
        z.2.val ∈ Ioo (lower+a) (upper+a)}) : Set P) := by
  intro P Time E a ha f hTime lower upper hLower
  ext q
  constructor
  · rintro ⟨p,⟨z,hzBand,hzp⟩,rfl⟩
    have hz : E z ∉ Set.range (Completion.surfaceMap disk) := by
      rw [hzp]
      exact p.property
    have ht : 1 < z.2.val := lt_trans hLower hzBand.1
    have hPoint : ASDGeometry.endPoint G side z hz=p := Subtype.ext hzp
    rw [←hPoint,hTime z ht hz]
    refine ⟨originalCylinderTimeShift a ha z,?_,rfl⟩
    change lower+a < z.2.val+a ∧ z.2.val+a < upper+a
    simpa only [add_comm] using
      And.intro (add_lt_add_right hzBand.1 a) (add_lt_add_right hzBand.2 a)
  · rintro ⟨z,hzBand,hzq⟩
    have hz : E z ∉ Set.range (Completion.surfaceMap disk) := by
      rw [hzq]
      exact q.property
    let back : ImmersedCobordism.UnitS3 × Time :=
      (z.1,⟨z.2.val-a,by change 0 < z.2.val-a; linarith [hzBand.1]⟩)
    have hBack : E back ∉ Set.range (Completion.surfaceMap disk) :=
      (same_original_end_point_keeps_its_complement_at_every_positive_time G side z back.2).mpr hz
    have hBackTime : 1 < back.2.val := by change 1 < z.2.val-a; linarith [hzBand.1]
    have hBackBand : back.2.val ∈ Ioo lower upper := by
      change lower < z.2.val-a ∧ z.2.val-a < upper
      constructor <;> linarith [hzBand.1,hzBand.2]
    have hShift : originalCylinderTimeShift a ha back=z := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change (z.2.val-a)+a=z.2.val
        ring
    refine ⟨ASDGeometry.endPoint G side back hBack,⟨back,hBackBand,rfl⟩,?_⟩
    rw [hTime back hBackTime hBack]
    apply Subtype.ext
    change E (originalCylinderTimeShift a ha back)=q.val
    rw [hShift]
    exact hzq

/-- Open real windows of width four translated by nonnegative integers have
multiplicity at most four. The endpoints are strict, so a fifth integer
cannot fit. -/
theorem same_integer_translates_of_an_open_width_four_window_have_overlap_four
    (t lower : ℝ) (indices : Finset ℕ)
    (h : ∀ n ∈ indices,t ∈ Ioo (lower+(n:ℝ)) (lower+4+n)) :
    indices.card ≤ 4 := by
  classical
  by_cases hEmpty : indices=∅
  · simp only [hEmpty,Finset.card_empty,Nat.zero_le]
  have hNonempty : indices.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
  let m := indices.min' hNonempty
  have hm : m ∈ indices := Finset.min'_mem indices hNonempty
  have hSub : indices ⊆ Finset.Icc m (m+3) := by
    intro n hn
    have hmn : m ≤ n := Finset.min'_le indices n hn
    have hDiff : (n:ℝ) < (m:ℝ)+4 := by
      have hnT := h n hn
      have hmT := h m hm
      linarith [hnT.1,hmT.2]
    have hnBound : n < m+4 := by exact_mod_cast hDiff
    exact Finset.mem_Icc.mpr ⟨hmn,by omega⟩
  calc
    indices.card ≤ (Finset.Icc m (m+3)).card := Finset.card_le_card hSub
    _ = 4 := by simp only [Nat.card_Icc]; omega

/-- The actual images of the fixed outer window have finite overlap four.
Their time read is the supplied original r, and no alternate measure or
coordinate support is used. -/
theorem same_actual_translated_outer_windows_have_overlap_four
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool) :
    let P := ASDGeometry.Complement G
    let Time := ↥Completion.PositiveTime
    let E := ASDGeometry.openEndMap (d := disk) side
    ∀ (r : P → ℝ),
      (∀ (z : ImmersedCobordism.UnitS3 × Time)
        (hz : E z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r (ASDGeometry.endPoint G side z hz)=z.2.val) →
    ∀ O : Set (Completion.Ambient disk),
      O ⊆ E '' {z : ImmersedCobordism.UnitS3 × Time | z.2.val ∈ Ioo (9/4) (25/4)} →
    ∀ f : ℕ → P → P,
      (∀ (n : ℕ) (z : ImmersedCobordism.UnitS3 × Time) (ht : 1 < z.2.val)
        (hz : E z ∉ Set.range (Completion.surfaceMap disk)),
        f n (ASDGeometry.endPoint G side z hz)=ASDGeometry.endPoint G side
          (originalCylinderTimeShift (n:ℝ) (Nat.cast_nonneg n) z)
          (original_actual_end_time_shift_preserves_complement G side z hz (n:ℝ) (Nat.cast_nonneg n))) →
      ∀ (q : P) (indices : Finset ℕ),
        (∀ n ∈ indices,q ∈ f n '' (Subtype.val ⁻¹' O : Set P)) → indices.card ≤ 4 := by
  intro P Time E r hRead O hO f hTime q indices hIndices
  apply same_integer_translates_of_an_open_width_four_window_have_overlap_four (r q) (9/4) indices
  intro n hn
  obtain ⟨p,hp,hpq⟩ := hIndices n hn
  obtain ⟨z,hzBand,hzp⟩ := hO hp
  have hz : E z ∉ Set.range (Completion.surfaceMap disk) := by
    rw [hzp]
    exact p.property
  have ht : 1 < z.2.val := by linarith [hzBand.1]
  have hPoint : ASDGeometry.endPoint G side z hz=p := Subtype.ext hzp
  have hShiftTime : 1 < (originalCylinderTimeShift (n:ℝ) (Nat.cast_nonneg n) z).2.val := by
    change 1 < z.2.val+(n:ℝ)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hTarget : ASDGeometry.endPoint G side
      (originalCylinderTimeShift (n:ℝ) (Nat.cast_nonneg n) z)
      (original_actual_end_time_shift_preserves_complement G side z hz (n:ℝ) (Nat.cast_nonneg n))=q := by
    rw [← hTime n z ht hz,hPoint]
    exact hpq
  have hReadQ : r q=z.2.val+(n:ℝ) := by
    rw [←hTarget,hRead _ _ hShiftTime]
    rfl
  rw [hReadQ]
  constructor <;> linarith [hzBand.1,hzBand.2]

#print axioms same_actual_positive_time_map_translates_each_fixed_open_band
#print axioms same_actual_translated_outer_windows_have_overlap_four

end Pro002V004.OriginalEndTranslatedWindowGeometry
end
end EndHigherProofUnit11
