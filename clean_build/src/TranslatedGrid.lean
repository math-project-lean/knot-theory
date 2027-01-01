import ElectricPlateaus
import TimeBandMeasure
import TranslatedStrips
import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalTensorJet

/-! Read the original normal translations on both staggered surface grids.
The chart support is contained in the same two electric-field plateaux.
Adapted from ActualTranslatedBandGeometry, SHA-256 a7739666c3be9cb21035605e5353da0813c4a9ec024276e845cce6c3477df010. -/
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal
namespace Knot036.Bands
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndParameterGeometry NativeEndPhysicalInverse
open NativeEndTranslation NativeEndTranslationSlabs NativeProductEndSmoothOneForm NativeTranslatedCoverGradient
open NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ActualRegularBandCutoff ActualRegularBandCore ActualWeakEndBandTime ActualTranslatedNormalTensorJet
open KnotHolonomy.ContractRevision20261030
open Grid

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

theorem actualPhysicalEndTimeBand_mem_of_end_time
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q : ASDGeometry.Complement S.completion) (hq : q.val∈actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d q.val) (J : Set Completion.PositiveTime)
    (hJ : (⟨actualAttachedTime d q.val,lt_trans zero_lt_one ht⟩ : Completion.PositiveTime)∈J) :
    q∈actualPhysicalEndTimeBand S side J := by
  let p := nativeEndParameterLift S.completion side anchor q
  let x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) :=
    ⟨p.val.1,(nativeOpenEnd_offAxis_iff S.completion side p.val).mp p.property⟩
  have hp : p.val.2.val=actualAttachedTime d q.val :=
    endParameter_time S.completion side (nativeEndPhysicalAnchor S.completion side anchor) q hq
  have hpt : p.val.2=(⟨actualAttachedTime d q.val,lt_trans zero_lt_one ht⟩ : Completion.PositiveTime) :=
    Subtype.ext hp
  refine ⟨(x,p.val.2),⟨?_,⟨Set.mem_univ _,?_⟩⟩,?_⟩
  · change 1 < p.val.2.val
    rw [hp]
    exact ht
  · rw [hpt]
    exact hJ
  · exact nativeEndParameterLift_base S.completion side anchor q hq

variable (hRegular : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
  S (fun _ => True))

def actualAxisBandLevel : ℝ := actualBandStart S hS hRegular+max (S.delta false) (S.delta true)+2

theorem actualAxisBandLevel_gt_delta (side : Bool) :
    S.delta side+3/8 < actualAxisBandLevel S hS hRegular := by
  have hc := actualBandStart_nonneg S hS hRegular
  have hd : S.delta side ≤ max (S.delta false) (S.delta true) := by
    cases side
    · exact le_max_left _ _
    · exact le_max_right _ _
  dsimp only [actualAxisBandLevel]
  linarith

def actualAxisBandShift (side : Bool) (phase : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ)+phase)/S.delta side

include hRegular in
theorem actualAxisBandShift_nonneg (side : Bool) (phase : ℝ) (hphase : 0 ≤ phase) (n : ℕ) :
    0 ≤ actualAxisBandShift S side phase n :=
  div_nonneg (add_nonneg (Nat.cast_nonneg n) hphase) (hRegular.1.2.2.1 side trivial).le

def actualNormalEndBandTime (s : Completion.Surface d) (z : Model 4) : ℝ :=
  actualAttachedTime d (ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart z)

theorem actualAxisBaseline_time_gt_one (side : Bool) (t : ℝ)
    (ht : |S.delta side*t-actualAxisBandLevel S hS hRegular| ≤ 3/8) : 1 < t := by
  have hd := hRegular.1.2.2.1 side trivial
  have hc := actualBandStart_nonneg S hS hRegular
  have hmax : S.delta side ≤ max (S.delta false) (S.delta true) := by
    cases side
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hl := (abs_le.mp ht).1
  dsimp only [actualAxisBandLevel] at hl
  have he : S.delta side*1 < S.delta side*t := by nlinarith
  exact (mul_lt_mul_iff_right₀ hd).mp he

include hS hRegular in
theorem actualRegularBand_end_time
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q : ASDGeometry.Complement S.completion) (hq : q.val∈actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d q.val) (k : ℝ) :
    actualRegularBand S (phi := S.weight) (max (S.delta false) (S.delta true)) k q=
      bandBump (max (S.delta false) (S.delta true)) (-(S.delta side)*actualAttachedTime d q.val+k) := by
  obtain ⟨p,hp,rfl⟩ := actualPhysicalEndTimeBand_mem_of_end_time S side anchor q hq ht Set.univ (Set.mem_univ _)
  rw [actualRegularBand_product_end S hRegular side p hp.1 k]
  change _=bandBump (max (S.delta false) (S.delta true))
    (-(S.delta side)*actualAttachedTime d (ASDGeometry.openEndMap (d := d) side (p.1.val,p.2))+k)
  rw [actualAttachedTime_openEnd_all]

theorem actualTranslatedCoverBase_time
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val∈actualEndOpen S.completion side) :
    actualAttachedTime d (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val).val=
      actualNormalEndBandTime S s z.val+c := by
  rw [nativeTranslatedCoverBase_apply,nativePhysicalEndTranslation_time S.completion side anchor c hc _ hend]
  rfl

theorem actualRegularBand_translated_patch_one
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (phase : ℝ) (hphase : 0 ≤ phase) (n : ℕ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val∈actualEndOpen S.completion side)
    (ht : |S.delta side*actualNormalEndBandTime S s z.val-actualAxisBandLevel S hS hRegular| ≤ 3/8) :
    actualRegularBand S (phi := S.weight) (max (S.delta false) (S.delta true))
      (actualBandStart S hS hRegular+phase+n)
      (nativeTranslatedCoverBase S side anchor (actualAxisBandShift S side phase n)
        (actualAxisBandShift_nonneg S hRegular side phase hphase n) q₀ s z.val)=1 := by
  let c := actualAxisBandShift S side phase n
  have hc := actualAxisBandShift_nonneg S hRegular side phase hphase n
  let q := nativeTranslatedCoverBase S side anchor c hc q₀ s z.val
  have hq : q.val∈actualEndOpen S.completion side :=
    nativePhysicalEndTranslation_mem_end S.completion side anchor c hc _
  have htime : actualAttachedTime d q.val=actualNormalEndBandTime S s z.val+c :=
    actualTranslatedCoverBase_time S side anchor c hc q₀ s z hend
  have hbase := actualAxisBaseline_time_gt_one S hS hRegular side (actualNormalEndBandTime S s z.val) ht
  have hqt : 1 < actualAttachedTime d q.val := by rw [htime]; linarith
  rw [actualRegularBand_end_time S hS hRegular side anchor q hq hqt,htime]
  apply (bandBump (max (S.delta false) (S.delta true))).one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq]
  have hd := hRegular.1.2.2.1 side trivial
  have he : -(S.delta side)*(actualNormalEndBandTime S s z.val+c)+
      (actualBandStart S hS hRegular+phase+n)-(-max (S.delta false) (S.delta true)-2)=
      -(S.delta side*actualNormalEndBandTime S s z.val-actualAxisBandLevel S hS hRegular) := by
    dsimp only [c,actualAxisBandShift,actualAxisBandLevel]
    field_simp [ne_of_gt hd]
    <;> ring
  rw [he,abs_neg]
  exact ht.trans (by norm_num [bandBump])

def actualElectricNeighborPlateau (side : Bool) (n : ℕ) : Set Completion.PositiveTime :=
  actualElectricForcingBandPlateau S hS hRegular side n ∪
    actualElectricForcingBandPlateau S hS hRegular side (n+1)

theorem actualElectricNeighborPlateau_measurable (side : Bool) (n : ℕ) :
    MeasurableSet (actualElectricNeighborPlateau S hS hRegular side n) :=
  (actualElectricForcingBandPlateau_measurable S hS hRegular side n).union
    (actualElectricForcingBandPlateau_measurable S hS hRegular side (n+1))

theorem actualTranslated_patch_mem_electric_neighbor_band
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (phase : ℝ) (hphase : 0 ≤ phase) (hphase' : phase ≤ 1/2) (n : ℕ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val∈actualEndOpen S.completion side)
    (ht : |S.delta side*actualNormalEndBandTime S s z.val-actualAxisBandLevel S hS hRegular| ≤ 3/8) :
    nativeTranslatedCoverBase S side anchor (actualAxisBandShift S side phase n)
      (actualAxisBandShift_nonneg S hRegular side phase hphase n) q₀ s z.val∈
      actualPhysicalEndTimeBand S side (actualElectricNeighborPlateau S hS hRegular side n) := by
  let c := actualAxisBandShift S side phase n
  have hc := actualAxisBandShift_nonneg S hRegular side phase hphase n
  let q := nativeTranslatedCoverBase S side anchor c hc q₀ s z.val
  have hq : q.val∈actualEndOpen S.completion side :=
    nativePhysicalEndTranslation_mem_end S.completion side anchor c hc _
  have htime : actualAttachedTime d q.val=actualNormalEndBandTime S s z.val+c :=
    actualTranslatedCoverBase_time S side anchor c hc q₀ s z hend
  have hbase := actualAxisBaseline_time_gt_one S hS hRegular side (actualNormalEndBandTime S s z.val) ht
  have hqt : 1 < actualAttachedTime d q.val := by rw [htime]; linarith
  apply actualPhysicalEndTimeBand_mem_of_end_time S side anchor q hq hqt
  have hd := hRegular.1.2.2.1 side trivial
  have hct : S.delta side*actualAttachedTime d q.val=
      S.delta side*actualNormalEndBandTime S s z.val+(n : ℝ)+phase := by
    rw [htime]
    dsimp only [c,actualAxisBandShift]
    field_simp [ne_of_gt hd]
    <;> ring
  obtain ⟨hlo,hhi⟩ := abs_le.mp ht
  dsimp only [actualAxisBandLevel] at hlo hhi
  change _∈actualElectricForcingBandPlateau S hS hRegular side n ∪
    actualElectricForcingBandPlateau S hS hRegular side (n+1)
  by_cases hm : S.delta side*actualAttachedTime d q.val ≤
      actualBandStart S hS hRegular+n+max (S.delta false) (S.delta true)+5/2
  · left
    constructor
    · apply (div_le_iff₀ hd).mpr
      change _ ≤ actualAttachedTime d q.val*S.delta side
      nlinarith
    · apply (le_div_iff₀ hd).mpr
      change actualAttachedTime d q.val*S.delta side ≤ _
      nlinarith
  · right
    constructor
    · apply (div_le_iff₀ hd).mpr
      change actualBandStart S hS hRegular+((n+1 : ℕ) : ℝ)+max (S.delta false) (S.delta true)+3/2 ≤
        actualAttachedTime d q.val*S.delta side
      push_cast
      nlinarith
    · apply (le_div_iff₀ hd).mpr
      change actualAttachedTime d q.val*S.delta side ≤
        actualBandStart S hS hRegular+((n+1 : ℕ) : ℝ)+max (S.delta false) (S.delta true)+5/2
      push_cast
      nlinarith


theorem shift_read (side b : Bool) (n : ℕ) :
    actualAxisBandShift S side (EndStrips.phase b) n = EndStrips.shift (S.delta side) b n := rfl

theorem baseline_patch (side : Bool) (z : Model 2)
    (h : z ∈ EndStrips.strip (S.delta side) (actualAxisBandLevel S hS hRegular) false 0) :
    1 < z 1 ∧ |S.delta side * z 1 - actualAxisBandLevel S hS hRegular| < 3/8 := by
  have hm : |S.delta side * z 1 - actualAxisBandLevel S hS hRegular| ≤ 1/4 := by
    simpa [EndStrips.phase] using h.2
  have ht : |S.delta side * z 1 - actualAxisBandLevel S hS hRegular| < 3/8 :=
    lt_of_le_of_lt hm (by norm_num)
  exact ⟨actualAxisBaseline_time_gt_one S hS hRegular side _ ht.le,ht⟩

#print axioms actualPhysicalEndTimeBand_mem_of_end_time
#print axioms actualAxisBandLevel_gt_delta
#print axioms actualRegularBand_translated_patch_one
#print axioms actualTranslated_patch_mem_electric_neighbor_band
#print axioms baseline_patch
end Knot036.Bands
end
