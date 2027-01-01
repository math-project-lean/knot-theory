import KnotHolonomy.ContractRevision20261029.ActualWeakEndBandForcing
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-! Literal time geometry of the already constructed actual Regular
bands. Their support lengths are derived from the original end-profile
formula. The same nonlinear field remains unweighted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualWeakEndBandTime
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261020.NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029.ActualRegularBandCutoff
open KnotHolonomy.ContractRevision20261029.ActualRegularBandCore
open KnotHolonomy.ContractRevision20261029.ActualWeakEndProductEnergy
open KnotHolonomy.ContractRevision20261029.ActualWeakEndBandForcing

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

theorem nativeEndTailTime_gt_one :
    ∀ᵐ t ∂nativeEndTailTimeMeasure, 1 < t.val := by
  have hp : MeasurePreserving (Subtype.val : Completion.PositiveTime → ℝ)
      nativeEndTailTimeMeasure ((volume : Measure ℝ).restrict (Ioi 1)) :=
    ⟨measurable_subtype_coe,nativeEndTailTimeMeasure_map⟩
  exact hp.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioi)

def actualEndBandTimeWindow (side : Bool) (c : ℝ) : Set Completion.PositiveTime :=
  (Subtype.val : Completion.PositiveTime → ℝ) ⁻¹'
    Icc ((c+max (delta false) (delta true)+1)/delta side)
      ((c+max (delta false) (delta true)+3)/delta side)

theorem actualEndBandTimeWindow_measurable (side : Bool) (c : ℝ) :
    MeasurableSet (actualEndBandTimeWindow (delta := delta) side c) :=
  measurable_subtype_coe measurableSet_Icc

/-- The bound is independent of the original outward band shift. -/
theorem actualEndBandTimeWindow_measure_le (side : Bool) (c : ℝ) :
    nativeEndTailTimeMeasure (actualEndBandTimeWindow (delta := delta) side c) ≤
      ENNReal.ofReal (2/delta side) := by
  let U := Icc ((c+max (delta false) (delta true)+1)/delta side)
    ((c+max (delta false) (delta true)+3)/delta side)
  calc
    _ = Measure.map (Subtype.val : Completion.PositiveTime → ℝ)
        nativeEndTailTimeMeasure U := (Measure.map_apply measurable_subtype_coe measurableSet_Icc).symm
    _ = ((volume : Measure ℝ).restrict (Ioi 1)) U := by rw [nativeEndTailTimeMeasure_map]
    _ ≤ (volume : Measure ℝ) U := Measure.restrict_le_self _
    _ = _ := by
      rw [Real.volume_Icc]
      congr 1
      ring

include hphi in
theorem actualRegularBand_product_end (side : Bool) (p : NativeEndProduct K side)
    (ht : 1 < p.2.val) (c : ℝ) :
    actualRegularBand S (phi := phi) (max (delta false) (delta true)) c
      (nativeProductEndPoint S.completion side p) =
      bandBump (max (delta false) (delta true)) (-(delta side)*p.2.val+c) := by
  unfold actualRegularBand nativeProductEndPoint
  rw [hphi.1.2.2.2 side (p.1.val,p.2) ht
    ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property)]
  simp only [ite_true,Real.log_exp]

include hphi in
theorem actualRegularBand_product_end_zero (side : Bool)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) (c : ℝ)
    (hp : p.2 ∉ actualEndBandTimeWindow (delta := delta) side c) :
    actualRegularBand S (phi := phi) (max (delta false) (delta true)) c
      (nativeProductEndPoint S.completion side p) = 0 := by
  rw [actualRegularBand_product_end S hphi side p ht c]
  apply image_eq_zero_of_notMem_tsupport
  intro hy
  obtain ⟨hl,hu⟩ := bandBump_support_bounds _ _ hy
  have hd : 0 < delta side := hphi.1.2.2.1 side trivial
  apply hp
  constructor
  · apply (div_le_iff₀ hd).mpr
    nlinarith
  · apply (le_div_iff₀ hd).mpr
    nlinarith

include hphi in
/-- Almost every genuine end time outside this exact time window sees
the actual localized envelope vanish for every original spatial point. -/
theorem actualBandBianchiEnvelope_time_support
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (side : Bool) (c : ℝ) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      t ∉ actualEndBandTimeWindow (delta := delta) side c →
      ∀ x, actualBandBianchiEnvelope S hS (delta := delta) (phi := phi) u c
        (nativeProductEndPoint S.completion side (x,t)) = 0 := by
  filter_upwards [nativeEndTailTime_gt_one] with t ht htu x
  rw [actualBandBianchiEnvelope,actualRegularBand_product_end_zero S hphi side (x,t) ht c htu,
    zero_mul]

include hphi in
/-- On every sufficiently far original time one of the actual unit
plateaus is exactly one on the ENTIRE same spatial end slice. -/
theorem actualRegularBand_tail_plateau_cover (side : Bool) (c0 : ℝ)
    (t : Completion.PositiveTime) (ht : 1 < t.val)
    (hlarge : c0+max (delta false) (delta true)+2 ≤ delta side*t.val) :
    ∃ n : ℕ, ∀ x, actualRegularBand S (phi := phi) (max (delta false) (delta true))
      (c0+n) (nativeProductEndPoint S.completion side (x,t)) = 1 := by
  let r := delta side*t.val-c0-max (delta false) (delta true)-2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  let n := Nat.floor (r+1/2)
  have hnlo : (n : ℝ) ≤ r+1/2 := Nat.floor_le (by linarith)
  have hnhi : r+1/2 < (n : ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨n,?_⟩
  intro x
  rw [actualRegularBand_product_end S hphi side (x,t) ht (c0+n)]
  apply (bandBump (max (delta false) (delta true))).one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq]
  change |-(delta side)*t.val+(c0+n)-(-max (delta false) (delta true)-2)| ≤ 1/2
  apply abs_le.mpr
  constructor <;> dsimp [r] at hnlo hnhi <;> linarith

#print axioms actualEndBandTimeWindow_measure_le
#print axioms actualBandBianchiEnvelope_time_support
#print axioms actualRegularBand_tail_plateau_cover
end KnotHolonomy.ContractRevision20261029.ActualWeakEndBandTime
end
