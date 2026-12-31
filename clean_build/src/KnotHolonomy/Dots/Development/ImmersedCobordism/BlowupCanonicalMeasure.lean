import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCanonicalDensity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Actual canonical measure and two-chart coverage prerequisites

This constructs a measure on the unchanged blow-up carrier. Its two-chart
consistency is a subsequent change-of-variables theorem, not an assumed field.
-/
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupCanonicalOverlap : Set (ℂ × ℂ) := {v | v.1 ≠ 0}

theorem blowupCanonicalOverlap_isOpen : IsOpen blowupCanonicalOverlap :=
  isOpen_ne.preimage continuous_fst

theorem blowupChartSwitch_involutive_on (v : ℂ × ℂ) (hv : v ∈ blowupCanonicalOverlap) :
    blowupChartSwitch (blowupChartSwitch v) = v := by
  apply Prod.ext
  · exact inv_inv v.1
  · change v.1⁻¹ * (v.1 * v.2) = v.2
    rw [← mul_assoc, inv_mul_cancel₀ hv, one_mul]

theorem blowupChartSwitch_injOn : InjOn blowupChartSwitch blowupCanonicalOverlap := by
  intro v hv w hw h
  rw [← blowupChartSwitch_involutive_on v hv, ← blowupChartSwitch_involutive_on w hw, h]

theorem blowupChartSwitch_image_overlap : blowupChartSwitch '' blowupCanonicalOverlap = blowupCanonicalOverlap := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact inv_ne_zero hw
  · intro hv
    exact ⟨blowupChartSwitch v, inv_ne_zero hv, blowupChartSwitch_involutive_on v hv⟩

theorem southBlowupFrom_switch (v : ℂ × ℂ) (hv : v ∈ blowupCanonicalOverlap) :
    southBlowupFrom (blowupChartSwitch v) = northBlowupFrom v := by
  have hs : blowupHeight (northBlowupFrom v).val.2 ≠ 1 :=
    fun h => hv ((northSphere_height_eq_one_iff v.1).mp h)
  have h := southBlowupFrom_to (northBlowupFrom v) hs
  rwa [north_to_south_formula v hv] at h

theorem northBlowupFrom_switch (v : ℂ × ℂ) (hv : v ∈ blowupCanonicalOverlap) :
    northBlowupFrom (blowupChartSwitch v) = southBlowupFrom v := by
  have hn : blowupHeight (southBlowupFrom v).val.2 ≠ -1 :=
    fun h => hv ((southSphere_height_eq_neg_one_iff v.1).mp h)
  have h := northBlowupFrom_to (southBlowupFrom v) hn
  rwa [south_to_north_formula v hv] at h

theorem northBlowupFrom_range : range northBlowupFrom = northBlowupChart.source := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact northSphere_height_ne_neg_one v.1
  · intro hx
    exact ⟨northBlowupTo x, northBlowupFrom_to x hx⟩

theorem northBlowupFrom_omitted_fiber :
    (range northBlowupFrom)ᶜ = range (fun w : ℂ => southBlowupFrom (0, w)) := by
  ext x
  rw [northBlowupFrom_range]
  constructor
  · intro hx
    have hh : blowupHeight x.val.2 = -1 := not_not.mp hx
    have hs : blowupHeight x.val.2 ≠ 1 := by rw [hh]; norm_num
    have hi := southBlowupFrom_to x hs
    have hbase : (southBlowupTo x).1 = 0 := by
      apply (southSphere_height_eq_neg_one_iff _).mp
      have he := congrArg (fun q : LocalBlowup => blowupHeight q.val.2) hi
      exact he.trans hh
    exact ⟨(southBlowupTo x).2, by rw [← hbase]; exact hi⟩
  · rintro ⟨w, rfl⟩
    change ¬blowupHeight (southSphere 0) ≠ -1
    rw [(southSphere_height_eq_neg_one_iff 0).mpr rfl]
    simp

/-- The chart omission is the actual codimension-two fiber coordinate plane. -/
theorem blowupCanonicalOverlap_compl_volume_zero :
    (volume : Measure (ℂ × ℂ)) blowupCanonicalOverlapᶜ = 0 := by
  have he : blowupCanonicalOverlapᶜ = ({0} : Set ℂ) ×ˢ (univ : Set ℂ) := by
    ext v
    simp [blowupCanonicalOverlap]
  rw [he, Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem blowupCanonicalOverlap_ae : ∀ᵐ v : ℂ × ℂ ∂volume, v ∈ blowupCanonicalOverlap :=
  (ae_iff.mpr blowupCanonicalOverlap_compl_volume_zero)

def canonicalBlowupCoordinateMeasure : Measure (ℂ × ℂ) :=
  volume.withDensity (fun v => ENNReal.ofReal (canonicalBlowupDensity v))

theorem canonicalBlowupDensity_measurable : Measurable (fun v => ENNReal.ofReal (canonicalBlowupDensity v)) :=
  canonicalBlowupDensity_smooth.continuous.measurable.ennreal_ofReal

def canonicalLocalBlowupMeasure : Measure LocalBlowup :=
  Measure.map northBlowupFrom canonicalBlowupCoordinateMeasure

end KnotHolonomy.Dots.Development.ImmersedCobordism
