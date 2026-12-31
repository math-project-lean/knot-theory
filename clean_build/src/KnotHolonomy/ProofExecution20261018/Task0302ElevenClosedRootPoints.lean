import KnotHolonomy.ProofExecution20261018.Task0302StandardClosedRootPoints
import KnotHolonomy.ProofExecution20261018.Task0302ElevenPhaseWidth
import KnotHolonomy.ProofExecution20261018.Task0302ElevenPhaseNorthExclusion

/-!
# Actual physical-zero roots in the original period-one closed torus

One actual width is selected below the original finite-root clock bound,
the actual physical-zero middle north-exclusion bound, and the actual
all-phase/support/collar bounds.  The SAME width fixes the SECOND root
clock and every torus root used by the later original11 consumer.

The FIRST and SECOND closed-loop clocks retain their original positive
one-half factor, and the orderedPointChart retains the original B-minus-A
source calibration. Generic half-clock and chart formulas are consumed
from the frozen earlier module. Width-dependent points and open chart
germs are rebuilt for this actual physical-zero width; no whole Gauss
fibre or local degree is asserted here.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ElevenClosedRootPoints

open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open TargetLinkingGaussMap
open ActualStandardBandRoots CollaredStandardRoots ActualBandParallelStrip
open ElevenPhaseWidth TorusPointCalibration
open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertNegativeBowl DoubleTwistSeifertPositivePortMotion
open ActualPhaseWinding ActualBandTransverseFrame FiniteWidthPhaseHomotopy

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Exact first-half application of the original period-one closed loop. -/
theorem closedLoopMap_trans_half_apply {X : Type} [TopologicalSpace X]
    {a b : X} (band bowl : Path a b) (t : unitInterval) :
    closedLoopMap (band.trans bowl.symm) (((t : ℝ) / 2 : ℝ) : LoopCircle) = band t :=
  StandardClosedRootPoints.closedLoopMap_trans_half_apply band bowl t

/-- The first branch tracks the original source circle time as well as its
value; the other branch is a literal point of the same Bowl-return path. -/
theorem closedLoopMap_trans_half_or_return {X : Type} [TopologicalSpace X]
    {a b : X} (band bowl : Path a b) (s : LoopCircle) :
    (∃ t : unitInterval, s = (((t : ℝ) / 2 : ℝ) : LoopCircle) ∧
      closedLoopMap (band.trans bowl.symm) s = band t) ∨
    (∃ v : unitInterval, closedLoopMap (band.trans bowl.symm) s = bowl v) :=
  StandardClosedRootPoints.closedLoopMap_trans_half_or_return band bowl s

variable (m : ℕ) (hm : 0 < m)

/-- The genuine north-exclusion width, specialized to the SAME internally
selected comparison collar used by the physical-zero phase homotopies. -/
def δNorth : ℝ := Classical.choose
  (ElevenPhaseNorthExclusion.exists_uniform_translated_phaseBand_north_exclusion m hm
    (comparisonCollar m hm) (comparisonCollar_mem_Ioo m hm))

private theorem δNorth_spec :
    0 < δNorth m hm ∧ ∀ (z : Circle) (t u : unitInterval) (y : ℝ),
      comparisonCollar m hm ≤ (t : ℝ) → (t : ℝ) ≤ 1 - comparisonCollar m hm →
      |y| < δNorth m hm →
        ElevenPhaseNorthExclusion.bowlDifference m hm z t u y ∉
          ElevenPhaseNorthExclusion.closedNorthRay :=
  Classical.choose_spec
    (ElevenPhaseNorthExclusion.exists_uniform_translated_phaseBand_north_exclusion m hm
      (comparisonCollar m hm) (comparisonCollar_mem_Ioo m hm))

theorem δNorth_pos : 0 < δNorth m hm := (δNorth_spec m hm).1

/-- The actual root-clock bound and actual middle north-exclusion bound
are both retained in the single extra bound passed to comparisonWidth. -/
def rootExtraBound : ℝ := min (rootWidthBound m hm) (δNorth m hm)

theorem rootExtraBound_pos : 0 < rootExtraBound m hm :=
  lt_min (rootWidthBound_pos m hm) (δNorth_pos m hm)

theorem rootExtraBound_le_root : rootExtraBound m hm ≤ rootWidthBound m hm := min_le_left _ _

theorem rootExtraBound_le_north : rootExtraBound m hm ≤ δNorth m hm := min_le_right _ _

/-- The SAME actual positive physical-zero width is used by every root
and by the full original phase/support comparisons. -/
def rootPhysicalWidth : PhysicalWidth m hm :=
  comparisonWidth m hm (rootExtraBound m hm) (rootExtraBound_pos m hm)

theorem rootPhysicalWidth_pos : 0 < (rootPhysicalWidth m hm : ℝ) :=
  comparisonWidth_pos m hm _ _

theorem rootPhysicalWidth_ne_zero : rootPhysicalWidth m hm ≠ zeroPhysicalWidth m hm :=
  comparisonWidth_ne_zero m hm _ _

theorem rootPhysicalWidth_lt_extra : (rootPhysicalWidth m hm : ℝ) < rootExtraBound m hm :=
  comparisonWidth_lt_bound m hm _ _

theorem rootPhysicalWidth_lt_root : (rootPhysicalWidth m hm : ℝ) < rootWidthBound m hm :=
  (rootPhysicalWidth_lt_extra m hm).trans_le (rootExtraBound_le_root m hm)

theorem rootPhysicalWidth_bound : |(rootPhysicalWidth m hm : ℝ)| < rootWidthBound m hm := by
  rw [abs_of_pos (rootPhysicalWidth_pos m hm)]
  exact rootPhysicalWidth_lt_root m hm

theorem rootPhysicalWidth_lt_north : (rootPhysicalWidth m hm : ℝ) < δNorth m hm :=
  (rootPhysicalWidth_lt_extra m hm).trans_le (rootExtraBound_le_north m hm)

theorem rootPhysicalWidth_north_bound : |(rootPhysicalWidth m hm : ℝ)| < δNorth m hm := by
  rw [abs_of_pos (rootPhysicalWidth_pos m hm)]
  exact rootPhysicalWidth_lt_north m hm

theorem rootPhysicalWidth_phase_bound : |(rootPhysicalWidth m hm : ℝ)| < finiteWidthBound m hm :=
  comparisonWidth_phase_bound m hm _ _

/-- At this SAME actual root width, every middle FIRST phase point has
SECOND-minus-FIRST difference outside the closed north ray against the whole
original width-zero Bowl return. -/
theorem rootPhysicalWidth_north_exclusion (z : Circle) (t u : unitInterval)
    (hta : comparisonCollar m hm ≤ (t : ℝ))
    (htb : (t : ℝ) ≤ 1 - comparisonCollar m hm) :
    ElevenPhaseNorthExclusion.bowlDifference m hm z t u (rootPhysicalWidth m hm : ℝ) ∉
      ElevenPhaseNorthExclusion.closedNorthRay :=
  (δNorth_spec m hm).2 z t u _ hta htb (rootPhysicalWidth_north_bound m hm)

/-- The original physical-zero all-phase/support exclusion also survives
the SAME internal root width selection. -/
theorem rootPhysicalWidth_avoids_inverseBowl (κ τ : unitInterval) (z : Circle) (t : unitInterval)
    (hta : comparisonCollar m hm ≤ (t : ℝ))
    (htb : (t : ℝ) ≤ 1 - comparisonCollar m hm) :
    ElevenPhaseWidth.translatedPhaseBand m hm (κ : ℝ) z t (rootPhysicalWidth m hm : ℝ) ∉
      (fun p => positivePortInverse m hm ((τ : ℝ), p)) '' negativeBowlSet m hm :=
  comparisonWidth_avoids_inverseBowl m hm _ _ κ τ z t hta htb

def secondRootTime (k : Fin m) : unitInterval :=
  secondRoot m hm k (rootPhysicalWidth m hm : ℝ) (rootPhysicalWidth_bound m hm)

theorem secondRootTime_mem_open (k : Fin m) :
    (secondRootTime m hm k : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  secondRoot_mem_open m hm k _ _

/-- The exact finite-width FIRST x clock is the SECOND zero-core clock. -/
theorem secondRootTime_clock (k : Fin m) :
    trimmedClock m hm (secondRootTime m hm k) =
      expandedClock m hm (standardRoot m hm k) (rootPhysicalWidth m hm : ℝ) :=
  trimmedClock_secondRoot m hm k _ _

theorem secondRootTime_unique (k : Fin m) (v : unitInterval)
    (hv : trimmedClock m hm v =
      expandedClock m hm (standardRoot m hm k) (rootPhysicalWidth m hm : ℝ)) :
    v = secondRootTime m hm k :=
  secondRoot_unique m hm k _ (rootPhysicalWidth_bound m hm) v hv

def rootFirstLift (k : Fin m) : ℝ := (standardRoot m hm k : ℝ) / 2

def rootSecondLift (k : Fin m) : ℝ := (secondRootTime m hm k : ℝ) / 2

theorem rootFirstLift_mem_open (k : Fin m) : rootFirstLift m hm k ∈ Ioo (0 : ℝ) (1 / 2) := by
  have ht := standardRootParameter_mem_unit m hm k
  change (standardRoot m hm k : ℝ) ∈ Ioo (0 : ℝ) 1 at ht
  change 0 < (standardRoot m hm k : ℝ) / 2 ∧ (standardRoot m hm k : ℝ) / 2 < 1 / 2
  constructor <;> linarith [ht.1, ht.2]

theorem rootSecondLift_mem_open (k : Fin m) : rootSecondLift m hm k ∈ Ioo (0 : ℝ) (1 / 2) := by
  have ht := secondRootTime_mem_open m hm k
  change 0 < (secondRootTime m hm k : ℝ) / 2 ∧ (secondRootTime m hm k : ℝ) / 2 < 1 / 2
  constructor <;> linarith [ht.1, ht.2]

/-- Original period-one FIRST, SECOND order, with the actual half-band clocks. -/
def rootPoint (k : Fin m) : Torus := orderedPoint (rootFirstLift m hm k) (rootSecondLift m hm k)

theorem rootPoint_fst (k : Fin m) :
    (rootPoint m hm k).1 = (((standardRoot m hm k : ℝ) / 2 : ℝ) : LoopCircle) := rfl

theorem rootPoint_snd (k : Fin m) :
    (rootPoint m hm k).2 = (((secondRootTime m hm k : ℝ) / 2 : ℝ) : LoopCircle) := rfl

theorem rootPoint_injective : Function.Injective (rootPoint m hm) := by
  intro k l h
  have he := congrArg Prod.fst h
  change (rootFirstLift m hm k : LoopCircle) = (rootFirstLift m hm l : LoopCircle) at he
  have hk := rootFirstLift_mem_open m hm k
  have hl := rootFirstLift_mem_open m hm l
  have heR := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ))
    ⟨hk.1.le, by linarith [hk.2]⟩ ⟨hl.1.le, by linarith [hl.2]⟩).mp he
  apply standardRoot_injective m hm
  apply Subtype.ext
  dsimp only [rootFirstLift] at heR
  linarith

/-- Precisely the original translated ordered chart used by B-minus-A calibration. -/
def rootChart (k : Fin m) := orderedPointChart (rootFirstLift m hm k) (rootSecondLift m hm k)

theorem rootPoint_mem_chart_source (k : Fin m) :
    rootPoint m hm k ∈ (rootChart m hm k).source :=
  orderedPoint_mem_chart_source _ _

theorem rootChart_center (k : Fin m) : rootChart m hm k (rootPoint m hm k) = 0 :=
  orderedPointChart_center _ _

/-- An exact formula for the inverse of the ORIGINAL calibrated ordered
chart.  Its plane identification is the original complex-to-north isometry. -/
theorem orderedPointChart_symm_apply (s t : ℝ) (q : NorthEquatorPlaneZ) :
    (orderedPointChart s t).symm q = orderedPoint
      (s + (complexNorthEquatorIsometryZ.symm q).re)
      (t + (complexNorthEquatorIsometryZ.symm q).im) :=
  StandardClosedRootPoints.orderedPointChart_symm_apply s t q

theorem rootChart_zero_mem_target (k : Fin m) : (0 : NorthEquatorPlaneZ) ∈ (rootChart m hm k).target := by
  rw [← rootChart_center m hm k]
  exact (rootChart m hm k).map_source (rootPoint_mem_chart_source m hm k)

/-- The original full band time recovered from the FIRST chart coordinate. -/
def firstBandTime (k : Fin m) (q : NorthEquatorPlaneZ) : ℝ :=
  2 * (rootFirstLift m hm k + (complexNorthEquatorIsometryZ.symm q).re)

/-- The original full core time recovered from the SECOND chart coordinate. -/
def secondBandTime (k : Fin m) (q : NorthEquatorPlaneZ) : ℝ :=
  2 * (rootSecondLift m hm k + (complexNorthEquatorIsometryZ.symm q).im)

theorem firstBandTime_continuous (k : Fin m) : Continuous (firstBandTime m hm k) :=
  (continuous_const.add (Complex.continuous_re.comp complexNorthEquatorIsometryZ.symm.continuous)).const_mul 2

theorem secondBandTime_continuous (k : Fin m) : Continuous (secondBandTime m hm k) :=
  (continuous_const.add (Complex.continuous_im.comp complexNorthEquatorIsometryZ.symm.continuous)).const_mul 2

theorem firstBandTime_zero (k : Fin m) : firstBandTime m hm k 0 = (standardRoot m hm k : ℝ) := by
  simp only [firstBandTime, map_zero, Complex.zero_re, add_zero, rootFirstLift]
  ring

theorem secondBandTime_zero (k : Fin m) : secondBandTime m hm k 0 = (secondRootTime m hm k : ℝ) := by
  simp only [secondBandTime, map_zero, Complex.zero_im, add_zero, rootSecondLift]
  ring

/-- The original FIRST chart coordinate produces the positive full-band
factor two; its axis remains the original north-plane e0. -/
theorem firstBandTime_coordinates (k : Fin m) (v : NorthEquatorPlaneZ) :
    firstBandTime m hm k v = (standardRoot m hm k : ℝ) +
      2 * (v : TargetLinkingGaussMap.E3) 0 := by
  have h : (complexNorthEquatorIsometryZ.symm v).re = (v : TargetLinkingGaussMap.E3) 0 := by
    have he := complexNorthEquatorIsometryZ_coordinates (complexNorthEquatorIsometryZ.symm v) 0
    rw [complexNorthEquatorIsometryZ.apply_symm_apply] at he
    exact he.symm
  unfold firstBandTime rootFirstLift
  rw [h]
  ring

/-- The original SECOND chart coordinate has the same positive factor two
on e1 and uses the newly selected actual physical-zero root width. -/
theorem secondBandTime_coordinates (k : Fin m) (v : NorthEquatorPlaneZ) :
    secondBandTime m hm k v = (secondRootTime m hm k : ℝ) +
      2 * (v : TargetLinkingGaussMap.E3) 1 := by
  have h : (complexNorthEquatorIsometryZ.symm v).im = (v : TargetLinkingGaussMap.E3) 1 := by
    have he := complexNorthEquatorIsometryZ_coordinates (complexNorthEquatorIsometryZ.symm v) 1
    rw [complexNorthEquatorIsometryZ.apply_symm_apply] at he
    exact he.symm
  unfold secondBandTime rootSecondLift
  rw [h]
  ring

/-- A concrete open chart neighborhood in which BOTH original circle
parameters remain on the first-half band/core branch. -/
def rootBandDomain (k : Fin m) : Set NorthEquatorPlaneZ :=
  (rootChart m hm k).target ∩
    ((firstBandTime m hm k) ⁻¹' Ioo (0 : ℝ) 1 ∩ (secondBandTime m hm k) ⁻¹' Ioo (0 : ℝ) 1)

theorem rootBandDomain_isOpen (k : Fin m) : IsOpen (rootBandDomain m hm k) :=
  (rootChart m hm k).open_target.inter
    ((isOpen_Ioo.preimage (firstBandTime_continuous m hm k)).inter
      (isOpen_Ioo.preimage (secondBandTime_continuous m hm k)))

theorem zero_mem_rootBandDomain (k : Fin m) : (0 : NorthEquatorPlaneZ) ∈ rootBandDomain m hm k := by
  refine ⟨rootChart_zero_mem_target m hm k, ?_, ?_⟩
  · change firstBandTime m hm k 0 ∈ Ioo (0 : ℝ) 1
    rw [firstBandTime_zero]
    exact standardRootParameter_mem_unit m hm k
  · change secondBandTime m hm k 0 ∈ Ioo (0 : ℝ) 1
    rw [secondBandTime_zero]
    exact secondRootTime_mem_open m hm k

def rootFirstBandTime (k : Fin m) (q : NorthEquatorPlaneZ) (hq : q ∈ rootBandDomain m hm k) :
    unitInterval := ⟨firstBandTime m hm k q, hq.2.1.1.le, hq.2.1.2.le⟩

def rootSecondBandTime (k : Fin m) (q : NorthEquatorPlaneZ) (hq : q ∈ rootBandDomain m hm k) :
    unitInterval := ⟨secondBandTime m hm k q, hq.2.2.1.le, hq.2.2.2.le⟩

theorem rootChart_symm_half_times (k : Fin m) (q : NorthEquatorPlaneZ)
    (hq : q ∈ rootBandDomain m hm k) :
    (rootChart m hm k).symm q = orderedPoint
      ((rootFirstBandTime m hm k q hq : ℝ) / 2)
      ((rootSecondBandTime m hm k q hq : ℝ) / 2) := by
  have hF : (rootFirstBandTime m hm k q hq : ℝ) / 2 =
      rootFirstLift m hm k + (complexNorthEquatorIsometryZ.symm q).re := by
    change (2 * _) / 2 = _
    ring
  have hS : (rootSecondBandTime m hm k q hq : ℝ) / 2 =
      rootSecondLift m hm k + (complexNorthEquatorIsometryZ.symm q).im := by
    change (2 * _) / 2 = _
    ring
  rw [hF, hS]
  exact orderedPointChart_symm_apply _ _ q

/-- The actual chart inverse lies in the FIRST path branch on this open
neighborhood, with its original exact band time, not only its range. -/
theorem rootChart_symm_first_half_apply {X : Type} [TopologicalSpace X]
    {a b : X} (band bowl : Path a b) (k : Fin m) (q : NorthEquatorPlaneZ)
    (hq : q ∈ rootBandDomain m hm k) :
    closedLoopMap (band.trans bowl.symm) ((rootChart m hm k).symm q).1 =
      band (rootFirstBandTime m hm k q hq) := by
  rw [rootChart_symm_half_times m hm k q hq]
  exact closedLoopMap_trans_half_apply band bowl _

theorem rootChart_symm_second_half_apply {X : Type} [TopologicalSpace X]
    {a b : X} (band bowl : Path a b) (k : Fin m) (q : NorthEquatorPlaneZ)
    (hq : q ∈ rootBandDomain m hm k) :
    closedLoopMap (band.trans bowl.symm) ((rootChart m hm k).symm q).2 =
      band (rootSecondBandTime m hm k q hq) := by
  rw [rootChart_symm_half_times m hm k q hq]
  exact closedLoopMap_trans_half_apply band bowl _

/-- Real full-band offsets, followed by their ORIGINAL positive one-half
closed-loop clocks.  The offsets use the original north-plane identification. -/
def bandOffsetPoint (k : Fin m) (q : NorthEquatorPlaneZ) : Torus :=
  orderedPoint (((standardRoot m hm k : ℝ) + (complexNorthEquatorIsometryZ.symm q).re) / 2)
    (((secondRootTime m hm k : ℝ) + (complexNorthEquatorIsometryZ.symm q).im) / 2)

theorem bandOffsetPoint_eq_chart_symm_half (k : Fin m) (q : NorthEquatorPlaneZ) :
    bandOffsetPoint m hm k q = (rootChart m hm k).symm ((1 / 2 : ℝ) • q) := by
  have hF : (complexNorthEquatorIsometryZ.symm ((1 / 2 : ℝ) • q)).re =
      (1 / 2 : ℝ) * (complexNorthEquatorIsometryZ.symm q).re := by
    rw [map_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hS : (complexNorthEquatorIsometryZ.symm ((1 / 2 : ℝ) • q)).im =
      (1 / 2 : ℝ) * (complexNorthEquatorIsometryZ.symm q).im := by
    rw [map_smul, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  change orderedPoint _ _ = (orderedPointChart _ _).symm _
  rw [orderedPointChart_symm_apply, hF, hS]
  apply congrArg₂ orderedPoint
  · dsimp only [bandOffsetPoint, rootFirstLift]
    ring
  · dsimp only [bandOffsetPoint, rootSecondLift]
    ring

/-- The exact local chart germ is positive scalar multiplication by 1/2,
with the FIRST/SECOND order and original plane identification unchanged. -/
theorem rootChart_bandOffsetPoint_eventually (k : Fin m) :
    (fun q : NorthEquatorPlaneZ => rootChart m hm k (bandOffsetPoint m hm k q)) =ᶠ[𝓝 0]
      (fun q => (1 / 2 : ℝ) • q) := by
  let V : Set NorthEquatorPlaneZ := {q | (1 / 2 : ℝ) • q ∈ (rootChart m hm k).target}
  have hhalf : Continuous (fun q : NorthEquatorPlaneZ => (1 / 2 : ℝ) • q) :=
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ NorthEquatorPlaneZ).continuous
  have hV : IsOpen V := (rootChart m hm k).open_target.preimage hhalf
  have h0 : (0 : NorthEquatorPlaneZ) ∈ V := by
    change (1 / 2 : ℝ) • (0 : NorthEquatorPlaneZ) ∈ (rootChart m hm k).target
    rw [smul_zero]
    exact rootChart_zero_mem_target m hm k
  filter_upwards [hV.mem_nhds h0] with q hq
  rw [bandOffsetPoint_eq_chart_symm_half]
  exact (rootChart m hm k).right_inv hq

theorem rootChart_bandOffsetPoint_hasFDerivAt (k : Fin m) :
    HasFDerivAt (fun q : NorthEquatorPlaneZ => rootChart m hm k (bandOffsetPoint m hm k q))
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ NorthEquatorPlaneZ) 0 := by
  have hL : HasFDerivAt (fun q : NorthEquatorPlaneZ => (1 / 2 : ℝ) • q)
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ NorthEquatorPlaneZ) 0 :=
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ NorthEquatorPlaneZ).hasFDerivAt
  exact hL.congr_of_eventuallyEq (rootChart_bandOffsetPoint_eventually m hm k)

end KnotHolonomy.ProofExecution20261018.Task0302.ElevenClosedRootPoints
