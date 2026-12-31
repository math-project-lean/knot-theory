import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalIntegerSiteFrames
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalIntegerSiteExceptional
import KnotHolonomy.Dots.Development.ImmersedCobordism.ClutchingGaugeClassification

/-! # Actual bundle isomorphism invariance of the integer tuple

All thirteen complete gates below passed before these proofs were developed.
An isomorphism is a continuous map of the actual total spaces with continuous
inverse and complex-linear fiber equivalences over the identity on the actual
base. No charge equality or disk extension is included in its definition.
The cap maps use the actual exceptional inclusion, and cap coefficients use
the actual generated unit frames and target trivializations. -/
noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ComplexConjugate ContDiff Manifold
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ChernSimonsFunctional
variable {K : Representative}

structure GlobalIntegerSiteBundleIso (d : ImmersedDisk K)
    (n m : ActualDoublePoint d → ℤ) where
  fiberEquiv : ∀ q : GlobalBlowup d, GlobalIntegerSiteFiber d n q ≃L[ℂ] GlobalIntegerSiteFiber d m q
  continuous_total : Continuous
    (fun p : GlobalIntegerSiteTotal d n => (⟨p.proj, fiberEquiv p.proj p.2⟩ : GlobalIntegerSiteTotal d m))
  continuous_total_inverse : Continuous
    (fun p : GlobalIntegerSiteTotal d m => (⟨p.proj, (fiberEquiv p.proj).symm p.2⟩ : GlobalIntegerSiteTotal d n))

def globalIntegerSiteExceptionalCap (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (z : ClutchingClosedDisk) : GlobalBlowup d :=
  match b with
  | false => globalExceptionalMap d y (northSphere (z : ℂ))
  | true => globalExceptionalMap d y (southSphere (star (z : ℂ)))

def globalIntegerSiteIsoCapCoefficient (d : ImmersedDisk K) (n m : ActualDoublePoint d → ℤ)
    (e : GlobalIntegerSiteBundleIso d n m) (y : ActualDoublePoint d) (b : Bool)
    (z : ClutchingClosedDisk) : ℂ :=
  ((globalIntegerSiteTrivialization d m (globalIntegerSiteExceptionalChart d y b))
    ⟨globalIntegerSiteExceptionalCap d y b z,
      e.fiberEquiv (globalIntegerSiteExceptionalCap d y b z)
        (globalIntegerSiteUnitFrame d n (globalIntegerSiteExceptionalChart d y b)
          (globalIntegerSiteExceptionalCap d y b z))⟩).2

#check (∀ (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ)
  (i j : GlobalIntegerSiteChartIndex d) (q : GlobalBlowup d)
  (hi : q ∈ globalIntegerSiteBaseSet d i) (hj : q ∈ globalIntegerSiteBaseSet d j)
  (v : GlobalIntegerSiteFiber d n q),
  ((globalIntegerSiteTrivialization d n j) ⟨q, v⟩).2 =
    globalIntegerSiteTransitionCoefficient d n i j q *
      ((globalIntegerSiteTrivialization d n i) ⟨q, v⟩).2)

#check (∀ (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ) (y : ActualDoublePoint d)
  (z : Circle) (v : ℂ),
  (globalIntegerSiteTrivialization d n (globalIntegerSiteExceptionalChart d y false)).coordChangeL ℂ
    (globalIntegerSiteTrivialization d n (globalIntegerSiteExceptionalChart d y true))
    (globalIntegerSiteExceptionalEquator d y z) v = (globalIntegerSiteEquatorCoordinateMap d n y z : ℂ) * v)

#check (∀ (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ) (y : ActualDoublePoint d) (z : Circle),
  globalIntegerSiteUnitFrame d n (globalIntegerSiteExceptionalChart d y true)
    (globalIntegerSiteExceptionalEquator d y z) =
      (globalIntegerSiteEquatorFrameMap d n y z : ℂ) •
        globalIntegerSiteUnitFrame d n (globalIntegerSiteExceptionalChart d y false)
          (globalIntegerSiteExceptionalEquator d y z))

#check (∀ (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
  Continuous (globalIntegerSiteExceptionalCap d y b))

#check (∀ (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) (z : ClutchingClosedDisk),
  globalIntegerSiteExceptionalCap d y b z ∈ globalIntegerSiteBaseSet d
    (globalIntegerSiteExceptionalChart d y b))

#check (∀ (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) (z : Circle),
  globalIntegerSiteExceptionalCap d y b (clutchingDiskBoundary z) = globalIntegerSiteExceptionalEquator d y z)

#check (∀ (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ) (y : ActualDoublePoint d) (b : Bool),
  Continuous (fun z : ClutchingClosedDisk =>
    (⟨globalIntegerSiteExceptionalCap d y b z,
      globalIntegerSiteUnitFrame d n (globalIntegerSiteExceptionalChart d y b)
        (globalIntegerSiteExceptionalCap d y b z)⟩ : GlobalIntegerSiteTotal d n)))

#check (∀ (d : ImmersedDisk K) (n m : ActualDoublePoint d → ℤ)
  (e : GlobalIntegerSiteBundleIso d n m) (y : ActualDoublePoint d) (b : Bool),
  Continuous (globalIntegerSiteIsoCapCoefficient d n m e y b))

#check (∀ (d : ImmersedDisk K) (n m : ActualDoublePoint d → ℤ)
  (e : GlobalIntegerSiteBundleIso d n m) (y : ActualDoublePoint d) (b : Bool) (z : ClutchingClosedDisk),
  globalIntegerSiteIsoCapCoefficient d n m e y b z ≠ 0)

#check (∀ (d : ImmersedDisk K) (n m : ActualDoublePoint d → ℤ)
  (e : GlobalIntegerSiteBundleIso d n m) (y : ActualDoublePoint d) (z : Circle),
  globalIntegerSiteIsoCapCoefficient d n m e y true (clutchingDiskBoundary z) *
    (globalIntegerSiteEquatorCoordinateMap d n y z : ℂ) =
  (globalIntegerSiteEquatorCoordinateMap d m y z : ℂ) *
    globalIntegerSiteIsoCapCoefficient d n m e y false (clutchingDiskBoundary z))

#check (∀ (d : ImmersedDisk K) (n m : ActualDoublePoint d → ℤ)
  (e : GlobalIntegerSiteBundleIso d n m) (y : ActualDoublePoint d),
  CircleClutchingDiskGaugeEquivalent (globalIntegerSiteEquatorCoordinateMap d n y)
    (globalIntegerSiteEquatorCoordinateMap d m y))

#check (∀ (d : ImmersedDisk K) (n m : ActualDoublePoint d → ℤ)
  (e : GlobalIntegerSiteBundleIso d n m), n = m)

#check (∀ (d : ImmersedDisk K) (n m : ActualDoublePoint d → ℤ),
  Nonempty (GlobalIntegerSiteBundleIso d n m) ↔ n = m)

/-- Actual section coordinates transform by the already proved generated cocycle. -/
theorem globalIntegerSiteSectionCoordinate_change (d : ImmersedDisk K)
    (n : ActualDoublePoint d → ℤ) (i j : GlobalIntegerSiteChartIndex d) (q : GlobalBlowup d)
    (hi : q ∈ globalIntegerSiteBaseSet d i) (hj : q ∈ globalIntegerSiteBaseSet d j)
    (v : GlobalIntegerSiteFiber d n q) :
    ((globalIntegerSiteTrivialization d n j) ⟨q, v⟩).2 =
      globalIntegerSiteTransitionCoefficient d n i j q *
        ((globalIntegerSiteTrivialization d n i) ⟨q, v⟩).2 := by
  let w : ℂ := v
  change globalIntegerSiteTransitionCoefficient d n ((globalIntegerSiteCore d n).indexAt q) j q * w =
    globalIntegerSiteTransitionCoefficient d n i j q *
      (globalIntegerSiteTransitionCoefficient d n ((globalIntegerSiteCore d n).indexAt q) i q * w)
  rw [← mul_assoc, globalIntegerSiteTransitionCoefficient_comp d n
    ((globalIntegerSiteCore d n).indexAt q) i j q ((globalIntegerSiteCore d n).mem_baseSet_at q) hi hj]

/-- The computed equatorial coordinate map is the actual generated bundle map. -/
theorem globalIntegerSiteEquatorCoordinateMap_actual_coordChange (d : ImmersedDisk K)
    (n : ActualDoublePoint d → ℤ) (y : ActualDoublePoint d) (z : Circle) (v : ℂ) :
    (globalIntegerSiteTrivialization d n (globalIntegerSiteExceptionalChart d y false)).coordChangeL ℂ
      (globalIntegerSiteTrivialization d n (globalIntegerSiteExceptionalChart d y true))
      (globalIntegerSiteExceptionalEquator d y z) v =
        (globalIntegerSiteEquatorCoordinateMap d n y z : ℂ) * v := by
  rw [globalIntegerSiteTrivialization_coordChange d n _ _ _
    (globalIntegerSiteExceptionalEquator_mem_chart d y false z)
    (globalIntegerSiteExceptionalEquator_mem_chart d y true z),
    globalIntegerSiteEquatorCoordinateMap_actual_coefficient]

/-- The computed inverse phase expresses the actual southern unit frame in the northern frame. -/
theorem globalIntegerSiteEquatorFrameMap_actual_frames (d : ImmersedDisk K)
    (n : ActualDoublePoint d → ℤ) (y : ActualDoublePoint d) (z : Circle) :
    globalIntegerSiteUnitFrame d n (globalIntegerSiteExceptionalChart d y true)
      (globalIntegerSiteExceptionalEquator d y z) =
        (globalIntegerSiteEquatorFrameMap d n y z : ℂ) •
          globalIntegerSiteUnitFrame d n (globalIntegerSiteExceptionalChart d y false)
            (globalIntegerSiteExceptionalEquator d y z) := by
  rw [globalIntegerSiteUnitFrame_change d n _ _ _
    (globalIntegerSiteExceptionalEquator_mem_chart d y false z)
    (globalIntegerSiteExceptionalEquator_mem_chart d y true z),
    globalIntegerSiteEquatorFrameMap_actual_coefficient]

/-- Both literal exceptional caps are continuous maps of the real closed disk. -/
theorem globalIntegerSiteExceptionalCap_continuous (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) : Continuous (globalIntegerSiteExceptionalCap d y b) := by
  cases b
  · exact (globalExceptionalMap_continuous d y).comp (northSphere_continuous.comp continuous_subtype_val)
  · exact (globalExceptionalMap_continuous d y).comp
      (southSphere_continuous.comp continuous_subtype_val.star)

/-- The same product chart is valid on each entire actual cap, including its center. -/
theorem globalIntegerSiteExceptionalCap_mem_chart (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) (z : ClutchingClosedDisk) :
    globalIntegerSiteExceptionalCap d y b z ∈ globalIntegerSiteBaseSet d
      (globalIntegerSiteExceptionalChart d y b) := by
  classical
  have hsite : globalIntegerSiteExceptionalCap d y b z ∈ globalSiteLineBaseSet d y (some b) := by
    cases b
    · refine ⟨globalExceptionalLocal d y (northSphere (z : ℂ)), ?_, rfl⟩
      have hx : exceptionalPoint (northSphere (z : ℂ)) ∈ northBlowupChart.source := by
        change blowupHeight (northSphere (z : ℂ)) ≠ -1
        exact northSphere_height_ne_neg_one (z : ℂ)
      simpa [globalCompactFormRestrictedChart, compactFormLocalChart, globalExceptionalLocal] using hx
    · refine ⟨globalExceptionalLocal d y (southSphere (star (z : ℂ))), ?_, rfl⟩
      have hx : exceptionalPoint (southSphere (star (z : ℂ))) ∈ southBlowupChart.source := by
        change blowupHeight (southSphere (star (z : ℂ))) ≠ 1
        exact southSphere_height_ne_one (star (z : ℂ))
      simpa [globalCompactFormRestrictedChart, compactFormLocalChart, globalExceptionalLocal] using hx
  have hlocal : globalIntegerSiteExceptionalCap d y b z ∈ globalLocalSiteImage d y := by
    cases b <;> exact globalExceptionalMap_mem_site d y _
  intro a
  by_cases ha : a = y
  · subst a
    simpa [globalIntegerSiteExceptionalChart] using hsite
  · simp only [globalIntegerSiteExceptionalChart, ite_eq_right ha]
    change globalIntegerSiteExceptionalCap d y b z ∉ globalFormSiteRegion d a
    intro hq
    exact Set.disjoint_left.mp (globalLocalSiteImages_disjoint d a y ha)
      (globalFormSiteRegion_subset_image d a hq) hlocal

/-- The cap parameterizations have the same literal equatorial boundary values. -/
theorem globalIntegerSiteExceptionalCap_boundary (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) (z : Circle) :
    globalIntegerSiteExceptionalCap d y b (clutchingDiskBoundary z) =
      globalIntegerSiteExceptionalEquator d y z := by
  cases b
  · rfl
  · change globalExceptionalMap d y (southSphere (star (z : ℂ))) =
      globalExceptionalMap d y (northSphere (z : ℂ))
    apply congrArg (globalExceptionalMap d y)
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj z, Circle.coe_inv]
    exact tautological_unit_frame_same_base (z : ℂ) (Circle.coe_ne_zero z)

/-- The actual generated unit frame along either closed cap is a continuous total section. -/
theorem globalIntegerSiteExceptionalCap_section_continuous (d : ImmersedDisk K)
    (n : ActualDoublePoint d → ℤ) (y : ActualDoublePoint d) (b : Bool) :
    Continuous (fun z : ClutchingClosedDisk =>
      (⟨globalIntegerSiteExceptionalCap d y b z,
        globalIntegerSiteUnitFrame d n (globalIntegerSiteExceptionalChart d y b)
          (globalIntegerSiteExceptionalCap d y b z)⟩ : GlobalIntegerSiteTotal d n)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (globalIntegerSiteUnitFrame_smoothAt d n (globalIntegerSiteExceptionalChart d y b)
    (globalIntegerSiteExceptionalCap d y b z)
    (globalIntegerSiteExceptionalCap_mem_chart d y b z)).continuousAt.comp
      (globalIntegerSiteExceptionalCap_continuous d y b).continuousAt

/-- The isomorphism gives continuous actual complex coefficients on both entire caps. -/
theorem globalIntegerSiteIsoCapCoefficient_continuous (d : ImmersedDisk K)
    (n m : ActualDoublePoint d → ℤ) (e : GlobalIntegerSiteBundleIso d n m)
    (y : ActualDoublePoint d) (b : Bool) :
    Continuous (globalIntegerSiteIsoCapCoefficient d n m e y b) :=
  ((globalIntegerSiteTrivialization d m (globalIntegerSiteExceptionalChart d y b)).continuousOn.comp_continuous
    (e.continuous_total.comp (globalIntegerSiteExceptionalCap_section_continuous d n y b))
    (fun z => globalIntegerSiteExceptionalCap_mem_chart d y b z)).snd

/-- An actual fiber isomorphism takes a unit vector to a nonzero vector in every valid target chart. -/
theorem globalIntegerSiteIsoCapCoefficient_ne_zero (d : ImmersedDisk K)
    (n m : ActualDoublePoint d → ℤ) (e : GlobalIntegerSiteBundleIso d n m)
    (y : ActualDoublePoint d) (b : Bool) (z : ClutchingClosedDisk) :
    globalIntegerSiteIsoCapCoefficient d n m e y b z ≠ 0 := by
  let q := globalIntegerSiteExceptionalCap d y b z
  let i := globalIntegerSiteExceptionalChart d y b
  let v := e.fiberEquiv q (globalIntegerSiteUnitFrame d n i q)
  have hi : q ∈ globalIntegerSiteBaseSet d i := globalIntegerSiteExceptionalCap_mem_chart d y b z
  have hv : v ≠ 0 := by
    intro hz
    have hu : globalIntegerSiteUnitFrame d n i q = 0 :=
      (e.fiberEquiv q).injective (hz.trans (map_zero (e.fiberEquiv q)).symm)
    have hn := globalIntegerSiteUnitFrame_norm d n i q hi
    rw [hu, norm_zero] at hn
    exact zero_ne_one hn
  intro hz
  have hcoord : (globalIntegerSiteTrivialization d m i).continuousLinearMapAt ℂ q v = 0 := by
    rw [(globalIntegerSiteTrivialization d m i).continuousLinearMapAt_apply_of_mem (R := ℂ) hi]
    exact hz
  have hback := (globalIntegerSiteTrivialization d m i).symmL_continuousLinearMapAt (R := ℂ) hi v
  rw [hcoord, map_zero] at hback
  exact hv hback.symm

/-- Fiber linearity and the actual north/south frame changes force this cap coefficient identity. -/
theorem globalIntegerSiteIsoCapCoefficient_boundary_relation (d : ImmersedDisk K)
    (n m : ActualDoublePoint d → ℤ) (e : GlobalIntegerSiteBundleIso d n m)
    (y : ActualDoublePoint d) (z : Circle) :
    globalIntegerSiteIsoCapCoefficient d n m e y true (clutchingDiskBoundary z) *
      (globalIntegerSiteEquatorCoordinateMap d n y z : ℂ) =
    (globalIntegerSiteEquatorCoordinateMap d m y z : ℂ) *
      globalIntegerSiteIsoCapCoefficient d n m e y false (clutchingDiskBoundary z) := by
  let q := globalIntegerSiteExceptionalEquator d y z
  let iN := globalIntegerSiteExceptionalChart d y false
  let iS := globalIntegerSiteExceptionalChart d y true
  have hN : q ∈ globalIntegerSiteBaseSet d iN := globalIntegerSiteExceptionalEquator_mem_chart d y false z
  have hS : q ∈ globalIntegerSiteBaseSet d iS := globalIntegerSiteExceptionalEquator_mem_chart d y true z
  have hframe := globalIntegerSiteUnitFrame_change d n iS iN q hS hN
  have he := congrArg (fun v : GlobalIntegerSiteFiber d n q =>
      (globalIntegerSiteTrivialization d m iS).continuousLinearMapAt ℂ q (e.fiberEquiv q v)) hframe
  simp only [map_smul] at he
  rw [(globalIntegerSiteTrivialization d m iS).continuousLinearMapAt_apply_of_mem (R := ℂ) hS,
    (globalIntegerSiteTrivialization d m iS).continuousLinearMapAt_apply_of_mem (R := ℂ) hS] at he
  have hc := globalIntegerSiteSectionCoordinate_change d m iN iS q hN hS
    (e.fiberEquiv q (globalIntegerSiteUnitFrame d n iN q))
  rw [he] at hc
  change globalIntegerSiteTransitionCoefficient d n iN iS q *
      ((globalIntegerSiteTrivialization d m iS) ⟨q, e.fiberEquiv q (globalIntegerSiteUnitFrame d n iS q)⟩).2 =
    globalIntegerSiteTransitionCoefficient d m iN iS q *
      ((globalIntegerSiteTrivialization d m iN) ⟨q, e.fiberEquiv q (globalIntegerSiteUnitFrame d n iN q)⟩).2 at hc
  dsimp only [iN, iS, q] at hc
  rw [globalIntegerSiteEquatorCoordinateMap_actual_coefficient,
    globalIntegerSiteEquatorCoordinateMap_actual_coefficient] at hc
  unfold globalIntegerSiteIsoCapCoefficient
  rw [globalIntegerSiteExceptionalCap_boundary, globalIntegerSiteExceptionalCap_boundary]
  exact (mul_comm _ _).trans hc

/-- Normalizing the actual nonzero cap coefficients constructs genuine disk gauges. -/
theorem globalIntegerSiteBundleIso_clutching_equivalent (d : ImmersedDisk K)
    (n m : ActualDoublePoint d → ℤ) (e : GlobalIntegerSiteBundleIso d n m)
    (y : ActualDoublePoint d) :
    CircleClutchingDiskGaugeEquivalent (globalIntegerSiteEquatorCoordinateMap d n y)
      (globalIntegerSiteEquatorCoordinateMap d m y) := by
  let A : Bool → C(ClutchingClosedDisk, ℂ) := fun b =>
    ⟨globalIntegerSiteIsoCapCoefficient d n m e y b,
      globalIntegerSiteIsoCapCoefficient_continuous d n m e y b⟩
  have hA : ∀ b z, A b z ≠ 0 := fun b z => globalIntegerSiteIsoCapCoefficient_ne_zero d n m e y b z
  let g : Bool → C(ClutchingClosedDisk, Circle) := fun b => normalNonzeroPhaseMap (A b) (hA b)
  refine ⟨g false, g true, ?_⟩
  apply ContinuousMap.ext
  intro z
  have hc : A true (clutchingDiskBoundary z) * (globalIntegerSiteEquatorCoordinateMap d n y z : ℂ) =
      (globalIntegerSiteEquatorCoordinateMap d m y z : ℂ) * A false (clutchingDiskBoundary z) :=
    globalIntegerSiteIsoCapCoefficient_boundary_relation d n m e y z
  have hp : normalNonzeroComplexPhase
      (A true (clutchingDiskBoundary z) * (globalIntegerSiteEquatorCoordinateMap d n y z : ℂ))
      (mul_ne_zero (hA true _) (Circle.coe_ne_zero _)) =
    normalNonzeroComplexPhase
      ((globalIntegerSiteEquatorCoordinateMap d m y z : ℂ) * A false (clutchingDiskBoundary z))
      (mul_ne_zero (Circle.coe_ne_zero _) (hA false _)) := by
    apply Circle.ext
    simp only [normalNonzeroComplexPhase_coe]
    rw [hc]
  rw [normalNonzeroComplexPhase_mul (A true (clutchingDiskBoundary z))
      (globalIntegerSiteEquatorCoordinateMap d n y z : ℂ) (hA true _) (Circle.coe_ne_zero _),
    normalNonzeroComplexPhase_mul (globalIntegerSiteEquatorCoordinateMap d m y z : ℂ)
      (A false (clutchingDiskBoundary z)) (Circle.coe_ne_zero _) (hA false _),
    normalNonzeroComplexPhase_circle, normalNonzeroComplexPhase_circle] at hp
  change g true (clutchingDiskBoundary z) * globalIntegerSiteEquatorCoordinateMap d n y z =
    globalIntegerSiteEquatorCoordinateMap d m y z * g false (clutchingDiskBoundary z) at hp
  change globalIntegerSiteEquatorCoordinateMap d m y z =
    (g true (clutchingDiskBoundary z) * globalIntegerSiteEquatorCoordinateMap d n y z) *
      (g false (clutchingDiskBoundary z))⁻¹
  calc
    globalIntegerSiteEquatorCoordinateMap d m y z =
        (globalIntegerSiteEquatorCoordinateMap d m y z * g false (clutchingDiskBoundary z)) *
          (g false (clutchingDiskBoundary z))⁻¹ := by simp only [mul_assoc, mul_inv_cancel, mul_one]
    _ = _ := congrArg (fun a : Circle => a * (g false (clutchingDiskBoundary z))⁻¹) hp.symm

/-- Actual global complex bundle isomorphism forces equality of every exceptional integer. -/
theorem globalIntegerSiteBundleIso_indices (d : ImmersedDisk K)
    (n m : ActualDoublePoint d → ℤ) (e : GlobalIntegerSiteBundleIso d n m) : n = m := by
  funext y
  have h := (circleClutchingDiskGaugeEquivalent_iff _ _).mp
    (globalIntegerSiteBundleIso_clutching_equivalent d n m e y)
  rw [globalIntegerSiteEquatorCoordinateMap_degree, globalIntegerSiteEquatorCoordinateMap_degree] at h
  exact h

/-- Equality of integer tuples is exactly isomorphism within this genuine geometric bundle family. -/
theorem globalIntegerSiteBundleIso_nonempty_iff (d : ImmersedDisk K)
    (n m : ActualDoublePoint d → ℤ) : Nonempty (GlobalIntegerSiteBundleIso d n m) ↔ n = m := by
  constructor
  · rintro ⟨e⟩
    exact globalIntegerSiteBundleIso_indices d n m e
  · rintro rfl
    refine ⟨{ fiberEquiv := fun q => ContinuousLinearEquiv.refl ℂ (GlobalIntegerSiteFiber d n q)
              continuous_total := ?_
              continuous_total_inverse := ?_ }⟩
    · exact continuous_id
    · exact continuous_id

end KnotHolonomy.Dots.Development.ImmersedCobordism
