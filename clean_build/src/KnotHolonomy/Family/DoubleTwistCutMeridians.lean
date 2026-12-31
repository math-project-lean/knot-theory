import KnotHolonomy.Family.DoubleTwistCutOrientation
import KnotHolonomy.Family.DoubleTwistComplementInfinity
import KnotHolonomy.Family.KnotExteriorPeripheralLoops
import KnotHolonomy.Topology.FourPuncturedPlaneFree
import KnotHolonomy.Topology.ComplexLinearLocalWinding

/-! Actual radius shrinking of the frozen planar generators and actual inverse
normal coordinates near the positive sphere-knot cut points. The full based
peripheral identification is developed only after the local winding proof. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped unitInterval Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Family.DoubleTwistCutMeridians
open KnotHolonomy.Unknotting KnotHolonomy.Geometry KnotHolonomy.Topology
open DoubleTwistCurve DoubleTwistComplementCover DoubleTwistOverlapRetraction DoubleTwistCutOrientation
open FourPuncturedPlane CircleFundamentalGroup

abbrev positiveRepresentative := OrientedDoubleTwistEmbedding.actualRepresentative

def planeSpatialMap (m : ℕ) : C(PuncturedPlane, SpatialComplement m) :=
  ⟨fun p => (planeInclusion m p).1, continuous_subtype_val.comp (planeInclusion m).continuous⟩

@[simp] theorem planeSpatialMap_base (m : ℕ) : planeSpatialMap m planeBasePoint = coverBasePoint m := by
  change (planeInclusion m planeBasePoint).1 = _
  rw [planeInclusion_basePoint]
  rfl

def positivePlaneMap (m : ℕ) : C(PuncturedPlane, KnotComplement.Complement (positiveRepresentative m)) :=
  (DoubleTwistComplementInfinity.positiveChartComplementMap m).comp (planeSpatialMap m)

@[simp] theorem positivePlaneMap_base (m : ℕ) :
    positivePlaneMap m planeBasePoint = DoubleTwistComplementInfinity.positiveChartComplementMap m (coverBasePoint m) := by
  change DoubleTwistComplementInfinity.positiveChartComplementMap m (planeSpatialMap m planeBasePoint) = _
  rw [planeSpatialMap_base]

/-- The original fixed generator, mapped by actual existing cut/chart inclusions. -/
def positivePlanarMeridianClass (m : ℕ) (j : Fin 4) : FundamentalGroup
    (KnotComplement.Complement (positiveRepresentative m))
      (DoubleTwistComplementInfinity.positiveChartComplementMap m (coverBasePoint m)) :=
  FundamentalGroup.mapOfEq (positivePlaneMap m) (positivePlaneMap_base m) (meridianClass j)

def positivePlanarMeridianLoop (m : ℕ) (j : Fin 4) : Path
    (DoubleTwistComplementInfinity.positiveChartComplementMap m (coverBasePoint m))
    (DoubleTwistComplementInfinity.positiveChartComplementMap m (coverBasePoint m)) :=
  ((meridianLoop j).map (positivePlaneMap m).continuous).cast
    (positivePlaneMap_base m).symm (positivePlaneMap_base m).symm

theorem positivePlanarMeridianClass_fromPath (m : ℕ) (j : Fin 4) :
    positivePlanarMeridianClass m j = FundamentalGroup.fromPath ⟦positivePlanarMeridianLoop m j⟧ := by
  unfold positivePlanarMeridianClass
  rw [FundamentalGroup.mapOfEq_apply]
  change ((Path.Homotopic.Quotient.mk (meridianLoop j)).map (positivePlaneMap m)).cast
    (positivePlaneMap_base m).symm (positivePlaneMap_base m).symm =
      Path.Homotopic.Quotient.mk (positivePlanarMeridianLoop m j)
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  rfl

/-- Variable smaller circles retain the frozen phase and CCW parameter convention. -/
def circleAtRadius (j : Fin 4) (r : ℝ) (hr : 0 < r) (hmax : r ≤ meridianRadius) (z : Circle) : PuncturedPlane :=
  ⟨![cutY j + r * (z : ℂ).re, r * (z : ℂ).im], by
    rintro ⟨k, hk⟩
    have hx := congrFun hk 0
    have hy := congrFun hk 1
    simp only [puncture, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
    have hx' : r * (z : ℂ).re = cutY k - cutY j := by linarith
    have hy' : r * (z : ℂ).im = 0 := hy.symm
    have hu := Circle.normSq_coe z
    simp only [Complex.normSq_apply] at hu
    have hsq : (r * (z : ℂ).re)^2 + (r * (z : ℂ).im)^2 = r^2 := by
      calc
        _ = r^2 * ((z : ℂ).re^2 + (z : ℂ).im^2) := by ring
        _ = r^2 := by
          have hu' : (z : ℂ).re^2 + (z : ℂ).im^2 = 1 := by nlinarith [hu]
          exact (congrArg (fun a : ℝ => r^2 * a) hu').trans (mul_one _)
    rw [hx', hy'] at hsq
    fin_cases j <;> fin_cases k <;> norm_num [cutY, meridianRadius] at hsq hmax <;> nlinarith⟩

theorem circleAtRadius_continuous (j : Fin 4) (r : ℝ) (hr : 0 < r) (hmax : r ≤ meridianRadius) :
    Continuous (circleAtRadius j r hr hmax) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  fin_cases a <;> simp <;> fun_prop

def circleAtRadiusMap (j : Fin 4) (r : ℝ) (hr : 0 < r) (hmax : r ≤ meridianRadius) : C(Circle, PuncturedPlane) :=
  ⟨circleAtRadius j r hr hmax, circleAtRadius_continuous j r hr hmax⟩

/-- At radius quarter the literal original frozen circle is recovered exactly. -/
theorem circleAtRadius_original (j : Fin 4) (z : Circle) :
    circleAtRadius j meridianRadius (by norm_num [meridianRadius]) le_rfl z = circleAround j z := by
  apply Subtype.ext
  rfl

def shrinkRadius (r : ℝ) (t : I) : ℝ := (1 - (t : ℝ)) * meridianRadius + (t : ℝ) * r

theorem shrinkRadius_pos (r : ℝ) (hr : 0 < r) (t : I) : 0 < shrinkRadius r t := by
  have hq : 0 < meridianRadius := by norm_num [meridianRadius]
  have ht0 := t.2.1
  have ht1 := t.2.2
  by_cases ht : (t : ℝ) = 0
  · simp [shrinkRadius, ht, hq]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
    have ha : 0 ≤ (1 - (t : ℝ)) * meridianRadius := mul_nonneg (by linarith) hq.le
    have hb : 0 < (t : ℝ) * r := mul_pos htpos hr
    dsimp [shrinkRadius]
    linarith

theorem shrinkRadius_le (r : ℝ) (hmax : r ≤ meridianRadius) (t : I) :
    shrinkRadius r t ≤ meridianRadius := by
  have hh := mul_le_mul_of_nonneg_left hmax t.2.1
  dsimp [shrinkRadius]
  nlinarith

/-- Actual original quarter circle shrinks through zero-avoiding planar circles. -/
def circleShrinkingHomotopy (j : Fin 4) (r : ℝ) (hr : 0 < r) (hmax : r ≤ meridianRadius) :
    (circleAroundMap j).Homotopy (circleAtRadiusMap j r hr hmax) where
  toFun q := circleAtRadius j (shrinkRadius r q.1) (shrinkRadius_pos r hr q.1) (shrinkRadius_le r hmax q.1) q.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    fin_cases a <;> simp [shrinkRadius] <;> fun_prop
  map_zero_left z := by apply Subtype.ext; simp [circleAtRadius, shrinkRadius, circleAroundMap, circleAround]
  map_one_left z := by apply Subtype.ext; simp [circleAtRadius, shrinkRadius, circleAtRadiusMap]

/-- Explicit radial basepoint trace, from frozen quarter-circle phase 1 to radius r. -/
def radialAccess (j : Fin 4) (r : ℝ) (hr : 0 < r) (hmax : r ≤ meridianRadius) :
    Path (meridianPoint j) (circleAtRadius j r hr hmax 1) :=
  (circleShrinkingHomotopy j r hr hmax).evalAt 1

@[simp] theorem radialAccess_val (j : Fin 4) (r : ℝ) (hr : 0 < r) (hmax : r ≤ meridianRadius) (t : I) :
    (radialAccess j r hr hmax t : Plane) = ![cutY j + shrinkRadius r t, 0] := by
  change (circleAtRadius j (shrinkRadius r t) (shrinkRadius_pos r hr t) (shrinkRadius_le r hmax t) (1 : Circle) : Plane) = _
  simp only [circleAtRadius, Circle.coe_one, Complex.one_re, Complex.one_im, mul_one, mul_zero]

/-- The access path is frozen original access followed by this actual radial trace. -/
def smallCircleAccess (j : Fin 4) (r : ℝ) (hr : 0 < r) (hmax : r ≤ meridianRadius) :
    Path planeBasePoint (circleAtRadius j r hr hmax 1) :=
  (baseWhisker j).trans (radialAccess j r hr hmax)

/-- Actual positive-chart disk with complex displacement coordinates (+y,+z). -/
def cutDiskComplex (m : ℕ) (j : Fin 4) (z : ℂ) : SphereChart.S3 := cutDisk m j ![z.re, z.im]

theorem cutDiskComplex_continuous (m : ℕ) (j : Fin 4) : Continuous (cutDiskComplex m j) :=
  OrientedSphereChart.chartMap_contMDiff.continuous.comp (by
    change Continuous (fun z : ℂ => cutDiskCoordinates m j ![z.re, z.im])
    unfold cutDiskCoordinates
    fun_prop)

@[simp] theorem cutDiskComplex_zero (m : ℕ) (j : Fin 4) :
    cutDiskComplex m j 0 = positiveRepresentative m (cutSource m j) := by
  change cutDisk m j ![(0 : ℝ), 0] = _
  have hz : ![(0 : ℝ), 0] = (0 : DiskCoordinates) := by ext i; fin_cases i <;> rfl
  rw [hz]
  exact cutDisk_zero m j

/-- A proved actual disk neighborhood is in the actual open tube image. -/
theorem exists_tube_disk_radius (m : ℕ) (j : Fin 4) : ∃ δ > 0,
    ∀ z : ℂ, ‖z‖ < δ → cutDiskComplex m j z ∈
      (KnotTubularNeighborhood.tubeImageOpen (positiveRepresentative m) : Set SphereChart.S3) := by
  have hopen : IsOpen ((cutDiskComplex m j) ⁻¹'
      (KnotTubularNeighborhood.tubeImageOpen (positiveRepresentative m) : Set SphereChart.S3)) :=
    (KnotTubularNeighborhood.tubeImageOpen _).isOpen.preimage (cutDiskComplex_continuous m j)
  have hzero : (0 : ℂ) ∈ (cutDiskComplex m j) ⁻¹'
      (KnotTubularNeighborhood.tubeImageOpen (positiveRepresentative m) : Set SphereChart.S3) := by
    rw [mem_preimage, cutDiskComplex_zero]
    exact KnotTubularNeighborhood.knotImage_subset_tubeImage _ ⟨cutSource m j, rfl⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hzero)
  exact ⟨δ, hδ, fun z hz => hb (by simpa using hz)⟩

def tubeDiskRadius (m : ℕ) (j : Fin 4) : ℝ := (exists_tube_disk_radius m j).choose

theorem tubeDiskRadius_pos (m : ℕ) (j : Fin 4) : 0 < tubeDiskRadius m j :=
  (exists_tube_disk_radius m j).choose_spec.1

theorem cutDiskComplex_mem_tube (m : ℕ) (j : Fin 4) (z : ℂ) (hz : ‖z‖ < tubeDiskRadius m j) :
    cutDiskComplex m j z ∈ (KnotTubularNeighborhood.tubeImageOpen (positiveRepresentative m) : Set SphereChart.S3) :=
  (exists_tube_disk_radius m j).choose_spec.2 z hz

/-- Actual normal component of the existing smooth global tube inverse. -/
def inverseNormalCoordinates (m : ℕ) (j : Fin 4) (z : ℂ) : KnotNormalTwoFrame.E2 :=
  ((KnotTubularNeighborhood.tubularHomeomorph (positiveRepresentative m)).symm (cutDiskComplex m j z)).2

@[simp] theorem inverseNormalCoordinates_zero (m : ℕ) (j : Fin 4) : inverseNormalCoordinates m j 0 = 0 := by
  let K := positiveRepresentative m
  have hs : (cutSource m j, (0 : KnotNormalTwoFrame.E2)) ∈ (KnotTubularNeighborhood.tubeDomainOpen K : Set KnotTubeMap.Source) := by
    change ‖(0 : KnotNormalTwoFrame.E2)‖ < KnotTubularNeighborhood.tubeRadius K
    simpa using KnotTubularNeighborhood.tubeRadius_pos K
  have hi := (KnotTubularNeighborhood.tubularHomeomorph K).left_inv hs
  rw [KnotTubularNeighborhood.tubularHomeomorph_apply, KnotTubeMap.tubeMap_zero] at hi
  change ((KnotTubularNeighborhood.tubularHomeomorph K).symm (cutDiskComplex m j 0)).2 = 0
  rw [cutDiskComplex_zero]
  exact congrArg Prod.snd hi

/-- Existing inverse coordinates obey the actual proved tube radius. -/
theorem inverseNormalCoordinates_norm_lt (m : ℕ) (j : Fin 4) (z : ℂ) (hz : ‖z‖ < tubeDiskRadius m j) :
    ‖inverseNormalCoordinates m j z‖ < KnotTubularNeighborhood.tubeRadius (positiveRepresentative m) :=
  (KnotTubularNeighborhood.tubularHomeomorph (positiveRepresentative m)).map_target (cutDiskComplex_mem_tube m j z hz)




/-- Actual generator transport follows the literal radial shrinking trace. -/
theorem radialAccess_transports_circleClass (j : Fin 4) (r : ℝ) (hr : 0 < r) (hmax : r ≤ meridianRadius) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (radialAccess j r hr hmax)
      (FundamentalGroup.map (circleAroundMap j) (1 : Circle) positiveClass) =
        FundamentalGroup.map (circleAtRadiusMap j r hr hmax) (1 : Circle) positiveClass :=
  ComplexLinearLocalWinding.homotopy_based_transport (circleShrinkingHomotopy j r hr hmax) 1 positiveClass

@[simp] theorem planeSpatialMap_val (m : ℕ) (p : PuncturedPlane) :
    (planeSpatialMap m p).1 = ![cutAxis m, p.1 0, p.1 1] := rfl

/-- The small actual planar circle and positive-chart disk are exactly the same sphere map. -/
theorem cutDiskComplex_on_circle (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ meridianRadius) (z : Circle) :
    cutDiskComplex m j (r • (z : ℂ)) =
      (positivePlaneMap m (circleAtRadius j r hr hmax z) : SphereChart.S3) := by
  change OrientedSphereChart.embedding (cutDiskCoordinates m j ![(r • (z : ℂ)).re, (r • (z : ℂ)).im]) = _
  rw [cutDiskCoordinates_literal]
  change OrientedSphereChart.embedding _ = OrientedSphereChart.embedding _
  congr 1
  simp [planeSpatialMap_val, circleAtRadius]

/-- The genuine inverse normal coordinates are continuous on the proved actual disk. -/
theorem inverseNormalCoordinates_continuousOn (m : ℕ) (j : Fin 4) :
    ContinuousOn (inverseNormalCoordinates m j) (Metric.ball (0 : ℂ) (tubeDiskRadius m j)) := by
  have hc : ContinuousOn (fun z : ℂ =>
      (KnotTubularNeighborhood.tubularHomeomorph (positiveRepresentative m)).symm (cutDiskComplex m j z))
        (Metric.ball (0 : ℂ) (tubeDiskRadius m j)) :=
    (KnotTubularNeighborhood.tubularHomeomorph (positiveRepresentative m)).continuousOn_symm.comp
      (cutDiskComplex_continuous m j).continuousOn
      (fun z hz => cutDiskComplex_mem_tube m j z (by simpa using hz))
  exact continuous_snd.comp_continuousOn hc

/-- At every sufficiently small actual cut-circle point the actual inverse normal
coordinate is nonzero, because zero would reconstruct an actual knot point. -/
theorem inverseNormalCoordinates_circle_ne_zero (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ meridianRadius) (hsmall : r < tubeDiskRadius m j) (z : Circle) :
    inverseNormalCoordinates m j (r • (z : ℂ)) ≠ 0 := by
  let K := positiveRepresentative m
  let H := KnotTubularNeighborhood.tubularHomeomorph K
  let Y := cutDiskComplex m j (r • (z : ℂ))
  have hy : Y ∈ H.target := cutDiskComplex_mem_tube m j _ (by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr] using hsmall)
  have ht : KnotTubeMap.tubeMap K (H.symm Y) = Y := H.right_inv hy
  have hk : Y ∉ range K := by
    rw [show Y = (positivePlaneMap m (circleAtRadius j r hr hmax z) : SphereChart.S3) from
      cutDiskComplex_on_circle m j r hr hmax z]
    exact (positivePlaneMap m (circleAtRadius j r hr hmax z)).2
  intro hz
  have he : H.symm Y = ((H.symm Y).1, (0 : KnotNormalTwoFrame.E2)) := Prod.ext rfl hz
  apply hk
  refine ⟨(H.symm Y).1, ?_⟩
  exact (KnotTubeMap.tubeMap_zero K (H.symm Y).1).symm.trans
    ((congrArg (KnotTubeMap.tubeMap K) he.symm).trans ht)

/-- Radius chosen from the proved tube neighborhood and the frozen quarter circle. -/
def smallTubeRadius (m : ℕ) (j : Fin 4) : ℝ := min (tubeDiskRadius m j) meridianRadius / 2

theorem smallTubeRadius_pos (m : ℕ) (j : Fin 4) : 0 < smallTubeRadius m j :=
  div_pos (lt_min (tubeDiskRadius_pos m j) (by norm_num [meridianRadius])) (by norm_num)

theorem smallTubeRadius_lt_tubeDiskRadius (m : ℕ) (j : Fin 4) : smallTubeRadius m j < tubeDiskRadius m j := by
  have hm := min_le_left (tubeDiskRadius m j) meridianRadius
  have hp : 0 < min (tubeDiskRadius m j) meridianRadius :=
    lt_min (tubeDiskRadius_pos m j) (by norm_num [meridianRadius])
  dsimp [smallTubeRadius]
  linarith

theorem smallTubeRadius_le_quarter (m : ℕ) (j : Fin 4) : smallTubeRadius m j ≤ meridianRadius := by
  have hm := min_le_right (tubeDiskRadius m j) meridianRadius
  have hp : 0 < min (tubeDiskRadius m j) meridianRadius :=
    lt_min (tubeDiskRadius_pos m j) (by norm_num [meridianRadius])
  dsimp [smallTubeRadius]
  linarith

/-- Actual nonzero normal-coordinate loop map on any proved small circle. -/
def inverseNormalCircleMap (m : ℕ) (j : Fin 4) (r : ℝ) (hr : 0 < r)
    (hmax : r ≤ meridianRadius) (hsmall : r < tubeDiskRadius m j) :
    C(Circle, ({0}ᶜ : Set KnotNormalTwoFrame.E2)) :=
  ⟨fun z => ⟨inverseNormalCoordinates m j (r • (z : ℂ)),
    inverseNormalCoordinates_circle_ne_zero m j r hr hmax hsmall z⟩, by
    apply Continuous.subtype_mk
    exact (inverseNormalCoordinates_continuousOn m j).comp_continuous
      (by fun_prop : Continuous (fun z : Circle => r • (z : ℂ)))
      (fun z => by simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr] using hsmall)⟩

def chosenInverseNormalCircleMap (m : ℕ) (j : Fin 4) : C(Circle, ({0}ᶜ : Set KnotNormalTwoFrame.E2)) :=
  inverseNormalCircleMap m j (smallTubeRadius m j) (smallTubeRadius_pos m j)
    (smallTubeRadius_le_quarter m j) (smallTubeRadius_lt_tubeDiskRadius m j)



/-- The actual disk map is smooth before applying the actual inverse tube chart. -/
theorem cutDiskComplex_contMDiff (m : ℕ) (j : Fin 4) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (cutDiskComplex m j) := by
  have hc : ContDiff ℝ ∞ (fun z : ℂ => cutDiskCoordinates m j ![z.re, z.im]) := by
    unfold cutDiskCoordinates
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hr : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
    have hi : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
    exact (contDiff_const.add (hr.smul contDiff_const)).add (hi.smul contDiff_const)
  exact OrientedSphereChart.chartMap_contMDiff.comp hc.contMDiff

/-- Genuine smooth inverse-normal coordinates on the proved disk neighborhood. -/
theorem inverseNormalCoordinates_contMDiffOn (m : ℕ) (j : Fin 4) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, KnotNormalTwoFrame.E2) ∞ (inverseNormalCoordinates m j)
      (Metric.ball (0 : ℂ) (tubeDiskRadius m j)) := by
  intro z hz
  have hy : cutDiskComplex m j z ∈ (KnotTubularNeighborhood.tubularHomeomorph (positiveRepresentative m)).target :=
    cutDiskComplex_mem_tube m j z (by simpa using hz)
  have hi : ContMDiffAt (𝓡 3) KnotTubeMap.sourceModel ∞
      (KnotTubularNeighborhood.tubularHomeomorph (positiveRepresentative m)).symm (cutDiskComplex m j z) :=
    (KnotTubularNeighborhood.tubularHomeomorph_contMDiffOn_symm _).contMDiffAt
      ((KnotTubularNeighborhood.tubularHomeomorph _).open_target.mem_nhds hy)
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) KnotTubeMap.sourceModel ∞
      (fun z => (KnotTubularNeighborhood.tubularHomeomorph (positiveRepresentative m)).symm (cutDiskComplex m j z)) z :=
    hi.comp z (cutDiskComplex_contMDiff m j z)
  exact (contMDiff_snd.contMDiffAt.comp z hc).contMDiffWithinAt

/-- Genuine ordinary smoothness at the actual zero normal coordinate. -/
theorem inverseNormalCoordinates_contDiffAt (m : ℕ) (j : Fin 4) :
    ContDiffAt ℝ ∞ (inverseNormalCoordinates m j) 0 :=
  ((inverseNormalCoordinates_contMDiffOn m j).contMDiffAt
    (Metric.ball_mem_nhds _ (tubeDiskRadius_pos m j))).contDiffAt

/-- This is the actual derivative; no Jacobian sign or winding property is supplied. -/
def inverseNormalDifferential (m : ℕ) (j : Fin 4) : ℂ →L[ℝ] KnotNormalTwoFrame.E2 :=
  fderiv ℝ (inverseNormalCoordinates m j) 0

theorem inverseNormalCoordinates_hasFDerivAt (m : ℕ) (j : Fin 4) :
    HasFDerivAt (inverseNormalCoordinates m j) (inverseNormalDifferential m j) 0 :=
  ((inverseNormalCoordinates_contDiffAt m j).differentiableAt (by simp)).hasFDerivAt

end KnotHolonomy.Family.DoubleTwistCutMeridians



