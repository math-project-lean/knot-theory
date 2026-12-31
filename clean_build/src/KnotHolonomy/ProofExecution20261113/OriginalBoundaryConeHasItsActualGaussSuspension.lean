import KnotHolonomy.ProofExecution20261113.OriginalGaussFillingReadsItsActualBoundaryCone

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.FullContracts20261013
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16600000
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.Dots.Development.SphereIntegration hiding E4
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
set_option maxHeartbeats 22300000
set_option maxRecDepth 14900
open KnotHolonomy.ProofExecution20261113
open OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
open OriginalPhysicalSourceFlatClassificationIncludesTheTrueGaugeEquation
open OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue
set_option maxHeartbeats 24200000

open KnotHolonomy.ProofExecution20261113
open OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
open OriginalGenericBoundaryReferenceExistsOnEveryKnot
open OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms
open KnotHolonomy.Dots.Interface KnotHolonomy.Unknotting.DiagramEquivalence
open MeasureTheory OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261020
open scoped ENNReal NNReal InnerProductSpace
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
set_option maxHeartbeats 26700000
set_option synthInstance.maxHeartbeats 1240000
open KnotHolonomy.ProofExecution20261113
open OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency
open OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction
open KnotHolonomy.Dots.Development.HolonomyPerturbation
set_option maxHeartbeats 34700000
set_option maxRecDepth 19000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
set_option maxHeartbeats 28400000

open Bundle
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod

open KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
open KnotHolonomy.ProofExecution20261113.OriginalSameTwoEndBoundaryRetainsItsExactRealOutputRotationPeriod
open KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsActualPhase
open KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsPeripheralClass
open DoubleTwistCanonicalPeripheral DoubleTwistCutMeridians KnotFramingCorrection
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveLoop positiveClass)
open scoped unitInterval

open KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriod
open KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriodIndependent
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirectionsCLM)

open KnotHolonomy.ProofExecution20261113.OriginalDiskBoundaryReadsItsActualChosenNormalCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalDiskNormalPushOffRealizesItsActualSignedTubeSlope
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
open KnotHolonomy.Family.KnotLongitudeKernel (integerMap_corrected_longitude)
open KnotHolonomy.Family.KnotExteriorPeripheralLoops (complementMeridian)
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveLoop positiveClass)
open KnotHolonomy.Unknotting.KnotType (S3)
open KnotHolonomy.ProofExecution20261113.OriginalDiskNormalPushOffReadsItsActualSignedRealPeriod
open KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffFillsItsActualSignedBoundary

open KnotHolonomy.Geometry.ImmersedDiskFiniteness (closedDiskMap closedPairCoe)
open KnotHolonomy.Topology.CompactDoublePoints (orderedDoublePairs)
open KnotHolonomy.ProofExecution20261113.OriginalDiskProperFillingUsesItsActualGaussBoundary
open KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffLocalizesAtItsActualCrossings

open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingLocalizesAtItsActualCrossings
open KnotHolonomy.ProofExecution20261113.OriginalDiskCrossSheetRootsPersist

open scoped BigOperators
open Classical
open KnotHolonomy.Dots.Development.ImmersedCobordism (negativeDoublePointCount)
open KnotHolonomy.Unknotting.KnotType (Representative)
open KnotHolonomy.Geometry.ImmersedDiskFiniteness (distinct_coincident_closed_points_interior)
open DifferentialGeometry.Topology
  (integralRelativeHomologyMap neighborhoodPointComplement_mapsTo singularSubspaceInclusion)
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualSignedCrossSheetRoots
open KnotHolonomy.ProofExecution20261113.OriginalDiskOrderedSignsReadItsSignedDoubleImages

open DifferentialGeometry.Topology
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualLocalIntersectionDegrees
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree

open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingReadsItsActualOrientedProductRim
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualRadialRim

open Topology ContinuousMap
open KnotHolonomy.Geometry
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryConeHasItsActualGaussSuspension

private abbrev JoinClock := unitInterval × (Circle × Circle)
private abbrev North := KnotHolonomy.Unknotting.SphereChart.northPole
private abbrev ChartR3 := KnotHolonomy.Geometry.OrientedSphereChart.R3
private abbrev radSq := KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius
private abbrev in3 := KnotHolonomy.Geometry.OrientedSphereChart.inclusionLinearMap
private abbrev euc3 := KnotHolonomy.Unknotting.SphereChart.euclideanCoordinates

private def left (r : unitInterval) : ℝ := min 1 (2 * (1 - (r : ℝ)))
private def right (r : unitInterval) : ℝ := min 1 (2 * (r : ℝ))
private def height (r : unitInterval) : ℝ := 2 * (r : ℝ) - 1

private theorem clock_values (r : unitInterval) :
    0 ≤ left r ∧ 0 ≤ right r ∧ max (left r) (right r) = 1 ∧
      right r - left r = height r := by
  by_cases hr : (r : ℝ) ≤ 1 / 2
  · have hl : left r = 1 := min_eq_left (by linarith)
    have hh : right r = 2 * (r : ℝ) := min_eq_right (by linarith)
    rw [hl, hh]
    exact ⟨zero_le_one, by linarith [r.property.1], max_eq_left (by linarith), by
      unfold height
      ring⟩
  · have hl : left r = 2 * (1 - (r : ℝ)) := min_eq_right (by linarith)
    have hh : right r = 1 := min_eq_left (by linarith)
    rw [hl, hh]
    exact ⟨by linarith [r.property.2], zero_le_one, max_eq_right (by linarith), by
      unfold height
      ring⟩

private theorem clock_mid {r : unitInterval} (h : height r = 0) :
    left r = 1 ∧ right r = 1 := by
  have he : (r : ℝ) = 1 / 2 := by unfold height at h; linarith
  norm_num [left, right, he]

private def numerator (s : unitInterval) (x : ChartR3) : E4 :=
  ((1 - (s : ℝ)) * radSq x - 4) • (North : E4) + (4 : ℝ) • in3 x

private theorem numerator_coords (s : unitInterval) (x : ChartR3) :
    numerator s x = WithLp.toLp 2
      ![(1 - (s : ℝ)) * radSq x - 4, 4 * x 0, 4 * x 1, -4 * x 2] := by
  rw [numerator, OrientedSphereChart.inclusionLinearMap_apply]
  ext i
  fin_cases i <;>
    simp [North, KnotHolonomy.Unknotting.SphereChart.northPole,
      KnotHolonomy.Geometry.OrientedSphereChart.fixedInclusion, EuclideanSpace.single]

private theorem numerator_ne_zero (s : unitInterval) (x : ChartR3) :
    numerator s x ≠ 0 := by
  intro h
  rw [numerator_coords] at h
  have h0 := congrArg (fun w : E4 => w 0) h
  have h1 := congrArg (fun w : E4 => w 1) h
  have h2 := congrArg (fun w : E4 => w 2) h
  have h3 := congrArg (fun w : E4 => w 3) h
  simp at h0 h1 h2 h3
  have hx0 : x 0 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  have hx2 : x 2 = 0 := by linarith
  norm_num [KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius, hx0, hx1, hx2] at h0

private theorem positive_ray_injective (s : unitInterval) (x y : ChartR3) (c : ℝ)
    (hc : 0 < c) (he : numerator s y = c • numerator s x) : y = x := by
  rw [numerator_coords, numerator_coords] at he
  have h0 := congrArg (fun w : E4 => w 0) he
  have h1 := congrArg (fun w : E4 => w 1) he
  have h2 := congrArg (fun w : E4 => w 2) he
  have h3 := congrArg (fun w : E4 => w 3) he
  simp at h0 h1 h2 h3
  have hy : y = c • x := by
    funext i
    fin_cases i
    · change y 0 = c * x 0
      nlinarith only [h1]
    · change y 1 = c * x 1
      nlinarith only [h2]
    · change y 2 = c * x 2
      nlinarith only [h3]
  have hrad : radSq y = c ^ 2 * radSq x := by
    rw [hy]
    simp only [KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hrad] at h0
  have hf : (c - 1) * ((1 - (s : ℝ)) * c * radSq x + 4) = 0 := by
    linear_combination h0
  have hp : 0 < (1 - (s : ℝ)) * c * radSq x + 4 := by
    have hs : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
    have hn : 0 ≤ radSq x := KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius_nonneg x
    positivity
  have hc1 : c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hp.ne')
  simpa [hc1] using hy

private def factor (s : unitInterval) (x : ChartR3) : ℝ :=
  (1 - (s : ℝ)) * (radSq x + 4)⁻¹ + (s : ℝ)

private theorem factor_pos (s : unitInterval) (x : ChartR3) : 0 < factor s x := by
  have hden := KnotHolonomy.Geometry.OrientedSphereChart.denominator_pos x
  by_cases hs : (s : ℝ) = 0
  · simpa [factor, hs] using inv_pos.mpr hden
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr s.property.2) (inv_nonneg.mpr hden.le))
      (lt_of_le_of_ne s.property.1 (Ne.symm hs))

private theorem numerator_start (x : ChartR3) :
    factor 0 x • numerator 0 x = KnotHolonomy.Geometry.OrientedSphereChart.ambientMap x := by
  rw [numerator_coords, KnotHolonomy.Geometry.OrientedSphereChart.ambientMap_formula]
  ext i
  fin_cases i <;> simp [factor, div_eq_mul_inv] <;> ring

private theorem two_positive_rays (s : unitInterval) (x y : ChartR3)
    (hxy : x ≠ y) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hab : A ≠ 0 ∨ B ≠ 0) :
    A • numerator s x - B • numerator s y ≠ 0 := by
  intro he
  have h := sub_eq_zero.mp he
  by_cases ha : A = 0
  · have hb : B ≠ 0 := hab.resolve_left (fun h => h ha)
    exact (smul_ne_zero hb (numerator_ne_zero s y))
      ((by simpa only [ha, zero_smul] using h.symm) : B • numerator s y = 0)
  · by_cases hb : B = 0
    · exact (smul_ne_zero ha (numerator_ne_zero s x))
        ((by simpa only [hb, zero_smul] using h) : A • numerator s x = 0)
    · have he' : numerator s y = (B⁻¹ * A) • numerator s x := by
        have hh := congrArg (fun v : E4 => B⁻¹ • v) h.symm
        simpa only [smul_smul, inv_mul_cancel₀ hb, one_smul] using hh
      exact hxy (positive_ray_injective s x y _ (mul_pos
        (inv_pos.mpr (lt_of_le_of_ne hB (Ne.symm hb)))
        (lt_of_le_of_ne hA (Ne.symm ha))) he').symm

private def stageOne (b : S3) (U V : C(Circle,ChartR3))
    (q : unitInterval × JoinClock) : E4 :=
  poleRotation b
    ((left q.2.1 * factor q.1 (U q.2.2.1)) • numerator q.1 (U q.2.2.1) -
      (right q.2.1 * factor q.1 (V q.2.2.2)) • numerator q.1 (V q.2.2.2))

private def invSize (x : ChartR3) : ℝ := ‖euc3 x‖⁻¹

private def stageTwo (b : S3) (U V : C(Circle,ChartR3))
    (q : unitInterval × JoinClock) : E4 :=
  let r := q.2.1
  let x := U q.2.2.1
  let y := V q.2.2.2
  poleRotation b ((4 * height r) • (North : E4) +
    (4 : ℝ) • in3 ((1 - (q.1 : ℝ)) • (left r • x - right r • y) +
      ((q.1 : ℝ) * left r * right r * invSize (y - x)) • (x - y)))

private theorem left_cont : Continuous left := by
  unfold left
  fun_prop

private theorem right_cont : Continuous right := by
  unfold right
  fun_prop

private theorem rad_cont : Continuous radSq := by
  unfold radSq KnotHolonomy.Geometry.OrientedSphereChart.squaredRadius
  fun_prop

private theorem factor_cont : Continuous fun q : unitInterval × ChartR3 => factor q.1 q.2 := by
  have hd : Continuous (fun q : unitInterval × ChartR3 => radSq q.2 + 4) :=
    (rad_cont.comp continuous_snd).add continuous_const
  have hs : Continuous fun q : unitInterval × ChartR3 => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have h1 : Continuous fun _ : unitInterval × ChartR3 => (1 : ℝ) := continuous_const
  exact ((h1.sub hs).mul
    (hd.inv₀ fun q => (KnotHolonomy.Geometry.OrientedSphereChart.denominator_pos q.2).ne')).add hs

private theorem numerator_cont :
    Continuous fun q : unitInterval × ChartR3 => numerator q.1 q.2 := by
  have hs : Continuous fun q : unitInterval × ChartR3 => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous fun q : unitInterval × ChartR3 => radSq q.2 :=
    rad_cont.comp continuous_snd
  have h1 : Continuous fun _ : unitInterval × ChartR3 => (1 : ℝ) := continuous_const
  have h4 : Continuous fun _ : unitInterval × ChartR3 => (4 : ℝ) := continuous_const
  have hN : Continuous fun _ : unitInterval × ChartR3 => (North : E4) := continuous_const
  exact ((((h1.sub hs).mul hx).sub h4).smul hN).add
    (h4.smul (in3.continuous.comp continuous_snd))

private theorem one_cont (b : S3) (U V : C(Circle,ChartR3)) :
    Continuous (stageOne b U V) := by
  let qx : unitInterval × JoinClock → unitInterval × ChartR3 := fun q => (q.1,U q.2.2.1)
  let qy : unitInterval × JoinClock → unitInterval × ChartR3 := fun q => (q.1,V q.2.2.2)
  have hqx : Continuous qx := continuous_fst.prodMk
    (U.continuous.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have hqy : Continuous qy := continuous_fst.prodMk
    (V.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hl := left_cont.comp (continuous_fst.comp continuous_snd :
    Continuous fun q : unitInterval × JoinClock => q.2.1)
  have hr := right_cont.comp (continuous_fst.comp continuous_snd :
    Continuous fun q : unitInterval × JoinClock => q.2.1)
  exact (poleRotation b).continuous.comp
    (((hl.mul (factor_cont.comp hqx)).smul (numerator_cont.comp hqx)).sub
      ((hr.mul (factor_cont.comp hqy)).smul (numerator_cont.comp hqy)))

private theorem two_cont (b : S3) (U V : C(Circle,ChartR3))
    (hdis : ∀ z w, U z ≠ V w) : Continuous (stageTwo b U V) := by
  have hs : Continuous fun q : unitInterval × JoinClock => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous fun q : unitInterval × JoinClock => q.2.1 :=
    continuous_fst.comp continuous_snd
  have hl := left_cont.comp ht
  have hr := right_cont.comp ht
  have hh : Continuous fun q : unitInterval × JoinClock => height q.2.1 := by
    unfold height
    exact (continuous_const.mul (continuous_subtype_val.comp ht)).sub continuous_const
  have hx : Continuous fun q : unitInterval × JoinClock => U q.2.2.1 :=
    U.continuous.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hy : Continuous fun q : unitInterval × JoinClock => V q.2.2.2 :=
    V.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hi : Continuous fun q : unitInterval × JoinClock => invSize (V q.2.2.2 - U q.2.2.1) :=
    ((euc3.continuous.comp (hy.sub hx)).norm).inv₀ fun q =>
      norm_ne_zero_iff.mpr fun h => (hdis q.2.2.1 q.2.2.2)
        (sub_eq_zero.mp (euc3.injective (h.trans (map_zero euc3).symm))).symm
  have h1 : Continuous fun _ : unitInterval × JoinClock => (1 : ℝ) := continuous_const
  have h4 : Continuous fun _ : unitInterval × JoinClock => (4 : ℝ) := continuous_const
  have hN : Continuous fun _ : unitInterval × JoinClock => (North : E4) := continuous_const
  exact (poleRotation b).continuous.comp (((h4.mul hh).smul hN).add
    (h4.smul (in3.continuous.comp
      (((h1.sub hs).smul ((hl.smul hx).sub (hr.smul hy))).add
        ((((hs.mul hl).mul hr).mul hi).smul (hx.sub hy))))))

private theorem one_ne (b : S3) (U V : C(Circle,ChartR3))
    (hdis : ∀ z w, U z ≠ V w) (q : unitInterval × JoinClock) : stageOne b U V q ≠ 0 := by
  have h := clock_values q.2.1
  have hsome : left q.2.1 ≠ 0 ∨ right q.2.1 ≠ 0 := by
    by_contra! hz
    simpa [hz.1, hz.2] using h.2.2.1
  have hAB : left q.2.1 * factor q.1 (U q.2.2.1) ≠ 0 ∨
      right q.2.1 * factor q.1 (V q.2.2.2) ≠ 0 :=
    hsome.imp (fun hu => mul_ne_zero hu (factor_pos q.1 (U q.2.2.1)).ne')
      (fun hv => mul_ne_zero hv (factor_pos q.1 (V q.2.2.2)).ne')
  intro he
  exact two_positive_rays q.1 (U q.2.2.1) (V q.2.2.2) (hdis q.2.2.1 q.2.2.2)
    (left q.2.1 * factor q.1 (U q.2.2.1)) (right q.2.1 * factor q.1 (V q.2.2.2))
    (mul_nonneg h.1 (factor_pos q.1 (U q.2.2.1)).le)
    (mul_nonneg h.2.1 (factor_pos q.1 (V q.2.2.2)).le) hAB
    ((poleRotation b).injective (he.trans (map_zero (poleRotation b)).symm))

private theorem two_ne (b : S3) (U V : C(Circle,ChartR3))
    (hdis : ∀ z w, U z ≠ V w) (q : unitInterval × JoinClock) : stageTwo b U V q ≠ 0 := by
  intro he
  let x := U q.2.2.1
  let y := V q.2.2.2
  let r := q.2.1
  let s := (q.1 : ℝ)
  have hh : (4 * height r) • (North : E4) +
      (4 : ℝ) • in3 ((1 - s) • (left r • x - right r • y) +
        (s * left r * right r * invSize (y - x)) • (x - y)) = 0 :=
    (poleRotation b).injective (he.trans (map_zero (poleRotation b)).symm)
  have h0 := congrArg (fun w : E4 => w 0) hh
  have hheight : height r = 0 := by
    simp [North, KnotHolonomy.Unknotting.SphereChart.northPole,
      OrientedSphereChart.fixedInclusion, EuclideanSpace.single] at h0
    linarith
  have hm := clock_mid hheight
  rw [hheight, hm.1, hm.2] at hh
  simp only [mul_zero, zero_smul, zero_add, one_smul, mul_one, ← add_smul] at hh
  have hi3 : Function.Injective in3 := by
    intro u v huv
    apply KnotHolonomy.Geometry.OrientedSphereChart.fixedComplementCoordinates.injective
    exact Subtype.ext huv
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr (hdis _ _)
  have hyx : 0 < invSize (y - x) := inv_pos.mpr (norm_pos_iff.mpr fun hz =>
    (hdis _ _) (sub_eq_zero.mp (euc3.injective
      (hz.trans (map_zero euc3).symm))).symm)
  have hc : 0 < 1 - s + s * invSize (y - x) := by
    by_cases hs : s = 0
    · simp [hs]
    · exact add_pos_of_nonneg_of_pos
        (sub_nonneg.mpr q.1.property.2)
        (mul_pos (lt_of_le_of_ne q.1.property.1 (Ne.symm hs)) hyx)
  exact (smul_ne_zero hc.ne' hxy)
    (hi3 ((smul_eq_zero.mp hh).resolve_left (by norm_num : (4 : ℝ) ≠ 0)
      |>.trans (map_zero in3).symm))

private theorem one_start (b : S3) (U V : C(Circle,ChartR3)) (q : JoinClock) :
    stageOne b U V (0,q) =
      left q.1 • (rotatedChart b (U q.2.1) : E4) -
        right q.1 • (rotatedChart b (V q.2.2) : E4) := by
  unfold stageOne
  simp only [← smul_smul, numerator_start, map_sub, map_smul]
  rfl

private theorem stages_meet (b : S3) (U V : C(Circle,ChartR3)) (q : JoinClock) :
    stageOne b U V (1,q) = stageTwo b U V (0,q) := by
  apply congrArg (poleRotation b)
  change (left q.1 * factor 1 (U q.2.1)) • numerator 1 (U q.2.1) -
    (right q.1 * factor 1 (V q.2.2)) • numerator 1 (V q.2.2) =
      (4 * height q.1) • (North : E4) + (4 : ℝ) • in3
        ((1 - ((0 : unitInterval) : ℝ)) • (left q.1 • U q.2.1 - right q.1 • V q.2.2) +
          (((0 : unitInterval) : ℝ) * left q.1 * right q.1 * invSize (V q.2.2 - U q.2.1)) •
            (U q.2.1 - V q.2.2))
  have algebra (a b : ℝ) (u v : E4) :
      a • ((-4 : ℝ) • (North : E4) + (4 : ℝ) • u) -
        b • ((-4 : ℝ) • (North : E4) + (4 : ℝ) • v) =
      (4 * (b - a)) • (North : E4) + (4 : ℝ) • (a • u - b • v) := by
    have hN : a • ((-4 : ℝ) • (North : E4)) - b • ((-4 : ℝ) • (North : E4)) =
        (4 * (b - a)) • (North : E4) := by
      rw [smul_smul, smul_smul, ← sub_smul]
      rw [show a * (-4 : ℝ) - b * (-4 : ℝ) = 4 * (b - a) by ring]
    have hV : a • ((4 : ℝ) • u) - b • ((4 : ℝ) • v) =
        (4 : ℝ) • (a • u - b • v) := by
      simp only [smul_sub, smul_smul]
      rw [mul_comm a (4 : ℝ), mul_comm b (4 : ℝ)]
    calc
      _ = (a • ((-4 : ℝ) • (North : E4)) - b • ((-4 : ℝ) • (North : E4))) +
          (a • ((4 : ℝ) • u) - b • ((4 : ℝ) • v)) := by
        simp only [smul_add]
        abel
      _ = _ := by rw [hN,hV]
  rw [← (clock_values q.1).2.2.2]
  simpa [factor, numerator, map_sub, map_smul] using
    algebra (left q.1) (right q.1) (in3 (U q.2.1)) (in3 (V q.2.2))

private theorem terminal_formula (b : S3) (U V : C(Circle,ChartR3)) (q : JoinClock) :
    stageTwo b U V (1,q) = poleRotation b
      ((4 * height q.1) • (North : E4) + (4 : ℝ) • in3
        ((left q.1 * right q.1 * invSize (V q.2.2 - U q.2.1)) •
          (U q.2.1 - V q.2.2))) := by
  simp [stageTwo]

private theorem stages_respect_fibers (b : S3) (U V : C(Circle,ChartR3))
    (s : unitInterval) (q q' : JoinClock)
    (h : q.1 = q'.1 ∧ (q.1 = 1 ∨ q.2.1 = q'.2.1) ∧
      (q.1 = 0 ∨ q.2.2 = q'.2.2)) :
    stageOne b U V (s,q) = stageOne b U V (s,q') ∧
      stageTwo b U V (s,q) = stageTwo b U V (s,q') := by
  rcases q with ⟨r,z,w⟩
  rcases q' with ⟨r',z',w'⟩
  rcases h with ⟨hr,hz,hw⟩
  change r = r' at hr
  subst r'
  rcases hz with hz | hz <;> rcases hw with hw | hw
  · change r = 1 at hz
    change r = 0 at hw
    exfalso
    exact one_ne_zero (congrArg Subtype.val (hz.symm.trans hw) : (1 : ℝ) = 0)
  · change r = 1 at hz
    change w = w' at hw
    subst r
    subst w'
    simp [stageOne, stageTwo, left, right]
  · change z = z' at hz
    change r = 0 at hw
    subst z'
    subst r
    simp [stageOne, stageTwo, left, right]
  · change z = z' at hz
    change w = w' at hw
    subst z'
    subst w'
    exact ⟨rfl,rfl⟩

private theorem descend_stage (J : C(JoinClock,ProductDiskRim)) (hJ : IsQuotientMap J)
    (F : unitInterval × JoinClock → E4) (hF : Continuous F) (hn : ∀ q, F q ≠ 0)
    (hfix : ∀ s q q', J q = J q' → F (s,q) = F (s,q')) :
    ∃ H : C(unitInterval × ProductDiskRim,puncturedE4),
      ∀ s q, (H (s,J q) : E4) = F (s,q) := by
  classical
  let f : unitInterval × JoinClock → unitInterval × ProductDiskRim := fun q => (q.1,J q.2)
  have hsurj : Surjective f := by
    rintro ⟨s,y⟩
    obtain ⟨q,hq⟩ := hJ.surjective y
    exact ⟨(s,q),Prod.ext rfl hq⟩
  have hf : IsQuotientMap f :=
    Topology.IsQuotientMap.of_surjective_continuous hsurj
      (continuous_fst.prodMk (J.continuous.comp continuous_snd))
  let lift : unitInterval × ProductDiskRim → E4 := fun q => F (q.1,Classical.choose (hJ.surjective q.2))
  have hl (s : unitInterval) (q : JoinClock) : lift (s,J q) = F (s,q) :=
    hfix s _ q (Classical.choose_spec (hJ.surjective (J q)))
  have hc : Continuous lift := by
    apply hf.continuous_iff.mpr
    convert hF using 1
    funext q
    exact hl q.1 q.2
  have hL (q : unitInterval × ProductDiskRim) : lift q ∈ puncturedE4 :=
    hn (q.1,Classical.choose (hJ.surjective q.2))
  exact ⟨⟨fun q => ⟨lift q,hL q⟩,hc.subtype_mk hL⟩,hl⟩

private theorem push_off_omits_actual_pole (K : Representative) (t : ℝ)
    (ht : 0 < t) (hsmall : t < tubeRadius K) (z q : Circle) :
    tubeMap K (z,t • circlePoint q) ≠
      (KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K) : S3) := by
  intro he
  have hz : (z,t • circlePoint q) ∈ closedRadialDomain (tubeRadius K) := by
    change ‖t • circlePoint q‖ ≤ tubeRadius K
    rw [norm_smul, Real.norm_of_nonneg ht.le, circlePoint_norm, mul_one]
    exact hsmall.le
  change tubeMap K (z,t • circlePoint q) = tubeMap K (boundarySource K (1,1)) at he
  have hh := tubeMap_injOn_closed K hz (boundarySource_mem_closed K (1,1)) he
  have hnorm := congrArg (fun v : KnotTubeMap.Source => ‖v.2‖) hh
  change ‖t • circlePoint q‖ = ‖radialCoordinates K 1‖ at hnorm
  rw [norm_smul, Real.norm_of_nonneg ht.le, circlePoint_norm, mul_one, radialCoordinates_norm]
    at hnorm
  exact hsmall.ne hnorm

private theorem actual_suspension
    (K : Representative) (P : C(Circle,Complement K))
    (hP : ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (P z : S3)))
    (hPpole : ∀ z, (P z : S3) ≠
      (KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K) : S3))
    (C : C(ProductDiskRim,puncturedE4)) (J : C(JoinClock,ProductDiskRim))
    (hQ : IsQuotientMap J)
    (hFib : ∀ q q', J q = J q' ↔
      q.1 = q'.1 ∧ (q.1 = 1 ∨ q.2.1 = q'.2.1) ∧ (q.1 = 0 ∨ q.2.2 = q'.2.2))
    (hCone : ∀ q, (C (J q) : E4) =
      left q.1 • ambientKnot K q.2.1 - right q.1 • ((P q.2.2 : S3) : E4)) :
    let b : S3 := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
    let U := fun z : Circle => rotatedChartInverse b (K z)
    let V := fun w : Circle => rotatedChartInverse b (P w : S3)
    (∀ z, K z ≠ b) ∧ (∀ z, (P z : S3) ≠ b) ∧
    (∀ z w, U z ≠ V w) ∧
    ∃ D : C(ProductDiskRim,puncturedE4), ∃ _H : C.Homotopy D,
      (∀ q : JoinClock, (D (J q) : E4) = poleRotation b
        ((4 * height q.1) • (North : E4) + (4 : ℝ) • in3
          ((left q.1 * right q.1 * invSize (V q.2.2 - U q.2.1)) •
            (U q.2.1 - V q.2.2)))) ∧
      integralSingularHomologyMap 3 D orderedProductRimClass =
        integralSingularHomologyMap 3 C orderedProductRimClass := by
  intro b U V
  have hk (z : Circle) : K z ≠ b := fun h =>
    point_not_mem_image (KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)) ⟨z,h⟩
  have hu (z : Circle) : rotatedChart b (U z) = K z := rotatedChart_right_inv _ _ (hk z)
  have hv (z : Circle) : rotatedChart b (V z) = (P z : S3) :=
    rotatedChart_right_inv _ _ (hPpole z)
  have huv (z w : Circle) : U z ≠ V w := by
    intro he
    exact point_not_mem_image (P w) ⟨z,(hu z).symm.trans ((congrArg (rotatedChart b) he).trans (hv w))⟩
  let Uc : C(Circle,ChartR3) := ⟨U,continuous_iff_continuousAt.mpr fun z =>
    (rotatedChartInverse_contMDiffAt b (K z) (hk z)).continuousAt.comp K.contMDiff.continuous.continuousAt⟩
  let Vc : C(Circle,ChartR3) := ⟨V,continuous_iff_continuousAt.mpr fun w => by
    have hinner : ContinuousAt (fun z : Circle => (P z : S3)) w :=
      hP.continuous.continuousAt
    have hout : ContinuousAt (rotatedChartInverse b) (P w : S3) :=
      (rotatedChartInverse_contMDiffAt b (P w : S3) (hPpole w)).continuousAt
    change ContinuousAt ((rotatedChartInverse b) ∘ (fun z : Circle => (P z : S3))) w
    exact ContinuousAt.comp (f := fun z : Circle => (P z : S3))
      (g := rotatedChartInverse b) (x := w) hout hinner⟩
  obtain ⟨A,hA⟩ := descend_stage J hQ _ (one_cont b Uc Vc) (one_ne b Uc Vc huv)
    (fun s q q' h => (stages_respect_fibers b Uc Vc s q q' ((hFib q q').mp h)).1)
  obtain ⟨B,hB⟩ := descend_stage J hQ _ (two_cont b Uc Vc huv) (two_ne b Uc Vc huv)
    (fun s q q' h => (stages_respect_fibers b Uc Vc s q q' ((hFib q q').mp h)).2)
  let E := A.comp ((ContinuousMap.const ProductDiskRim (1 : unitInterval)).prodMk (ContinuousMap.id _))
  let D := B.comp ((ContinuousMap.const ProductDiskRim (1 : unitInterval)).prodMk (ContinuousMap.id _))
  let H₁ : C.Homotopy E :=
    { toContinuousMap := A
      map_zero_left := by
        intro y
        obtain ⟨q,rfl⟩ := hQ.surjective y
        apply Subtype.ext
        change (A (0,J q) : E4) = (C (J q) : E4)
        calc
          _ = stageOne b Uc Vc (0,q) := hA 0 q
          _ = left q.1 • (rotatedChart b (U q.2.1) : E4) -
                right q.1 • (rotatedChart b (V q.2.2) : E4) := one_start b Uc Vc q
          _ = (C (J q) : E4) := by
            simp only [hCone q, hu q.2.1, hv q.2.2, ambientKnot]
      map_one_left := fun _ => rfl }
  let H₂ : E.Homotopy D :=
    { toContinuousMap := B
      map_zero_left := by
        intro y
        obtain ⟨q,rfl⟩ := hQ.surjective y
        apply Subtype.ext
        change (B (0,J q) : E4) = (A (1,J q) : E4)
        rw [hA,hB,stages_meet]
      map_one_left := fun _ => rfl }
  let H := H₁.trans H₂
  refine ⟨hk,hPpole,huv,D,H,?_,?_⟩
  · intro q
    change (B (1,J q) : E4) = _
    exact (hB 1 q).trans (terminal_formula b Uc Vc q)
  · exact DFunLike.congr_fun (integralSingularHomologyMap_homotopic 3 ⟨H⟩).symm
      orderedProductRimClass

theorem the_actual_boundary_cone_is_homotopic_to_its_ordered_gauss_suspension :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (_hx : x ∈ spectralParameters m)
      (ν ell : ℕ) (_hν : 0 < (ν : ℝ)) (_hνx : (ν : ℝ) * x.val = (ell : ℝ)),
      let K := OrientedDoubleTwistEmbedding.actualRepresentative m
      ∀ d : ImmersedDisk K,
      let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
      let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
      ∃ (Q : Circle → E2 →L[ℝ] E2) (p : C(Circle,Circle)) (j : ℤ),
        (∀ z, Bijective (Q z) ∧ ∀ u : E2,
          F (circlePoint z) (Q z u) = normalDirectionsCLM K z u) ∧
        ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
          let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
          (B true).val.val = (referenceB m hm x.val).form ∧
          ASDReference.BoundaryNormalForm ν ell bd ∧
          ∃ (k g ε η : ℝ) (G : ℝ → E2 → E4),
            k ≠ 0 ∧ g ≠ 0 ∧ 0 < ε ∧ ε ≤ tubeRadius K ∧ ε ≤ r0 m hm ∧
            0 < η ∧ η ≤ ε ∧ G 0 = d.map ∧
            ∀ t : ℝ, 0 < t → t < η →
              ∃ a : ℝ, ∃ (P : C(Circle,Complement K)) (wP : Path b (P 1)),
                outwardClockRadius K a = t ∧
                (∀ y ∈ closedD2, ContDiffAt ℝ ∞ (G t) y ∧ ‖G t y‖ ≤ 1 ∧
                  (‖G t y‖ = 1 ↔ ‖y‖ = 1)) ∧
                (∀ y ∈ interiorD2, G t y ≠ d.map y) ∧
                (∀ y ∈ closedD2, ∀ z ∈ closedD2, (‖y‖ = 1 ∨ ‖z‖ = 1) →
                  d.map y - G t z ≠ 0) ∧
                ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (P z : S3)) ∧
                (∀ z, (P z : S3) = tubeMap K (z,t • circlePoint (p z))) ∧
                (∀ z, G t (circlePoint z) = ((P z : S3) : E4)) ∧
                (FundamentalGroup.fundamentalGroupMulEquivOfPath wP).symm
                  (FundamentalGroup.map P 1 positiveClass) = correctedComplementLongitude K (-j) ∧
                (let Gp := orderedPoleGaussIntegral K (b : S3) (fun z => (P z : S3))
                 Gp = g * ((correctionInteger m + j : ℤ) : ℝ) ∧
                 outwardRealPeriod K j a (bd true).val = (-(x.val*(2*Real.pi))/k)*Gp ∧
                 (outwardRealPeriod K j a (bd true).val = 0 ↔ -j = correctionInteger m)) ∧
                let n : ℤ :=
                  2 * ((positiveDoublePointCount d : ℤ) - (negativeDoublePointCount d : ℤ))
                ∃ (L : C(ProductDiskSpace,E4)),
                  (∀ y ∈ Metric.closedBall (0 : ProductDiskSpace) 1, L y = d.map y.1 - G t y.2) ∧
                  (∀ y : ProductDiskSpace,
                    L y = 0 ↔ y.1 ∈ closedD2 ∧ y.2 ∈ closedD2 ∧ d.map y.1 = G t y.2) ∧
                  ∃ hOut : MapsTo L ProductDiskExterior puncturedE4,
                    integralRelativeHomologyMap 4 L hOut orderedProductClass = n • targetGenerator ∧
                    ∃ R : C(ProductDiskRim,puncturedE4),
                      (∀ y : ProductDiskRim, (R y : E4) = d.map y.1.1 - G t y.1.2) ∧
                      (∀ x : ProductDiskExterior, (R (outerRim x) : E4) = L x) ∧
                      integralSingularHomologyMap 3 R orderedProductRimClass =
                        n • integralRelativeConnecting 3 puncturedE4 targetGenerator ∧
                      ∃ C : C(ProductDiskRim,puncturedE4), ∃ H : R.Homotopy C,
                        (∀ (u : unitInterval) (y : ProductDiskRim),
                          (H (u,y) : E4) =
                            ((1 - (u : ℝ)) • d.map y.1.1 +
                              (u : ℝ) • (‖y.1.1‖ • d.map (‖y.1.1‖⁻¹ • y.1.1))) -
                            ((1 - (u : ℝ)) • G t y.1.2 +
                              (u : ℝ) • (‖y.1.2‖ • G t (‖y.1.2‖⁻¹ • y.1.2)))) ∧
                        (∀ y : ProductDiskRim,
                          (C y : E4) = ‖y.1.1‖ • d.map (‖y.1.1‖⁻¹ • y.1.1) -
                            ‖y.1.2‖ • G t (‖y.1.2‖⁻¹ • y.1.2)) ∧
                        integralSingularHomologyMap 3 C orderedProductRimClass =
                          n • integralRelativeConnecting 3 puncturedE4 targetGenerator ∧
                        ∃ J : C(unitInterval × (Circle × Circle),ProductDiskRim),
                          IsQuotientMap J ∧
                          (∀ (q : unitInterval × (Circle × Circle)),
                            (J q : ProductDiskSpace) =
                              ((min 1 (2 * (1 - (q.1 : ℝ)))) • circlePoint q.2.1,
                                (min 1 (2 * (q.1 : ℝ))) • circlePoint q.2.2)) ∧
                          (∀ (q p : unitInterval × (Circle × Circle)), J q = J p ↔
                            q.1 = p.1 ∧ (q.1 = 1 ∨ q.2.1 = p.2.1) ∧
                              (q.1 = 0 ∨ q.2.2 = p.2.2)) ∧
                          (∀ (q : unitInterval × (Circle × Circle)),
                            ‖(J q).1.2‖ - ‖(J q).1.1‖ = 2 * (q.1 : ℝ) - 1) ∧
                          (∀ (q : unitInterval × (Circle × Circle)),
                            (C (J q) : E4) =
                              (min 1 (2 * (1 - (q.1 : ℝ)))) • ambientKnot K q.2.1 -
                              (min 1 (2 * (q.1 : ℝ))) • ((P q.2.2 : S3) : E4)) ∧
                          let U := fun z : Circle => rotatedChartInverse (b : S3) (K z)
                          let V := fun w : Circle => rotatedChartInverse (b : S3) (P w : S3)
                          (∀ z, K z ≠ (b : S3)) ∧ (∀ z, (P z : S3) ≠ (b : S3)) ∧
                          (∀ z w, U z ≠ V w) ∧
                          ∃ D : C(ProductDiskRim,puncturedE4), ∃ _H : C.Homotopy D,
                            (∀ (q : unitInterval × (Circle × Circle)),
                              (D (J q) : E4) = poleRotation (b : S3)
                                ((4 * (2 * (q.1 : ℝ) - 1)) • (SphereChart.northPole : E4) +
                                  (4 : ℝ) • OrientedSphereChart.inclusionLinearMap
                                    (((min 1 (2 * (1 - (q.1 : ℝ)))) *
                                        (min 1 (2 * (q.1 : ℝ))) *
                                        ‖SphereChart.euclideanCoordinates (V q.2.2 - U q.2.1)‖⁻¹) •
                                      (U q.2.1 - V q.2.2)))) ∧
                            integralSingularHomologyMap 3 D orderedProductRimClass =
                              n • integralRelativeConnecting 3 puncturedE4 targetGenerator := by
  intro m hm x hx ν ell hν hνx K d F b
  obtain ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,hEvery⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalGaussFillingReadsItsActualBoundaryCone.the_original_gauss_filling_reads_its_actual_join_quotient m hm x hx ν ell hν hνx d
  refine ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,?_⟩
  intro t ht htη
  obtain ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    L,hL,hRoot,hOut,hd,R,hR,hFactor,hDegree,C,H,hHom,hCone,hCDegree,
    J,hJ,hJread,hJfiber,hJheight,hCJ⟩ := hEvery t ht htη
  have hp (z : Circle) : (P z : S3) ≠ (b : S3) := by
    rw [hTubeMap z]
    exact push_off_omits_actual_pole K t ht (htη.trans_le (hηε.trans hTube)) z (p z)
  obtain ⟨hkPole,hpPole,hdis,D,HD,hD,hdc⟩ :=
    actual_suspension K P hSmooth hp C J hJ hJfiber hCJ
  exact ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    L,hL,hRoot,hOut,hd,R,hR,hFactor,hDegree,C,H,hHom,hCone,hCDegree,
    J,hJ,hJread,hJfiber,hJheight,hCJ,hkPole,hpPole,hdis,D,HD,hD,hdc.trans hCDegree⟩

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryConeHasItsActualGaussSuspension
