import KnotHolonomy.ProofExecution20261113.OriginalGaussFillingReadsItsActualOrientedProductRim
import KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree
import KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualRadialRim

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

namespace KnotHolonomy.ProofExecution20261113.OriginalGaussFillingReadsItsActualBoundaryCone

private def leftRadius (u : unitInterval) : ℝ := min 1 (2 * (1 - (u : ℝ)))
private def rightRadius (u : unitInterval) : ℝ := min 1 (2 * (u : ℝ))

private theorem radii_read (u : unitInterval) :
    0 ≤ leftRadius u ∧ 0 ≤ rightRadius u ∧
      max (leftRadius u) (rightRadius u) = 1 ∧
      rightRadius u - leftRadius u = 2 * (u : ℝ) - 1 := by
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · have hl : leftRadius u = 1 := min_eq_left (by linarith)
    have hr : rightRadius u = 2 * (u : ℝ) := min_eq_right (by linarith)
    rw [hl, hr]
    exact ⟨zero_le_one, by linarith [u.property.1],
      max_eq_left (by linarith), by ring⟩
  · have hl : leftRadius u = 2 * (1 - (u : ℝ)) := min_eq_right (by linarith)
    have hr : rightRadius u = 1 := min_eq_left (by linarith)
    rw [hl, hr]
    exact ⟨by linarith [u.property.2], zero_le_one,
      max_eq_right (by linarith), by ring⟩

private theorem left_zero (u : unitInterval) : leftRadius u = 0 ↔ u = 1 := by
  constructor
  · intro h
    apply Subtype.ext
    change (u : ℝ) = 1
    unfold leftRadius at h
    rw [min_def] at h
    split at h
    · norm_num at h
    · linarith
  · intro h
    subst u
    norm_num [leftRadius]

private theorem right_zero (u : unitInterval) : rightRadius u = 0 ↔ u = 0 := by
  constructor
  · intro h
    apply Subtype.ext
    change (u : ℝ) = 0
    unfold rightRadius at h
    rw [min_def] at h
    split at h
    · norm_num at h
    · linarith
  · intro h
    subst u
    norm_num [rightRadius]

private abbrev ClockDomain := unitInterval × (Circle × Circle)

private def clockPair (q : ClockDomain) : ProductDiskSpace :=
  (leftRadius q.1 • circlePoint q.2.1, rightRadius q.1 • circlePoint q.2.2)

private theorem clock_norm_first (q : ClockDomain) :
    ‖(clockPair q).1‖ = leftRadius q.1 := by
  rw [clockPair, norm_smul, Real.norm_of_nonneg (radii_read q.1).1, circlePoint_norm, mul_one]

private theorem clock_norm_second (q : ClockDomain) :
    ‖(clockPair q).2‖ = rightRadius q.1 := by
  rw [clockPair, norm_smul, Real.norm_of_nonneg (radii_read q.1).2.1, circlePoint_norm, mul_one]

private theorem clock_on_rim (q : ClockDomain) : ‖clockPair q‖ = 1 := by
  rw [Prod.norm_def, clock_norm_first, clock_norm_second]
  exact (radii_read q.1).2.2.1

private theorem continuous_clock_pair : Continuous clockPair := by
  have hu : Continuous fun q : ClockDomain => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hl : Continuous fun q : ClockDomain => leftRadius q.1 :=
    continuous_const.min (continuous_const.mul (continuous_const.sub hu))
  have hr : Continuous fun q : ClockDomain => rightRadius q.1 :=
    continuous_const.min (continuous_const.mul hu)
  have hz : Continuous fun q : ClockDomain => circlePoint q.2.1 :=
    KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.continuous.comp
      (continuous_fst.comp continuous_snd)
  have hw : Continuous fun q : ClockDomain => circlePoint q.2.2 :=
    KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.continuous.comp
      (continuous_snd.comp continuous_snd)
  exact (hl.smul hz).prodMk (hr.smul hw)

private def clockMap : C(ClockDomain,ProductDiskRim) :=
  ⟨fun q => ⟨clockPair q,clock_on_rim q⟩,
    continuous_clock_pair.subtype_mk clock_on_rim⟩

private theorem circle_radial_read (y : E2) :
    ∃ z : Circle, ‖y‖ • circlePoint z = y := by
  by_cases h : y = 0
  · exact ⟨1, by simp [h]⟩
  · have hn : 0 < ‖y‖ := norm_pos_iff.mpr h
    have hnorm : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    obtain ⟨z,hz⟩ := exists_circlePoint_of_norm_eq_one (‖y‖⁻¹ • y) hnorm
    exact ⟨z,by rw [hz,smul_smul,mul_inv_cancel₀ hn.ne',one_smul]⟩

private theorem clock_is_surjective : Surjective clockMap := by
  intro y
  let r : ℝ := ‖y.1.1‖
  let s : ℝ := ‖y.1.2‖
  have hmax : max r s = 1 := y.2
  have hle : r ≤ 1 ∧ s ≤ 1 := max_le_iff.mp hmax.le
  have hnonr : 0 ≤ r := norm_nonneg _
  have hnons : 0 ≤ s := norm_nonneg _
  let u : unitInterval := ⟨(s-r+1)/2,⟨by linarith [hle.1],by linarith [hle.2]⟩⟩
  have hrad : leftRadius u = r ∧ rightRadius u = s := by
    rcases le_total r s with h | h
    · have hs : s = 1 := (max_eq_right h).symm.trans hmax
      have hlv : 2 * (1 - (u : ℝ)) = r := by
        change 2 * (1 - ((s-r+1)/2)) = r
        rw [hs]
        ring
      have hrv : 2 * (u : ℝ) = 2-r := by
        change 2 * ((s-r+1)/2) = 2-r
        rw [hs]
        ring
      constructor
      · rw [leftRadius,hlv,min_eq_right hle.1]
      · rw [rightRadius,hrv,min_eq_left (by linarith [hle.1]),hs]
    · have hr : r = 1 := (max_eq_left h).symm.trans hmax
      have hlv : 2 * (1 - (u : ℝ)) = 2-s := by
        change 2 * (1 - ((s-r+1)/2)) = 2-s
        rw [hr]
        ring
      have hrv : 2 * (u : ℝ) = s := by
        change 2 * ((s-r+1)/2) = s
        rw [hr]
        ring
      constructor
      · rw [leftRadius,hlv,min_eq_left (by linarith [hle.2]),hr]
      · rw [rightRadius,hrv,min_eq_right hle.2]
  obtain ⟨z,hz⟩ := circle_radial_read y.1.1
  obtain ⟨v,hv⟩ := circle_radial_read y.1.2
  refine ⟨(u,z,v),Subtype.ext ?_⟩
  change (leftRadius u • circlePoint z,rightRadius u • circlePoint v) = y.1
  rw [hrad.1,hrad.2,hz,hv]

private theorem clock_quotient : IsQuotientMap clockMap :=
  Topology.IsQuotientMap.of_surjective_continuous clock_is_surjective clockMap.continuous

private theorem clock_same_fiber (q p : ClockDomain) :
    clockMap q = clockMap p ↔
      q.1 = p.1 ∧ (q.1 = 1 ∨ q.2.1 = p.2.1) ∧ (q.1 = 0 ∨ q.2.2 = p.2.2) := by
  constructor
  · intro he
    have he' := congrArg Subtype.val he
    change clockPair q = clockPair p at he'
    have hL : leftRadius q.1 = leftRadius p.1 :=
      (clock_norm_first q).symm.trans
        ((congrArg (fun y : ProductDiskSpace => ‖y.1‖) he').trans (clock_norm_first p))
    have hR : rightRadius q.1 = rightRadius p.1 :=
      (clock_norm_second q).symm.trans
        ((congrArg (fun y : ProductDiskSpace => ‖y.2‖) he').trans (clock_norm_second p))
    have hu : q.1 = p.1 := by
      apply Subtype.ext
      linarith [(radii_read q.1).2.2.2,(radii_read p.1).2.2.2]
    refine ⟨hu, ?_, ?_⟩
    · by_cases h : leftRadius q.1 = 0
      · exact Or.inl ((left_zero _).mp h)
      · right
        apply KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective
        have hp := congrArg Prod.fst he'
        change leftRadius q.1 • circlePoint q.2.1 =
          leftRadius p.1 • circlePoint p.2.1 at hp
        rw [← hL] at hp
        have hinv := congrArg (fun y : E2 => (leftRadius q.1)⁻¹ • y) hp
        simpa only [smul_smul,inv_mul_cancel₀ h,one_smul] using hinv
    · by_cases h : rightRadius q.1 = 0
      · exact Or.inl ((right_zero _).mp h)
      · right
        apply KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective
        have hp := congrArg Prod.snd he'
        change rightRadius q.1 • circlePoint q.2.2 =
          rightRadius p.1 • circlePoint p.2.2 at hp
        rw [← hR] at hp
        have hinv := congrArg (fun y : E2 => (rightRadius q.1)⁻¹ • y) hp
        simpa only [smul_smul,inv_mul_cancel₀ h,one_smul] using hinv
  · rintro ⟨hu,hz,hw⟩
    apply Subtype.ext
    change clockPair q = clockPair p
    apply Prod.ext
    · change leftRadius q.1 • circlePoint q.2.1 =
        leftRadius p.1 • circlePoint p.2.1
      rw [← hu]
      rcases hz with h | h
      · simp only [(left_zero _).mpr h,zero_smul]
      · rw [h]
    · change rightRadius q.1 • circlePoint q.2.2 =
        rightRadius p.1 • circlePoint p.2.2
      rw [← hu]
      rcases hw with h | h
      · simp only [(right_zero _).mpr h,zero_smul]
      · rw [h]



theorem the_original_gauss_filling_reads_its_actual_join_quotient :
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
                              (min 1 (2 * (q.1 : ℝ))) • ((P q.2.2 : S3) : E4)) := by
  intro m hm x hx ν ell hν hνx K d F b
  obtain ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,hEvery⟩ :=
    the_original_gauss_filling_reads_its_actual_boundary_cone
      m hm x hx ν ell hν hνx d
  refine ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,?_⟩
  intro t ht htη
  obtain ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    L,hL,hRoot,hOut,hd,R,hR,hFactor,hDegree,C,H,hHom,hCone,hJoin,hCDegree⟩ :=
    hEvery t ht htη
  refine ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    L,hL,hRoot,hOut,hd,R,hR,hFactor,hDegree,C,H,hHom,hCone,hCDegree,
    clockMap,clock_quotient,fun _ => rfl,clock_same_fiber,?_,?_⟩
  · intro q
    change ‖(clockPair q).2‖ - ‖(clockPair q).1‖ = _
    rw [clock_norm_first,clock_norm_second]
    exact (radii_read q.1).2.2.2
  · intro q
    exact hJoin (leftRadius q.1) (rightRadius q.1) q.2.1 q.2.2
      (radii_read q.1).1 (radii_read q.1).2.1 (clock_on_rim q)

end KnotHolonomy.ProofExecution20261113.OriginalGaussFillingReadsItsActualBoundaryCone
