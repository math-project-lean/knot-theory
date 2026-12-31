import KnotHolonomy.ProofExecution20261113.OriginalNorthGaussReadsItsActualSpatialClock
import KnotHolonomy.ProofExecution20261113.OriginalDiskNorthGaussMapRetainsItsExactOutwardClass
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaussMapHasItsExactIntegerDegree
import KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateAddsOnItsActualComplement
import KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateDescendsToItsActualBasedGroup
import KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussNegativePhysicalRay
import KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussPrimitiveClass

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
private theorem OriginalDiskNorthGaussMapRetainsItsExactOutwardClass_locally_path_connected (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
attribute [local instance] OriginalDiskNorthGaussMapRetainsItsExactOutwardClass_locally_path_connected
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

open KnotHolonomy.ProofExecution20261113.OriginalGaussSuspensionReadsItsActualOrderedTorus

open CategoryTheory

open KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.ProofExecution20261113.OriginalGaussTargetBoundaryUsesItsFixedOutwardCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree (targetGenerator)
open DifferentialGeometry.Topology


open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle (torus2ClassZ)
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass (homotopyEquivHnZLinearEquiv)
open KnotHolonomy.ProofContracts20261013.Classical (gaussCoordinate)
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateAddsOnItsActualComplement
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateDescendsToItsActualBasedGroup
open KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussNegativePhysicalRay
open KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussPrimitiveClass
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaussMapHasItsExactIntegerDegree
open KnotHolonomy.ProofExecution20261113.OriginalDiskNorthGaussMapRetainsItsExactOutwardClass
open KnotHolonomy.ProofExecution20261113.OriginalNorthGaussReadsItsActualSpatialClock
open KnotHolonomy.Family.DoubleTwistComplementCover (coverBasePoint)
open KnotHolonomy.Family.DoubleTwistComplementInfinity
open KnotHolonomy.Family.DoubleTwistComplementPushout (positiveBoundaryGroupEquiv)
open KnotHolonomy.Family.DoubleTwistCutMeridians (planeSpatialMap planeSpatialMap_base)
open KnotHolonomy.Topology.FourPuncturedPlane (meridianLoop)
open KnotHolonomy.Family.DoubleTwistCurve (circleCurve)
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskNorthGaussReadsItsActualMeridianCharacter

private abbrev Ec := TargetLinkingGaussMap.E3

end KnotHolonomy.ProofExecution20261113.OriginalDiskNorthGaussReadsItsActualMeridianCharacter

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskNorthGaussReadsItsActualMeridianCharacter

private abbrev EClock : Torus ≃ₜ ExactTorus :=
  let h := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  h.prodCongr h
private abbrev IClock : C(Torus,ExactTorus) := ⟨EClock,EClock.continuous⟩
private abbrev signCorrection : ℤ := SignType.sign (LinearMap.det
  OrientedSphereChart.euclideanCoordinateCorrection.toContinuousLinearEquiv.toLinearMap)
local notation "tr" => FundamentalGroup.fundamentalGroupMulEquivOfPath

private theorem determinant_unit : signCorrection.natAbs = 1 := by
  let D := LinearMap.det OrientedSphereChart.euclideanCoordinateCorrection.toContinuousLinearEquiv.toLinearMap
  have hD : D ≠ 0 := OrientedSphereChart.euclideanCoordinateCorrection.toLinearEquiv.isUnit_det'.ne_zero
  change (↑(SignType.sign D) : ℤ).natAbs = 1
  rcases lt_or_gt_of_ne hD with h | h
  · simp [SignType.sign, h, not_lt.mpr h.le]
  · simp [SignType.sign, h]

private theorem the_actual_character_scale (m : ℕ) :
    let K := positiveRepresentative m
    let L := actualComplementGaussCharacter m
    let a := (L (complementMeridian K)).toAdd
    a.natAbs = 1 ∧ ∀ g : ComplementGroup K, (L g).toAdd = a * (actualIntegerMap m g).toAdd := by
  intro K L a
  have hu := (original_based_meridian_negative_ray_unique m).2.2.2
  have hn := (original_based_meridian_same_class_primitive m).1
  have ha : a.natAbs = 1 := by
    change ((actualComplementGaussCharacter m) (complementMeridian (positiveRepresentative m))).toAdd.natAbs = 1
    rw [hu]
    change (gaussCoordinate (orderedGauss m _)).natAbs = 1
    rcases hn with hp | hn
    · rw [hp]
      decide
    · rw [hn]
      decide
  refine ⟨ha, ?_⟩
  let U := Abelianization.lift L
  let A := actualAbelianization m
  let F := U.comp A.symm.toMonoidHom
  have hF (g : ComplementGroup K) : F (actualIntegerMap m g) = L g := by
    change U (A.symm (A (Abelianization.of g))) = _
    rw [MulEquiv.symm_apply_apply, Abelianization.lift_apply_of]
  have hOne : F (Multiplicative.ofAdd (1 : ℤ)) = L (complementMeridian K) := by
    rw [← actualIntegerMap_meridian m]
    exact hF _
  intro g
  let v := (actualIntegerMap m g).toAdd
  have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ v = actualIntegerMap m g := by
    apply Multiplicative.toAdd.injective
    change v • (1 : ℤ) = v
    rw [Int.zsmul_eq_mul, mul_one]
  have h : (L g).toAdd = v * a := by
    rw [← hF g, ← hpow, map_zpow, hOne]
    change v • a = _
    rw [Int.zsmul_eq_mul]
  simpa only [v, mul_comm] using h

private theorem original_cycle_coordinate_is_unit (m : ℕ)
    (e : ℤ ≃ₗ[ℤ] integralSingularHomology 2 ExactTorus) :
    let z := integralSingularHomologyMap 2 IClock torus2ClassZ
    let a := e.symm z
    a.natAbs = 1 ∧ z = a • e 1 := by
  intro z a
  let H := homotopyEquivHnZLinearEquiv 2 EClock.toHomotopyEquiv
  have hz : H torus2ClassZ = z := rfl
  let γ := ((meridianLoop 0).map (planeSpatialMap m).continuous).cast
    (planeSpatialMap_base m).symm (planeSpatialMap_base m).symm
  let F := orderedGauss m γ
  let U := sphere2EquatorCoordinatesZ.toLinearMap.comp
    ((integralSingularHomologyMap 2 F).comp H.symm.toLinearMap)
  have hU : U z = gaussCoordinate F := by
    change sphere2EquatorCoordinatesZ (integralSingularHomologyMap 2 F (H.symm z)) = _
    rw [← hz, H.symm_apply_apply]
    rfl
  have hclass : z = a • e 1 := by
    calc
      z = e a := (e.apply_symm_apply z).symm
      _ = e (a • (1 : ℤ)) := by rw [Int.zsmul_eq_mul,mul_one]
      _ = a • e 1 := map_zsmul e a (1 : ℤ)
  refine ⟨?_,hclass⟩
  have hnum : (U z).natAbs = 1 := by
    rw [hU]
    rcases (original_based_meridian_same_class_primitive m).1 with h | h
    · change gaussCoordinate F = 1 at h
      rw [h]
      decide
    · change gaussCoordinate F = -1 at h
      rw [h]
      decide
  rw [hclass, map_zsmul, Int.zsmul_eq_mul, Int.natAbs_mul] at hnum
  exact Nat.dvd_one.mp ⟨(U (e 1)).natAbs,hnum.symm⟩

private theorem actual_character_reads_loop (m : ℕ)
    (γ : Path (coverBasePoint m) (coverBasePoint m)) :
    actualComplementGaussCharacter m (positiveBoundaryGroupEquiv m (FundamentalGroup.fromPath ⟦γ⟧)) =
    Multiplicative.ofAdd (gaussCoordinate (orderedGauss m γ)) := by
  unfold actualComplementGaussCharacter
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  rfl

/-- The same physical radial disk push-off: the original spatial complement
character reads the actual north H₂ image, including the normalized meridian
scale; each retained sign is attached to its actual independently defined map. -/
theorem the_same_disk_north_degree_reads_its_original_peripheral_character :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (_hx : x ∈ spectralParameters m)
    (ν ell : ℕ) (_hν : 0 < (ν : ℝ)) (_hνx : (ν : ℝ) * x.val = (ell : ℝ)),
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ d : ImmersedDisk K,
      let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
      let h := AddCircle.homeomorphCircle (T := 1) one_ne_zero
      let c : C(Torus, ExactTorus) := ⟨h.prodCongr h,(h.prodCongr h).continuous⟩
      let sig : ℤ := SignType.sign (LinearMap.det
        OrientedSphereChart.euclideanCoordinateCorrection.toContinuousLinearEquiv.toLinearMap)
      let L := actualComplementGaussCharacter m
      let mu := (L (complementMeridian K)).toAdd
      let n : ℤ := 2 * ((positiveDoublePointCount d : ℤ) - (negativeDoublePointCount d : ℤ))
      ∃ (p : C(Circle,Circle)) (j : ℤ) (η g : ℝ) (G : ℝ → E2 → E4),
        0 < η ∧ η ≤ r0 m hm ∧ g ≠ 0 ∧ G 0 = d.map ∧
        sig.natAbs = 1 ∧ mu.natAbs = 1 ∧
        ∀ t : ℝ, 0 < t → t < η →
          ∃ (P : C(Circle,Complement K)) (wP : Path b (P 1))
            (J : C(JoinClock,ProductDiskRim)) (pin : C(ProductDiskRim,ActualSusp))
            (Γnorth : C(ExactTorus,Sphere2)),
            (∀ z, (P z : S3) = tubeMap K (z,t • circlePoint (p z))) ∧
            (∀ z, G t (circlePoint z) = ((P z : S3) : E4)) ∧
            (∀ z, (P z : S3) ≠ SphereChart.northPole) ∧
            (FundamentalGroup.fundamentalGroupMulEquivOfPath wP).symm (FundamentalGroup.map P 1 positiveClass) = correctedComplementLongitude K (-j) ∧
            orderedPoleGaussIntegral K (b : S3) (fun z => (P z : S3)) = g * ((correctionInteger m + j : ℤ) : ℝ) ∧
            (∀ q : JoinClock, (J q : ProductDiskSpace) =
              ((min 1 (2 * (1 - (q.1 : ℝ)))) • circlePoint q.2.1,
                (min 1 (2 * (q.1 : ℝ))) • circlePoint q.2.2)) ∧
            (∀ q, pin (J q) = suspend q) ∧
            (∀ q : ExactTorus, (Γnorth q : Ec) =
              ‖SphereChart.euclideanCoordinates
                (rotatedChartInverse SphereChart.northPole (K q.1) -
                  rotatedChartInverse SphereChart.northPole (P q.2 : S3))‖⁻¹ •
              SphereChart.euclideanCoordinates
                (rotatedChartInverse SphereChart.northPole (K q.1) -
                  rotatedChartInverse SphereChart.northPole (P q.2 : S3))) ∧
            ∃ e : ℤ ≃ₗ[ℤ] integralSingularHomology 2 ExactTorus,
              let τ := lowerFirstTorusBoundary (integralSingularHomologyMap 3 pin orderedProductRimClass)
              let a := e.symm (integralSingularHomologyMap 2 c torus2ClassZ)
              let outwardCoordinate := fixedOutwardTargetCoordinates targetGenerator
              e 1 = τ ∧ a.natAbs = 1 ∧ outwardCoordinate.natAbs = 1 ∧
              integralSingularHomologyMap 2 c torus2ClassZ = a • τ ∧
              sphere2EquatorCoordinatesZ (integralSingularHomologyMap 2 Γnorth τ) = n * outwardCoordinate ∧
              (L ((FundamentalGroup.fundamentalGroupMulEquivOfPath wP).symm (FundamentalGroup.map P 1 positiveClass))).toAdd =
                -sig * (a * (n * outwardCoordinate)) ∧
              mu * (correctionInteger m + j) = -sig * (a * (n * outwardCoordinate)) ∧
              (correctionInteger m + j).natAbs = n.natAbs := by
  intro m hm x _hx ν ell _hν _hνx K d b h c sig L mu n
  obtain ⟨_Q,p,j,_hQ,_B,_hRef,_hBNF,_k,g,_ε,η,G,_hk,hg,_hε,_hTube,hR0,hη,hηε,hG0,_γ,ρ,hρ,_hCore,hEvery⟩ :=
    the_same_original_disk_push_off_transfers_its_exact_gauss_class_to_north m hm x _hx ν ell _hν _hνx d
  obtain ⟨η',_p',hη',_hηR',hEvery'⟩ :=
    the_same_physical_gauss_map_multiplies_on_the_primitive_torus_basis m hm x _hx ν ell _hν _hνx d
  obtain ⟨hMu,hScale⟩ := the_actual_character_scale m
  refine ⟨p,j,min η η',g,G,lt_min hη hη',(min_le_left _ _).trans (hηε.trans hR0),hg,hG0,
    determinant_unit,hMu,?_⟩
  intro t ht htη
  obtain ⟨_aP,P,wP,_hout,_hSmooth,hTubeMap,hPath,hG,hLong,hReal,J,_hJ,hJRead,pi,_hpi,hpiRead,hTau,
    _Γ,Γnorth,_hΓ,hΓnorth,_hHom,_hSame,_hCls,hInt,hω,_hArea,_hAreaNorth⟩ :=
    hEvery t ht (htη.trans_le (min_le_left _ _))
  obtain ⟨_P',J',pin',_Γ',_hP',_hJ',_hpin',hJRead',hPinRead',_hΓ',e,he,_hMap⟩ :=
    hEvery' t ht (htη.trans_le (min_le_right _ _))
  let τ := lowerFirstTorusBoundary (integralSingularHomologyMap 3 pi orderedProductRimClass)
  have heτ : e 1 = τ := he.trans (hTau J' pin' (fun q => (hJRead' q).trans (hJRead q).symm)
    (fun q => congrArg Subtype.val (hPinRead' q)))
  have hPnorth (z : Circle) : (P z : S3) ≠ SphereChart.northPole := by
    have hb := hPath 1 z
    rw [Path.target] at hb
    change ρ ≤ dist SphereChart.northPole (P z : S3) at hb
    intro hz
    rw [hz,dist_self] at hb
    exact (not_le_of_gt hρ) hb
  obtain ⟨γ',F,hF,hFval,hAccess⟩ :=
    the_north_push_off_reads_the_original_based_spatial_gauss m P hPnorth Γnorth hΓnorth
  have hFeq : F = orderedGauss m γ' := by
    apply ContinuousMap.ext
    intro q
    apply Subtype.ext
    exact hF q
  let a := e.symm (integralSingularHomologyMap 2 c torus2ClassZ)
  obtain ⟨ha,hSource⟩ := original_cycle_coordinate_is_unit m e
  have hSource' : integralSingularHomologyMap 2 c torus2ClassZ = a • τ := by
    change integralSingularHomologyMap 2 c torus2ClassZ = a • e 1 at hSource
    rw [heτ] at hSource
    exact hSource
  have hχ := (hAccess L wP).symm.trans (actual_character_reads_loop m γ')
  have hRead : (L ((tr wP).symm (FundamentalGroup.map P 1 positiveClass))).toAdd =
      -sig * (a * (n * fixedOutwardTargetCoordinates targetGenerator)) := by
    have hInt' := congrArg Multiplicative.toAdd hχ
    change (L ((tr wP).symm (FundamentalGroup.map P 1 positiveClass))).toAdd =
      gaussCoordinate (orderedGauss m γ') at hInt'
    rw [hInt', ← hFeq, hFval, hSource', map_zsmul, map_zsmul, Int.zsmul_eq_mul, hInt]
  have hSlope : (actualIntegerMap m ((tr wP).symm (FundamentalGroup.map P 1 positiveClass))).toAdd =
      correctionInteger m + j := by
    rw [hLong, integerMap_corrected_longitude K (actualIntegerMap m) (actualIntegerMap_meridian m)]
    change -(-j) + correctionInteger m = _
    rw [neg_neg, add_comm]
  have hSigned : mu * (correctionInteger m + j) =
      -sig * (a * (n * fixedOutwardTargetCoordinates targetGenerator)) := by
    rw [← hSlope, ← hScale]
    exact hRead
  have hUnsigned : (correctionInteger m + j).natAbs = n.natAbs := by
    have hNat := congrArg Int.natAbs hSigned
    change a.natAbs = 1 at ha
    change mu.natAbs = 1 at hMu
    have hSig : sig.natAbs = 1 := determinant_unit
    simpa only [Int.natAbs_mul, Int.natAbs_neg, hMu, hSig, ha, hω, one_mul, mul_one] using hNat
  refine ⟨P,wP,J,pi,Γnorth,hTubeMap,hG,hPnorth,hLong,hReal.1,hJRead,?_,hΓnorth,
    e,heτ,ha,hω,hSource',hInt,hRead,hSigned,hUnsigned⟩
  intro q
  exact Subtype.ext (hpiRead q)

end KnotHolonomy.ProofExecution20261113.OriginalDiskNorthGaussReadsItsActualMeridianCharacter
