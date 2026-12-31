import KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualLocalIntersectionDegrees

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
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.Dots.Development.SphereIntegration hiding E4
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
open KnotHolonomy.ProofExecution20261113
open OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
open OriginalPhysicalSourceFlatClassificationIncludesTheTrueGaugeEquation
open OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue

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
open KnotHolonomy.ProofExecution20261113
open OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency
open OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors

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

set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 1240000
set_option maxRecDepth 19000
open private the_original_ordered_determinants_read_twice_the_signed_image_count
  from KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualLocalIntersectionDegrees

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskClockPersistsToItsSameLocalIntersection

private theorem clockAndProperFilling :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (_ : x ∈ spectralParameters m)
    (ν ell : ℕ) (_ : 0 < (ν : ℝ)) (_ : (ν : ℝ) * x.val = (ell : ℝ)),
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ d : ImmersedDisk K,
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
    ∃ (Q : Circle → E2 →L[ℝ] E2) (p : C(Circle,Circle)) (j : ℤ) (θ : C(unitInterval,ℝ)),
      let v := Q 1 (circlePoint 1)
      ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q ∧
      (∀ z : Circle, Bijective (Q z) ∧
        ∀ u : E2, F (circlePoint z) (Q z u) = normalDirectionsCLM K z u) ∧
      v ≠ 0 ∧ p 1 = 1 ∧ θ 0 = 0 ∧ θ 1 = j • (2 * Real.pi) ∧
      (∀ t : unitInterval, Circle.exp (θ t) = p (positiveLoop t)) ∧
      (∀ z : Circle, circlePoint (p z) = ‖(Q z).inverse v‖⁻¹ • (Q z).inverse v) ∧
      ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
        let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
        (B true).val.val = (referenceB m hm x.val).form ∧
        ASDReference.BoundaryNormalForm ν ell bd ∧
        ∃ (k g ε : ℝ) (G : ℝ → E2 → E4),
          k ≠ 0 ∧ g ≠ 0 ∧ 0 < ε ∧ ε ≤ tubeRadius K ∧ ε ≤ r0 m hm ∧
          G 0 = d.map ∧
          (∀ y ∈ closedD2, ContDiffAt ℝ ∞ (fun z : ℝ × E2 => G z.1 z.2) (0,y)) ∧
          (∀ y ∈ closedD2, ∃ w : E4, HasDerivAt (fun t => G t y) w 0 ∧
            w ∉ LinearMap.range (fderiv ℝ d.map y).toLinearMap) ∧
          (∀ y z : E2, Matrix.det (fun i j =>
            (![fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (y,z) (basis2 0,0),
               fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (y,z) (basis2 1,0),
               fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (y,z) (0,basis2 0),
               fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (y,z) (0,basis2 1)] :
              Fin 4 → E4) j i) = doublePointDeterminant d.map y z) ∧
          ∀ r : ℝ, 0 < r → r < ε →
            ∃ (a : ℝ) (P : C(Circle,Complement K)) (wP : Path b (P 1)),
              outwardClockRadius K a = r ∧
              (∀ y ∈ closedD2, ContDiffAt ℝ ∞ (G r) y ∧ ‖G r y‖ ≤ 1 ∧
                (‖G r y‖ = 1 ↔ ‖y‖ = 1)) ∧
              (∀ y ∈ interiorD2, G r y ≠ d.map y) ∧
              (∀ y ∈ closedD2, ∀ z ∈ closedD2, (‖y‖ = 1 ∨ ‖z‖ = 1) →
                d.map y - G r z ≠ 0) ∧
              ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (P z : S3)) ∧
              (∀ z, (P z : S3) = tubeMap K (z,r • circlePoint (p z))) ∧
              (∀ z, G r (circlePoint z) = ((P z : S3) : E4)) ∧
              (∀ t : unitInterval, ((wP t : S3) : E4) =
                (Real.sqrt (1+‖(r+(1-(t : ℝ))*(tubeRadius K-r)) • circlePoint 1‖^2))⁻¹ •
                  (d.map (circlePoint 1) +
                    F (circlePoint 1) (Q 1 ((r+(1-(t : ℝ))*(tubeRadius K-r)) • circlePoint 1)))) ∧
              (FundamentalGroup.fundamentalGroupMulEquivOfPath wP).symm
                (FundamentalGroup.map P 1 positiveClass) = correctedComplementLongitude K (-j) ∧
              let Gp := orderedPoleGaussIntegral K (b : S3) (fun z => (P z : S3))
              Gp = g * ((correctionInteger m + j : ℤ) : ℝ) ∧
              outwardRealPeriod K j a (bd true).val = (-(x.val*(2*Real.pi))/k)*Gp ∧
              (outwardRealPeriod K j a (bd true).val = 0 ↔ -j = correctionInteger m) := by
  intro m hm x hx ν ell hν hνx K d F b
  obtain ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hB,hBNF,_hLine,_hInc,_hFlat,
    k,g,ε,hk,hg,hε,hTube,hR0,hsmall⟩ :=
      same_disk_push_off_reads_the_original_selected_period_at_its_signed_slope.{0} m hm x hx
        ν ell hν hνx d
  obtain ⟨G,hG0,hGJoint,hG,hVelocity,_hDerivative,hDet⟩ :=
    the_actual_disk_frame_graph_has_a_proper_same_disk_filling d Q p
      (fun z => (hQ z).1) (fun z => (hQ z).2) hphase
  refine ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hB,hBNF,k,g,min ε (1/4),G,hk,hg,lt_min hε (by norm_num),
    (min_le_left _ _).trans hTube,(min_le_left _ _).trans hR0,hG0,hGJoint,hVelocity,hDet,?_⟩
  intro r hr hsmall'
  obtain ⟨a,_J,_w,P,wP,ha,_hJ,hw,hwP,hPS,hPT,hPF,hClass,_hGaussJ,hGauss,
    hPeriod,hZero⟩ := hsmall r hr (hsmall'.trans_le (min_le_left _ _))
  obtain ⟨hProper,hDiagonal,hRim⟩ :=
    hG r hr (hsmall'.trans_le (min_le_right _ _))
  obtain ⟨hBoundary,hDisjoint⟩ := hRim P hPF
  refine ⟨a,P,wP,ha,hProper,hDiagonal,?_,hPS,hPT,hBoundary,?_,hClass,hGauss,hPeriod,hZero⟩
  · intro y hy z hz hRim
    exact sub_ne_zero.mpr (hDisjoint y hy z hz hRim)
  · intro t
    exact (congrArg (fun q : S3 => (q : E4)) (hwP t)).trans (hw t)

private theorem clockAndLocalization :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (_hx : x ∈ spectralParameters m)
    (ν ell : ℕ) (_hν : 0 < (ν : ℝ)) (_hνx : (ν : ℝ) * x.val = (ell : ℝ)),
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ d : ImmersedDisk K,
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
    ∃ (Q : Circle → E2 →L[ℝ] E2) (p : C(Circle,Circle)) (j : ℤ) (θ : C(unitInterval,ℝ)),
      let v := Q 1 (circlePoint 1)
      ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q ∧
      (∀ z : Circle, Bijective (Q z) ∧
        ∀ u : E2, F (circlePoint z) (Q z u) = normalDirectionsCLM K z u) ∧
      v ≠ 0 ∧ p 1 = 1 ∧ θ 0 = 0 ∧ θ 1 = j • (2 * Real.pi) ∧
      (∀ t : unitInterval, Circle.exp (θ t) = p (positiveLoop t)) ∧
      (∀ z : Circle, circlePoint (p z) = ‖(Q z).inverse v‖⁻¹ • (Q z).inverse v) ∧
      ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
        let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
        (B true).val.val = (referenceB m hm x.val).form ∧
        ASDReference.BoundaryNormalForm ν ell bd ∧
        ∃ (k g ε : ℝ) (G : ℝ → E2 → E4),
          k ≠ 0 ∧ g ≠ 0 ∧ 0 < ε ∧ ε ≤ tubeRadius K ∧ ε ≤ r0 m hm ∧
          G 0 = d.map ∧
          (∀ y ∈ closedD2, ContDiffAt ℝ ∞ (fun z : ℝ × E2 => G z.1 z.2) (0,y)) ∧
          (∀ y ∈ closedD2, ∃ w : E4, HasDerivAt (fun t => G t y) w 0 ∧
            w ∉ LinearMap.range (fderiv ℝ d.map y).toLinearMap) ∧
          (∀ y z : E2, Matrix.det (fun i j =>
            (![fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (y,z) (basis2 0,0),
               fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (y,z) (basis2 1,0),
               fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (y,z) (0,basis2 0),
               fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (y,z) (0,basis2 1)] :
              Fin 4 → E4) j i) = doublePointDeterminant d.map y z) ∧
          ((orderedDoublePairs (closedDiskMap d.map)).Finite ∧
            ∃ εLoc > (0 : ℝ), εLoc ≤ ε ∧ ∃ δ > (0 : ℝ),
              (∀ t : ℝ, 0 < t → t < εLoc → ∀ y ∈ closedD2, ∀ z ∈ closedD2,
                dist y z < δ → d.map y ≠ G t z) ∧
              ∀ U : Set (E2 × E2), IsOpen U →
                (∀ p ∈ orderedDoublePairs (closedDiskMap d.map), closedPairCoe p ∈ U) →
                ∃ η > (0 : ℝ), η ≤ εLoc ∧ ∀ t : ℝ, 0 < t → t < η →
                  ∀ y ∈ closedD2, ∀ z ∈ closedD2,
                    d.map y = G t z → (y,z) ∈ U) ∧
          ∀ r : ℝ, 0 < r → r < ε →
            ∃ (a : ℝ) (P : C(Circle,Complement K)) (wP : Path b (P 1)),
              outwardClockRadius K a = r ∧
              (∀ y ∈ closedD2, ContDiffAt ℝ ∞ (G r) y ∧ ‖G r y‖ ≤ 1 ∧
                (‖G r y‖ = 1 ↔ ‖y‖ = 1)) ∧
              (∀ y ∈ interiorD2, G r y ≠ d.map y) ∧
              (∀ y ∈ closedD2, ∀ z ∈ closedD2, (‖y‖ = 1 ∨ ‖z‖ = 1) →
                d.map y - G r z ≠ 0) ∧
              ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (P z : S3)) ∧
              (∀ z, (P z : S3) = tubeMap K (z,r • circlePoint (p z))) ∧
              (∀ z, G r (circlePoint z) = ((P z : S3) : E4)) ∧
              (∀ t : unitInterval, ((wP t : S3) : E4) =
                (Real.sqrt (1+‖(r+(1-(t : ℝ))*(tubeRadius K-r)) • circlePoint 1‖^2))⁻¹ •
                  (d.map (circlePoint 1) +
                    F (circlePoint 1) (Q 1 ((r+(1-(t : ℝ))*(tubeRadius K-r)) • circlePoint 1)))) ∧
              (FundamentalGroup.fundamentalGroupMulEquivOfPath wP).symm
                (FundamentalGroup.map P 1 positiveClass) = correctedComplementLongitude K (-j) ∧
              let Gp := orderedPoleGaussIntegral K (b : S3) (fun z => (P z : S3))
              Gp = g * ((correctionInteger m + j : ℤ) : ℝ) ∧
              outwardRealPeriod K j a (bd true).val = (-(x.val*(2*Real.pi))/k)*Gp ∧
              (outwardRealPeriod K j a (bd true).val = 0 ↔ -j = correctionInteger m) := by
  intro m hm x _hx ν ell _hν _hνx K d F b
  obtain ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hB,hBNF,k,g,ε,G,hk,hg,hε,hTube,hR0,hG0,hGJoint,hVelocity,hDet,hRadius⟩ :=
    clockAndProperFilling m hm x _hx
      ν ell _hν _hνx d
  obtain ⟨hFinite,α,hα,δ,hδ,hSep,hLoc⟩ :=
    the_same_normal_push_off_collisions_localize d G hG0 hGJoint hVelocity
  refine ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hB,hBNF,k,g,ε,G,hk,hg,hε,hTube,hR0,hG0,hGJoint,
    hVelocity,hDet,⟨hFinite,min ε α,lt_min hε hα,min_le_left _ _,δ,hδ,?_,?_⟩,hRadius⟩
  · intro t ht htε y hy z hz hdist
    exact hSep t ht (htε.trans_le (min_le_right _ _)) y hy z hz hdist
  · intro U hU hCover
    obtain ⟨η,hη,hηα,hAll⟩ := hLoc U hU hCover
    refine ⟨min ε η,lt_min hε hη,min_le_min_left _ hηα,?_⟩
    intro t ht htη y hy z hz heq
    exact hAll t ht (htη.trans_le (min_le_right _ _)) y hy z hz heq

private theorem clockAndSignedRoots :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (_hx : x ∈ spectralParameters m)
    (ν ell : ℕ) (_hν : 0 < (ν : ℝ)) (_hνx : (ν : ℝ) * x.val = (ell : ℝ)),
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ d : ImmersedDisk K,
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
    ∃ (Q : Circle → E2 →L[ℝ] E2) (p : C(Circle,Circle)) (j : ℤ) (θ : C(unitInterval,ℝ)),
      let v := Q 1 (circlePoint 1)
      ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q ∧
      (∀ z : Circle, Bijective (Q z) ∧
        ∀ u : E2, F (circlePoint z) (Q z u) = normalDirectionsCLM K z u) ∧
      v ≠ 0 ∧ p 1 = 1 ∧ θ 0 = 0 ∧ θ 1 = j • (2 * Real.pi) ∧
      (∀ t : unitInterval, Circle.exp (θ t) = p (positiveLoop t)) ∧
      (∀ z : Circle, circlePoint (p z) = ‖(Q z).inverse v‖⁻¹ • (Q z).inverse v) ∧
      ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
        let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
        (B true).val.val = (referenceB m hm x.val).form ∧
        ASDReference.BoundaryNormalForm ν ell bd ∧
        ∃ (k g ε : ℝ) (G : ℝ → E2 → E4),
          k ≠ 0 ∧ g ≠ 0 ∧ 0 < ε ∧ ε ≤ tubeRadius K ∧ ε ≤ r0 m hm ∧
          G 0 = d.map ∧
          (∀ y ∈ closedD2, ContDiffAt ℝ ∞ (fun z : ℝ × E2 => G z.1 z.2) (0,y)) ∧
          (∀ y ∈ closedD2, ∃ w : E4, HasDerivAt (fun t => G t y) w 0 ∧
            w ∉ LinearMap.range (fderiv ℝ d.map y).toLinearMap) ∧
          (∀ y z : E2, Matrix.det (fun i j =>
            (![fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (y,z) (basis2 0,0),
               fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (y,z) (basis2 1,0),
               fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (y,z) (0,basis2 0),
               fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G 0 u.2) (y,z) (0,basis2 1)] :
              Fin 4 → E4) j i) = doublePointDeterminant d.map y z) ∧
          ((orderedDoublePairs (closedDiskMap d.map)).Finite ∧
            ∃ εLoc > (0 : ℝ), εLoc ≤ ε ∧ ∃ δ > (0 : ℝ),
              (∀ t : ℝ, 0 < t → t < εLoc → ∀ y ∈ closedD2, ∀ z ∈ closedD2,
                dist y z < δ → d.map y ≠ G t z) ∧
              ∀ U : Set (E2 × E2), IsOpen U →
                (∀ p ∈ orderedDoublePairs (closedDiskMap d.map), closedPairCoe p ∈ U) →
                ∃ η > (0 : ℝ), η ≤ εLoc ∧ ∀ t : ℝ, 0 < t → t < η →
                  ∀ y ∈ closedD2, ∀ z ∈ closedD2,
                    d.map y = G t z → (y,z) ∈ U) ∧
          (∃ εLoc > (0 : ℝ), εLoc ≤ ε ∧
            let CrossingIndex := {p // p ∈ orderedDoublePairs (closedDiskMap d.map)}
            let Det := fun (t : ℝ) (y : E2 × E2) =>
                Matrix.det (fun i j =>
                (![fderiv ℝ (fun u : (E2 × E2) => d.map u.1 - G t u.2) y (basis2 0,0),
                   fderiv ℝ (fun u : (E2 × E2) => d.map u.1 - G t u.2) y (basis2 1,0),
                   fderiv ℝ (fun u : (E2 × E2) => d.map u.1 - G t u.2) y (0,basis2 0),
                   fderiv ℝ (fun u : (E2 × E2) => d.map u.1 - G t u.2) y (0,basis2 1)] :
                    Fin 4 → E4) j i)
            ∃ η > (0 : ℝ), η ≤ εLoc ∧
              (∀ i : CrossingIndex, Det 0 (closedPairCoe i.1) = Det 0 (Prod.swap (closedPairCoe i.1))) ∧
              ∃ (U : CrossingIndex → Set (E2 × E2)) (r : CrossingIndex → ℝ → E2 × E2),
                Pairwise (fun i j => Disjoint (U i) (U j)) ∧
                (∀ i, IsOpen (U i) ∧ closedPairCoe i.1 ∈ U i ∧ r i 0 = closedPairCoe i.1 ∧
                  ContinuousAt (r i) 0 ∧ ∀ y ∈ U i,
                    y.1 ∈ interiorD2 ∧ y.2 ∈ interiorD2 ∧ y.1 ≠ y.2) ∧
                ∀ t : ℝ, 0 < t → t < η →
                  (∀ i, r i t ∈ U i ∧
                    (∀ y ∈ U i, d.map y.1 = G t y.2 ↔ y = r i t) ∧
                    0 < Det t (r i t) *
                      doublePointDeterminant d.map i.1.1 i.1.2) ∧
                  let C := {y : E2 × E2 // y.1 ∈ closedD2 ∧ y.2 ∈ closedD2 ∧ d.map y.1 = G t y.2}
                  ∃ e : CrossingIndex ≃ C,
                    (∀ i, (e i).1 = r i t) ∧
                    (∑ᶠ y : C, if 0 < Det t y.1 then (1 : ℤ) else -1) =
                      ∑ᶠ i : CrossingIndex, if 0 < doublePointDeterminant d.map i.1.1 i.1.2 then (1 : ℤ) else -1) ∧
          ∀ r : ℝ, 0 < r → r < ε →
            ∃ (a : ℝ) (P : C(Circle,Complement K)) (wP : Path b (P 1)),
              outwardClockRadius K a = r ∧
              (∀ y ∈ closedD2, ContDiffAt ℝ ∞ (G r) y ∧ ‖G r y‖ ≤ 1 ∧
                (‖G r y‖ = 1 ↔ ‖y‖ = 1)) ∧
              (∀ y ∈ interiorD2, G r y ≠ d.map y) ∧
              (∀ y ∈ closedD2, ∀ z ∈ closedD2, (‖y‖ = 1 ∨ ‖z‖ = 1) →
                d.map y - G r z ≠ 0) ∧
              ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (P z : S3)) ∧
              (∀ z, (P z : S3) = tubeMap K (z,r • circlePoint (p z))) ∧
              (∀ z, G r (circlePoint z) = ((P z : S3) : E4)) ∧
              (∀ t : unitInterval, ((wP t : S3) : E4) =
                (Real.sqrt (1+‖(r+(1-(t : ℝ))*(tubeRadius K-r)) • circlePoint 1‖^2))⁻¹ •
                  (d.map (circlePoint 1) +
                    F (circlePoint 1) (Q 1 ((r+(1-(t : ℝ))*(tubeRadius K-r)) • circlePoint 1)))) ∧
              (FundamentalGroup.fundamentalGroupMulEquivOfPath wP).symm
                (FundamentalGroup.map P 1 positiveClass) = correctedComplementLongitude K (-j) ∧
              let Gp := orderedPoleGaussIntegral K (b : S3) (fun z => (P z : S3))
              Gp = g * ((correctionInteger m + j : ℤ) : ℝ) ∧
              outwardRealPeriod K j a (bd true).val = (-(x.val*(2*Real.pi))/k)*Gp ∧
              (outwardRealPeriod K j a (bd true).val = 0 ↔ -j = correctionInteger m) := by
  intro m hm x hx ν ell hν hνx K d F b
  obtain ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hB,hBNF,k,g,ε,G,hk,hg,hε,hTube,hR0,hG0,hGJoint,hVelocity,hDet,hLoc,hRadius⟩ :=
    clockAndLocalization m hm x hx ν ell hν hνx d
  obtain ⟨hFinite,εLoc,hεLoc,hLocε,δ,hδ,hSep,hCover⟩ := hLoc
  have hDet0 (y : E2 × E2) :
      Matrix.det (fun i j =>
        (![fderiv ℝ (fun v : E2 × E2 => d.map v.1 - G 0 v.2) y (basis2 0,0),
           fderiv ℝ (fun v : E2 × E2 => d.map v.1 - G 0 v.2) y (basis2 1,0),
           fderiv ℝ (fun v : E2 × E2 => d.map v.1 - G 0 v.2) y (0,basis2 0),
           fderiv ℝ (fun v : E2 × E2 => d.map v.1 - G 0 v.2) y (0,basis2 1)] :
          Fin 4 → E4) j i) = doublePointDeterminant d.map y.1 y.2 := hDet y.1 y.2
  have hPersistence := the_actual_cross_sheet_roots_persist_exhaustively d G εLoc hεLoc
    hG0 hGJoint hDet0 hFinite hCover
  exact ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hB,hBNF,k,g,ε,G,hk,hg,hε,hTube,hR0,hG0,hGJoint,hVelocity,hDet,
    ⟨hFinite,εLoc,hεLoc,hLocε,δ,hδ,hSep,hCover⟩,⟨εLoc,hεLoc,hLocε,hPersistence⟩,hRadius⟩

theorem the_same_disk_clock_persists_to_its_local_intersection :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (_hx : x ∈ spectralParameters m)
      (ν ell : ℕ) (_hν : 0 < (ν : ℝ)) (_hνx : (ν : ℝ) * x.val = (ell : ℝ)),
      let K := OrientedDoubleTwistEmbedding.actualRepresentative m
      ∀ d : ImmersedDisk K,
      let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
      let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
      ∃ (Q : Circle → E2 →L[ℝ] E2) (p : C(Circle,Circle)) (j : ℤ) (θ : C(unitInterval,ℝ)),
        let v := Q 1 (circlePoint 1)
        ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q ∧
        (∀ z : Circle, Bijective (Q z) ∧
          ∀ u : E2, F (circlePoint z) (Q z u) = normalDirectionsCLM K z u) ∧
        v ≠ 0 ∧ p 1 = 1 ∧ θ 0 = 0 ∧ θ 1 = j • (2 * Real.pi) ∧
        (∀ t : unitInterval, Circle.exp (θ t) = p (positiveLoop t)) ∧
        (∀ z : Circle, circlePoint (p z) = ‖(Q z).inverse v‖⁻¹ • (Q z).inverse v) ∧
        ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
          let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
          (B true).val.val = (referenceB m hm x.val).form ∧
          ASDReference.BoundaryNormalForm ν ell bd ∧
          ∃ (k g ε η : ℝ) (G : ℝ → E2 → E4),
            k ≠ 0 ∧ g ≠ 0 ∧ 0 < ε ∧ ε ≤ tubeRadius K ∧ ε ≤ r0 m hm ∧
            0 < η ∧ η ≤ ε ∧ G 0 = d.map ∧
            ∀ t : ℝ, 0 < t → t < η →
              let CrossingIndex := {q // q ∈ orderedDoublePairs (closedDiskMap d.map)}
              let C := {y : E2 × E2 // y.1 ∈ closedD2 ∧ y.2 ∈ closedD2 ∧ d.map y.1 = G t y.2}
              let Det := fun (y : E2 × E2) =>
                Matrix.det (fun i j =>
                  (![fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G t u.2) y (basis2 0,0),
                     fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G t u.2) y (basis2 1,0),
                     fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G t u.2) y (0,basis2 0),
                     fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G t u.2) y (0,basis2 1)] :
                      Fin 4 → E4) j i)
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
                Finite C ∧
                (∃ e : CrossingIndex ≃ C, ∀ q, 0 < Det (e q).1 *
                  doublePointDeterminant d.map q.1.1 q.1.2) ∧
                (∑ᶠ y : C, if 0 < Det y.1 then (1 : ℤ) else -1) =
                  2 * ((positiveDoublePointCount d : ℤ) - (negativeDoublePointCount d : ℤ)) ∧
                ∀ y : C,
                  ∃ e : E4 ≃L[ℝ] (E2 × E2),
                    (∀ i : Fin 4, e (EuclideanSpace.single i 1) =
                      (![(basis2 0,0), (basis2 1,0), (0,basis2 0), (0,basis2 1)] :
                        Fin 4 → E2 × E2) i) ∧
                    ∃ (r : ℝ) (hr : 0 < r),
                      let W := Metric.ball (0 : E4) r
                      let V : Set W := {(⟨0, Metric.mem_ball_self hr⟩ : W)}ᶜ
                      (∀ v ∈ W, (y.1 + e v).1 ∈ interiorD2 ∧ (y.1 + e v).2 ∈ interiorD2) ∧
                      ∃ h : C(W,E4),
                        (∀ v : W, h v = d.map (y.1 + e (v : E4)).1 - G t (y.1 + e (v : E4)).2) ∧
                        ∃ hh : MapsTo h V ({0}ᶜ : Set E4),
                          integralRelativeHomologyMap 4 h hh =
                            (SignType.sign (Det y.1) : ℤ) • integralRelativeHomologyMap 4
                              (singularSubspaceInclusion W)
                              (neighborhoodPointComplement_mapsTo (0 : E4) W
                                (Metric.mem_ball_self hr)) := by
  intro m hm x hx ν ell hν hνx K d F b
  obtain ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hRef,hBNF,k,g,ε,G,hk,hg,hε,hTube,hR0,hG0,_hJoint,_hVelocity,_hZeroDet,
    hLoc,hRoots,hRadius⟩ :=
    clockAndSignedRoots
      m hm x hx ν ell hν hνx d
  obtain ⟨α,_hα,hαε,η,hη,hηα,_hSwap,U,r,_hDisjoint,hU,hPersist⟩ := hRoots
  refine ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηα.trans hαε,hG0,?_⟩
  intro t ht htη CrossingIndex C Det
  obtain ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,_hPath,hClass,hGauss⟩ :=
    hRadius t ht ((htη.trans_le hηα).trans_le hαε)
  obtain ⟨hReg,e,he,hSum⟩ := hPersist t ht htη
  have : Finite CrossingIndex := hLoc.1.to_subtype
  have hFinite : Finite C := Finite.of_injective e.symm e.symm.injective
  have hsign (i : CrossingIndex) :
      0 < Det (e i).1 * doublePointDeterminant d.map i.1.1 i.1.2 := by
    rw [he i]
    exact (hReg i).2.2
  refine ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    hFinite,⟨e,hsign⟩,hSum.trans (the_original_ordered_determinants_read_twice_the_signed_image_count d),?_⟩
  intro y
  let i := e.symm y
  have hi : (e i).1 = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
  have hyr : y.1 = r i t := hi.symm.trans (he i)
  have hyU : y.1 ∈ U i := hyr.symm ▸ (hReg i).1
  have hInterior := (hU i).2.2.2.2 y.1 hyU
  have hdet : Det y.1 ≠ 0 := by
    have hpos := hsign i
    rw [hi] at hpos
    intro hz
    rw [hz,zero_mul] at hpos
    exact lt_irrefl _ hpos
  exact the_actual_disk_difference_local_h4_has_its_ordered_determinant_sign
    d.map (G t) y.1 d.smooth.contDiffAt (hProper y.1.2 y.2.2.1).1
    hInterior.1 hInterior.2.1 y.2.2.2 hdet

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (_hx : x ∈ spectralParameters m)
      (ν ell : ℕ) (_hν : 0 < (ν : ℝ)) (_hνx : (ν : ℝ) * x.val = (ell : ℝ)),
      let K := OrientedDoubleTwistEmbedding.actualRepresentative m
      ∀ d : ImmersedDisk K,
      let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
      let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
      ∃ (Q : Circle → E2 →L[ℝ] E2) (p : C(Circle,Circle)) (j : ℤ) (θ : C(unitInterval,ℝ)),
        let v := Q 1 (circlePoint 1)
        ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q ∧
        (∀ z : Circle, Bijective (Q z) ∧
          ∀ u : E2, F (circlePoint z) (Q z u) = normalDirectionsCLM K z u) ∧
        v ≠ 0 ∧ p 1 = 1 ∧ θ 0 = 0 ∧ θ 1 = j • (2 * Real.pi) ∧
        (∀ t : unitInterval, Circle.exp (θ t) = p (positiveLoop t)) ∧
        (∀ z : Circle, circlePoint (p z) = ‖(Q z).inverse v‖⁻¹ • (Q z).inverse v) ∧
        ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
          let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
          (B true).val.val = (referenceB m hm x.val).form ∧
          ASDReference.BoundaryNormalForm ν ell bd ∧
          ∃ (k g ε η : ℝ) (G : ℝ → E2 → E4),
            k ≠ 0 ∧ g ≠ 0 ∧ 0 < ε ∧ ε ≤ tubeRadius K ∧ ε ≤ r0 m hm ∧
            0 < η ∧ η ≤ ε ∧ G 0 = d.map ∧
            ∀ t : ℝ, 0 < t → t < η →
              let CrossingIndex := {q // q ∈ orderedDoublePairs (closedDiskMap d.map)}
              let C := {y : E2 × E2 // y.1 ∈ closedD2 ∧ y.2 ∈ closedD2 ∧ d.map y.1 = G t y.2}
              let Det := fun (y : E2 × E2) =>
                Matrix.det (fun i j =>
                  (![fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G t u.2) y (basis2 0,0),
                     fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G t u.2) y (basis2 1,0),
                     fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G t u.2) y (0,basis2 0),
                     fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G t u.2) y (0,basis2 1)] :
                      Fin 4 → E4) j i)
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
                Finite C ∧
                (∃ e : CrossingIndex ≃ C, ∀ q, 0 < Det (e q).1 *
                  doublePointDeterminant d.map q.1.1 q.1.2) ∧
                (∑ᶠ y : C, if 0 < Det y.1 then (1 : ℤ) else -1) =
                  2 * ((positiveDoublePointCount d : ℤ) - (negativeDoublePointCount d : ℤ)) ∧
                ∀ y : C,
                  ∃ e : E4 ≃L[ℝ] (E2 × E2),
                    (∀ i : Fin 4, e (EuclideanSpace.single i 1) =
                      (![(basis2 0,0), (basis2 1,0), (0,basis2 0), (0,basis2 1)] :
                        Fin 4 → E2 × E2) i) ∧
                    ∃ (r : ℝ) (hr : 0 < r),
                      let W := Metric.ball (0 : E4) r
                      let V : Set W := {(⟨0, Metric.mem_ball_self hr⟩ : W)}ᶜ
                      (∀ v ∈ W, (y.1 + e v).1 ∈ interiorD2 ∧ (y.1 + e v).2 ∈ interiorD2) ∧
                      ∃ h : C(W,E4),
                        (∀ v : W, h v = d.map (y.1 + e (v : E4)).1 - G t (y.1 + e (v : E4)).2) ∧
                        ∃ hh : MapsTo h V ({0}ᶜ : Set E4),
                          integralRelativeHomologyMap 4 h hh =
                            (SignType.sign (Det y.1) : ℤ) • integralRelativeHomologyMap 4
                              (singularSubspaceInclusion W)
                              (neighborhoodPointComplement_mapsTo (0 : E4) W
                                (Metric.mem_ball_self hr)) := the_same_disk_clock_persists_to_its_local_intersection

end KnotHolonomy.ProofExecution20261113.OriginalDiskClockPersistsToItsSameLocalIntersection
