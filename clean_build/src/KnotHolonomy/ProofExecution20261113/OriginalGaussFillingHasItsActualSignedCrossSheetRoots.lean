import KnotHolonomy.ProofExecution20261113.OriginalGaussFillingLocalizesAtItsActualCrossings
import KnotHolonomy.ProofExecution20261113.OriginalDiskCrossSheetRootsPersist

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

namespace KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualSignedCrossSheetRoots

/-- The original proper family and its Gauss boundary are unchanged. Its actual
small-radius collisions now have the exhaustive ordered, signed continuation. -/
theorem the_original_gauss_filling_has_exactly_its_actual_signed_cross_sheet_roots :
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
  obtain ⟨Q,p,j,hQ,B,hB,hBNF,k,g,ε,G,hk,hg,hε,hTube,hR0,hG0,hGJoint,hVelocity,hDet,hLoc,hRadius⟩ :=
    the_original_gauss_filling_collisions_localize_on_its_same_disk m hm x hx ν ell hν hνx d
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
  exact ⟨Q,p,j,hQ,B,hB,hBNF,k,g,ε,G,hk,hg,hε,hTube,hR0,hG0,hGJoint,hVelocity,hDet,
    ⟨hFinite,εLoc,hεLoc,hLocε,δ,hδ,hSep,hCover⟩,⟨εLoc,hεLoc,hLocε,hPersistence⟩,hRadius⟩

end KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualSignedCrossSheetRoots
