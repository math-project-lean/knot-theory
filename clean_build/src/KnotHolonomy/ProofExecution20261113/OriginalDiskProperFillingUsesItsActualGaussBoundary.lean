import KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffFillsItsActualSignedBoundary
import KnotHolonomy.ProofExecution20261113.OriginalDiskNormalPushOffReadsItsActualSignedRealPeriod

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

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskProperFillingUsesItsActualGaussBoundary

/-- On the actual disk and selected outgoing connection, the loop to which the original
Gauss character is applied is exactly the boundary of the new single proper family.
The rim of the genuine product of disks avoids the origin. The time-zero comparison
has the original double determinant and a transverse diagonal time velocity. -/
private theorem actualGaussBoundaryCore :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (_ : x ∈ spectralParameters m)
    (ν ell : ℕ) (_ : 0 < (ν : ℝ)) (_ : (ν : ℝ) * x.val = (ell : ℝ)),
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
  obtain ⟨Q,p,j,_θ,_hQS,hQ,_hv,_hp,_hθ0,_hθ1,_hθ,hphase,B,hB,hBNF,_hLine,_hInc,_hFlat,
    k,g,ε,hk,hg,hε,hTube,hR0,hsmall⟩ :=
      same_disk_push_off_reads_the_original_selected_period_at_its_signed_slope.{0} m hm x hx
        ν ell hν hνx d
  obtain ⟨G,hG0,hGJoint,hG,hVelocity,_hDerivative,hDet⟩ :=
    the_actual_disk_frame_graph_has_a_proper_same_disk_filling d Q p
      (fun z => (hQ z).1) (fun z => (hQ z).2) hphase
  refine ⟨Q,p,j,hQ,B,hB,hBNF,k,g,min ε (1/4),G,hk,hg,lt_min hε (by norm_num),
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

/-- The exact original return proposition is elaborated once as a value in the smaller context. -/
private def actualGaussBoundaryResult :
    (m : ℕ) → 2 ≤ m → ParameterInterval m → ℕ → ℕ → Prop :=
  fun m hm x ν ell =>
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
              (outwardRealPeriod K j a (bd true).val = 0 ↔ -j = correctionInteger m)

/-- Public named API: all three proof arguments are consumed by the same actual core. -/
theorem the_actual_gauss_boundary_is_filled_by_the_same_proper_disk_family (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (hx : x ∈ spectralParameters m)
    (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (hνx : (ν : ℝ) * x.val = (ell : ℝ)) :
    actualGaussBoundaryResult m hm x ν ell :=
  actualGaussBoundaryCore m hm x hx ν ell hν hνx

end KnotHolonomy.ProofExecution20261113.OriginalDiskProperFillingUsesItsActualGaussBoundary
