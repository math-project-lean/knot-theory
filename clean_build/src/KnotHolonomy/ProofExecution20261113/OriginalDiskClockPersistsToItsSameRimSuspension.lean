import KnotHolonomy.ProofExecution20261113.OriginalDiskClockPersistsToItsSameLocalIntersection
import KnotHolonomy.ProofExecution20261113.OriginalGaussSuspensionReadsItsActualOrderedTorus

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

open DifferentialGeometry.Topology
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualLocalIntersectionDegrees
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree

open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingReadsItsActualOrientedProductRim
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualRadialRim

open Topology ContinuousMap
open KnotHolonomy.Geometry
open KnotHolonomy.Unknotting

open KnotHolonomy.ProofExecution20261113.OriginalBoundaryConeHasItsActualGaussSuspension

set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 1240000
set_option maxRecDepth 19000
open KnotHolonomy.ProofExecution20261113.OriginalDiskClockPersistsToItsSameLocalIntersection
open private the_actual_proper_disk_difference_has_its_radial_rim_homotopy
  from KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualRadialRim
open private clockMap clock_quotient clock_same_fiber clockPair clock_norm_first clock_norm_second
  radii_read leftRadius rightRadius clock_on_rim
  from KnotHolonomy.ProofExecution20261113.OriginalGaussFillingReadsItsActualBoundaryCone
open private push_off_omits_actual_pole actual_suspension
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryConeHasItsActualGaussSuspension
open private rawSusp ordered_gauss_factor
  from KnotHolonomy.ProofExecution20261113.OriginalGaussSuspensionReadsItsActualOrderedTorus

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskClockPersistsToItsSameRimSuspension

private theorem clockAndProductRim :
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
                PhysicalGlobalDegree d (G t)
                  (2 * ((positiveDoublePointCount d : ℤ) - (negativeDoublePointCount d : ℤ))) := by
  intro m hm x hx ν ell hν hνx K d F b
  obtain ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,hEvery⟩ :=
    the_same_disk_clock_persists_to_its_local_intersection
      m hm x hx ν ell hν hνx d
  refine ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,?_⟩
  intro t ht htη
  obtain ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    hFinite,⟨e,he⟩,hSum,_hLocal⟩ := hEvery t ht htη
  have hReg (q : PhysicalRoots d (G t)) : RealDifferenceDeterminant d (G t) q ≠ 0 := by
    let i := e.symm q
    have hi : (e i).1 = q.1 := congrArg Subtype.val (e.apply_symm_apply q)
    have hPos := he i
    rw [hi] at hPos
    intro hz
    change 0 < RealDifferenceDeterminant d (G t) q *
      doublePointDeterminant d.map i.1.1 i.1.2 at hPos
    rw [hz,zero_mul] at hPos
    exact lt_irrefl _ hPos
  have h := the_actual_immersed_disk_difference_reads_its_signed_roots_on_one_class
    d (G t) (fun y hy => (hProper y hy).1) hRim hFinite hReg
  obtain ⟨L,hL,hRoot,hOut,hd,r,R,hr,hR,hFactor,hDegree⟩ := h
  have eq_r : r = outerRim := by
    apply ContinuousMap.ext
    intro y
    exact Subtype.ext (hr y)
  subst r
  change (∑ᶠ q : PhysicalRoots d (G t),
    if 0 < RealDifferenceDeterminant d (G t) q then (1 : ℤ) else -1) = _ at hSum
  refine ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    L,hL,hRoot,hOut,?_,R,hR,hFactor,?_⟩
  · exact hd.trans (congrArg (fun n : ℤ => n • targetGenerator) hSum)
  · exact hDegree.trans (congrArg (fun n : ℤ =>
      n • integralRelativeConnecting 3 puncturedE4 targetGenerator) hSum)

private theorem clockAndRadialCone :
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
                        (∀ (r s : ℝ) (z w : Circle) (_hr : 0 ≤ r) (_hs : 0 ≤ s)
                          (hy : ‖(r • circlePoint z, s • circlePoint w)‖ = 1),
                          (C ⟨(r • circlePoint z,s • circlePoint w),hy⟩ : E4) =
                            r • ambientKnot K z - s • ((P w : S3) : E4)) ∧
                        integralSingularHomologyMap 3 C orderedProductRimClass =
                          n • integralRelativeConnecting 3 puncturedE4 targetGenerator := by
  intro m hm x hx ν ell hν hνx K d F b
  obtain ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,hEvery⟩ :=
    clockAndProductRim
      m hm x hx ν ell hν hνx d
  refine ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,?_⟩
  intro t ht htη
  obtain ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,hDeg⟩ :=
    hEvery t ht htη
  obtain ⟨L,hL,hRoot,hOut,hd,R,hR,hFactor,hDegree⟩ := hDeg
  obtain ⟨C,H,hCone,hHom,hJoin,hClassEq⟩ :=
    the_actual_proper_disk_difference_has_its_radial_rim_homotopy d (G t) hProper hRim R hR
  refine ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    L,hL,hRoot,hOut,hd,R,hR,hFactor,hDegree,C,H,hHom,hCone,?_,hClassEq.trans hDegree⟩
  intro r s z w hr hs hy
  rw [hJoin r s z w hr hs hy, hBoundary w]

private theorem clockAndJoin :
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
  obtain ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,hEvery⟩ :=
    clockAndRadialCone
      m hm x hx ν ell hν hνx d
  refine ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,?_⟩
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

private theorem clockAndGaussSuspension :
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
  obtain ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,hEvery⟩ :=
    clockAndJoin m hm x hx ν ell hν hνx d
  refine ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,?_⟩
  intro t ht htη
  obtain ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    L,hL,hRoot,hOut,hd,R,hR,hFactor,hDegree,C,H,hHom,hCone,hCDegree,
    J,hJ,hJread,hJfiber,hJheight,hCJ⟩ := hEvery t ht htη
  have hpole (z : Circle) : (P z : S3) ≠ (b : S3) := by
    rw [hTubeMap z]
    exact push_off_omits_actual_pole K t ht (htη.trans_le (hηε.trans hTube)) z (p z)
  obtain ⟨hkPole,hpPole,hdis,D,HD,hD,hdc⟩ :=
    actual_suspension K P hSmooth hpole C J hJ hJfiber hCJ
  exact ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    L,hL,hRoot,hOut,hd,R,hR,hFactor,hDegree,C,H,hHom,hCone,hCDegree,
    J,hJ,hJread,hJfiber,hJheight,hCJ,hkPole,hpPole,hdis,D,HD,hD,hdc.trans hCDegree⟩

theorem the_same_disk_clock_persists_to_its_rim_suspension :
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
                              n • integralRelativeConnecting 3 puncturedE4 targetGenerator ∧
                            (poleRotation (b : S3)).toLinearMap.det = 1 ∧
                            (∀ z, (rotatedOutwardFirstFrame (b : S3) (U z)).det = chartDensity (U z)) ∧
                            (∀ w, (rotatedOutwardFirstFrame (b : S3) (V w)).det = chartDensity (V w)) ∧
                            let suspCoords := fun q : unitInterval × (Circle × Circle) =>
                              (q.1, ((q.1 : ℝ) * (1 - (q.1 : ℝ))) • circlePoint q.2.1,
                                ((q.1 : ℝ) * (1 - (q.1 : ℝ))) • circlePoint q.2.2)
                            ∃ «π» : C(ProductDiskRim, Set.range suspCoords), IsQuotientMap «π» ∧
                              (∀ q, («π» (J q)).val = suspCoords q) ∧
                              ∃ S : C(Set.range suspCoords,puncturedE4), D = S.comp «π» ∧
                                (∀ z w : Circle,
                                  (S («π» (J (0,z,w))) : E4) = (-4 : ℝ) • ((b : S3) : E4)) ∧
                                (∀ z w : Circle,
                                  (S («π» (J (1,z,w))) : E4) = (4 : ℝ) • ((b : S3) : E4)) ∧
                                (∀ q : unitInterval × (Circle × Circle),
                                  (S («π» (J q)) : E4) = poleRotation (b : S3)
                                    ((4 * (2 * (q.1 : ℝ) - 1)) • (SphereChart.northPole : E4) -
                                      (4 * (min 1 (2 * (1 - (q.1 : ℝ)))) *
                                        (min 1 (2 * (q.1 : ℝ)))) •
                                        OrientedSphereChart.inclusionLinearMap
                                          (‖SphereChart.euclideanCoordinates (V q.2.2 - U q.2.1)‖⁻¹ •
                                            (V q.2.2 - U q.2.1)))) := by
  intro m hm x hx ν ell hν hνx K d F b
  obtain ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,hEvery⟩ :=
    clockAndGaussSuspension
      m hm x hx ν ell hν hνx d
  refine ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,?_⟩
  intro t ht htη
  obtain ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    L,hL,hRoot,hOut,hd,R,hR,hFactor,hDegree,C,H,hHom,hCone,hCDegree,
    J,hJ,hJread,hJfiber,hJheight,hCJ,hkPole,hpPole,hdis,D,HD,hD,hDDegree⟩ := hEvery t ht htη
  let U := fun z : Circle => rotatedChartInverse (b : S3) (K z)
  let V := fun w : Circle => rotatedChartInverse (b : S3) (P w : S3)
  obtain ⟨«π»,hπq,hπ,S,hS,h0,h1,hread⟩ :=
    ordered_gauss_factor (b : S3) U V J hJ hJfiber D hD
  refine ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    L,hL,hRoot,hOut,hd,R,hR,hFactor,hDegree,C,H,hHom,hCone,hCDegree,
    J,hJ,hJread,hJfiber,hJheight,hCJ,hkPole,hpPole,hdis,D,HD,hD,hDDegree,
    poleRotation_det (b : S3), (fun z => rotatedOutwardFirstFrame_det (b : S3) (U z)),
    (fun w => rotatedOutwardFirstFrame_det (b : S3) (V w)),«π»,hπq,?_,S,hS,?_,?_,?_⟩
  · intro q
    exact congrArg Subtype.val (hπ q)
  · intro z w
    change (S («π» (J (0,z,w))) : E4) = (-4 : ℝ) • ((b : S3) : E4)
    exact (congrArg (fun y : Set.range rawSusp => (S y : E4)) (hπ (0,z,w))).trans (h0 z w)
  · intro z w
    change (S («π» (J (1,z,w))) : E4) = (4 : ℝ) • ((b : S3) : E4)
    exact (congrArg (fun y : Set.range rawSusp => (S y : E4)) (hπ (1,z,w))).trans (h1 z w)
  · intro q
    change (S («π» (J q)) : E4) = _
    exact (congrArg (fun y : Set.range rawSusp => (S y : E4)) (hπ q)).trans (hread q)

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
                              n • integralRelativeConnecting 3 puncturedE4 targetGenerator ∧
                            (poleRotation (b : S3)).toLinearMap.det = 1 ∧
                            (∀ z, (rotatedOutwardFirstFrame (b : S3) (U z)).det = chartDensity (U z)) ∧
                            (∀ w, (rotatedOutwardFirstFrame (b : S3) (V w)).det = chartDensity (V w)) ∧
                            let suspCoords := fun q : unitInterval × (Circle × Circle) =>
                              (q.1, ((q.1 : ℝ) * (1 - (q.1 : ℝ))) • circlePoint q.2.1,
                                ((q.1 : ℝ) * (1 - (q.1 : ℝ))) • circlePoint q.2.2)
                            ∃ «π» : C(ProductDiskRim, Set.range suspCoords), IsQuotientMap «π» ∧
                              (∀ q, («π» (J q)).val = suspCoords q) ∧
                              ∃ S : C(Set.range suspCoords,puncturedE4), D = S.comp «π» ∧
                                (∀ z w : Circle,
                                  (S («π» (J (0,z,w))) : E4) = (-4 : ℝ) • ((b : S3) : E4)) ∧
                                (∀ z w : Circle,
                                  (S («π» (J (1,z,w))) : E4) = (4 : ℝ) • ((b : S3) : E4)) ∧
                                (∀ q : unitInterval × (Circle × Circle),
                                  (S («π» (J q)) : E4) = poleRotation (b : S3)
                                    ((4 * (2 * (q.1 : ℝ) - 1)) • (SphereChart.northPole : E4) -
                                      (4 * (min 1 (2 * (1 - (q.1 : ℝ)))) *
                                        (min 1 (2 * (q.1 : ℝ)))) •
                                        OrientedSphereChart.inclusionLinearMap
                                          (‖SphereChart.euclideanCoordinates (V q.2.2 - U q.2.1)‖⁻¹ •
                                            (V q.2.2 - U q.2.1)))) := the_same_disk_clock_persists_to_its_rim_suspension

end KnotHolonomy.ProofExecution20261113.OriginalDiskClockPersistsToItsSameRimSuspension
