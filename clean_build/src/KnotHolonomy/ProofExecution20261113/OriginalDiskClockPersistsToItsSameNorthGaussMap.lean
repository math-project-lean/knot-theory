import KnotHolonomy.ProofExecution20261113.OriginalDiskClockPersistsToItsSameRimSuspension
import KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffReadsItsActualNorthGaussMap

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
open OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
open OriginalGenericBoundaryReferenceExistsOnEveryKnot
open OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms
open KnotHolonomy.Dots.Interface KnotHolonomy.Unknotting.DiagramEquivalence
open MeasureTheory OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261020
open scoped ENNReal NNReal InnerProductSpace
attribute [local instance] complement_locallyPathConnected
open OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency
open OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
open Bundle
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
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
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualSignedCrossSheetRoots
open KnotHolonomy.ProofExecution20261113.OriginalDiskOrderedSignsReadItsSignedDoubleImages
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
set_option maxHeartbeats 55000000
set_option synthInstance.maxHeartbeats 1240000
set_option maxRecDepth 19000

open KnotHolonomy.ProofExecution20261113.OriginalDiskClockPersistsToItsSameRimSuspension
open private lowerFirstBoundary_reads_actual_factored_class from
  KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary
open private DifferenceRead actual_lower actual_upper physicalGauss physicalGauss_at
  cap cap_open cap_contractible cap_cover unrotate physical_target_transfer from
  KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary
open private physical_ordered_area_reads_the_same_real_gauss from
  KnotHolonomy.ProofExecution20261113.OriginalDiskGaussDegreeHasItsFixedOutwardInteger
open private pathUniformTubeGap from
  KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffHasItsUniformCommonPolePath
open private StandardS2 orderedOutwardArea actualNorthGauss from
  KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffReadsItsActualNorthGaussMap

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskClockPersistsToItsSameNorthGaussMap

theorem the_same_disk_clock_persists_to_its_north_gauss_map :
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
            ∃ (γ : Path b (DoubleTwistComplementInfinity.positiveInfinityPoint m)) (ρ : ℝ),
              0 < ρ ∧
              (∀ (u : unitInterval) (z : Circle), ρ ≤ dist (γ u : S3) (K z)) ∧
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
                  (∀ (u : unitInterval) (z : Circle), ρ ≤ dist (γ u : S3) (P z : S3)) ∧
                  (∃ Γnorth : C(ExactTorus,StandardS2),
                    (∀ z, K z ≠ SphereChart.northPole) ∧
                    (∀ w, (P w : S3) ≠ SphereChart.northPole) ∧
                    (∀ z, rotatedChart SphereChart.northPole
                      (rotatedChartInverse SphereChart.northPole (K z)) = K z) ∧
                    (∀ w, rotatedChart SphereChart.northPole
                      (rotatedChartInverse SphereChart.northPole (P w : S3)) = (P w : S3)) ∧
                    (∀ q : ExactTorus, (Γnorth q : SphereChart.E3) =
                      ‖SphereChart.euclideanCoordinates
                        (rotatedChartInverse SphereChart.northPole (K q.1) -
                          rotatedChartInverse SphereChart.northPole (P q.2 : S3))‖⁻¹ •
                      SphereChart.euclideanCoordinates
                        (rotatedChartInverse SphereChart.northPole (K q.1) -
                          rotatedChartInverse SphereChart.northPole (P q.2 : S3))) ∧
                    (∀ z : Circle, 0 < (rotatedOutwardFirstFrame SphereChart.northPole
                      (rotatedChartInverse SphereChart.northPole (K z))).det) ∧
                    (∀ w : Circle, 0 < (rotatedOutwardFirstFrame SphereChart.northPole
                      (rotatedChartInverse SphereChart.northPole (P w : S3))).det) ∧
                    orderedOutwardArea Γnorth =
                      -orderedPoleGaussIntegral K SphereChart.northPole (fun w => (P w : S3))) ∧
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
                                              (V q.2.2 - U q.2.1)))) ∧
                                  let τ := lowerFirstTorusBoundary
                                    (integralSingularHomologyMap 3 «π» orderedProductRimClass)
                                  (∀ (J' : C(JoinClock,ProductDiskRim))
                                      (π' : C(ProductDiskRim,ActualSusp)),
                                    (∀ q, (J' q : ProductDiskSpace) = (J q : ProductDiskSpace)) →
                                    (∀ q, (π' (J' q)).val = (suspend q).val) →
                                    lowerFirstTorusBoundary
                                      (integralSingularHomologyMap 3 π' orderedProductRimClass) = τ) ∧
                                  ∃ Γ : C(ExactTorus,StandardS2),
                                    (∀ z : ExactTorus, (Γ z : SphereChart.E3) =
                                      ‖SphereChart.euclideanCoordinates (U z.1 - V z.2)‖⁻¹ •
                                        SphereChart.euclideanCoordinates (U z.1 - V z.2)) ∧
                                    integralSingularHomologyMap 2 Γ τ =
                                      n • signedGaussBoundary (b : S3)
                                        (integralRelativeConnecting 3 puncturedE4 targetGenerator) ∧
                                    sphere2EquatorCoordinatesZ (integralSingularHomologyMap 2 Γ τ) =
                                      n * fixedOutwardTargetCoordinates targetGenerator ∧
                                    (fixedOutwardTargetCoordinates targetGenerator).natAbs = 1 ∧
                                    orderedOutwardArea Γ = -(g * ((correctionInteger m + j : ℤ) : ℝ)) := by
  intro m hm x hx ν ell hν hνx K d F b
  obtain ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,
    hR0,hη,hηε,hG0,hEvery⟩ :=
    the_same_disk_clock_persists_to_its_rim_suspension m hm x hx ν ell hν hνx d
  let north : Complement K := DoubleTwistComplementInfinity.positiveInfinityPoint m
  obtain ⟨γ⟩ := KnotComplementPathConnected.joined K b north
  obtain ⟨ρ,δ,hρ,hδ,hCore,hNear⟩ := pathUniformTubeGap K b north γ
  refine ⟨Q,p,j,θ,hQS,hQ,hv,hp,hθ0,hθ1,hθ,hphase,B,hRef,hBNF,k,g,ε,min η δ,G,hk,hg,hε,hTube,hR0,lt_min hη hδ,
    (min_le_left η δ).trans hηε,hG0,γ,ρ,hρ,hCore,?_⟩
  intro t ht htNew
  have htOld : t < η := htNew.trans_le (min_le_left _ _)
  have htδ : t < δ := htNew.trans_le (min_le_right _ _)
  obtain ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    L,hL,hRoot,hOut,hd,R,hR,hFactor,hDegree,C,H,hHom,hCone,hCDegree,
    J,hJ,hJread,hJfiber,hJheight,hCJ,hkPole,hpPole,hdis,D,HD,hD,hDDegree,
    hRot,hFirst,hSecond,«π»,hπq,hπ,S,hS,h0,h1,hRead⟩ := hEvery t ht htOld
  have hPath : ∀ (u : unitInterval) (z : Circle), ρ ≤ dist (γ u : S3) (P z : S3) := by
    intro u z
    rw [hTubeMap]
    apply hNear u z
    simpa only [norm_smul, Real.norm_eq_abs, circlePoint_norm, mul_one, abs_of_pos ht] using htδ
  have hEnd : (γ 1 : S3) = SphereChart.northPole :=
    congrArg (fun q : Complement K => (q : S3)) γ.target
  have hKn : ∀ z, K z ≠ SphereChart.northPole := by
    intro z hz
    have h := hCore 1 z
    rw [hEnd,hz,dist_self] at h
    exact (not_le_of_gt hρ) h
  have hPn : ∀ w, (P w : S3) ≠ SphereChart.northPole := by
    intro w hw
    have h := hPath 1 w
    rw [hEnd,hw,dist_self] at h
    exact (not_le_of_gt hρ) h
  obtain ⟨Γnorth,hNorthDis,hΓnorth⟩ := actualNorthGauss K P hKn hPn
  have hArea : orderedOutwardArea Γnorth =
      -orderedPoleGaussIntegral K SphereChart.northPole (fun w => (P w : S3)) :=
    physical_ordered_area_reads_the_same_real_gauss K SphereChart.northPole (fun w => (P w : S3))
      hKn hPn hSmooth hNorthDis Γnorth hΓnorth
  refine ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hPath,
    ⟨Γnorth,hKn,hPn,fun z => rotatedChart_right_inv _ _ (hKn z),
      fun w => rotatedChart_right_inv _ _ (hPn w),hΓnorth,
      fun _ => rotatedOutwardFirstFrame_det_pos _ _,fun _ => rotatedOutwardFirstFrame_det_pos _ _,hArea⟩,
    hBoundary,hClass,hGauss,L,hL,hRoot,hOut,hd,R,hR,hFactor,hDegree,C,H,hHom,hCone,hCDegree,
    J,hJ,hJread,hJfiber,hJheight,hCJ,hkPole,hpPole,hdis,D,HD,hD,hDDegree,
    hRot,hFirst,hSecond,«π»,hπq,hπ,S,hS,h0,h1,hRead,?_,?_⟩
  · intro J' π' hJ' hπ'
    have heJ : J' = J := ContinuousMap.ext (fun q => Subtype.ext (hJ' q))
    have heπ : π' = «π» := by
      apply ContinuousMap.ext
      intro y
      obtain ⟨q,rfl⟩ := hJ.surjective y
      apply Subtype.ext
      have h1' := hπ' q
      rw [heJ] at h1'
      exact h1'.trans (hπ q).symm
    rw [heπ]
    rfl
  let U := fun z : Circle => rotatedChartInverse (b : S3) (K z)
  let V := fun w : Circle => rotatedChartInverse (b : S3) (P w : S3)
  have h : DifferenceRead (b : S3) U V S := by
    intro q
    have hEq : «π» (J q) = suspend q := Subtype.ext (hπ q)
    have hEval : (S (suspend q) : E4) = (S («π» (J q)) : E4) :=
      congrArg (fun y : ActualSusp => (S y : E4)) hEq.symm
    with_unfolding_all
      exact hEval.trans (hRead q)
  let lower := actual_lower (b : S3) U V S h hdis
  let upper := actual_upper (b : S3) U V S h hdis
  let : ContractibleSpace (cap (-1)) := cap_contractible (-1) (by norm_num)
  let : ContractibleSpace (cap 1) := cap_contractible 1 (by norm_num)
  have hΓ := physicalGauss_at (b : S3) U V S h hdis
  have hΓclass : integralSingularHomologyMap 2 (physicalGauss (b : S3) S lower upper)
      (lowerFirstTorusBoundary (integralSingularHomologyMap 3 «π» orderedProductRimClass)) =
      (2 * ((positiveDoublePointCount d : ℤ) - (negativeDoublePointCount d : ℤ))) •
        signedGaussBoundary (b : S3) (integralRelativeConnecting 3 puncturedE4 targetGenerator) := by
    apply physical_target_transfer (b : S3) U V «π» S D h hdis _ hDDegree
    rw [hS]
    exact lowerFirstBoundary_reads_actual_factored_class (cap (-1)) (cap 1)
      (cap_open (-1)) (cap_open 1) cap_cover «π» ((unrotate (b : S3)).comp S)
      lower upper orderedProductRimClass
  refine ⟨physicalGauss (b : S3) S lower upper,hΓ,hΓclass,?_⟩
  obtain ⟨hCal,hUnit⟩ := signed_actual_target_boundary_has_fixed_outward_coordinates
    (b : S3) targetGenerator
  refine ⟨?_,hUnit,?_⟩
  · rw [hΓclass, hCal, smul_smul]
    rw [map_zsmul, sphere2EquatorCoordinatesZ_generator, smul_eq_mul, mul_one]
  · exact (physical_ordered_area_reads_the_same_real_gauss K (b : S3) (fun z => (P z : S3))
        hkPole hpPole hSmooth hdis (physicalGauss (b : S3) S lower upper) hΓ).trans (congrArg Neg.neg hGauss.1)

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
            ∃ (γ : Path b (DoubleTwistComplementInfinity.positiveInfinityPoint m)) (ρ : ℝ),
              0 < ρ ∧
              (∀ (u : unitInterval) (z : Circle), ρ ≤ dist (γ u : S3) (K z)) ∧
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
                  (∀ (u : unitInterval) (z : Circle), ρ ≤ dist (γ u : S3) (P z : S3)) ∧
                  (∃ Γnorth : C(ExactTorus,StandardS2),
                    (∀ z, K z ≠ SphereChart.northPole) ∧
                    (∀ w, (P w : S3) ≠ SphereChart.northPole) ∧
                    (∀ z, rotatedChart SphereChart.northPole
                      (rotatedChartInverse SphereChart.northPole (K z)) = K z) ∧
                    (∀ w, rotatedChart SphereChart.northPole
                      (rotatedChartInverse SphereChart.northPole (P w : S3)) = (P w : S3)) ∧
                    (∀ q : ExactTorus, (Γnorth q : SphereChart.E3) =
                      ‖SphereChart.euclideanCoordinates
                        (rotatedChartInverse SphereChart.northPole (K q.1) -
                          rotatedChartInverse SphereChart.northPole (P q.2 : S3))‖⁻¹ •
                      SphereChart.euclideanCoordinates
                        (rotatedChartInverse SphereChart.northPole (K q.1) -
                          rotatedChartInverse SphereChart.northPole (P q.2 : S3))) ∧
                    (∀ z : Circle, 0 < (rotatedOutwardFirstFrame SphereChart.northPole
                      (rotatedChartInverse SphereChart.northPole (K z))).det) ∧
                    (∀ w : Circle, 0 < (rotatedOutwardFirstFrame SphereChart.northPole
                      (rotatedChartInverse SphereChart.northPole (P w : S3))).det) ∧
                    orderedOutwardArea Γnorth =
                      -orderedPoleGaussIntegral K SphereChart.northPole (fun w => (P w : S3))) ∧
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
                                              (V q.2.2 - U q.2.1)))) ∧
                                  let τ := lowerFirstTorusBoundary
                                    (integralSingularHomologyMap 3 «π» orderedProductRimClass)
                                  (∀ (J' : C(JoinClock,ProductDiskRim))
                                      (π' : C(ProductDiskRim,ActualSusp)),
                                    (∀ q, (J' q : ProductDiskSpace) = (J q : ProductDiskSpace)) →
                                    (∀ q, (π' (J' q)).val = (suspend q).val) →
                                    lowerFirstTorusBoundary
                                      (integralSingularHomologyMap 3 π' orderedProductRimClass) = τ) ∧
                                  ∃ Γ : C(ExactTorus,StandardS2),
                                    (∀ z : ExactTorus, (Γ z : SphereChart.E3) =
                                      ‖SphereChart.euclideanCoordinates (U z.1 - V z.2)‖⁻¹ •
                                        SphereChart.euclideanCoordinates (U z.1 - V z.2)) ∧
                                    integralSingularHomologyMap 2 Γ τ =
                                      n • signedGaussBoundary (b : S3)
                                        (integralRelativeConnecting 3 puncturedE4 targetGenerator) ∧
                                    sphere2EquatorCoordinatesZ (integralSingularHomologyMap 2 Γ τ) =
                                      n * fixedOutwardTargetCoordinates targetGenerator ∧
                                    (fixedOutwardTargetCoordinates targetGenerator).natAbs = 1 ∧
                                    orderedOutwardArea Γ = -(g * ((correctionInteger m + j : ℤ) : ℝ)) := the_same_disk_clock_persists_to_its_north_gauss_map

end KnotHolonomy.ProofExecution20261113.OriginalDiskClockPersistsToItsSameNorthGaussMap
