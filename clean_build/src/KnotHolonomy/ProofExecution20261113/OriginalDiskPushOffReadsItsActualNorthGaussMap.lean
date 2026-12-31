import KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffHasItsUniformCommonPolePath
import KnotHolonomy.ProofExecution20261113.OriginalDiskGaussDegreeHasItsFixedOutwardInteger
import KnotHolonomy.Dots.Development.SphereIntegration.ChartSmoothInverse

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
private theorem OriginalDiskPushOffReadsItsActualNorthGaussMap_locally_path_connected (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
attribute [local instance] OriginalDiskPushOffReadsItsActualNorthGaussMap_locally_path_connected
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

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffReadsItsActualNorthGaussMap
private abbrev E3 := SphereChart.E3
private abbrev StandardS2 := Metric.sphere (0 : E3) 1

private def areaRowDet (r u v : E3) : ℝ :=
  (Matrix.of (fun i j : Fin 3 => ![r j, u j, v j] i)).det

private def orderedOutwardArea (Γ : C(ExactTorus,StandardS2)) : ℝ :=
  let W := fun s t : ℝ => (Γ (Circle.exp s,Circle.exp t) : E3)
  (4 * Real.pi)⁻¹ * ∫ q : ℝ × ℝ in Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi),
    areaRowDet (W q.1 q.2) (deriv (fun s => W s q.2) q.1) (deriv (W q.1) q.2)

end KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffReadsItsActualNorthGaussMap

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffReadsItsActualNorthGaussMap


open Lean in
local macro "b4424ReadSamePhysicalOutwardArea" : term =>
  pure <| mkIdent <| (((Name.mkSimple "_private").append
    `KnotHolonomy.ProofExecution20261113.OriginalDiskGaussDegreeHasItsFixedOutwardInteger).num 0).append
    `KnotHolonomy.ProofExecution20261113.OriginalDiskGaussDegreeHasItsFixedOutwardInteger.physical_ordered_area_reads_the_same_real_gauss

/-- The chart uses the literal omitted north pole, the same physical loops,
and the same K-minus-P order as the suspension parent. -/
private theorem actualNorthGauss (K : Representative) (P : C(Circle,Complement K))
    (hK : ∀ z, K z ≠ SphereChart.northPole)
    (hP : ∀ w, (P w : S3) ≠ SphereChart.northPole) :
    ∃ Γ : C(ExactTorus,StandardS2),
      (∀ z w, rotatedChartInverse SphereChart.northPole (K z) ≠
        rotatedChartInverse SphereChart.northPole (P w : S3)) ∧
      ∀ q : ExactTorus, (Γ q : E3) =
      ‖SphereChart.euclideanCoordinates
        (rotatedChartInverse SphereChart.northPole (K q.1) -
          rotatedChartInverse SphereChart.northPole (P q.2 : S3))‖⁻¹ •
      SphereChart.euclideanCoordinates
        (rotatedChartInverse SphereChart.northPole (K q.1) -
          rotatedChartInverse SphereChart.northPole (P q.2 : S3)) := by
  let U := fun z : Circle => rotatedChartInverse SphereChart.northPole (K z)
  let V := fun w : Circle => rotatedChartInverse SphereChart.northPole (P w : S3)
  have hpcont : Continuous (fun w => (P w : S3)) := continuous_subtype_val.comp P.continuous
  have hUc : Continuous U := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (rotatedChartInverse_contMDiffAt _ _ (hK z)).continuousAt.comp
      (K.contMDiff.continuous.continuousAt (x := z))
  have hVc : Continuous V := by
    rw [continuous_iff_continuousAt]
    intro w
    change ContinuousAt (fun z : Circle =>
      rotatedChartInverse SphereChart.northPole (P z : S3)) w
    have hc : ContinuousAt (rotatedChartInverse SphereChart.northPole) (P w : S3) :=
      (rotatedChartInverse_contMDiffAt _ _ (hP w)).continuousAt
    have hpc : ContinuousAt (fun z : Circle => (P z : S3)) w := hpcont.continuousAt
    exact ContinuousAt.comp' (f := fun z : Circle => (P z : S3)) hc hpc
  let D : ExactTorus → E3 := fun q => SphereChart.euclideanCoordinates (U q.1 - V q.2)
  have hDc : Continuous D := SphereChart.euclideanCoordinates.continuous.comp
    ((hUc.comp continuous_fst).sub (hVc.comp continuous_snd))
  have hdis (z w : Circle) : U z ≠ V w := by
    intro he
    have heq := congrArg (rotatedChart SphereChart.northPole) he
    change rotatedChart SphereChart.northPole (rotatedChartInverse SphereChart.northPole (K z)) =
      rotatedChart SphereChart.northPole (rotatedChartInverse SphereChart.northPole (P w : S3)) at heq
    rw [rotatedChart_right_inv _ _ (hK z),rotatedChart_right_inv _ _ (hP w)] at heq
    exact (P w).property ⟨z,heq⟩
  have hD (q : ExactTorus) : D q ≠ 0 := by
    intro hz
    apply hdis q.1 q.2
    exact sub_eq_zero.mp
      (SphereChart.euclideanCoordinates.injective (hz.trans (map_zero _).symm))
  have hnorm (q : ExactTorus) : ‖D q‖ ≠ 0 := norm_ne_zero_iff.mpr (hD q)
  have hSphere (q : ExactTorus) : ‖D q‖⁻¹ • D q ∈ StandardS2 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (hnorm q)]
  let Γ : C(ExactTorus,StandardS2) :=
    ⟨fun q => ⟨‖D q‖⁻¹ • D q,hSphere q⟩,
      ((hDc.norm.inv₀ hnorm).smul hDc).subtype_mk _⟩
  exact ⟨Γ,hdis,fun _ => rfl⟩


theorem the_same_original_disk_push_off_has_its_actual_north_gauss_map :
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
                    (∀ q : ExactTorus, (Γnorth q : E3) =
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
                                    (∀ z : ExactTorus, (Γ z : E3) =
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
  obtain ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,
      γ,ρ,hρ,hCore,hEvery⟩ :=
    OriginalDiskPushOffHasItsUniformCommonPolePath.the_same_original_disk_push_off_has_its_uniform_common_pole_path
      m hm x hx ν ell hν hνx d
  refine ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,
    γ,ρ,hρ,hCore,?_⟩
  intro t ht htη
  obtain ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hPath,hTail⟩ := hEvery t ht htη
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
    b4424ReadSamePhysicalOutwardArea K SphereChart.northPole (fun w => (P w : S3))
      hKn hPn hSmooth hNorthDis Γnorth hΓnorth
  exact ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hPath,
    ⟨Γnorth,hKn,hPn,fun z => rotatedChart_right_inv _ _ (hKn z),
      fun w => rotatedChart_right_inv _ _ (hPn w),hΓnorth,
      fun _ => rotatedOutwardFirstFrame_det_pos _ _,fun _ => rotatedOutwardFirstFrame_det_pos _ _,hArea⟩,
    hTail⟩

end KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffReadsItsActualNorthGaussMap
