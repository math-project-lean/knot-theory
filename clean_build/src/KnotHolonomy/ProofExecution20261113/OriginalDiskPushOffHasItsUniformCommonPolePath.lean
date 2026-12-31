import KnotHolonomy.ProofExecution20261113.OriginalDiskGaussDegreeHasItsFixedOutwardInteger
import KnotHolonomy.Family.DoubleTwistComplementInfinity
import KnotHolonomy.Family.KnotComplementPathConnected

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
private theorem OriginalDiskPushOffHasItsUniformCommonPolePath_locally_path_connected (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
attribute [local instance] OriginalDiskPushOffHasItsUniformCommonPolePath_locally_path_connected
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

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffHasItsUniformCommonPolePath
private abbrev E3 := SphereChart.E3
private abbrev StandardS2 := Metric.sphere (0 : E3) 1

private def areaRowDet (r u v : E3) : ℝ :=
  (Matrix.of (fun i j : Fin 3 => ![r j, u j, v j] i)).det

private def orderedOutwardArea (Γ : C(ExactTorus,StandardS2)) : ℝ :=
  let W := fun s t : ℝ => (Γ (Circle.exp s,Circle.exp t) : E3)
  (4 * Real.pi)⁻¹ * ∫ q : ℝ × ℝ in Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi),
    areaRowDet (W q.1 q.2) (deriv (fun s => W s q.2) q.1) (deriv (W q.1) q.2)

end KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffHasItsUniformCommonPolePath

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffHasItsUniformCommonPolePath


/-- A quantitative margin for both the zero section and every actual tube
fiber of one sufficiently small radius, with no phase or radius in the
choice of the path. Compactness is used twice on the same compact square. -/
private theorem pathUniformTubeGap (K : Representative) (b n : Complement K)
    (γ : Path b n) :
    ∃ (ρ δ : ℝ), 0 < ρ ∧ 0 < δ ∧
      (∀ (u : unitInterval) (z : Circle), ρ ≤ dist (γ u : S3) (K z)) ∧
      ∀ (u : unitInterval) (z : Circle) (v : E2), ‖v‖ < δ →
        ρ ≤ dist (γ u : S3) (tubeMap K (z,v)) := by
  let gap : unitInterval × Circle → ℝ := fun q => dist (γ q.1 : S3) (K q.2)
  have hγ : Continuous (fun u : unitInterval => (γ u : S3)) :=
    continuous_subtype_val.comp γ.continuous
  have hgap : Continuous gap :=
    (hγ.comp continuous_fst).dist (K.contMDiff.continuous.comp continuous_snd)
  obtain ⟨q,_,hq⟩ := (isCompact_univ (X := unitInterval × Circle)).exists_isMinOn
    Set.univ_nonempty hgap.continuousOn
  have hgapPos : 0 < gap q := by
    apply dist_pos.mpr
    intro heq
    exact (γ q.1).property ⟨q.2,heq.symm⟩
  let ρ := gap q / 2
  have hρ : 0 < ρ := half_pos hgapPos
  have hstrict : ∀ u z, ρ < gap (u,z) := by
    intro u z
    exact (half_lt_self hgapPos).trans_le (hq (Set.mem_univ (u,z)))
  let U : Set ((unitInterval × Circle) × E2) :=
    {w | ρ < dist (γ w.1.1 : S3) (tubeMap K (w.1.2,w.2))}
  have hU : IsOpen U := by
    apply isOpen_lt continuous_const
    exact (hγ.comp (continuous_fst.comp continuous_fst)).dist
      ((tubeMap_contMDiff K).continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hSub : (Set.univ : Set (unitInterval × Circle)) ×ˢ ({(0 : E2)} : Set E2) ⊆ U := by
    rintro ⟨⟨u,z⟩,v⟩ hv
    have hz : v = 0 := hv.2
    change ρ < dist (γ u : S3) (tubeMap K (z,v))
    rw [hz,tubeMap_zero]
    exact hstrict u z
  obtain ⟨A,B,_,hB,hA,h0,hAB⟩ := generalized_tube_lemma
    (isCompact_univ (X := unitInterval × Circle)) (isCompact_singleton (x := (0 : E2))) hU hSub
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hB 0 (h0 (by simp))
  refine ⟨ρ,δ,hρ,hδ,fun u z => (hstrict u z).le,?_⟩
  intro u z v hv
  have hv' : v ∈ Metric.ball (0 : E2) δ := by
    rwa [Metric.mem_ball,dist_zero_right]
  have hw : ((u,z),v) ∈ U := hAB ⟨hA (Set.mem_univ (u,z)),hball hv'⟩
  exact (show ρ < dist (γ u : S3) (tubeMap K (z,v)) from hw).le


theorem the_same_original_disk_push_off_has_its_uniform_common_pole_path :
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
  obtain ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,hEvery⟩ :=
    OriginalDiskGaussDegreeHasItsFixedOutwardInteger.the_same_original_gauss_torus_has_its_fixed_outward_integer_and_area
      m hm x hx ν ell hν hνx d
  let north : Complement K := DoubleTwistComplementInfinity.positiveInfinityPoint m
  obtain ⟨γ⟩ := KnotComplementPathConnected.joined K b north
  obtain ⟨ρ,δ,hρ,hδ,hCore,hNear⟩ := pathUniformTubeGap K b north γ
  refine ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,min η δ,G,hk,hg,hε,hTube,hR0,lt_min hη hδ,
    (min_le_left η δ).trans hηε,hG0,γ,ρ,hρ,hCore,?_⟩
  intro t ht htNew
  have htOld : t < η := htNew.trans_le (min_le_left _ _)
  have htδ : t < δ := htNew.trans_le (min_le_right _ _)
  obtain ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hTail⟩ := hEvery t ht htOld
  have hDisj : ∀ (u : unitInterval) (z : Circle), ρ ≤ dist (γ u : S3) (P z : S3) := by
    intro u z
    rw [hTubeMap]
    apply hNear u z
    simpa only [norm_smul, Real.norm_eq_abs, circlePoint_norm, mul_one, abs_of_pos ht] using htδ
  exact ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hDisj,hTail⟩

end KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffHasItsUniformCommonPolePath
