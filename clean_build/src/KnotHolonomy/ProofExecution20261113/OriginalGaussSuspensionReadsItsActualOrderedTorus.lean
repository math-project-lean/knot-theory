import KnotHolonomy.ProofExecution20261113.OriginalBoundaryConeHasItsActualGaussSuspension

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

open KnotHolonomy.ProofExecution20261113.OriginalBoundaryConeHasItsActualGaussSuspension

namespace KnotHolonomy.ProofExecution20261113.OriginalGaussSuspensionReadsItsActualOrderedTorus

private abbrev JoinClock := unitInterval × (Circle × Circle)
private abbrev ChartR3 := OrientedSphereChart.R3
private abbrev SuspensionSpace := unitInterval × (E2 × E2)

private def pinch (r : unitInterval) : ℝ := (r : ℝ) * (1 - (r : ℝ))
private def rawSusp (q : JoinClock) : SuspensionSpace :=
  (q.1,pinch q.1 • circlePoint q.2.1,pinch q.1 • circlePoint q.2.2)

private def torusSusp : C(JoinClock,Set.range rawSusp) := by
  have hθ : Continuous pinch := by
    unfold pinch
    exact continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)
  have hy₁ : Continuous fun q : JoinClock => circlePoint q.2.1 :=
    KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.continuous.comp
      (continuous_fst.comp continuous_snd)
  have hy₂ : Continuous fun q : JoinClock => circlePoint q.2.2 :=
    KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.continuous.comp
      (continuous_snd.comp continuous_snd)
  have ht : Continuous rawSusp :=
    continuous_fst.prodMk (((hθ.comp continuous_fst).smul hy₁).prodMk
      ((hθ.comp continuous_fst).smul hy₂))
  exact ⟨fun q => ⟨rawSusp q,⟨q,rfl⟩⟩,ht.subtype_mk (fun q => ⟨q,rfl⟩)⟩

private theorem pinch_quotient : IsQuotientMap torusSusp :=
  Topology.IsQuotientMap.of_surjective_continuous
    (fun y => by obtain ⟨q,hq⟩ := y.property; exact ⟨q,Subtype.ext hq⟩)
    torusSusp.continuous

private theorem pinch_join_fiber (q q' : JoinClock)
    (h : q.1 = q'.1 ∧ (q.1 = 1 ∨ q.2.1 = q'.2.1) ∧
      (q.1 = 0 ∨ q.2.2 = q'.2.2)) : torusSusp q = torusSusp q' := by
  rcases q with ⟨r,z,w⟩
  rcases q' with ⟨r',z',w'⟩
  obtain ⟨hr,hz,hw⟩ := h
  change r = r' at hr
  subst r'
  apply Subtype.ext
  change rawSusp (r,z,w) = rawSusp (r,z',w')
  rcases hz with hz | hz <;> rcases hw with hw | hw
  · change r = 1 at hz
    change r = 0 at hw
    exfalso
    exact one_ne_zero (congrArg Subtype.val (hz.symm.trans hw) : (1 : ℝ) = 0)
  · change r = 1 at hz
    subst r
    simp [rawSusp,pinch]
  · change r = 0 at hw
    subst r
    simp [rawSusp,pinch]
  · change z = z' at hz
    change w = w' at hw
    subst z'
    subst w'
    rfl

private theorem pinch_only_ends (q q' : JoinClock) (h : torusSusp q = torusSusp q') :
    q.1 = q'.1 ∧ (q.1 = 0 ∨ q.1 = 1 ∨ (q.2.1 = q'.2.1 ∧ q.2.2 = q'.2.2)) := by
  rcases q with ⟨r,z,w⟩
  rcases q' with ⟨r',z',w'⟩
  have h' := congrArg Subtype.val h
  have hr : r = r' := congrArg Prod.fst h'
  subst r'
  change rawSusp (r,z,w) = rawSusp (r,z',w') at h'
  refine ⟨rfl,?_⟩
  by_cases h0 : r = 0
  · exact Or.inl h0
  by_cases h1 : r = 1
  · exact Or.inr (Or.inl h1)
  right
  right
  have hp : pinch r ≠ 0 := by
    intro hz
    rcases mul_eq_zero.mp hz with hs | hs
    · exact h0 (Subtype.ext hs)
    · exact h1 (Subtype.ext (sub_eq_zero.mp hs).symm)
  constructor
  · apply KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective
    have he := congrArg (fun q : SuspensionSpace => (pinch r)⁻¹ • q.2.1) h'
    change (pinch r)⁻¹ • (pinch r • circlePoint z) =
      (pinch r)⁻¹ • (pinch r • circlePoint z') at he
    simpa only [smul_smul,inv_mul_cancel₀ hp,one_smul] using he
  · apply KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective
    have he := congrArg (fun q : SuspensionSpace => (pinch r)⁻¹ • q.2.2) h'
    change (pinch r)⁻¹ • (pinch r • circlePoint w) =
      (pinch r)⁻¹ • (pinch r • circlePoint w') at he
    simpa only [smul_smul,inv_mul_cancel₀ hp,one_smul] using he

private theorem continuous_factor
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (hf : IsQuotientMap f) (d : C(X,Z))
    (h : ∀ x x', f x = f x' → d x = d x') :
    ∃ g : C(Y,Z), ∀ x, g (f x) = d x := by
  classical
  let ψ : Y → Z := fun y => d (Classical.choose (hf.surjective y))
  have hψ (x : X) : ψ (f x) = d x := h _ _ (Classical.choose_spec (hf.surjective (f x)))
  have hc : Continuous ψ := by
    apply hf.continuous_iff.mpr
    convert d.continuous using 1
    funext x
    exact hψ x
  exact ⟨⟨ψ,hc⟩,hψ⟩

private theorem ordered_gauss_factor
    (b : S3) (U V : Circle → ChartR3)
    (J : C(JoinClock,ProductDiskRim)) (hJ : IsQuotientMap J)
    (hFib : ∀ q q', J q = J q' ↔
      q.1 = q'.1 ∧ (q.1 = 1 ∨ q.2.1 = q'.2.1) ∧ (q.1 = 0 ∨ q.2.2 = q'.2.2))
    (D : C(ProductDiskRim,puncturedE4))
    (hD : ∀ q : JoinClock, (D (J q) : E4) = poleRotation b
      ((4 * (2 * (q.1 : ℝ) - 1)) • (SphereChart.northPole : E4) +
        (4 : ℝ) • OrientedSphereChart.inclusionLinearMap
          (((min 1 (2 * (1 - (q.1 : ℝ)))) * (min 1 (2 * (q.1 : ℝ))) *
            ‖SphereChart.euclideanCoordinates (V q.2.2 - U q.2.1)‖⁻¹) •
            (U q.2.1 - V q.2.2)))) :
    ∃ «π» : C(ProductDiskRim, Set.range rawSusp), IsQuotientMap «π» ∧
      (∀ q, «π» (J q) = torusSusp q) ∧
      ∃ S : C(Set.range rawSusp,puncturedE4), D = S.comp «π» ∧
        (∀ z w : Circle, (S (torusSusp (0,z,w)) : E4) = (-4 : ℝ) • (b : E4)) ∧
        (∀ z w : Circle, (S (torusSusp (1,z,w)) : E4) = (4 : ℝ) • (b : E4)) ∧
        (∀ q : JoinClock, (S (torusSusp q) : E4) =
          poleRotation b ((4 * (2 * (q.1 : ℝ) - 1)) • (SphereChart.northPole : E4) -
            (4 * (min 1 (2 * (1 - (q.1 : ℝ)))) * (min 1 (2 * (q.1 : ℝ)))) •
              OrientedSphereChart.inclusionLinearMap
                (‖SphereChart.euclideanCoordinates (V q.2.2 - U q.2.1)‖⁻¹ •
                  (V q.2.2 - U q.2.1)))) := by
  obtain ⟨«π»,hπ⟩ := continuous_factor J hJ torusSusp
    (fun q q' h => pinch_join_fiber q q' ((hFib q q').mp h))
  have hπq : IsQuotientMap «π» := by
    have hcomp : IsQuotientMap ((⇑«π») ∘ (⇑J)) := by
      change IsQuotientMap (fun q : JoinClock => «π» (J q))
      rw [show (fun q : JoinClock => «π» (J q)) = (torusSusp : JoinClock → Set.range rawSusp) from funext hπ]
      exact pinch_quotient
    exact Topology.IsQuotientMap.of_comp_isQuotientMap hJ hcomp
  obtain ⟨S,hS⟩ := continuous_factor torusSusp pinch_quotient (D.comp J) (by
    intro q q' h
    obtain ⟨hr,hs⟩ := pinch_only_ends q q' h
    apply Subtype.ext
    change (D (J q) : E4) = (D (J q') : E4)
    rw [hD,hD]
    rcases hs with h0 | h1 | ⟨hz,hw⟩
    · have h0' : q'.1 = 0 := hr.symm.trans h0
      simp [h0,h0']
    · have h1' : q'.1 = 1 := hr.symm.trans h1
      simp [h1,h1']
    · simp [hr,hz,hw])
  refine ⟨«π»,hπq,hπ,S,?_,?_,?_,?_⟩
  · apply ContinuousMap.ext
    intro y
    obtain ⟨q,rfl⟩ := hJ.surjective y
    exact ((congrArg S (hπ q)).trans (hS q)).symm
  · intro z w
    rw [hS]
    change (D (J (0,z,w)) : E4) = _
    rw [hD]
    norm_num [map_smul,poleRotation_north]
    exact (OrientedSphereChart.inclusionLinearMap_apply (0 : ChartR3)).symm.trans
      (map_zero OrientedSphereChart.inclusionLinearMap)
  · intro z w
    rw [hS]
    change (D (J (1,z,w)) : E4) = _
    rw [hD]
    norm_num [map_smul,poleRotation_north]
    exact (OrientedSphereChart.inclusionLinearMap_apply (0 : ChartR3)).symm.trans
      (map_zero OrientedSphereChart.inclusionLinearMap)
  · intro q
    rw [hS]
    change (D (J q) : E4) = _
    rw [hD]
    apply congrArg (poleRotation b)
    rw [show U q.2.1 - V q.2.2 = -(V q.2.2 - U q.2.1) from (neg_sub _ _).symm]
    simp only [smul_neg,map_neg,map_smul,← sub_eq_add_neg,smul_smul]
    ring_nf

theorem the_same_rim_class_factors_through_its_ordered_torus_suspension :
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
  obtain ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,hEvery⟩ :=
    the_actual_boundary_cone_is_homotopic_to_its_ordered_gauss_suspension
      m hm x hx ν ell hν hνx d
  refine ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,?_⟩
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

end KnotHolonomy.ProofExecution20261113.OriginalGaussSuspensionReadsItsActualOrderedTorus
