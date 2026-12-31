import KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary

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
private theorem b4415_n_complement_locally_path_connected (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
attribute [local instance] b4415_n_complement_locally_path_connected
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

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary

private abbrev R3 := OrientedSphereChart.R3
private abbrev E3 := SphereChart.E3
private abbrev AxisCoordinates := ℝ × R3
private abbrev AxisPuncture := ({0}ᶜ : Set AxisCoordinates)
private abbrev HorizontalPuncture := ({0}ᶜ : Set R3)
private abbrev StandardS2 := Metric.sphere (0 : E3) 1

private def splitAxis : C(E4,AxisCoordinates) :=
  ⟨fun x => (x 0,![x 1,x 2,-x 3]), (by fun_prop)⟩

private theorem splitAxis_zero_iff (x : E4) : splitAxis x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply PiLp.ext
    intro j
    have h0 : x 0 = 0 := congrArg Prod.fst h
    have h1 : x 1 = 0 := congrArg (fun y : AxisCoordinates => y.2 0) h
    have h2 : x 2 = 0 := congrArg (fun y : AxisCoordinates => y.2 1) h
    have h3 : -x 3 = 0 := congrArg (fun y : AxisCoordinates => y.2 2) h
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact neg_eq_zero.mp h3
  · rintro rfl
    ext j
    · rfl
    · fin_cases j <;> simp [splitAxis]

private theorem splitAxis_formula (a c : ℝ) (v : R3) :
    splitAxis (a • (SphereChart.northPole : E4) -
      c • OrientedSphereChart.inclusionLinearMap v) = (a,-c • v) := by
  change ((a • (SphereChart.northPole : E4) - c • OrientedSphereChart.fixedInclusion v) 0,
    ![(a • (SphereChart.northPole : E4) - c • OrientedSphereChart.fixedInclusion v) 1,
      (a • (SphereChart.northPole : E4) - c • OrientedSphereChart.fixedInclusion v) 2,
      -(a • (SphereChart.northPole : E4) - c • OrientedSphereChart.fixedInclusion v) 3]) = _
  apply Prod.ext
  · simp [SphereChart.northPole,OrientedSphereChart.fixedInclusion]
  · funext j
    fin_cases j <;> simp [SphereChart.northPole,OrientedSphereChart.fixedInclusion]

private def joinAxis : C(AxisCoordinates,E4) :=
  ⟨fun x => x.1 • (SphereChart.northPole : E4) + OrientedSphereChart.inclusionLinearMap x.2,
     (continuous_fst.smul continuous_const).add
       (OrientedSphereChart.inclusionLinearMap.continuous.comp continuous_snd)⟩

private theorem splitAxis_joinAxis (x : AxisCoordinates) : splitAxis (joinAxis x) = x := by
  simpa only [joinAxis,ContinuousMap.coe_mk,neg_smul,one_smul,sub_neg_eq_add,neg_neg] using
    (splitAxis_formula x.1 (-1) x.2)

private theorem splitAxis_injective : Function.Injective splitAxis := by
  intro x y h
  apply PiLp.ext
  intro j
  have h0 : x 0 = y 0 := congrArg (fun q : AxisCoordinates => q.1) h
  have h1 : x 1 = y 1 := congrArg (fun q : AxisCoordinates => q.2 0) h
  have h2 : x 2 = y 2 := congrArg (fun q : AxisCoordinates => q.2 1) h
  have h3 : -x 3 = -y 3 := congrArg (fun q : AxisCoordinates => q.2 2) h
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact neg_injective h3

private def splitAxisHomeo : E4 ≃ₜ AxisCoordinates where
  toFun := splitAxis
  invFun := joinAxis
  left_inv x := splitAxis_injective (splitAxis_joinAxis (splitAxis x))
  right_inv := splitAxis_joinAxis
  continuous_toFun := splitAxis.continuous
  continuous_invFun := joinAxis.continuous

private def unrotateHomeo (b : S3) : puncturedE4 ≃ₜ AxisPuncture := by
  let H := (poleRotation b).symm.toHomeomorph.trans splitAxisHomeo
  apply H.subtype
  intro x
  change x ≠ 0 ↔ splitAxis ((poleRotation b).symm x) ≠ 0
  have hz : (poleRotation b).symm x = 0 ↔ x = 0 :=
    ⟨fun h => (poleRotation b).symm.injective (h.trans (map_zero _).symm),by intro hx; subst x; exact map_zero _⟩
  exact not_congr ((splitAxis_zero_iff _).trans hz).symm

private def unrotate (b : S3) : C(puncturedE4,AxisPuncture) :=
  ⟨unrotateHomeo b,(unrotateHomeo b).continuous⟩

private def capRegion (e : ℝ) (y : AxisCoordinates) : Prop :=
  0 < e * y.1 ∨ y.2 ≠ 0

private def cap (e : ℝ) : Set AxisPuncture := {x | capRegion e x.val}

private theorem capRegion_nonzero {e : ℝ} {y : AxisCoordinates} (h : capRegion e y) :
    y ≠ 0 := by
  rintro rfl
  simp [capRegion] at h

private theorem cap_open (e : ℝ) : IsOpen (cap e) := by
  change IsOpen ((fun x : AxisPuncture => e * x.val.1) ⁻¹' Ioi 0 ∪
    (fun x : AxisPuncture => x.val.2) ⁻¹' {0}ᶜ)
  exact (isOpen_Ioi.preimage (by fun_prop)).union
    (isOpen_compl_singleton.preimage (continuous_snd.comp continuous_subtype_val))

private theorem cap_cover : cap (-1) ∪ cap 1 = univ := by
  ext x
  simp only [mem_union,mem_univ,iff_true]
  by_cases hz : x.val.2 = 0
  · have hx : x.val.1 ≠ 0 := fun h => x.property (Prod.ext h hz)
    rcases lt_or_gt_of_ne hx with hl | hr
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inl (Or.inr hz)

private def capCtr (e : ℝ) (he : e ≠ 0) : cap e := by
  have hp : capRegion e (e,0) := Or.inl (mul_self_pos.mpr he)
  exact ⟨⟨(e,0),capRegion_nonzero hp⟩,hp⟩

private def capLine (e : ℝ) (p : unitInterval × cap e) : AxisCoordinates :=
  (1 - (p.1 : ℝ)) • p.2.val.val + (p.1 : ℝ) • (e,0)

private theorem capLine_mem (e : ℝ) (he : e ≠ 0) (p : unitInterval × cap e) :
    capRegion e (capLine e p) := by
  have hs := p.1.property.1
  have hr := sub_nonneg.mpr p.1.property.2
  rcases p.2.property with hl | hne
  · left
    change 0 < e * ((1 - (p.1 : ℝ)) * p.2.val.val.1 + (p.1 : ℝ) * e)
    calc
      0 < (1 - (p.1 : ℝ)) * (e * p.2.val.val.1) + (p.1 : ℝ) * (e * e) := by
        rcases eq_or_lt_of_le hs with h | h
        · rw [← h,sub_zero,one_mul,zero_mul,add_zero]
          exact hl
        · exact add_pos_of_nonneg_of_pos (mul_nonneg hr hl.le)
            (mul_pos h (mul_self_pos.mpr he))
      _ = _ := by ring
  · by_cases h : (p.1 : ℝ) = 1
    · left
      change 0 < e * ((1 - (p.1 : ℝ)) * p.2.val.val.1 + (p.1 : ℝ) * e)
      rw [h]; simpa using mul_self_pos.mpr he
    · right
      change (1 - (p.1 : ℝ)) • p.2.val.val.2 + (p.1 : ℝ) • (0 : R3) ≠ 0
      simpa only [smul_zero,add_zero] using smul_ne_zero (sub_ne_zero.mpr (fun hh => h hh.symm)) hne

private theorem cap_contractible (e : ℝ) (he : e ≠ 0) : ContractibleSpace (cap e) := by
  have hc : Continuous (capLine e) := by unfold capLine; fun_prop
  have h (p : unitInterval × cap e) : capLine e p ∈ AxisPuncture :=
    capRegion_nonzero (capLine_mem e he p)
  apply (contractible_iff_id_nullhomotopic (cap e)).2
  refine ⟨capCtr e he,⟨⟨⟨fun p => ⟨⟨capLine e p,h p⟩,capLine_mem e he p⟩,
    (hc.subtype_mk _).subtype_mk _⟩,?_,?_⟩⟩⟩
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    change capLine e (0,p) = p.val.val
    simp [capLine]
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    change capLine e (1,p) = (e,0)
    simp [capLine]

private abbrev AxisMiddle := subspaceIntersection (cap (-1)) (cap 1)

private def horizontal : C(AxisMiddle,HorizontalPuncture) := by
  have hc : Continuous fun x : AxisMiddle => x.val.val.val.2 :=
    continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hp (x : AxisMiddle) : x.val.val.val.2 ≠ 0 := by
    intro h
    rcases x.property with hneg | hne
    · rcases x.val.property with hpos | hne
      · change 0 < (-1 : ℝ) * x.val.val.val.1 at hneg
        change 0 < (1 : ℝ) * x.val.val.val.1 at hpos
        linarith
      · exact hne h
    · exact hne h
  exact ⟨fun x => ⟨_,hp x⟩,hc.subtype_mk hp⟩

private def horizontalHomeo : AxisMiddle ≃ₜ HorizontalPuncture × ℝ where
  toFun := fun x => (horizontal x,x.val.val.val.1)
  invFun := fun x =>
    ⟨⟨⟨(x.2,x.1.val),fun h => x.1.property (congrArg Prod.snd h)⟩,Or.inr x.1.property⟩,
      Or.inr x.1.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  continuous_toFun := horizontal.continuous.prodMk
    (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))
  continuous_invFun :=
    ((continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)).subtype_mk _).subtype_mk _ |>.subtype_mk _

private def horizontalEquiv : AxisMiddle ≃ₕ HorizontalPuncture :=
  horizontalHomeo.toHomotopyEquiv.trans
    (KnotHolonomy.Handoff20261011.IntegralHurewiczTorusCover.productContractibleHomotopyEquivZ
      HorizontalPuncture ℝ)

private def euclideanPuncturedHomeo : HorizontalPuncture ≃ₜ ({0}ᶜ : Set E3) := by
  let H := SphereChart.euclideanCoordinates
  apply H.toHomeomorph.subtype
  intro x
  change x ≠ 0 ↔ H x ≠ 0
  have h : H x = 0 ↔ x = 0 :=
    ⟨fun h => H.injective (h.trans H.map_zero.symm),fun h => h ▸ H.map_zero⟩
  exact not_congr h.symm

private def normHorizontalEquiv : HorizontalPuncture ≃ₕ StandardS2 :=
  euclideanPuncturedHomeo.toHomotopyEquiv.trans (puncturedSpaceSphereHomotopyEquiv E3)

private def normHorizontal : C(HorizontalPuncture,StandardS2) := normHorizontalEquiv.toFun

private theorem normHorizontal_value (x : HorizontalPuncture) :
    (normHorizontal x : E3) = ‖SphereChart.euclideanCoordinates (x : R3)‖⁻¹ •
      SphereChart.euclideanCoordinates (x : R3) :=
  puncturedSpaceSphereHomotopyEquiv_apply E3 (euclideanPuncturedHomeo x)

private def capBoundary : integralSingularHomology 3 AxisPuncture ≃ₗ[ℤ]
    integralSingularHomology 2 AxisMiddle := by
  letI : ContractibleSpace (cap (-1)) := cap_contractible (-1) (by norm_num)
  letI : ContractibleSpace (cap 1) := cap_contractible 1 (by norm_num)
  exact integralHomologyContractibleCoverEquiv 1 (cap (-1)) (cap 1)
    (cap_open (-1)) (cap_open 1) cap_cover

def signedGaussBoundary (b : S3) :
    integralSingularHomology 3 puncturedE4 ≃ₗ[ℤ] integralSingularHomology 2 StandardS2 :=
  (integralSingularHomologyHomotopyEquiv 3 (unrotateHomeo b).toHomotopyEquiv).trans
    (capBoundary.trans (integralSingularHomologyHomotopyEquiv 2
      (horizontalEquiv.trans normHorizontalEquiv)))

private def physicalGauss (b : S3) (S : C(ActualSusp,puncturedE4))
    (ha : MapsTo ((unrotate b).comp S) low (cap (-1)))
    (hb : MapsTo ((unrotate b).comp S) high (cap 1)) : C(ExactTorus,StandardS2) :=
  (normHorizontal.comp horizontal).comp
    ((intersectionMap (cap (-1)) (cap 1) ((unrotate b).comp S) ha hb).comp exactEquator)

private theorem min_pos_join (q : JoinClock) (h0 : 0 < (q.1 : ℝ)) (h1 : (q.1 : ℝ) < 1) :
    0 < 4 * min 1 (2 * (1 - (q.1 : ℝ))) * min 1 (2 * (q.1 : ℝ)) := by
  exact mul_pos (mul_pos (by norm_num) (lt_min (by norm_num) (by linarith)))
    (lt_min (by norm_num) (by linarith))

private def DifferenceRead (b : S3) (U V : Circle → R3) (S : C(ActualSusp,puncturedE4)) : Prop :=
  ∀ q : JoinClock, (S (suspend q) : E4) = poleRotation b
    ((4 * (2 * (q.1 : ℝ) - 1)) • (SphereChart.northPole : E4) -
      (4 * min 1 (2 * (1 - (q.1 : ℝ))) * min 1 (2 * (q.1 : ℝ))) •
        OrientedSphereChart.inclusionLinearMap
          (‖SphereChart.euclideanCoordinates (V q.2.2 - U q.2.1)‖⁻¹ • (V q.2.2 - U q.2.1)))

private theorem rotated_read (b : S3) (U V : Circle → R3) (S : C(ActualSusp,puncturedE4))
    (h : DifferenceRead b U V S) (q : JoinClock) :
    (((unrotate b).comp S) (suspend q)).val =
      (4 * (2 * (q.1 : ℝ) - 1),
        -(4 * min 1 (2 * (1 - (q.1 : ℝ))) * min 1 (2 * (q.1 : ℝ))) •
          (‖SphereChart.euclideanCoordinates (V q.2.2 - U q.2.1)‖⁻¹ •
            (V q.2.2 - U q.2.1))) := by
  change splitAxis ((poleRotation b).symm (S (suspend q) : E4)) = _
  rw [h q,LinearIsometryEquiv.symm_apply_apply,splitAxis_formula]

private theorem horizontal_nonzero (U V : Circle → R3) (hne : ∀ z w, U z ≠ V w)
    (q : JoinClock) (h0 : 0 < (q.1 : ℝ)) (h1 : (q.1 : ℝ) < 1) :
    -(4 * min 1 (2 * (1 - (q.1 : ℝ))) * min 1 (2 * (q.1 : ℝ))) •
      (‖SphereChart.euclideanCoordinates (V q.2.2 - U q.2.1)‖⁻¹ •
        (V q.2.2 - U q.2.1)) ≠ 0 := by
  have d : V q.2.2 - U q.2.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (hne _ _))
  have h : SphereChart.euclideanCoordinates (V q.2.2 - U q.2.1) ≠ 0 :=
    fun h => d (SphereChart.euclideanCoordinates.injective (h.trans
      SphereChart.euclideanCoordinates.map_zero.symm))
  exact smul_ne_zero (neg_ne_zero.mpr (min_pos_join q h0 h1).ne')
    (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr h)) d)

private theorem actual_lower (b : S3) (U V : Circle → R3) (S : C(ActualSusp,puncturedE4))
    (h : DifferenceRead b U V S) (hn : ∀ z w, U z ≠ V w) :
    MapsTo ((unrotate b).comp S) low (cap (-1)) := by
  intro x hx
  obtain ⟨q,rfl⟩ := suspension_cover_coordinates.1 x
  change (q.1 : ℝ) < 1 at hx
  change capRegion (-1) ((((unrotate b).comp S) (suspend q)).val)
  rw [rotated_read b U V S h q]
  rcases eq_or_lt_of_le q.1.property.1 with h0 | h0
  · exact Or.inl (by dsimp; rw [← h0]; norm_num)
  · exact Or.inr (horizontal_nonzero U V hn q h0 hx)

private theorem actual_upper (b : S3) (U V : Circle → R3) (S : C(ActualSusp,puncturedE4))
    (h : DifferenceRead b U V S) (hn : ∀ z w, U z ≠ V w) :
    MapsTo ((unrotate b).comp S) high (cap 1) := by
  intro x hx
  obtain ⟨q,rfl⟩ := suspension_cover_coordinates.1 x
  change 0 < (q.1 : ℝ) at hx
  change capRegion 1 ((((unrotate b).comp S) (suspend q)).val)
  rw [rotated_read b U V S h q]
  rcases eq_or_lt_of_le q.1.property.2 with h1 | h1
  · exact Or.inl (by dsimp; rw [h1]; norm_num)
  · exact Or.inr (horizontal_nonzero U V hn q hx h1)

private theorem physicalGauss_at (b : S3) (U V : Circle → R3) (S : C(ActualSusp,puncturedE4))
    (h : DifferenceRead b U V S) (hn : ∀ z w, U z ≠ V w) (z : ExactTorus) :
    (physicalGauss b S (actual_lower b U V S h hn) (actual_upper b U V S h hn) z : E3) =
      ‖SphereChart.euclideanCoordinates (U z.1 - V z.2)‖⁻¹ •
        SphereChart.euclideanCoordinates (U z.1 - V z.2) := by
  let q : JoinClock := (halfTime,z)
  have hq : (exactEquator z).val.val = suspend q :=
    Subtype.ext (suspension_cover_coordinates.2 z)
  have hhor : (horizontal ((intersectionMap (cap (-1)) (cap 1)
      ((unrotate b).comp S) (actual_lower b U V S h hn) (actual_upper b U V S h hn))
        (exactEquator z)) : R3) =
      (4 * ‖SphereChart.euclideanCoordinates (U z.1 - V z.2)‖⁻¹) • (U z.1 - V z.2) := by
    change ((((unrotate b).comp S) ((exactEquator z).val.val)).val).2 = _
    rw [hq,rotated_read b U V S h q]
    change -(4 * min 1 (2 * (1 - (1 / 2 : ℝ))) * min 1 (2 * (1 / 2 : ℝ))) •
      (‖SphereChart.euclideanCoordinates (V z.2 - U z.1)‖⁻¹ • (V z.2 - U z.1)) = _
    rw [show V z.2 - U z.1 = -(U z.1 - V z.2) from (neg_sub _ _).symm]
    have hscale : (4 : ℝ) * min 1 (2 * (1 - 1 / 2)) * min 1 (2 * (1 / 2)) = 4 := by norm_num
    rw [hscale]
    simp only [map_neg,norm_neg,smul_neg,smul_smul]
    rw [neg_mul,neg_smul,neg_neg]
  let d := SphereChart.euclideanCoordinates (U z.1 - V z.2)
  have hd : d ≠ 0 := fun hh => sub_ne_zero.mpr (hn _ _)
    (SphereChart.euclideanCoordinates.injective (hh.trans SphereChart.euclideanCoordinates.map_zero.symm))
  let f := physicalGauss b S (actual_lower b U V S h hn) (actual_upper b U V S h hn)
  change (f z : E3) = ‖d‖⁻¹ • d
  have he : SphereChart.euclideanCoordinates
      (horizontal ((intersectionMap (cap (-1)) (cap 1) ((unrotate b).comp S)
        (actual_lower b U V S h hn) (actual_upper b U V S h hn)) (exactEquator z))) =
      (4 * ‖d‖⁻¹) • d := by rw [hhor,map_smul]
  change (normHorizontal (horizontal ((intersectionMap (cap (-1)) (cap 1)
    ((unrotate b).comp S) (actual_lower b U V S h hn) (actual_upper b U V S h hn)) (exactEquator z))) : E3) = _
  rw [normHorizontal_value,he]
  have hh : 0 < (4 : ℝ) * ‖d‖⁻¹ := mul_pos (by norm_num) (inv_pos.mpr (norm_pos_iff.mpr hd))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh,mul_inv_rev,smul_smul,
    mul_assoc,inv_mul_cancel₀ hh.ne',mul_one]

private theorem physical_target_transfer (b : S3) (U V : Circle → R3)
    («π» : C(ProductDiskRim,ActualSusp)) (S : C(ActualSusp,puncturedE4))
    (D : C(ProductDiskRim,puncturedE4)) (h : DifferenceRead b U V S) (hn : ∀ z w, U z ≠ V w)
    (n : ℤ) (hnD : integralSingularHomologyMap 3 D orderedProductRimClass =
      n • integralRelativeConnecting 3 puncturedE4 targetGenerator)
    (hv : capBoundary (integralSingularHomologyMap 3 ((unrotate b).comp D) orderedProductRimClass) =
      integralSingularHomologyMap 2
        ((intersectionMap (cap (-1)) (cap 1) ((unrotate b).comp S)
          (actual_lower b U V S h hn) (actual_upper b U V S h hn)).comp exactEquator)
        (lowerFirstTorusBoundary (integralSingularHomologyMap 3 «π» orderedProductRimClass))) :
    integralSingularHomologyMap 2
      (physicalGauss b S (actual_lower b U V S h hn) (actual_upper b U V S h hn))
      (lowerFirstTorusBoundary (integralSingularHomologyMap 3 «π» orderedProductRimClass)) =
      n • signedGaussBoundary b (integralRelativeConnecting 3 puncturedE4 targetGenerator) := by
  rw [integralSingularHomologyMap_comp] at hv
  have hh := congrArg (integralSingularHomologyMap 2 (normHorizontal.comp horizontal)) hv
  have hc := LinearMap.congr_fun (integralSingularHomologyMap_comp 2
    ((intersectionMap (cap (-1)) (cap 1) ((unrotate b).comp S)
      (actual_lower b U V S h hn) (actual_upper b U V S h hn)).comp exactEquator)
      (normHorizontal.comp horizontal))
      (lowerFirstTorusBoundary (integralSingularHomologyMap 3 «π» orderedProductRimClass))
  have htrace : signedGaussBoundary b (integralSingularHomologyMap 3 D orderedProductRimClass) =
      integralSingularHomologyMap 2
        (physicalGauss b S (actual_lower b U V S h hn) (actual_upper b U V S h hn))
        (lowerFirstTorusBoundary (integralSingularHomologyMap 3 «π» orderedProductRimClass)) :=
    hh.trans hc.symm
  rw [hnD, map_zsmul] at htrace
  exact htrace.symm

end KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary

theorem the_actual_ordered_gauss_map_reads_the_same_disk_degree_on_the_torus :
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
                                      (integralRelativeConnecting 3 puncturedE4 targetGenerator) := by
  intro m hm x hx ν ell hν hνx K d F b
  obtain ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,hEvery⟩ := the_same_original_rim_class_has_its_actual_torus_boundary
      m hm x hx ν ell hν hνx d
  refine ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,?_⟩
  intro t ht htη
  obtain ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    L,hL,hRoot,hOut,hd,R,hR,hFactor,hDegree,C,H,hHom,hCone,hCDegree,
    J,hJ,hJread,hJfiber,hJheight,hCJ,hkPole,hpPole,hdis,D,HD,hD,hDDegree,
    hRot,hFirst,hSecond,«π»,hπq,hπ,S,hS,h0,h1,hRead,hUnique,hTransfer⟩ := hEvery t ht htη
  refine ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    L,hL,hRoot,hOut,hd,R,hR,hFactor,hDegree,C,H,hHom,hCone,hCDegree,
    J,hJ,hJread,hJfiber,hJheight,hCJ,hkPole,hpPole,hdis,D,HD,hD,hDDegree,
    hRot,hFirst,hSecond,«π»,hπq,hπ,S,hS,h0,h1,hRead,?_⟩
  refine ⟨hUnique,?_⟩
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
  refine ⟨physicalGauss (b : S3) S lower upper, physicalGauss_at (b : S3) U V S h hdis,?_⟩
  let : ContractibleSpace (cap (-1)) := cap_contractible (-1) (by norm_num)
  let : ContractibleSpace (cap 1) := cap_contractible 1 (by norm_num)
  have hv := hTransfer AxisPuncture (cap (-1)) (cap 1) (cap_open (-1)) (cap_open 1)
    cap_cover (unrotate (b : S3)) lower upper
  exact physical_target_transfer (b : S3) U V «π» S D h hdis _ hDDegree hv

end KnotHolonomy.ProofExecution20261113.OriginalDiskDegreeReadsItsActualTorusBoundary
