import KnotHolonomy.ProofExecution20261113.OriginalGaussSuspensionReadsItsActualOrderedTorus
import KnotHolonomy.Family.KnotBoundaryTorus
import KnotHolonomy.Dots.SharedGeometry
import KnotHolonomy.Handoff20261011.IntegralHurewiczTorusCover
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ContractiblePair
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality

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
private theorem b4415_m_complement_locally_path_connected (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
attribute [local instance] b4415_m_complement_locally_path_connected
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

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary

abbrev ExactTorus := Circle × Circle
abbrev JoinClock := unitInterval × ExactTorus

def pinch (t : unitInterval) : ℝ := (t : ℝ) * (1 - (t : ℝ))

def suspCoords (q : JoinClock) :=
  (q.1, pinch q.1 • circlePoint q.2.1, pinch q.1 • circlePoint q.2.2)

abbrev ActualSusp := Set.range suspCoords

private theorem pinch_continuous : Continuous pinch :=
  continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)

private theorem suspCoords_continuous : Continuous suspCoords := by
  have hc := KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.continuous
  exact continuous_fst.prodMk
    (((pinch_continuous.comp continuous_fst).smul (hc.comp (continuous_fst.comp continuous_snd))).prodMk
      ((pinch_continuous.comp continuous_fst).smul (hc.comp (continuous_snd.comp continuous_snd))))

def suspend : C(JoinClock, ActualSusp) :=
  ⟨fun q => ⟨suspCoords q,⟨q,rfl⟩⟩, suspCoords_continuous.subtype_mk _⟩

private theorem suspend_surjective : Function.Surjective suspend := by
  intro y
  obtain ⟨q,hq⟩ := y.property
  exact ⟨q,Subtype.ext hq⟩

def low : Set ActualSusp := {x | ((x.val.1 : unitInterval) : ℝ) < 1}

def high : Set ActualSusp := {x | 0 < ((x.val.1 : unitInterval) : ℝ)}

private theorem low_open : IsOpen low :=
  isOpen_lt (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) continuous_const

private theorem high_open : IsOpen high :=
  isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

private theorem low_high_cover : low ∪ high = univ := by
  ext x
  change (((x.val.1 : unitInterval) : ℝ) < 1 ∨ 0 < ((x.val.1 : unitInterval) : ℝ)) ↔ True
  constructor
  · exact fun _ => trivial
  · intro _
    by_cases h : ((x.val.1 : unitInterval) : ℝ) < 1
    · exact Or.inl h
    · exact Or.inr (by linarith)

private def shrinkTime (s t : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * (t : ℝ), mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1,
    by nlinarith [mul_nonneg s.property.1 t.property.1,t.property.2]⟩

private def growTime (s t : unitInterval) : unitInterval :=
  ⟨(s : ℝ) + (1 - (s : ℝ)) * (t : ℝ),
    add_nonneg s.property.1 (mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1),
    by nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr t.property.2)]⟩

private def shrinkFactor (s t : unitInterval) : ℝ :=
  (1 - (s : ℝ)) * (1 - (shrinkTime s t : ℝ)) / (1 - (t : ℝ))

private def growFactor (s t : unitInterval) : ℝ :=
  (growTime s t : ℝ) * (1 - (s : ℝ)) / (t : ℝ)

private theorem shrink_pinch (s t : unitInterval) (ht : (t : ℝ) < 1) :
    shrinkFactor s t * pinch t = pinch (shrinkTime s t) := by
  unfold shrinkFactor pinch shrinkTime
  dsimp
  field_simp [show 1 - (t : ℝ) ≠ 0 by linarith]

private theorem grow_pinch (s t : unitInterval) (ht : 0 < (t : ℝ)) :
    growFactor s t * pinch t = pinch (growTime s t) := by
  unfold growFactor pinch growTime
  dsimp
  field_simp [ht.ne']
  ring

private def shrink (s t : unitInterval) : unitInterval := shrinkTime s t
private def grow (s t : unitInterval) : unitInterval := growTime s t

private theorem shrink_lt (s t : unitInterval) (h : (t : ℝ) < 1) :
    (shrink s t : ℝ) < 1 := by
  change (1 - (s : ℝ)) * (t : ℝ) < 1
  nlinarith [mul_nonneg s.property.1 t.property.1]

private theorem grow_pos (s t : unitInterval) (h : 0 < (t : ℝ)) :
    0 < (grow s t : ℝ) := by
  change 0 < (s : ℝ) + (1 - (s : ℝ)) * (t : ℝ)
  nlinarith [mul_nonneg s.property.1 (sub_nonneg.mpr t.property.2)]

private def lowerHom (q : unitInterval × low) : low := by
  let s := q.1
  let t := q.2.val.val.1
  let f := shrinkFactor s t
  have h : (t : ℝ) < 1 := q.2.property
  refine ⟨⟨(shrink s t,f • q.2.val.val.2.1,f • q.2.val.val.2.2),?_⟩,shrink_lt s t h⟩
  obtain ⟨⟨r,z,w⟩,hr⟩ := q.2.val.property
  have ht : r = t := congrArg Prod.fst hr
  have hz : pinch r • circlePoint z = q.2.val.val.2.1 :=
    congrArg (fun x => x.2.1) hr
  have hw : pinch r • circlePoint w = q.2.val.val.2.2 :=
    congrArg (fun x => x.2.2) hr
  refine ⟨(shrink s t,z,w),?_⟩
  change (shrink s t, pinch (shrink s t) • circlePoint z, pinch (shrink s t) • circlePoint w) = _
  rw [← hz,← hw,ht,smul_smul,smul_smul,shrink_pinch s t h]
  rfl

private def upperHom (q : unitInterval × high) : high := by
  let s := q.1
  let t := q.2.val.val.1
  let f := growFactor s t
  have h : 0 < (t : ℝ) := q.2.property
  refine ⟨⟨(grow s t,f • q.2.val.val.2.1,f • q.2.val.val.2.2),?_⟩,grow_pos s t h⟩
  obtain ⟨⟨r,z,w⟩,hr⟩ := q.2.val.property
  have ht : r = t := congrArg Prod.fst hr
  have hz : pinch r • circlePoint z = q.2.val.val.2.1 :=
    congrArg (fun x => x.2.1) hr
  have hw : pinch r • circlePoint w = q.2.val.val.2.2 :=
    congrArg (fun x => x.2.2) hr
  refine ⟨(grow s t,z,w),?_⟩
  change (grow s t, pinch (grow s t) • circlePoint z, pinch (grow s t) • circlePoint w) = _
  rw [← hz,← hw,ht,smul_smul,smul_smul,grow_pinch s t h]
  rfl

private theorem lowerHom_continuous : Continuous lowerHom := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have ht : Continuous fun q : unitInterval × low => q.2.val.val.1 := by fun_prop
  have hs : Continuous fun q : unitInterval × low => q.1 := continuous_fst
  have hr : Continuous fun q : unitInterval × low => shrink q.1 q.2.val.val.1 := by
    apply Continuous.subtype_mk
    change Continuous (fun q : unitInterval × low => (1 - (q.1 : ℝ)) * (q.2.val.val.1 : ℝ))
    exact (continuous_const.sub (continuous_subtype_val.comp hs)).mul
      (continuous_subtype_val.comp ht)
  have hf : Continuous fun q : unitInterval × low => shrinkFactor q.1 q.2.val.val.1 := by
    unfold shrinkFactor
    exact ((continuous_const.sub (continuous_subtype_val.comp hs)).mul
      (continuous_const.sub (continuous_subtype_val.comp hr))).div
      (continuous_const.sub (continuous_subtype_val.comp ht)) (fun q => by
        have ht' : (q.2.val.val.1 : ℝ) < 1 := q.2.property
        linarith)
  exact hr.prodMk ((hf.smul (by fun_prop)).prodMk (hf.smul (by fun_prop)))

private theorem upperHom_continuous : Continuous upperHom := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have ht : Continuous fun q : unitInterval × high => q.2.val.val.1 := by fun_prop
  have hs : Continuous fun q : unitInterval × high => q.1 := continuous_fst
  have hr : Continuous fun q : unitInterval × high => grow q.1 q.2.val.val.1 := by
    apply Continuous.subtype_mk
    change Continuous (fun q : unitInterval × high => (q.1 : ℝ) + (1 - (q.1 : ℝ)) * (q.2.val.val.1 : ℝ))
    exact (continuous_subtype_val.comp hs).add
      ((continuous_const.sub (continuous_subtype_val.comp hs)).mul
        (continuous_subtype_val.comp ht))
  have hf : Continuous fun q : unitInterval × high => growFactor q.1 q.2.val.val.1 := by
    unfold growFactor
    exact ((continuous_subtype_val.comp hr).mul
      (continuous_const.sub (continuous_subtype_val.comp hs))).div
      (continuous_subtype_val.comp ht) (fun q =>
        ne_of_gt (show 0 < (q.2.val.val.1 : ℝ) from q.2.property))
  exact hr.prodMk ((hf.smul (by fun_prop)).prodMk (hf.smul (by fun_prop)))

private theorem lower_contractible : ContractibleSpace low := by
  let o : low := ⟨suspend (0,1,1),by change (0 : ℝ) < 1; norm_num⟩
  apply (contractible_iff_id_nullhomotopic low).2
  refine ⟨o,⟨⟨⟨lowerHom,lowerHom_continuous⟩,?_ ,?_⟩⟩⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    have ht : (x.val.val.1 : ℝ) < 1 := x.property
    have hr : shrink 0 x.val.val.1 = x.val.val.1 := by
      apply Subtype.ext
      simp [shrink,shrinkTime]
    have hf : shrinkFactor 0 x.val.val.1 = 1 := by
      rw [shrinkFactor,show shrinkTime 0 x.val.val.1 = x.val.val.1 from hr]
      simp [show 1 - (x.val.val.1 : ℝ) ≠ 0 by linarith]
    change (shrink 0 x.val.val.1, shrinkFactor 0 x.val.val.1 • x.val.val.2.1,
      shrinkFactor 0 x.val.val.1 • x.val.val.2.2) = x.val.val
    simp only [hr,hf,one_smul]
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    have hr : shrink 1 x.val.val.1 = 0 := by
      apply Subtype.ext
      simp [shrink,shrinkTime]
    change (shrink 1 x.val.val.1, shrinkFactor 1 x.val.val.1 • x.val.val.2.1,
      shrinkFactor 1 x.val.val.1 • x.val.val.2.2) = suspCoords (0,1,1)
    simp [hr,shrinkFactor,suspCoords,pinch]

private theorem upper_contractible : ContractibleSpace high := by
  let o : high := ⟨suspend (1,1,1),by change (0 : ℝ) < 1; norm_num⟩
  apply (contractible_iff_id_nullhomotopic high).2
  refine ⟨o,⟨⟨⟨upperHom,upperHom_continuous⟩,?_ ,?_⟩⟩⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    have ht : 0 < (x.val.val.1 : ℝ) := x.property
    have hr : grow 0 x.val.val.1 = x.val.val.1 := by
      apply Subtype.ext
      simp [grow,growTime]
    have hf : growFactor 0 x.val.val.1 = 1 := by
      rw [growFactor,show growTime 0 x.val.val.1 = x.val.val.1 from hr]
      simp [ht.ne']
    change (grow 0 x.val.val.1, growFactor 0 x.val.val.1 • x.val.val.2.1,
      growFactor 0 x.val.val.1 • x.val.val.2.2) = x.val.val
    simp only [hr,hf,one_smul]
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    have hr : grow 1 x.val.val.1 = 1 := by
      apply Subtype.ext
      simp [grow,growTime]
    change (grow 1 x.val.val.1, growFactor 1 x.val.val.1 • x.val.val.2.1,
      growFactor 1 x.val.val.1 • x.val.val.2.2) = suspCoords (1,1,1)
    simp [hr,growFactor,suspCoords,pinch]

private def lowerFirstBoundary :
    integralSingularHomology 3 ActualSusp ≃ₗ[ℤ]
      integralSingularHomology 2 (subspaceIntersection low high) := by
  letI : ContractibleSpace low := lower_contractible
  letI : ContractibleSpace high := upper_contractible
  exact integralHomologyContractibleCoverEquiv 1 low high low_open high_open low_high_cover

private abbrev OpenClock := Ioo (0 : ℝ) 1
abbrev ActualMiddle := subspaceIntersection low high

private def midClock (x : ActualMiddle) : OpenClock :=
  ⟨x.val.val.val.1.val,x.val.property,x.property⟩

private theorem midClock_continuous : Continuous midClock := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp
    (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))

private def openClockToI (t : OpenClock) : unitInterval :=
  ⟨t.val,t.property.1.le,t.property.2.le⟩

private theorem openClockToI_continuous : Continuous openClockToI :=
  continuous_subtype_val.subtype_mk _

private theorem pinch_pos (t : unitInterval) (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) :
    0 < pinch t := mul_pos h0 (sub_pos.mpr h1)

private def midEncode : C(ExactTorus × OpenClock, ActualMiddle) := by
  have hc : Continuous (fun q : ExactTorus × OpenClock => (openClockToI q.2,q.1)) :=
    (openClockToI_continuous.comp continuous_snd).prodMk continuous_fst
  let m : C(ExactTorus × OpenClock,ActualSusp) :=
    suspend.comp ⟨fun q => (openClockToI q.2,q.1),hc⟩
  exact ⟨fun p => ⟨⟨m p,p.2.property.1⟩,p.2.property.2⟩,
    (m.continuous.subtype_mk _).subtype_mk _⟩

private def midRaw (x : ActualMiddle) :=
  ((pinch x.val.val.val.1)⁻¹ • x.val.val.val.2.1,
    (pinch x.val.val.val.1)⁻¹ • x.val.val.val.2.2)

private theorem midRaw_continuous : Continuous midRaw := by
  let g : ActualMiddle → ActualSusp := fun x => x.val.val
  have hg : Continuous g := continuous_subtype_val.comp continuous_subtype_val
  have hp := pinch_continuous.comp (continuous_fst.comp (continuous_subtype_val.comp hg))
  have hi := hp.inv₀ (fun x =>
    (pinch_pos x.val.val.val.1 x.val.property x.property).ne')
  exact (hi.smul (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp hg)))).prodMk
    (hi.smul (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp hg))))

private theorem mid_has_chart (x : ActualMiddle) :
    ∃ z w : Circle, midEncode ((z,w),midClock x) = x := by
  obtain ⟨⟨t,z,w⟩,ht⟩ := x.val.val.property
  have ht' : t = x.val.val.val.1 := congrArg Prod.fst ht
  refine ⟨z,w,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  change suspCoords (openClockToI (midClock x),z,w) = x.val.val.val
  rw [show openClockToI (midClock x) = t from ht'.symm]
  exact ht

private theorem midRaw_encode (z w : Circle) (t : OpenClock) :
    midRaw (midEncode ((z,w),t)) = (circlePoint z,circlePoint w) := by
  change ((pinch (openClockToI t))⁻¹ • (pinch (openClockToI t) • circlePoint z),
     (pinch (openClockToI t))⁻¹ • (pinch (openClockToI t) • circlePoint w)) = _
  simp only [smul_smul,inv_mul_cancel₀ (pinch_pos (openClockToI t) t.property.1 t.property.2).ne',
    one_smul]

private def circlePairEmbedding : C(ExactTorus, E2 × E2) :=
  ⟨fun z => (circlePoint z.1,circlePoint z.2),
    (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.continuous.comp
      continuous_fst).prodMk
    (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.continuous.comp
      continuous_snd)⟩

private theorem circlePair_isEmbedding : IsEmbedding circlePairEmbedding := by
  refine (circlePairEmbedding.continuous.isClosedEmbedding ?_).isEmbedding
  intro x y h
  exact Prod.ext
    (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective (congrArg Prod.fst h))
    (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective (congrArg Prod.snd h))

private theorem midRaw_in_circle (x : ActualMiddle) :
    ∃ z : ExactTorus, circlePairEmbedding z = midRaw x := by
  obtain ⟨z,w,hzw⟩ := mid_has_chart x
  exact ⟨(z,w), (midRaw_encode z w (midClock x)).symm.trans (congrArg midRaw hzw)⟩

private def middleTorusMap : C(ActualMiddle,ExactTorus) := by
  let f := fun x => Classical.choose (midRaw_in_circle x)
  refine ⟨f, circlePair_isEmbedding.continuous_iff.mpr ?_⟩
  have hf : (circlePairEmbedding : ExactTorus → E2 × E2) ∘ f = midRaw :=
    funext (fun x => Classical.choose_spec (midRaw_in_circle x))
  rw [hf]
  exact midRaw_continuous

private theorem middleTorusMap_encode (z w : Circle) (t : OpenClock) :
    middleTorusMap (midEncode ((z,w),t)) = (z,w) := by
  apply circlePair_isEmbedding.injective
  exact (Classical.choose_spec (midRaw_in_circle (midEncode ((z,w),t)))).trans (midRaw_encode z w t)

private def middleHomeomorph : ActualMiddle ≃ₜ ExactTorus × OpenClock where
  toFun := fun x => (middleTorusMap x,midClock x)
  invFun := midEncode
  left_inv x := by
    obtain ⟨z,w,hzw⟩ := mid_has_chart x
    have hread : middleTorusMap x = (z,w) :=
      (congrArg middleTorusMap hzw).symm.trans (middleTorusMap_encode z w (midClock x))
    change midEncode (middleTorusMap x,midClock x) = x
    rw [hread]
    exact hzw
  right_inv q := by
    rcases q with ⟨⟨z,w⟩,t⟩
    exact Prod.ext (middleTorusMap_encode z w t) rfl
  continuous_toFun := middleTorusMap.continuous.prodMk midClock_continuous
  continuous_invFun := midEncode.continuous

private def middleProjectionEquiv : ActualMiddle ≃ₕ ExactTorus := by
  letI : ContractibleSpace OpenClock :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1/2,by constructor <;> norm_num⟩
  exact middleHomeomorph.toHomotopyEquiv.trans
    (KnotHolonomy.Handoff20261011.IntegralHurewiczTorusCover.productContractibleHomotopyEquivZ
      ExactTorus OpenClock)

def lowerFirstTorusBoundary : integralSingularHomology 3 ActualSusp ≃ₗ[ℤ]
    integralSingularHomology 2 ExactTorus :=
  lowerFirstBoundary.trans (integralSingularHomologyHomotopyEquiv 2 middleProjectionEquiv)

private def halfClock : OpenClock := ⟨1/2,by constructor <;> norm_num⟩

def halfTime : unitInterval := openClockToI halfClock

def exactEquator : C(ExactTorus,ActualMiddle) :=
  midEncode.comp ⟨fun z => (z,halfClock),continuous_id.prodMk continuous_const⟩

theorem suspension_cover_coordinates :
    Function.Surjective suspend ∧
      ∀ z : ExactTorus, (exactEquator z).val.val.val = suspCoords (halfTime,z) :=
  ⟨suspend_surjective,fun _ => rfl⟩

private theorem exactEquator_homology (h : integralSingularHomology 2 ActualMiddle) :
    integralSingularHomologyMap 2 exactEquator
        ((integralSingularHomologyHomotopyEquiv 2 middleProjectionEquiv) h) = h := by
  have hproj : (integralSingularHomologyHomotopyEquiv 2 middleProjectionEquiv).toLinearMap =
      integralSingularHomologyMap 2 middleTorusMap := rfl
  have hall : (integralSingularHomologyMap 2 middleTorusMap)
        ((integralSingularHomologyMap 2 exactEquator) ((integralSingularHomologyHomotopyEquiv 2
          middleProjectionEquiv) h)) = (integralSingularHomologyMap 2 middleTorusMap) h := by
    rw [← LinearMap.comp_apply,← integralSingularHomologyMap_comp]
    have hc : middleTorusMap.comp exactEquator = ContinuousMap.id ExactTorus := by
      apply ContinuousMap.ext
      intro z
      exact middleTorusMap_encode z.1 z.2 halfClock
    rw [hc, integralSingularHomologyMap_id]
    rfl
  exact (integralSingularHomologyHomotopyEquiv 2 middleProjectionEquiv).injective hall

private theorem inverse_open_excision_natural {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (A₁ B₁ : Set X) (A₂ B₂ : Set Y)
    (hA₁ : IsOpen A₁) (hB₁ : IsOpen B₁) (hc₁ : A₁ ∪ B₁ = univ)
    (hA₂ : IsOpen A₂) (hB₂ : IsOpen B₂) (hc₂ : A₂ ∪ B₂ = univ)
    (hfA : MapsTo f A₁ A₂) (hfB : MapsTo f B₁ B₂)
    (a : integralRelativeHomology 3 A₁) :
    let fB := singularPairRestriction f hfB
    let hfI : MapsTo fB (subspaceIntersection A₁ B₁) (subspaceIntersection A₂ B₂) :=
      fun _ hx => hfA hx
    (integralRelativeOpenExcisionIso 3 A₂ B₂ hA₂ hB₂ hc₂).inv.hom
        (integralRelativeHomologyMap 3 f hfA a) =
      integralRelativeHomologyMap 3 fB hfI
        ((integralRelativeOpenExcisionIso 3 A₁ B₁ hA₁ hB₁ hc₁).inv.hom a) := by
  let fB := singularPairRestriction f hfB
  let hfI : MapsTo fB (subspaceIntersection A₁ B₁) (subspaceIntersection A₂ B₂) :=
    fun _ hx => hfA hx
  let e₁ := (integralRelativeOpenExcisionIso 3 A₁ B₁ hA₁ hB₁ hc₁).toLinearEquiv
  let e₂ := (integralRelativeOpenExcisionIso 3 A₂ B₂ hA₂ hB₂ hc₂).toLinearEquiv
  have hc : (integralRelativeHomologyMap 3 f hfA).comp e₁.toLinearMap =
      e₂.toLinearMap.comp (integralRelativeHomologyMap 3 fB hfI) := by
    change (integralRelativeHomologyMap 3 f hfA).comp
        (integralRelativeHomologyMap 3 (singularSubspaceInclusion B₁)
          (subspaceIntersection_mapsTo A₁ B₁)) =
      (integralRelativeHomologyMap 3 (singularSubspaceInclusion B₂)
          (subspaceIntersection_mapsTo A₂ B₂)).comp (integralRelativeHomologyMap 3 fB hfI)
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    rfl
  change e₂.symm (integralRelativeHomologyMap 3 f hfA a) =
    integralRelativeHomologyMap 3 fB hfI (e₁.symm a)
  apply e₂.injective
  simpa only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] using
    LinearMap.congr_fun hc (e₁.symm a)

def intersectionMap {Y : Type} [TopologicalSpace Y] (A B : Set Y)
    (f : C(ActualSusp,Y)) (hA : MapsTo f low A) (hB : MapsTo f high B) :
    C(subspaceIntersection low high,subspaceIntersection A B) :=
  singularPairRestriction (singularPairRestriction f hB) (fun _ hx => hA hx)

end KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary

/-- The literal lower-first connecting class is natural on the actual
compactified torus. In particular the compared input is the actual image
under a rim quotient; nothing is replaced by an abstract generator. -/
private theorem lowerFirstBoundary_reads_actual_factored_class
    {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (A B : Set Y) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hc : A ∪ B = univ)
    («π» : C(P,ActualSusp)) (S : C(ActualSusp,Y))
    (hSA : MapsTo S low A) (hSB : MapsTo S high B)
    (a : integralSingularHomology 3 P) :
    integralHomologyContractibleCoverEquiv 1 A B hA hB hc
        (integralSingularHomologyMap 3 (S.comp «π») a) =
      integralSingularHomologyMap 2 ((intersectionMap A B S hSA hSB).comp exactEquator)
        (lowerFirstTorusBoundary (integralSingularHomologyMap 3 «π» a)) := by
  rw [integralSingularHomologyMap_comp, integralSingularHomologyMap_comp]
  change _ = integralSingularHomologyMap 2 (intersectionMap A B S hSA hSB)
    (integralSingularHomologyMap 2 exactEquator
      ((integralSingularHomologyHomotopyEquiv 2 middleProjectionEquiv)
        (lowerFirstBoundary (integralSingularHomologyMap 3 «π» a))))
  rw [exactEquator_homology]
  let c := integralSingularHomologyMap 3 «π» a
  let fB := singularPairRestriction S hSB
  let hfI : MapsTo fB (subspaceIntersection low high) (subspaceIntersection A B) :=
    fun _ hx => hSA hx
  let e₁ := integralRelativeOpenExcisionIso 3 low high low_open high_open low_high_cover
  let e₂ := integralRelativeOpenExcisionIso 3 A B hA hB hc
  change integralRelativeConnecting 2 (subspaceIntersection A B)
      (e₂.inv.hom (integralAbsoluteToRelative 3 A (integralSingularHomologyMap 3 S c))) =
    integralSingularHomologyMap 2 (singularPairRestriction fB hfI)
      (integralRelativeConnecting 2 (subspaceIntersection low high)
        (e₁.inv.hom (integralAbsoluteToRelative 3 low c)))
  have hnat : integralAbsoluteToRelative 3 A (integralSingularHomologyMap 3 S c) =
      integralRelativeHomologyMap 3 S hSA (integralAbsoluteToRelative 3 low c) :=
    LinearMap.congr_fun (integralAbsoluteToRelative_natural 3 S hSA) c
  rw [hnat]
  rw [inverse_open_excision_natural S low high A B low_open high_open low_high_cover hA hB hc hSA hSB]
  exact (LinearMap.congr_fun (integralRelativeConnecting_natural 2 fB hfI)
    (e₁.inv.hom (integralAbsoluteToRelative 3 low c))).symm

end KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary

theorem the_same_original_rim_class_has_its_actual_torus_boundary :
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
                                ∀ (Y : Type) [TopologicalSpace Y] (A B : Set Y)
                                  [ContractibleSpace A] [ContractibleSpace B]
                                  (hA : IsOpen A) (hB : IsOpen B) (hc : A ∪ B = univ)
                                  (T : C(puncturedE4,Y))
                                  (hTA : MapsTo (T.comp S) low A)
                                  (hTB : MapsTo (T.comp S) high B),
                                  integralHomologyContractibleCoverEquiv 1 A B hA hB hc
                                    (integralSingularHomologyMap 3 (T.comp D) orderedProductRimClass) =
                                    integralSingularHomologyMap 2
                                      ((intersectionMap A B (T.comp S) hTA hTB).comp exactEquator) τ := by
  intro m hm x hx ν ell hν hνx K d F b
  obtain ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,hEvery⟩ := the_same_rim_class_factors_through_its_ordered_torus_suspension
      m hm x hx ν ell hν hνx d
  refine ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,?_⟩
  intro t ht htη
  obtain ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    L,hL,hRoot,hOut,hd,R,hR,hFactor,hDegree,C,H,hHom,hCone,hCDegree,
    J,hJ,hJread,hJfiber,hJheight,hCJ,hkPole,hpPole,hdis,D,HD,hD,hDDegree,
    hRot,hFirst,hSecond,«π»,hπq,hπ,S,hS,h0,h1,hRead⟩ := hEvery t ht htη
  refine ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    L,hL,hRoot,hOut,hd,R,hR,hFactor,hDegree,C,H,hHom,hCone,hCDegree,
    J,hJ,hJread,hJfiber,hJheight,hCJ,hkPole,hpPole,hdis,D,HD,hD,hDDegree,
    hRot,hFirst,hSecond,«π»,hπq,hπ,S,hS,h0,h1,hRead,?_⟩
  constructor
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
  · intro Y _ A B _ _ hA hB hc T hTA hTB
    rw [hS]
    exact lowerFirstBoundary_reads_actual_factored_class A B hA hB hc «π»
      (T.comp S) hTA hTB orderedProductRimClass

end KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary
