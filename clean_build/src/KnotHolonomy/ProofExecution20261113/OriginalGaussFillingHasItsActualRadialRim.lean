import KnotHolonomy.ProofExecution20261113.OriginalGaussFillingReadsItsActualOrientedProductRim
import KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree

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

open Topology ContinuousMap

namespace KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualRadialRim

private def ray (x : E2) : E2 := ‖x‖⁻¹ • x

private theorem norm_ray_of_ne {x : E2} (hx : x ≠ 0) : ‖ray x‖ = 1 := by
  have h : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [ray, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h.le),
    inv_mul_cancel₀ h.ne']

private theorem ray_closed (x : E2) : ray x ∈ closedD2 := by
  rw [closedD2, Metric.mem_closedBall, dist_zero_right]
  by_cases hx : x = 0
  · subst x
    simp [ray]
  · exact (norm_ray_of_ne hx).le

private def cone (f : E2 → E4) (x : E2) : E4 := ‖x‖ • f (ray x)

private theorem cone_norm_of_proper (f : E2 → E4)
    (hf : ∀ x ∈ closedD2, ‖x‖ = 1 → ‖f x‖ = 1) (x : E2) :
    ‖cone f x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · subst x
    simp [cone]
  · rw [cone, norm_smul, Real.norm_of_nonneg (norm_nonneg x),
      hf _ (ray_closed x) (norm_ray_of_ne hx), mul_one]

private theorem cone_eq_on_boundary (f : E2 → E4) {x : E2} (hx : ‖x‖ = 1) :
    cone f x = f x := by
  simp [cone, ray, hx]

private theorem cone_on_ray (f : E2 → E4) (r : ℝ) (hr : 0 ≤ r)
    (z : E2) (hz : ‖z‖ = 1) : cone f (r • z) = r • f z := by
  have hN : ‖r • z‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr, hz, mul_one]
  by_cases he : r = 0
  · simp [cone, he]
  · simp only [cone, ray, hN, smul_smul, inv_mul_cancel₀ he, one_smul]

private theorem continuous_cone (f : E2 → E4)
    (hf : ∀ x ∈ closedD2, ‖x‖ = 1 → ‖f x‖ = 1)
    (hfc : ∀ x ∈ closedD2, ContinuousAt f x) : Continuous (cone f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro y hy
    have hZero : cone f 0 = 0 := by simp [cone]
    rw [hZero, dist_zero_right, cone_norm_of_proper f hf y]
    simpa only [dist_zero_right] using hy
  · have hRay : ContinuousAt ray x :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
    exact continuous_norm.continuousAt.smul ((hfc _ (ray_closed x)).comp hRay)

private def interpolate (f : E2 → E4) (u : unitInterval) (x : E2) : E4 :=
  (1 - (u : ℝ)) • f x + (u : ℝ) • cone f x

private theorem interpolate_interior (f : E2 → E4) (u : unitInterval)
    (hfi : ∀ x ∈ interiorD2, ‖f x‖ < 1)
    (hf : ∀ x ∈ closedD2, ‖x‖ = 1 → ‖f x‖ = 1)
    {x : E2} (hx : x ∈ interiorD2) : ‖interpolate f u x‖ < 1 := by
  have hx' : ‖x‖ < 1 := by
    simpa only [interiorD2, Metric.mem_ball, dist_zero_right] using hx
  have hu : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr u.property.2
  have hmax : max ‖f x‖ ‖x‖ < 1 := max_lt (hfi x hx) hx'
  calc
    ‖interpolate f u x‖ ≤ (1 - (u : ℝ)) * ‖f x‖ + (u : ℝ) * ‖x‖ := by
      unfold interpolate
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg u.property.1,
        cone_norm_of_proper f hf]
    _ ≤ (1 - (u : ℝ)) * max ‖f x‖ ‖x‖ + (u : ℝ) * max ‖f x‖ ‖x‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) u.property.1)
    _ = max ‖f x‖ ‖x‖ := by ring
    _ < 1 := hmax

private theorem interpolate_boundary (f : E2 → E4) (u : unitInterval)
    {x : E2} (hx : ‖x‖ = 1) : interpolate f u x = f x := by
  rw [interpolate, cone_eq_on_boundary f hx, ← add_smul]
  simp

private theorem interpolate_continuousOn (f : E2 → E4)
    (hf : ∀ x ∈ closedD2, ‖x‖ = 1 → ‖f x‖ = 1)
    (hfc : ∀ x ∈ closedD2, ContinuousAt f x) :
    ContinuousOn (fun q : unitInterval × E2 => interpolate f q.1 q.2)
      (Prod.snd ⁻¹' closedD2) := by
  have hfOn : ContinuousOn f closedD2 := fun x hx => (hfc x hx).continuousWithinAt
  have hsnd : ContinuousOn (Prod.snd : unitInterval × E2 → E2) (Prod.snd ⁻¹' closedD2) :=
    continuous_snd.continuousOn
  have hf' : ContinuousOn (fun q : unitInterval × E2 => f q.2) (Prod.snd ⁻¹' closedD2) :=
    hfOn.comp hsnd (fun _ hx => hx)
  have hu : Continuous fun q : unitInterval × E2 => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub hu).continuousOn.smul hf').add
    (hu.smul ((continuous_cone f hf hfc).comp continuous_snd)).continuousOn

private theorem rim_members (y : ProductDiskRim) :
    y.1.1 ∈ closedD2 ∧ y.1.2 ∈ closedD2 ∧ (‖y.1.1‖ = 1 ∨ ‖y.1.2‖ = 1) := by
  have he : max ‖y.1.1‖ ‖y.1.2‖ = 1 := y.2
  have hle := max_le_iff.mp he.le
  refine ⟨?_, ?_, ?_⟩
  · simpa only [closedD2, Metric.mem_closedBall, dist_zero_right] using hle.1
  · simpa only [closedD2, Metric.mem_closedBall, dist_zero_right] using hle.2
  · rcases le_total ‖y.1.1‖ ‖y.1.2‖ with h | h
    · exact Or.inr ((max_eq_right h).symm.trans he)
    · exact Or.inl ((max_eq_left h).symm.trans he)

private theorem interpolate_sub_ne_zero (f g : E2 → E4) (u : unitInterval)
    (hf : ∀ x ∈ closedD2, ‖x‖ = 1 → ‖f x‖ = 1)
    (hg : ∀ x ∈ closedD2, ‖x‖ = 1 → ‖g x‖ = 1)
    (hfi : ∀ x ∈ interiorD2, ‖f x‖ < 1)
    (hgi : ∀ x ∈ interiorD2, ‖g x‖ < 1)
    (hRim : ∀ x ∈ closedD2, ∀ z ∈ closedD2, (‖x‖ = 1 ∨ ‖z‖ = 1) →
      f x - g z ≠ 0) (y : ProductDiskRim) :
    interpolate f u y.1.1 - interpolate g u y.1.2 ≠ 0 := by
  obtain ⟨h₁,h₂,hr⟩ := rim_members y
  intro hZero
  have hEq := sub_eq_zero.mp hZero
  have hN := congrArg norm hEq
  have hi (x : E2) (hx : x ∈ closedD2) (hne : ‖x‖ ≠ 1) : x ∈ interiorD2 := by
    have hle : ‖x‖ ≤ 1 := by
      simpa only [closedD2, Metric.mem_closedBall, dist_zero_right] using hx
    simpa only [interiorD2, Metric.mem_ball, dist_zero_right] using lt_of_le_of_ne hle hne
  have hf₁ : ‖y.1.1‖ = 1 := by
    rcases hr with h | h
    · exact h
    · by_contra hn
      rw [interpolate_boundary g u h, hg _ h₂ h] at hN
      exact (interpolate_interior f u hfi hf (hi _ h₁ hn)).ne hN
  have hg₁ : ‖y.1.2‖ = 1 := by
    by_contra hn
    rw [interpolate_boundary f u hf₁, hf _ h₁ hf₁] at hN
    exact (interpolate_interior g u hgi hg (hi _ h₂ hn)).ne hN.symm
  rw [interpolate_boundary f u hf₁, interpolate_boundary g u hg₁] at hZero
  exact hRim _ h₁ _ h₂ hr hZero

/-- The same physical rim difference has an explicit homotopy through proper radial fillings
to the two actual boundary cones. Its induced map on the same ordered rim class is unchanged. -/
private theorem the_actual_proper_disk_difference_has_its_radial_rim_homotopy
    {K : Representative} (d : ImmersedDisk K) (g : E2 → E4)
    (hg : ∀ x ∈ closedD2, ContDiffAt ℝ ∞ g x ∧ ‖g x‖ ≤ 1 ∧ (‖g x‖ = 1 ↔ ‖x‖ = 1))
    (hRim : ∀ x ∈ closedD2, ∀ z ∈ closedD2, (‖x‖ = 1 ∨ ‖z‖ = 1) →
      d.map x - g z ≠ 0)
    (R : C(ProductDiskRim,puncturedE4))
    (hR : ∀ y : ProductDiskRim, (R y : E4) = d.map y.1.1 - g y.1.2) :
    ∃ C : C(ProductDiskRim,puncturedE4), ∃ H : R.Homotopy C,
      (∀ y : ProductDiskRim,
        (C y : E4) = ‖y.1.1‖ • d.map (‖y.1.1‖⁻¹ • y.1.1) -
          ‖y.1.2‖ • g (‖y.1.2‖⁻¹ • y.1.2)) ∧
      (∀ (u : unitInterval) (y : ProductDiskRim),
        (H (u,y) : E4) =
          ((1 - (u : ℝ)) • d.map y.1.1 +
            (u : ℝ) • (‖y.1.1‖ • d.map (‖y.1.1‖⁻¹ • y.1.1))) -
          ((1 - (u : ℝ)) • g y.1.2 +
            (u : ℝ) • (‖y.1.2‖ • g (‖y.1.2‖⁻¹ • y.1.2)))) ∧
      (∀ (r s : ℝ) (z w : Circle) (_hr : 0 ≤ r) (_hs : 0 ≤ s)
        (hy : ‖(r • circlePoint z, s • circlePoint w)‖ = 1),
        (C ⟨(r • circlePoint z,s • circlePoint w),hy⟩ : E4) =
          r • ambientKnot K z - s • g (circlePoint w)) ∧
      integralSingularHomologyMap 3 C orderedProductRimClass =
        integralSingularHomologyMap 3 R orderedProductRimClass := by
  have hd₁ (x : E2) (_hx : x ∈ closedD2) (hx' : ‖x‖ = 1) : ‖d.map x‖ = 1 := by
    obtain ⟨z,hz⟩ := exists_circlePoint_of_norm_eq_one x hx'
    simp [← hz, d.boundary_eq]
  have hg₁ (x : E2) (hx : x ∈ closedD2) (hx' : ‖x‖ = 1) : ‖g x‖ = 1 :=
    (hg x hx).2.2.mpr hx'
  have hgi (x : E2) (hx : x ∈ interiorD2) : ‖g x‖ < 1 := by
    have hx' : ‖x‖ < 1 := by
      simpa only [interiorD2, Metric.mem_ball, dist_zero_right] using hx
    have hc : x ∈ closedD2 := by
      simpa only [closedD2, Metric.mem_closedBall, dist_zero_right] using hx'.le
    exact lt_of_le_of_ne (hg x hc).2.1 (fun he => hx'.ne ((hg x hc).2.2.mp he))
  have hdC : ∀ x ∈ closedD2, ContinuousAt d.map x := fun _ _ => d.smooth.continuous.continuousAt
  have hgC : ∀ x ∈ closedD2, ContinuousAt g x := fun x hx => (hg x hx).1.continuousAt
  let J : unitInterval × ProductDiskRim → E4 := fun q =>
    interpolate d.map q.1 q.2.1.1 - interpolate g q.1 q.2.1.2
  have hJ : Continuous J := by
    have hdq : Continuous fun q : unitInterval × ProductDiskRim => (q.1,q.2.1.1) :=
      continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    have hgq : Continuous fun q : unitInterval × ProductDiskRim => (q.1,q.2.1.2) :=
      continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    have hdj := (interpolate_continuousOn d.map hd₁ hdC).comp_continuous hdq
      (fun q => (rim_members q.2).1)
    have hgj := (interpolate_continuousOn g hg₁ hgC).comp_continuous hgq
      (fun q => (rim_members q.2).2.1)
    exact hdj.sub hgj
  have hJn (q : unitInterval × ProductDiskRim) : J q ∈ puncturedE4 :=
    interpolate_sub_ne_zero d.map g q.1 hd₁ hg₁ d.interior_mem hgi hRim q.2
  let HC : C(unitInterval × ProductDiskRim,puncturedE4) :=
    ⟨fun q => ⟨J q,hJn q⟩,hJ.subtype_mk hJn⟩
  let C : C(ProductDiskRim,puncturedE4) := HC.comp
    ((ContinuousMap.const ProductDiskRim (1 : unitInterval)).prodMk (ContinuousMap.id _))
  have hC (y : ProductDiskRim) : (C y : E4) = cone d.map y.1.1 - cone g y.1.2 := by
    change J (1,y) = _
    simp [J, interpolate]
  let H : R.Homotopy C :=
    { toContinuousMap := HC
      map_zero_left := fun y => Subtype.ext (by
        change J (0,y) = (R y : E4)
        rw [hR]
        simp [J, interpolate])
      map_one_left := fun _ => rfl }
  refine ⟨C,H, hC, fun _ _ => rfl, ?_, ?_⟩
  · intro r s z w hr hs hy
    rw [hC, cone_on_ray _ r hr _ (by simp), cone_on_ray _ s hs _ (by simp), d.boundary_eq]
  · exact DFunLike.congr_fun (integralSingularHomologyMap_homotopic 3 ⟨H⟩).symm
      orderedProductRimClass


/-- The original degree travels without a new source generator to the radial join of the two physical loops. -/
theorem the_original_gauss_filling_reads_its_actual_boundary_cone :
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
                        (∀ (r s : ℝ) (z w : Circle) (_hr : 0 ≤ r) (_hs : 0 ≤ s)
                          (hy : ‖(r • circlePoint z, s • circlePoint w)‖ = 1),
                          (C ⟨(r • circlePoint z,s • circlePoint w),hy⟩ : E4) =
                            r • ambientKnot K z - s • ((P w : S3) : E4)) ∧
                        integralSingularHomologyMap 3 C orderedProductRimClass =
                          n • integralRelativeConnecting 3 puncturedE4 targetGenerator := by
  intro m hm x hx ν ell hν hνx K d F b
  obtain ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,hEvery⟩ :=
    the_original_gauss_filling_reads_its_actual_oriented_product_rim_degree
      m hm x hx ν ell hν hνx d
  refine ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηε,hG0,?_⟩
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

end KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualRadialRim
