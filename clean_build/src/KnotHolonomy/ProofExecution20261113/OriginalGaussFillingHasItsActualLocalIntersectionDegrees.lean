import KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualSignedCrossSheetRoots
import KnotHolonomy.ProofExecution20261113.OriginalDiskOrderedSignsReadItsSignedDoubleImages
import KnotHolonomy.Dots.Development.ImmersedCobordism.SignedCounts
import Mathlib.Algebra.BigOperators.Finprod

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

namespace KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualLocalIntersectionDegrees

section RootCount
variable {K : Representative}

private abbrev Ordered (d : ImmersedDisk K) := ↥(orderedDoublePairs (closedDiskMap d.map))
private abbrev Images (d : ImmersedDisk K) := ↥(doubleImages d.map)
private abbrev Positive (d : ImmersedDisk K) := ↥(positiveDoubleImages d.map)
private abbrev Negative (d : ImmersedDisk K) := ↥(negativeDoubleImages d.map)

private theorem orderedData (d : ImmersedDisk K) (i : Ordered d) :
    (i.1.1 : E2) ∈ interiorD2 ∧ (i.1.2 : E2) ∈ interiorD2 ∧
    (i.1.1 : E2) ≠ (i.1.2 : E2) ∧ d.map i.1.1 = d.map i.1.2 := by
  have hne : (i.1.1 : E2) ≠ (i.1.2 : E2) := fun e => i.property.1 (Subtype.ext e)
  have he : d.map i.1.1 = d.map i.1.2 := i.property.2
  have h := distinct_coincident_closed_points_interior K d.map d.boundary_eq d.interior_mem
    i.1.1 i.1.2 i.1.1.property i.1.2.property hne he
  exact ⟨h.1, h.2, hne, he⟩

private def imageOf (d : ImmersedDisk K) (i : Ordered d) : Images d :=
  ⟨d.map i.1.1, i.1.1, (orderedData d i).1, i.1.2, (orderedData d i).2.1,
    (orderedData d i).2.2.1, rfl, (orderedData d i).2.2.2.symm⟩

private theorem imageOf_surjective (d : ImmersedDisk K) : Surjective (imageOf d) := by
  intro z
  obtain ⟨p, hp, q, hq, hpq, hpy, hqy⟩ := z.property
  let i : Ordered d := ⟨(⟨p, interiorD2_subset_closedD2 hp⟩,
    ⟨q, interiorD2_subset_closedD2 hq⟩), fun e => hpq (congrArg Subtype.val e),
      hpy.trans hqy.symm⟩
  exact ⟨i, Subtype.ext hpy⟩

private def reverseSheets (d : ImmersedDisk K) (i : Ordered d) : Ordered d :=
  ⟨(i.1.2, i.1.1), i.property.1.symm, i.property.2.symm⟩

private theorem imageOf_reverseSheets (d : ImmersedDisk K) (i : Ordered d) :
    imageOf d (reverseSheets d i) = imageOf d i :=
  Subtype.ext i.property.2.symm

private theorem reverseSheets_ne (d : ImmersedDisk K) (i : Ordered d) :
    reverseSheets d i ≠ i := by
  intro he
  exact i.property.1 ((congrArg (fun j : Ordered d => j.val.1) he).symm)

private theorem exact_sheets (d : ImmersedDisk K) (a b : Ordered d)
    (h : imageOf d a = imageOf d b) : b = a ∨ b = reverseSheets d a := by
  have ha := orderedData d a
  have hb := orderedData d b
  have he : d.map a.1.1 = d.map b.1.1 := congrArg Subtype.val h
  have classify {x : E2} (hx : x ∈ interiorD2) (hax : d.map a.1.1 = d.map x) :
      x = (a.1.1 : E2) ∨ x = (a.1.2 : E2) := by
    rcases d.noTriple a.1.1 ha.1 a.1.2 ha.2.1 x hx ha.2.2.2 hax with h' | h' | h'
    · exact (ha.2.2.1 h').elim
    · exact Or.inl h'.symm
    · exact Or.inr h'.symm
  rcases classify hb.1 he with h₁ | h₁ <;>
    rcases classify hb.2.1 (he.trans hb.2.2.2) with h₂ | h₂
  · exact (hb.2.2.1 (h₁.trans h₂.symm)).elim
  · exact Or.inl (Subtype.ext (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)))
  · exact Or.inr (Subtype.ext (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)))
  · exact (hb.2.2.1 (h₁.trans h₂.symm)).elim

private def selectOrder (d : ImmersedDisk K) (z : Images d) : Ordered d :=
  Classical.choose (imageOf_surjective d z)

private theorem selectOrder_spec (d : ImmersedDisk K) (z : Images d) :
    imageOf d (selectOrder d z) = z := Classical.choose_spec (imageOf_surjective d z)

private def readOrder (d : ImmersedDisk K) (zb : Images d × Bool) : Ordered d :=
  if zb.2 then reverseSheets d (selectOrder d zb.1) else selectOrder d zb.1

private theorem imageOf_readOrder (d : ImmersedDisk K) (zb : Images d × Bool) :
    imageOf d (readOrder d zb) = zb.1 := by
  cases zb with
  | mk z b =>
    cases b <;> simp [readOrder, imageOf_reverseSheets, selectOrder_spec]

private theorem readOrder_bijective (d : ImmersedDisk K) : Bijective (readOrder d) := by
  constructor
  · rintro ⟨x,b⟩ ⟨y,c⟩ he
    have hxy := (imageOf_readOrder d (x,b)).symm.trans
      ((congrArg (imageOf d) he).trans (imageOf_readOrder d (y,c)))
    change x = y at hxy
    subst y
    have hn := reverseSheets_ne d (selectOrder d x)
    cases b <;> cases c <;> simp_all [readOrder, ne_comm]
  · intro i
    let z := imageOf d i
    rcases exact_sheets d (selectOrder d z) i (selectOrder_spec d z) with h | h
    · exact ⟨(z,false), h.symm⟩
    · exact ⟨(z,true), h.symm⟩

private theorem ordered_positive_iff (d : ImmersedDisk K) (i : Ordered d) :
    0 < doublePointDeterminant d.map i.1.1 i.1.2 ↔
      (imageOf d i : E4) ∈ positiveDoubleImages d.map := by
  have hi := orderedData d i
  constructor
  · intro h
    exact ⟨i.1.1, hi.1, i.1.2, hi.2.1, hi.2.2.1, rfl, hi.2.2.2.symm, h⟩
  · rintro ⟨p, hp, q, hq, hpq, hpv, hqv, hdet⟩
    have he := d.determinant_eq_of_double_preimages i.1.1 i.1.2 p q
      hi.1 hi.2.1 hp hq hi.2.2.1 hpq hi.2.2.2 hpv.symm hqv.symm
    exact he.symm ▸ hdet

private def unionImage (d : ImmersedDisk K) : Positive d ⊕ Negative d → Images d :=
  Sum.elim
    (fun z => ⟨z, positiveDoubleImages_subset d.map z.property⟩)
    (fun z => ⟨z, negativeDoubleImages_subset d.map z.property⟩)

private theorem unionImage_bijective (d : ImmersedDisk K) : Bijective (unionImage d) := by
  have hd := Set.disjoint_left.mp (signedDoubleImages_disjoint d)
  constructor
  · rintro (x | x) (y | y) he
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : Images d => (z : E4)) he))
    · exact (hd x.property ((congrArg (fun z : Images d => (z : E4)) he).symm ▸ y.property)).elim
    · exact (hd y.property ((congrArg (fun z : Images d => (z : E4)) he) ▸ x.property)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : Images d => (z : E4)) he))
  · intro z
    have hv (x : E4) : x ∈ doubleImages d.map →
        x ∈ positiveDoubleImages d.map ∪ negativeDoubleImages d.map := by
      rw [signedDoubleImages_union d]
      exact id
    rcases hv z z.property with hp | hn
    · exact ⟨Sum.inl ⟨z,hp⟩, Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨z,hn⟩, Subtype.ext rfl⟩

private def imageSign (d : ImmersedDisk K) (z : Images d) : ℤ :=
  if (z : E4) ∈ positiveDoubleImages d.map then 1 else -1

/-- The original ordered source coincidences contribute twice the signed
actual image count, in the original determinant convention. Each double image
has exactly two distinct orders: precisely these, not two assumed labels. -/
private theorem the_original_ordered_determinants_read_twice_the_signed_image_count
    (d : ImmersedDisk K) :
    (∑ᶠ i : ↥(orderedDoublePairs (closedDiskMap d.map)),
      if 0 < doublePointDeterminant d.map i.1.1 i.1.2 then (1 : ℤ) else -1) =
      2 * ((positiveDoublePointCount d : ℤ) - (negativeDoublePointCount d : ℤ)) := by
  classical
  let : Fintype (Images d) := d.finiteDoubleImages.fintype
  let : Fintype (Positive d) := d.positiveDoubleImages_finite.fintype
  let : Fintype (Negative d) := (negativeDoubleImages_finite d).fintype
  let signed (i : Ordered d) : ℤ :=
    if 0 < doublePointDeterminant d.map i.1.1 i.1.2 then 1 else -1
  have hread (zb : Images d × Bool) : imageSign d zb.1 = signed (readOrder d zb) := by
    unfold imageSign signed
    simp only [ordered_positive_iff, imageOf_readOrder]
  have h₁ : (∑ᶠ zb : Images d × Bool, imageSign d zb.1) = ∑ᶠ i : Ordered d, signed i :=
    finsum_eq_of_bijective (readOrder d) (readOrder_bijective d) hread
  have h₂ : (∑ᶠ z : Positive d ⊕ Negative d, Sum.elim (fun _ => (1 : ℤ)) (fun _ => -1) z) =
      ∑ᶠ z : Images d, imageSign d z := by
    apply finsum_eq_of_bijective (unionImage d) (unionImage_bijective d)
    rintro (p | n)
    · exact (ite_eq_left p.property).symm
    · exact (ite_eq_right (fun h => Set.disjoint_left.mp (signedDoubleImages_disjoint d) h n.property)).symm
  have hsum :
      (∑ᶠ z : Images d, imageSign d z) =
        (positiveDoublePointCount d : ℤ) - ((negativeDoubleImages d.map).ncard : ℤ) := by
    rw [← h₂, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, mul_neg, sub_eq_add_neg]
    change (Fintype.card ↥(positiveDoubleImages d.map) : ℤ) +
        -(Fintype.card ↥(negativeDoubleImages d.map) : ℤ) =
      ((positiveDoubleImages d.map).ncard : ℤ) + -((negativeDoubleImages d.map).ncard : ℤ)
    rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard]
  change (∑ᶠ i : Ordered d, signed i) =
    2 * ((positiveDoublePointCount d : ℤ) - ((negativeDoubleImages d.map).ncard : ℤ))
  rw [← h₁, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, two_nsmul]
  rw [Finset.sum_add_distrib, ← finsum_eq_sum_of_fintype, hsum]
  ring

end RootCount

/-- On the same original B4398 push-off (and with its actual boundary loop),
all genuine roots are interior, and each has precisely the local degree-four
linear map of its signed original crossing. The sum of its regular root signs
is twice the signed count of the original double images. This does not assert
that the global relative fundamental class is locally normalized or that a
boundary Gauss linking number has already been computed. -/
theorem the_original_gauss_filling_has_its_actual_local_intersection_degrees :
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
              let CrossingIndex := {q // q ∈ orderedDoublePairs (closedDiskMap d.map)}
              let C := {y : E2 × E2 // y.1 ∈ closedD2 ∧ y.2 ∈ closedD2 ∧ d.map y.1 = G t y.2}
              let Det := fun (y : E2 × E2) =>
                Matrix.det (fun i j =>
                  (![fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G t u.2) y (basis2 0,0),
                     fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G t u.2) y (basis2 1,0),
                     fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G t u.2) y (0,basis2 0),
                     fderiv ℝ (fun u : E2 × E2 => d.map u.1 - G t u.2) y (0,basis2 1)] :
                      Fin 4 → E4) j i)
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
                Finite C ∧
                (∃ e : CrossingIndex ≃ C, ∀ q, 0 < Det (e q).1 *
                  doublePointDeterminant d.map q.1.1 q.1.2) ∧
                (∑ᶠ y : C, if 0 < Det y.1 then (1 : ℤ) else -1) =
                  2 * ((positiveDoublePointCount d : ℤ) - (negativeDoublePointCount d : ℤ)) ∧
                ∀ y : C,
                  ∃ e : E4 ≃L[ℝ] (E2 × E2),
                    (∀ i : Fin 4, e (EuclideanSpace.single i 1) =
                      (![(basis2 0,0), (basis2 1,0), (0,basis2 0), (0,basis2 1)] :
                        Fin 4 → E2 × E2) i) ∧
                    ∃ (r : ℝ) (hr : 0 < r),
                      let W := Metric.ball (0 : E4) r
                      let V : Set W := {(⟨0, Metric.mem_ball_self hr⟩ : W)}ᶜ
                      (∀ v ∈ W, (y.1 + e v).1 ∈ interiorD2 ∧ (y.1 + e v).2 ∈ interiorD2) ∧
                      ∃ h : C(W,E4),
                        (∀ v : W, h v = d.map (y.1 + e (v : E4)).1 - G t (y.1 + e (v : E4)).2) ∧
                        ∃ hh : MapsTo h V ({0}ᶜ : Set E4),
                          integralRelativeHomologyMap 4 h hh =
                            (SignType.sign (Det y.1) : ℤ) • integralRelativeHomologyMap 4
                              (singularSubspaceInclusion W)
                              (neighborhoodPointComplement_mapsTo (0 : E4) W
                                (Metric.mem_ball_self hr)) := by
  intro m hm x hx ν ell hν hνx K d F b
  obtain ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,G,hk,hg,hε,hTube,hR0,hG0,_hJoint,_hVelocity,_hZeroDet,
    hLoc,hRoots,hRadius⟩ :=
    the_original_gauss_filling_has_exactly_its_actual_signed_cross_sheet_roots
      m hm x hx ν ell hν hνx d
  obtain ⟨α,_hα,hαε,η,hη,hηα,_hSwap,U,r,_hDisjoint,hU,hPersist⟩ := hRoots
  refine ⟨Q,p,j,hQ,B,hRef,hBNF,k,g,ε,η,G,hk,hg,hε,hTube,hR0,hη,hηα.trans hαε,hG0,?_⟩
  intro t ht htη CrossingIndex C Det
  obtain ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,_hPath,hClass,hGauss⟩ :=
    hRadius t ht ((htη.trans_le hηα).trans_le hαε)
  obtain ⟨hReg,e,he,hSum⟩ := hPersist t ht htη
  have : Finite CrossingIndex := hLoc.1.to_subtype
  have hFinite : Finite C := Finite.of_injective e.symm e.symm.injective
  have hsign (i : CrossingIndex) :
      0 < Det (e i).1 * doublePointDeterminant d.map i.1.1 i.1.2 := by
    rw [he i]
    exact (hReg i).2.2
  refine ⟨a,P,wP,ha,hProper,hDiag,hRim,hSmooth,hTubeMap,hBoundary,hClass,hGauss,
    hFinite,⟨e,hsign⟩,hSum.trans (the_original_ordered_determinants_read_twice_the_signed_image_count d),?_⟩
  intro y
  let i := e.symm y
  have hi : (e i).1 = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
  have hyr : y.1 = r i t := hi.symm.trans (he i)
  have hyU : y.1 ∈ U i := hyr.symm ▸ (hReg i).1
  have hInterior := (hU i).2.2.2.2 y.1 hyU
  have hdet : Det y.1 ≠ 0 := by
    have hp := hsign i
    rw [hi] at hp
    intro hz
    rw [hz,zero_mul] at hp
    exact lt_irrefl _ hp
  exact the_actual_disk_difference_local_h4_has_its_ordered_determinant_sign
    d.map (G t) y.1 d.smooth.contDiffAt (hProper y.1.2 y.2.2.1).1
    hInterior.1 hInterior.2.1 y.2.2.2 hdet

end KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualLocalIntersectionDegrees

