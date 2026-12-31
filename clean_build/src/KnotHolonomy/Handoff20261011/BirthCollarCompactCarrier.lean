import KnotHolonomy.Handoff20261011.KnotComplementCompactSupport
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarExtensionCutoff
import KnotHolonomy.Dots.Development.SphereIntegration.TubeConeImage
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The actual radial collar supplies a genuine compact support carrier

The original knot image is compact in the original S3.  The proved actual
small tube is an open neighborhood of that image, so a positive metric
collar lies inside it.  Consequently vanishing on the literal radial collar
supplies compact support in the unchanged open complement.  The scalar
cutoff's smaller radius is a concrete consumer of this geometric fact.

No compact exterior, punctured-tube compactness, or compact-support
certificate is assumed.  This module does not assert that a given closed
form vanishes there; constructing that representative remains separate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set Function Filter Topology
open scoped Manifold ContDiff

universe u v
namespace KnotHolonomy.Handoff20261011.BirthCollarCompactCarrier
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotComplementCompactSupport

/-- Every actual positive-radius tube ball contains the original knot image. -/
theorem knotImage_subset_tubeBallImage (K : Representative) {R : ℝ} (hR : 0 < R) :
    Set.range K ⊆ tubeBallImage K R := by
  rintro _ ⟨s, rfl⟩
  refine ⟨(s, (0 : E2)), ?_, tubeMap_zero K s⟩
  change ‖(0 : E2)‖ < R
  simpa using hR

/-- Compactness of the actual knot yields a positive distance collar contained
in the actual radial tube; no chosen collar neighborhood is assumed. -/
theorem exists_distance_collar_subset_tubeBallImage (K : Representative)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Complement K,
      knotImageDistance K p < δ → (p : S3) ∈ tubeBallImage K R := by
  obtain ⟨δ, hδ, hsub⟩ := (image_isCompact K).exists_thickening_subset_open
    (tubeBallImage_isOpen K hRt) (knotImage_subset_tubeBallImage K hR)
  refine ⟨δ, hδ, ?_⟩
  intro p hp
  apply hsub
  exact (Metric.mem_thickening_iff_infDist_lt (Set.range_nonempty K)).mpr hp

/-- The actual inverse identifies membership in the smaller tube with the
original radial inequality on its genuine punctured domain. -/
theorem mem_tubeBallImage_iff_inverse_bound (K : Representative) {R : ℝ}
    (hRt : R ≤ tubeRadius K) (p : Complement K) :
    (p : S3) ∈ tubeBallImage K R ↔
      p ∈ puncturedTube K ∧ ‖(tubeInverse K p).2‖ < R := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hyt : y ∈ (tubularHomeomorph K).source := lt_of_lt_of_le hy hRt
    have hp : p ∈ puncturedTube K := by
      change (p : S3) ∈ (tubularHomeomorph K).target
      rw [← he]
      exact (tubularHomeomorph K).map_source hyt
    refine ⟨hp, ?_⟩
    have hi : tubeInverse K p = y := by
      change (tubularHomeomorph K).symm (p : S3) = y
      rw [← he]
      exact (tubularHomeomorph K).left_inv hyt
    rw [hi]
    exact hy
  · rintro ⟨hp, hr⟩
    exact ⟨tubeInverse K p, hr, tubeInverse_right_inv K hp⟩

/-- A positive distance collar lies in the genuine inverse-coordinate collar. -/
theorem exists_distance_collar_subset_radial (K : Representative)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Complement K,
      knotImageDistance K p < δ →
        p ∈ puncturedTube K ∧ ‖(tubeInverse K p).2‖ < R := by
  obtain ⟨δ, hδ, hsub⟩ := exists_distance_collar_subset_tubeBallImage K hR hRt
  exact ⟨δ, hδ, fun p hp => (mem_tubeBallImage_iff_inverse_bound K hRt p).mp (hsub p hp)⟩

variable {A : Type u} [Zero A]

/-- Radial collar vanishing supplies actual compact support in Complement K. -/
theorem hasCompactSupport_of_radial_tube_zero (K : Representative)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (f : Complement K → A)
    (hzero : ∀ p, p ∈ puncturedTube K → ‖(tubeInverse K p).2‖ < R → f p = 0) :
    HasCompactSupport f := by
  obtain ⟨δ, hδ, hsub⟩ := exists_distance_collar_subset_radial K hR hRt
  apply hasCompactSupport_of_collar_zero K δ hδ f
  intro p hp
  exact hzero p (hsub p hp).1 (hsub p hp).2

/-- The already constructed scalar-extension inner radius is a legitimate
actual compact-support threshold, with no new radius certificate. -/
theorem hasCompactSupport_of_collarExtensionInner_zero (K : Representative)
    (f : Complement K → A)
    (hzero : ∀ p, p ∈ puncturedTube K →
      ‖(tubeInverse K p).2‖ ≤ collarExtensionInnerRadius K → f p = 0) :
    HasCompactSupport f := by
  apply hasCompactSupport_of_radial_tube_zero K (collarExtensionInnerRadius_pos K)
    ((collarExtensionInnerRadius_lt_inner K).trans
      ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K))).le f
  intro p hp hr
  exact hzero p hp hr.le

/-- The same actual radial threshold constructs one common compact carrier
for an arbitrary family, independent of its parameter set. -/
theorem family_exists_common_compactCarrier_of_radial_zero {P : Type v}
    (K : Representative) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (f : P → Complement K → A)
    (hzero : ∀ a p, p ∈ puncturedTube K → ‖(tubeInverse K p).2‖ < R → f a p = 0) :
    ∃ C : Set (Complement K), IsCompact C ∧ ∀ a, tsupport (f a) ⊆ C := by
  obtain ⟨δ, hδ, hsub⟩ := exists_distance_collar_subset_radial K hR hRt
  apply family_exists_common_compactCarrier K δ hδ f
  intro a p hp
  exact hzero a p (hsub p hp).1 (hsub p hp).2

end KnotHolonomy.Handoff20261011.BirthCollarCompactCarrier
