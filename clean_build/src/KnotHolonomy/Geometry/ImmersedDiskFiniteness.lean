import KnotHolonomy.Geometry.DoublePointTransversality
import KnotHolonomy.Topology.CompactDoublePoints
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Actual finiteness of transverse immersed-disk double images

Finite-dimensional injective strict derivatives give actual local injectivity.
The actual difference map on pairs has a bijective derivative at each transverse
pair. Hence its zero is locally isolated. Compactness of the closed source disk,
together with boundary injectivity and interior/boundary norm separation, makes
the actual double-image set finite. No finite-set or no-triple certificate is
assumed, and no collar or standard-disk equivalence is asserted.
-/

noncomputable section
open Set Function Filter
open scoped Topology ContDiff EuclideanSpace NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Geometry.ImmersedDiskFiniteness
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Topology.CompactDoublePoints

/-- An injective strict derivative on a finite-dimensional domain gives an
actual open neighborhood on which the original nonlinear function is injective. -/
theorem exists_open_injOn_of_hasStrictFDerivAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {A : E →L[ℝ] F} {p : E}
    (hf : HasStrictFDerivAt f A p) (hA : Injective A) :
    ∃ u : Set E, IsOpen u ∧ p ∈ u ∧ InjOn f u := by
  obtain ⟨K, hK, hAnti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hA
  have hKreal : (0 : ℝ) < K := hK
  let c : ℝ≥0 := ⟨(K : ℝ)⁻¹ / 2, by positivity⟩
  have hc : 0 < c := by change (0 : ℝ) < (K : ℝ)⁻¹ / 2; positivity
  obtain ⟨s, hsp, hs⟩ := hf.approximates_deriv_on_nhds (c := c) (Or.inr hc)
  obtain ⟨u, hus, hu, hpu⟩ := mem_nhds_iff.mp hsp
  refine ⟨u, hu, hpu, ?_⟩
  intro x hx y hy hxy
  have hEstimate := hs x (hus hx) y (hus hy)
  rw [hxy, sub_self, zero_sub, norm_neg] at hEstimate
  have hBound : ‖x - y‖ ≤ (K : ℝ) * ‖A (x - y)‖ :=
    ZeroHomClass.bound_of_antilipschitz A hAnti (x - y)
  have hCoeff : (K : ℝ) * (c : ℝ) = 1 / 2 := by
    change (K : ℝ) * ((K : ℝ)⁻¹ / 2) = (1 : ℝ) / 2
    rw [← mul_div_assoc, mul_inv_cancel₀ (ne_of_gt hKreal)]
  have hSmall : ‖x - y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    calc
      ‖x - y‖ ≤ (K : ℝ) * ‖A (x - y)‖ := hBound
      _ ≤ (K : ℝ) * ((c : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hEstimate (le_of_lt hKreal)
      _ = (1 / 2 : ℝ) * ‖x - y‖ := by rw [← mul_assoc, hCoeff]
  have hzero : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Actual local injectivity follows from smoothness and immersion at a point. -/
theorem exists_open_injOn_of_regular (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    (p : E2) (hp : Injective (fderiv ℝ f p)) :
    ∃ u : Set E2, IsOpen u ∧ p ∈ u ∧ InjOn f u :=
  exists_open_injOn_of_hasStrictFDerivAt (hf.hasStrictFDerivAt (by simp)) hp

/-- The literal actual four-dimensional difference map on source pairs. -/
def pairDifference (f : E2 → E4) : E2 × E2 → E4 := fun x => f x.1 - f x.2

/-- The literal derivative candidate: the first tangent map minus the second. -/
def differenceDerivative (f : E2 → E4) (p q : E2) : (E2 × E2) →L[ℝ] E4 :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.fst ℝ E2 E2) -
    (fderiv ℝ f q).comp (ContinuousLinearMap.snd ℝ E2 E2)

@[simp] theorem differenceDerivative_apply (f : E2 → E4) (p q : E2) (x : E2 × E2) :
    differenceDerivative f p q x = fderiv ℝ f p x.1 - fderiv ℝ f q x.2 := rfl

/-- Global smoothness proves that the literal candidate is the actual strict derivative. -/
theorem pairDifference_hasStrictFDerivAt (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    (p q : E2) :
    HasStrictFDerivAt (pairDifference f) (differenceDerivative f p q) (p, q) := by
  exact ((hf.hasStrictFDerivAt (x := p) (by simp)).comp (p, q)
    hasStrictFDerivAt_fst).sub
    ((hf.hasStrictFDerivAt (x := q) (by simp)).comp (p, q) hasStrictFDerivAt_snd)

/-- The actual transverse tangent ranges make the actual difference derivative onto. -/
theorem differenceDerivative_surjective (f : E2 → E4) (p q : E2)
    (hdet : doublePointDeterminant f p q ≠ 0) :
    Surjective (differenceDerivative f p q) := by
  have hRanges := (DoublePointTransversality.doublePointDeterminant_ne_zero_iff f p q).mp hdet
  intro y
  have hy : y ∈ (fderiv ℝ f p).range ⊔ (fderiv ℝ f q).range := by
    rw [hRanges]
    trivial
  obtain ⟨a, ⟨u, rfl⟩, b, ⟨v, rfl⟩, huv⟩ := Submodule.mem_sup.mp hy
  refine ⟨(u, -v), ?_⟩
  rw [differenceDerivative_apply, map_neg, sub_neg_eq_add]
  convert! huv

/-- Both the actual pair source and actual target have real dimension four. -/
theorem differenceDerivative_bijective (f : E2 → E4) (p q : E2)
    (hdet : doublePointDeterminant f p q ≠ 0) :
    Bijective (differenceDerivative f p q) := by
  have hdim : Module.finrank ℝ (E2 × E2) = Module.finrank ℝ E4 := by
    simp [E2, E4, KnotHolonomy.Unknotting.SphereChart.E4, Module.finrank_prod]
  have hSurj := differenceDerivative_surjective f p q hdet
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hSurj, hSurj⟩

/-- The transverse actual difference derivative has an actual continuous inverse. -/
def differenceDerivativeEquiv (f : E2 → E4) (p q : E2)
    (hdet : doublePointDeterminant f p q ≠ 0) : (E2 × E2) ≃L[ℝ] E4 :=
  (LinearEquiv.ofBijective (differenceDerivative f p q).toLinearMap
    (differenceDerivative_bijective f p q hdet)).toContinuousLinearEquiv

@[simp] theorem differenceDerivativeEquiv_coe (f : E2 → E4) (p q : E2)
    (hdet : doublePointDeterminant f p q ≠ 0) :
    (differenceDerivativeEquiv f p q hdet : (E2 × E2) →L[ℝ] E4) =
      differenceDerivative f p q := rfl

/-- The actual inverse function theorem gives local injectivity of the actual
four-dimensional difference map at every transverse pair. -/
theorem pairDifference_locally_injective (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    (p q : E2) (hdet : doublePointDeterminant f p q ≠ 0) :
    ∃ u : Set (E2 × E2), IsOpen u ∧ (p, q) ∈ u ∧ InjOn (pairDifference f) u := by
  have hDeriv : HasStrictFDerivAt (pairDifference f)
      (differenceDerivativeEquiv f p q hdet : (E2 × E2) →L[ℝ] E4) (p, q) := by
    rw [differenceDerivativeEquiv_coe]
    exact pairDifference_hasStrictFDerivAt f hf p q
  let e := hDeriv.toOpenPartialHomeomorph (pairDifference f)
  exact ⟨e.source, e.open_source, hDeriv.mem_toOpenPartialHomeomorph_source, e.injOn⟩

/-- Every point of the actual source boundary has image norm one. -/
theorem boundary_image_norm (K : Representative) (f : E2 → E4)
    (hboundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (p : E2) (hp : ‖p‖ = 1) : ‖f p‖ = 1 := by
  obtain ⟨z, rfl⟩ := exists_circlePoint_of_norm_eq_one p hp
  rw [hboundary, ambientKnot_norm]

/-- The exact actual embedded knot boundary makes the source boundary injective. -/
theorem boundary_injective (K : Representative) (f : E2 → E4)
    (hboundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (p q : E2) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (heq : f p = f q) : p = q := by
  obtain ⟨z, rfl⟩ := exists_circlePoint_of_norm_eq_one p hp
  obtain ⟨w, rfl⟩ := exists_circlePoint_of_norm_eq_one q hq
  rw [hboundary, hboundary] at heq
  have hzw : K z = K w := Subtype.ext heq
  exact congrArg circlePoint (K.isEmbedding.injective hzw)

/-- Actual interior/boundary norm separation and the exact embedded boundary
force every distinct closed-disk coincidence pair to lie in the interior. -/
theorem distinct_coincident_closed_points_interior (K : Representative) (f : E2 → E4)
    (hboundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hinterior : ∀ p ∈ interiorD2, ‖f p‖ < 1)
    (p q : E2) (hp : p ∈ closedD2) (hq : q ∈ closedD2)
    (hpq : p ≠ q) (heq : f p = f q) : p ∈ interiorD2 ∧ q ∈ interiorD2 := by
  have hpN : ‖p‖ ≤ 1 := by
    simpa only [closedD2, Metric.mem_closedBall, dist_zero_right] using hp
  have hqN : ‖q‖ ≤ 1 := by
    simpa only [closedD2, Metric.mem_closedBall, dist_zero_right] using hq
  rcases lt_or_eq_of_le hpN with hpL | hpE <;>
    rcases lt_or_eq_of_le hqN with hqL | hqE
  · exact ⟨by simpa only [interiorD2, Metric.mem_ball, dist_zero_right] using hpL,
      by simpa only [interiorD2, Metric.mem_ball, dist_zero_right] using hqL⟩
  · have hpI : p ∈ interiorD2 := by
      simpa only [interiorD2, Metric.mem_ball, dist_zero_right] using hpL
    have hLow := hinterior p hpI
    rw [heq, boundary_image_norm K f hboundary q hqE] at hLow
    exact (lt_irrefl _ hLow).elim
  · have hqI : q ∈ interiorD2 := by
      simpa only [interiorD2, Metric.mem_ball, dist_zero_right] using hqL
    have hLow := hinterior q hqI
    rw [← heq, boundary_image_norm K f hboundary p hpE] at hLow
    exact (lt_irrefl _ hLow).elim
  · exact (hpq (boundary_injective K f hboundary p q hpE hqE heq)).elim

/-- The compact actual source disk, retaining its actual Euclidean points. -/
abbrev ClosedDisk := {p : E2 // p ∈ closedD2}

theorem closedD2_isCompact : IsCompact closedD2 := isCompact_closedBall (0 : E2) 1

/-- The original actual map restricted to the compact closed source disk. -/
def closedDiskMap (f : E2 → E4) : ClosedDisk → E4 := fun p => f p

theorem closedDiskMap_continuous (f : E2 → E4) (hf : ContDiff ℝ ∞ f) :
    Continuous (closedDiskMap f) := hf.continuous.comp continuous_subtype_val

/-- Immersion gives the compact-domain local-injectivity hypothesis directly. -/
theorem closedDiskMap_locally_injective (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    (hregular : ∀ p ∈ closedD2, Injective (fderiv ℝ f p)) (p : ClosedDisk) :
    ∃ u : Set ClosedDisk, IsOpen u ∧ p ∈ u ∧ InjOn (closedDiskMap f) u := by
  obtain ⟨u, hu, hpu, hinj⟩ := exists_open_injOn_of_regular f hf p (hregular p p.property)
  refine ⟨Subtype.val ⁻¹' u, hu.preimage continuous_subtype_val, hpu, ?_⟩
  intro x hx y hy hxy
  exact Subtype.ext (hinj hx hy hxy)

/-- The actual ambient source pair underlying a compact-domain pair. -/
def closedPairCoe : ClosedDisk × ClosedDisk → E2 × E2 := fun p => (p.1, p.2)

theorem closedPairCoe_continuous : Continuous closedPairCoe :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

/-- The actual transverse pair derivative isolates every actual coincidence pair
in the compact-domain pair space. -/
theorem closedDiskMap_pair_isolated (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f)
    (hboundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hinterior : ∀ p ∈ interiorD2, ‖f p‖ < 1)
    (htransverse : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
      p ≠ q → f p = f q → doublePointDeterminant f p q ≠ 0)
    (p : ClosedDisk × ClosedDisk) (hp : p ∈ orderedDoublePairs (closedDiskMap f)) :
    ∃ u : Set (ClosedDisk × ClosedDisk), IsOpen u ∧ p ∈ u ∧
      ∀ q ∈ u, q ∈ orderedDoublePairs (closedDiskMap f) → q = p := by
  have hne : (p.1 : E2) ≠ (p.2 : E2) := fun he => hp.1 (Subtype.ext he)
  have heq : f p.1 = f p.2 := hp.2
  obtain ⟨hpI, hqI⟩ := distinct_coincident_closed_points_interior K f hboundary hinterior
    p.1 p.2 p.1.property p.2.property hne heq
  obtain ⟨u, hu, hpu, hinj⟩ := pairDifference_locally_injective f hf p.1 p.2
    (htransverse p.1 hpI p.2 hqI hne heq)
  refine ⟨closedPairCoe ⁻¹' u, hu.preimage closedPairCoe_continuous, hpu, ?_⟩
  intro q hqu hq
  have hDifference : pairDifference f (closedPairCoe q) =
      pairDifference f (closedPairCoe p) := by
    change f q.1 - f q.2 = f p.1 - f p.2
    rw [show f q.1 = f q.2 from hq.2, heq, sub_self, sub_self]
  have hqp : closedPairCoe q = closedPairCoe p := hinj hqu hpu hDifference
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hqp))
    (Subtype.ext (congrArg Prod.snd hqp))

/-- The actual ordered coincidence pairs are finite, from compactness and
geometrically proved local injectivity/isolation. -/
theorem orderedDoublePairs_closedDiskMap_finite (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f)
    (hregular : ∀ p ∈ closedD2, Injective (fderiv ℝ f p))
    (hboundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hinterior : ∀ p ∈ interiorD2, ‖f p‖ < 1)
    (htransverse : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
      p ≠ q → f p = f q → doublePointDeterminant f p q ≠ 0) :
    (orderedDoublePairs (closedDiskMap f)).Finite := by
  let : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp closedD2_isCompact
  exact orderedDoublePairs_finite (closedDiskMap f) (closedDiskMap_continuous f hf)
    (closedDiskMap_locally_injective f hf hregular)
    (closedDiskMap_pair_isolated K f hf hboundary hinterior htransverse)

/-- The frozen actual interior double-image set is exactly the actual image set
of the compact-domain ordered coincidence pairs. -/
theorem doubleImages_eq_doubleImageSet (K : Representative) (f : E2 → E4)
    (hboundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hinterior : ∀ p ∈ interiorD2, ‖f p‖ < 1) :
    doubleImages f = doubleImageSet (closedDiskMap f) := by
  ext y
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hpy, hqy⟩
    apply (mem_doubleImageSet _ _).mpr
    refine ⟨⟨p, interiorD2_subset_closedD2 hp⟩, ⟨q, interiorD2_subset_closedD2 hq⟩,
      ?_, hpy, hqy⟩
    exact fun he => hpq (congrArg Subtype.val he)
  · intro hy
    obtain ⟨p, q, hpq, hpy, hqy⟩ := (mem_doubleImageSet _ _).mp hy
    have hne : (p : E2) ≠ (q : E2) := fun he => hpq (Subtype.ext he)
    obtain ⟨hpI, hqI⟩ := distinct_coincident_closed_points_interior K f hboundary hinterior
      p q p.property q.property hne (hpy.trans hqy.symm)
    exact ⟨p, hpI, q, hqI, hne, hpy, hqy⟩

/-- The actual shared double-image set is finite under geometric regularity,
exact embedded boundary, proper interior behavior and actual transverse pairs.
No no-triple or finiteness assumption is required. -/
theorem doubleImages_finite (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f)
    (hregular : ∀ p ∈ closedD2, Injective (fderiv ℝ f p))
    (hboundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hinterior : ∀ p ∈ interiorD2, ‖f p‖ < 1)
    (htransverse : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
      p ≠ q → f p = f q → doublePointDeterminant f p q ≠ 0) :
    (doubleImages f).Finite := by
  rw [doubleImages_eq_doubleImageSet K f hboundary hinterior, doubleImageSet]
  exact (orderedDoublePairs_closedDiskMap_finite K f hf hregular hboundary hinterior
    htransverse).image _
end KnotHolonomy.Geometry.ImmersedDiskFiniteness