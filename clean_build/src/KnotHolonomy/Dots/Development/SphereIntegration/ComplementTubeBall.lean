import KnotHolonomy.Dots.Development.SphereIntegration.ConeInnerVolumeJacobian
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementTubeMeasure

/-! Actual smaller punctured tube sets, their genuine inverse source, and
compact exteriors in the fixed native complement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def complementTubeBall (K : Representative) (R : ℝ) : Set (Complement K) :=
  (fun p : Complement K => (p : S3)) ⁻¹' tubeBallImage K R

theorem complementTubeBall_isOpen (K : Representative) {R : ℝ} (hR : R ≤ tubeRadius K) :
    IsOpen (complementTubeBall K R) :=
  (tubeBallImage_isOpen K hR).preimage continuous_subtype_val

theorem complementTubeBall_subset (K : Representative) {R : ℝ} (hR : R ≤ tubeRadius K) :
    complementTubeBall K R ⊆ puncturedTube K := by
  rintro p ⟨x, hx, he⟩
  exact ⟨x, lt_of_lt_of_le hx hR, he⟩

def nativeTubeSourceOfPoint (K : Representative) (p : Complement K) (hp : p ∈ puncturedTube K) :
    nativeTubeSourceOpen K :=
  ⟨tubeInverse K p, tubeInverse_mem_domain K hp, tubeInverse_normal_ne_zero K hp⟩

@[simp] theorem nativeTubeParam_sourceOfPoint (K : Representative) (p : Complement K)
    (hp : p ∈ puncturedTube K) : nativeTubeParam K (nativeTubeSourceOfPoint K p hp) = p :=
  Subtype.ext (tubeInverse_right_inv K hp)

theorem mem_complementTubeBall_iff (K : Representative) {R : ℝ} (hR : R ≤ tubeRadius K)
    (p : Complement K) : p ∈ complementTubeBall K R ↔
      p ∈ puncturedTube K ∧ ‖(tubeInverse K p).2‖ < R := by
  constructor
  · rintro h
    have ht := complementTubeBall_subset K hR h
    refine ⟨ht, ?_⟩
    obtain ⟨x, hx, he⟩ := h
    have hi : tubeInverse K p = x := by
      unfold tubeInverse
      change tubeMap K x = (p : S3) at he
      rw [← he]
      exact (tubularHomeomorph K).left_inv (lt_of_lt_of_le hx hR)
    rwa [hi]
  · rintro ⟨hp, hr⟩
    exact ⟨tubeInverse K p, hr, tubeInverse_right_inv K hp⟩

/-- The complement of every genuine positive smaller tube is compact in the
actual knot complement; this includes the entire patch annulus and exterior. -/
theorem complementTubeBall_compl_isCompact (K : Representative) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) : IsCompact (complementTubeBall K R)ᶜ := by
  have hs : (tubeBallImage K R)ᶜ ⊆ range (fun p : Complement K => (p : S3)) := by
    intro p hp
    refine ⟨⟨p, ?_⟩, rfl⟩
    rintro ⟨s, rfl⟩
    apply hp
    exact ⟨(s, 0), by change ‖(0 : E2)‖ < R; simpa only [norm_zero] using hR, tubeMap_zero K s⟩
  exact (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff hs).mpr
    (tubeBallImage_isOpen K hRt).isClosed_compl.isCompact

/-- Exact inverse-tube coordinates of a point on the unchanged polar carrier. -/
theorem tubeInverse_tubePolarPoint (K : Representative) (s : TubeAngle) (r : TubeRadial K)
    (z : TubeAngle) : tubeInverse K (tubePolarPoint K s r z) =
      (AddCircle.homeomorphCircle' s, (r : ℝ) • circleCoordinates (AddCircle.homeomorphCircle' z)) := by
  apply (tubularHomeomorph K).left_inv
  change ‖(r : ℝ) • circleCoordinates (AddCircle.homeomorphCircle' z)‖ < tubeRadius K
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos r.property.1, circleCoordinates_norm, mul_one]
    using r.property.2

theorem tubePolarPoint_mem_tube (K : Representative) (s : TubeAngle) (r : TubeRadial K)
    (z : TubeAngle) : tubePolarPoint K s r z ∈ puncturedTube K := by
  apply (tubularHomeomorph K).map_source
  change ‖(r : ℝ) • circleCoordinates (AddCircle.homeomorphCircle' z)‖ < tubeRadius K
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos r.property.1, circleCoordinates_norm, mul_one]
    using r.property.2

theorem tubePolarPoint_mem_ball_iff (K : Representative) {R : ℝ} (hR : R ≤ tubeRadius K)
    (s : TubeAngle) (r : TubeRadial K) (z : TubeAngle) :
    tubePolarPoint K s r z ∈ complementTubeBall K R ↔ (r : ℝ) < R := by
  rw [mem_complementTubeBall_iff K hR, tubeInverse_tubePolarPoint]
  simp only [tubePolarPoint_mem_tube, true_and, norm_smul, Real.norm_eq_abs,
    abs_of_pos r.property.1, circleCoordinates_norm, mul_one]

end KnotHolonomy.Dots.Development.SphereIntegration
