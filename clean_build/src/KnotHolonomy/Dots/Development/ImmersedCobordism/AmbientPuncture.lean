import KnotHolonomy.Dots.Development.ImmersedCobordism.BoundaryOrientation
import KnotHolonomy.Dots.Development.ImmersedCobordism.SphereRegularity
import KnotHolonomy.Dots.Development.ImmersedCobordism.AmbientShell

/-!
# Actual ambient coordinate-ball puncture of every supplied immersed disk

All ambient charts, radii, sheet isolation, and sphere/unknot identities are
constructed from the supplied actual disk. Positive Jacobians and explicit radial
side/frame signs support orientation comparisons. A complete smooth manifold-with-
boundary/cobordism object and oriented blow-ups are not asserted by this file.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- An actual positive local ambient chart and an actual Euclidean coordinate-ball
puncture exist, with exact disk-intersection and standard-unknot normalization.
The prior source-ball deletion and this ambient deletion are proved identical on
the actual disk image, and the frozen positive-double-image count is preserved. -/
theorem exists_ambient_puncture (d : ImmersedDisk K) :
    ∃ p ∈ interiorD2, ∃ (r : ℝ) (e : OpenPartialHomeomorph E4 E4),
      0 < r ∧ ‖p‖ + r < 1 ∧
      Metric.closedBall p r ⊆ interiorD2 ∧
      Metric.closedBall (0 : E4) r ⊆ e.source ∧
      ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ v ∈ e.source, 0 < LinearMap.det (fderiv ℝ e v).toLinearMap) ∧
      e.target ⊆ Metric.ball (0 : E4) 1 ∧
      IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E4) ∞ (coordinateSphereParameter e r) ∧
      frontier (ambientPuncturedBall e r) = Metric.sphere (0 : E4) 1 ∪ coordinateSphere e r ∧
      frontier (coordinateBall e r) = coordinateSphere e r ∧
      puncturedImage d p r = (d.map '' closedD2) \ coordinateBall e r ∧
      (d.map '' closedD2) ∩ frontier (coordinateBall e r) = range (innerEnd d p r) ∧
      (∀ z : Circle, coordinateSphereParameter e r (unknotRepresentative z) = innerEnd d p r z) ∧
      (∀ z : Circle, r⁻¹ • e.symm (innerEnd d p r z) = ambientKnot unknotRepresentative z) ∧
      (puncturedPositiveDoubleImages d p r).ncard = positiveDoublePointCount d ∧
      (puncturedNegativeDoubleImages d p r).ncard = negativeDoublePointCount d ∧
      (puncturedDoubleImages d p r).ncard = totalDoublePointCount d := by
  obtain ⟨p, hp, R, hR, hmargin, hsource, _, hclean⟩ := exists_clean_patch_with_margin d
  have hsingle : d.map p ∉ doubleImages d.map := hclean p (Metric.mem_closedBall_self hR.le)
  obtain ⟨e, he0, he, hi, hpos, htarget, hplane, hisolate⟩ :=
    exists_isolated_positive_chart d hp hsingle
  obtain ⟨a, ha, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds he0)
  let r := min R a / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r ≤ R := (div_le_self (le_of_lt (lt_min hR ha)) (by norm_num)).trans (min_le_left _ _)
  have hra : r ≤ a := (div_le_self (le_of_lt (lt_min hR ha)) (by norm_num)).trans (min_le_right _ _)
  have hsource' : Metric.closedBall p r ⊆ interiorD2 :=
    (Metric.closedBall_subset_closedBall hrR).trans hsource
  have hball' : Metric.closedBall (0 : E4) r ⊆ e.source :=
    (Metric.closedBall_subset_closedBall hra).trans hball
  have hclean' : ∀ q ∈ Metric.closedBall p r, d.map q ∉ doubleImages d.map :=
    fun q hq => hclean q (Metric.closedBall_subset_closedBall hrR hq)
  have hfront := frontier_coordinateBall e he.continuous hr hball'
  refine ⟨p, hp, r, e, hr, by linarith, hsource', hball', he, hi, hpos, htarget,
    coordinateSphereParameter_isSmoothEmbedding e he hpos hr hball',
    frontier_ambientPuncturedBall e he.continuous hr hball' htarget, hfront,
    puncturedImage_eq_ambient_deletion d e hplane hisolate hball', ?_,
    coordinateSphereParameter_unknot d e hplane r,
    innerEnd_normalizes_to_standard_unknot d e hplane hr hball',
    punctured_positive_count_eq d hclean', punctured_negative_count_eq d hclean',
    punctured_total_count_eq d hclean'⟩
  rw [hfront]
  exact disk_inter_coordinateSphere d e hplane hisolate hr hball' hsource'

end KnotHolonomy.Dots.Development.ImmersedCobordism
