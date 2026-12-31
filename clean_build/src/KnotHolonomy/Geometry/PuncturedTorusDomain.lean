import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# An actual punctured-torus domain

The carrier is the complement, in `Circle × Circle`, of the image of the
literal open Euclidean disk of radius `1/4` in angular coordinates. The boundary
circle is the literal exponential image of the corresponding Euclidean circle.
All statements concern these actual maps and sets. No genus, surface atlas,
homology calculation, knot boundary, or Seifert form is assumed or asserted.

Only local injectivity of the angular exponential is used. No global continuity
of the principal argument function is used.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Geometry.PuncturedTorusDomain

abbrev Torus := Circle × Circle
abbrev Plane := ℝ × ℝ

/-- The fixed genuine radius of the removed angular disk. -/
def radius : ℝ := 1 / 4

@[simp] theorem radius_pos : 0 < radius := by norm_num [radius]
@[simp] theorem radius_ne_zero : radius ≠ 0 := ne_of_gt radius_pos
@[simp] theorem abs_radius : |radius| = radius := abs_of_pos radius_pos
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

theorem radius_lt_pi : radius < Real.pi := by
  have hp := Real.pi_gt_three
  norm_num [radius] at ⊢
  linarith

/-- Actual two-angle exponential coordinates on the product of circles. -/
def angleMap (p : Plane) : Torus := (Circle.exp p.1, Circle.exp p.2)

/-- The literal Euclidean open disk, expressed in real angular coordinates. -/
def openDisk : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 < radius ^ 2}

/-- Its actual closed Euclidean disk. -/
def closedDisk : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 ≤ radius ^ 2}

/-- The actual open disk image removed from the torus. -/
def puncture : Set Torus := angleMap '' openDisk

/-- The actual compact torus-minus-open-disk set. -/
def puncturedTorus : Set Torus := punctureᶜ

/-- The source carrier, with the subspace topology of the actual torus. -/
abbrev Domain := ↥puncturedTorus

/-- Same angular coordinates using the standard complex Euclidean plane. -/
def complexAngleMap (w : ℂ) : Torus := angleMap (w.re, w.im)

/-- Actual boundary circle in the torus, with the fixed radius. -/
def boundaryCircle (z : Circle) : Torus := complexAngleMap (radius • (z : ℂ))

@[simp] theorem boundaryCircle_apply (z : Circle) :
    boundaryCircle z =
      (Circle.exp (radius * (z : ℂ).re), Circle.exp (radius * (z : ℂ).im)) := by
  simp [boundaryCircle, complexAngleMap, angleMap]

theorem angleMap_continuous : Continuous angleMap := by
  exact isLocalHomeomorph_circleExp.continuous.prodMap
    isLocalHomeomorph_circleExp.continuous

theorem angleMap_isOpenMap : IsOpenMap angleMap := by
  exact isLocalHomeomorph_circleExp.isOpenMap.prodMap
    isLocalHomeomorph_circleExp.isOpenMap

theorem complexAngleMap_continuous : Continuous complexAngleMap := by
  exact angleMap_continuous.comp
    (Complex.continuous_re.prodMk Complex.continuous_im)

theorem openDisk_isOpen : IsOpen openDisk := by
  exact (continuous_fst.pow 2 |>.add (continuous_snd.pow 2)).isOpen_preimage _ isOpen_Iio

theorem puncture_isOpen : IsOpen puncture := angleMap_isOpenMap _ openDisk_isOpen

theorem puncturedTorus_isClosed : IsClosed puncturedTorus := puncture_isOpen.isClosed_compl

theorem puncturedTorus_isCompact : IsCompact puncturedTorus :=
  puncturedTorus_isClosed.isCompact

instance : CompactSpace Domain := isCompact_iff_compactSpace.mp puncturedTorus_isCompact

private theorem coords_mem_openDisk (w : ℂ) :
    (w.re, w.im) ∈ openDisk ↔ ‖w‖ < radius := by
  have hs : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    simpa [Complex.normSq_apply, pow_two] using Complex.normSq_eq_norm_sq w
  change w.re ^ 2 + w.im ^ 2 < radius ^ 2 ↔ _
  rw [hs]
  constructor <;> intro h <;> nlinarith [norm_nonneg w, radius_pos]

private theorem coords_mem_closedDisk (w : ℂ) :
    (w.re, w.im) ∈ closedDisk ↔ ‖w‖ ≤ radius := by
  have hs : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    simpa [Complex.normSq_apply, pow_two] using Complex.normSq_eq_norm_sq w
  change w.re ^ 2 + w.im ^ 2 ≤ radius ^ 2 ↔ _
  rw [hs]
  constructor <;> intro h <;> nlinarith [norm_nonneg w, radius_pos]

/-- The angular open-disk image is exactly the image of the genuine complex ball. -/
theorem puncture_eq_image_ball :
    puncture = complexAngleMap '' Metric.ball (0 : ℂ) radius := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    let w : ℂ := p.1 + p.2 * Complex.I
    have hwcoords : (w.re, w.im) = p := by simp [w]
    refine ⟨w, ?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right]
      exact (coords_mem_openDisk w).mp (hwcoords.symm ▸ hp)
    · simp only [complexAngleMap, hwcoords]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(w.re, w.im), ?_, rfl⟩
    exact (coords_mem_openDisk w).mpr (by simpa using hw)

/-- On the entire closed small disk, the genuine angular exponential is injective. -/
theorem complexAngleMap_injOn_closedBall :
    InjOn complexAngleMap (Metric.closedBall (0 : ℂ) radius) := by
  intro w hw v hv h
  have hw' : ‖w‖ ≤ radius := by simpa using hw
  have hv' : ‖v‖ ≤ radius := by simpa using hv
  have hwr : w.re ∈ Icc (-radius) radius :=
    abs_le.mp ((Complex.abs_re_le_norm w).trans hw')
  have hwi : w.im ∈ Icc (-radius) radius :=
    abs_le.mp ((Complex.abs_im_le_norm w).trans hw')
  have hvr : v.re ∈ Icc (-radius) radius :=
    abs_le.mp ((Complex.abs_re_le_norm v).trans hv')
  have hvi : v.im ∈ Icc (-radius) radius :=
    abs_le.mp ((Complex.abs_im_le_norm v).trans hv')
  have hi : InjOn Circle.exp (Icc (-radius) radius) :=
    Circle.exp_injOn_Icc (by linarith [radius_lt_pi])
  apply Complex.ext
  · exact hi hwr hvr (congrArg Prod.fst h)
  · exact hi hwi hvi (congrArg Prod.snd h)

/-- The actual closure of the removed image is the actual closed-disk image. -/
theorem closure_puncture :
    closure puncture = complexAngleMap '' Metric.closedBall (0 : ℂ) radius := by
  rw [puncture_eq_image_ball]
  apply Set.Subset.antisymm
  · apply closure_minimal
    · exact Set.image_mono Metric.ball_subset_closedBall
    · exact ((isCompact_closedBall (0 : ℂ) radius).image complexAngleMap_continuous).isClosed
  · have h := image_closure_subset_closure_image complexAngleMap_continuous
      (s := Metric.ball (0 : ℂ) radius)
    simpa only [closure_ball (0 : ℂ) radius_ne_zero] using h

@[simp] theorem scaled_circle_norm (z : Circle) : ‖radius • (z : ℂ)‖ = radius := by
  simp [Real.norm_eq_abs]

/-- Every actual complex sphere point of the fixed radius has a standard circle parameter. -/
theorem exists_scaled_circle_of_norm_eq (w : ℂ) (hw : ‖w‖ = radius) :
    ∃ z : Circle, radius • (z : ℂ) = w := by
  have hz : ‖radius⁻¹ • w‖ = 1 := by
    simp [Real.norm_eq_abs, hw]
  let z : Circle := ⟨radius⁻¹ • w, mem_sphere_zero_iff_norm.mpr hz⟩
  refine ⟨z, ?_⟩
  change radius • (radius⁻¹ • w) = w
  rw [smul_smul, mul_inv_cancel₀ radius_ne_zero, one_smul]

/-- An actual boundary image cannot lie inside the removed open disk image. -/
theorem boundaryCircle_not_mem_puncture (z : Circle) : boundaryCircle z ∉ puncture := by
  rw [puncture_eq_image_ball]
  rintro ⟨w, hw, heq⟩
  have hwb : w ∈ Metric.closedBall (0 : ℂ) radius := Metric.ball_subset_closedBall hw
  have hzb : radius • (z : ℂ) ∈ Metric.closedBall (0 : ℂ) radius := by
    simp
  have hsame : w = radius • (z : ℂ) := complexAngleMap_injOn_closedBall hwb hzb heq
  have hw' : ‖w‖ < radius := by simpa using hw
  rw [hsame, scaled_circle_norm] at hw'
  exact (lt_irrefl radius) hw'

/-- The ambient frontier in the torus of the actual compact punctured-torus set
is exactly the range of the literal boundary circle. -/
theorem frontier_puncturedTorus : frontier puncturedTorus = Set.range boundaryCircle := by
  rw [puncturedTorus, frontier_compl, puncture_isOpen.frontier_eq, closure_puncture]
  ext y
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hout⟩
    have hwle : ‖w‖ ≤ radius := by simpa using hw
    have hweq : ‖w‖ = radius := by
      apply le_antisymm hwle
      by_contra h
      have hwlt : ‖w‖ < radius := lt_of_not_ge h
      apply hout
      rw [puncture_eq_image_ball]
      exact ⟨w, by simpa using hwlt, rfl⟩
    obtain ⟨z, hz⟩ := exists_scaled_circle_of_norm_eq w hweq
    exact ⟨z, congrArg complexAngleMap hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨radius • (z : ℂ), by simp, rfl⟩, boundaryCircle_not_mem_puncture z⟩

/-- The literal boundary circle is an actual injective map. -/
theorem boundaryCircle_injective : Injective boundaryCircle := by
  intro z w h
  have hz : radius • (z : ℂ) ∈ Metric.closedBall (0 : ℂ) radius := by simp
  have hw : radius • (w : ℂ) ∈ Metric.closedBall (0 : ℂ) radius := by simp
  have hs := complexAngleMap_injOn_closedBall hz hw h
  have hs' : radius • (z : ℂ) = radius • (w : ℂ) := hs
  have heq : (z : ℂ) = (w : ℂ) := by
    have hcancel := congrArg (fun u : ℂ => radius⁻¹ • u) hs'
    simpa only [smul_smul, inv_mul_cancel₀ radius_ne_zero, one_smul] using hcancel
  exact Subtype.ext heq

/-- Actual C∞ regularity into the product-circle manifold. -/
theorem boundaryCircle_contMDiff :
    ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ boundaryCircle := by
  have hre : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun z : Circle => radius * (z : ℂ).re) :=
    (radius • Complex.reCLM).contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1))
  have him : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun z : Circle => radius * (z : ℂ).im) :=
    (radius • Complex.imCLM).contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1))
  rw [show boundaryCircle = (fun z : Circle =>
    (Circle.exp (radius * (z : ℂ).re), Circle.exp (radius * (z : ℂ).im))) from
      funext boundaryCircle_apply]
  exact (contMDiff_circleExp.comp hre).prodMk (contMDiff_circleExp.comp him)

theorem boundaryCircle_continuous : Continuous boundaryCircle := boundaryCircle_contMDiff.continuous

/-- Compactness of Circle and actual injectivity yield an actual topological embedding. -/
theorem boundaryCircle_isEmbedding : IsEmbedding boundaryCircle :=
  (boundaryCircle_continuous.isClosedEmbedding boundaryCircle_injective).isEmbedding

/-- Every actual boundary point lies in the actual compact domain. -/
theorem boundaryCircle_mem_domain (z : Circle) : boundaryCircle z ∈ puncturedTorus :=
  boundaryCircle_not_mem_puncture z

/-- The actual punctured-torus domain is nonempty, witnessed by a literal boundary point. -/
theorem puncturedTorus_nonempty : puncturedTorus.Nonempty :=
  ⟨boundaryCircle 1, boundaryCircle_mem_domain 1⟩

end KnotHolonomy.Geometry.PuncturedTorusDomain


