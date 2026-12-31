import KnotHolonomy.Geometry.PuncturedTorusDomain
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A literal outward radial collar of the actual punctured torus

The duration is the actual interval `[0,1/4)`. The map sends `(z,t)` to
`(exp((1/4+t) Re z), exp((1/4+t) Im z))`. Its image is an open neighborhood
of the previously proved actual boundary, in the actual compact domain.
The homeomorphism is obtained from actual maps, not supplied as a field.
No boundary atlas, orientation, genus, homology, or knot identification is
assumed or asserted in this module.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Geometry.PuncturedTorusCollar
open PuncturedTorusDomain
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

/-- Actual positive width of the literal collar. -/
def width : ℝ := radius

@[simp] theorem width_pos : 0 < width := radius_pos

/-- The larger angular radius used only to control this collar. -/
def outerRadius : ℝ := radius + width

@[simp] theorem outerRadius_pos : 0 < outerRadius := by
  dsimp [outerRadius, width]
  linarith [radius_pos]

theorem outerRadius_lt_pi : outerRadius < Real.pi := by
  have hp := Real.pi_gt_three
  norm_num [outerRadius, width, radius] at ⊢
  linarith

abbrev Duration := Ico (0 : ℝ) width
abbrev Source := Circle × Duration
abbrev AmbientSource := Circle × ℝ

/-- Literal radial plane point underlying the collar. -/
def radialPlane (p : Source) : ℂ := (radius + (p.2 : ℝ)) • (p.1 : ℂ)

/-- Ambient smooth extension, on all circle parameters and all real times. -/
def radialExtension (p : AmbientSource) : Torus :=
  complexAngleMap ((radius + p.2) • (p.1 : ℂ))

@[simp] theorem radialExtension_apply (p : AmbientSource) :
    radialExtension p =
      (Circle.exp ((radius + p.2) * (p.1 : ℂ).re),
       Circle.exp ((radius + p.2) * (p.1 : ℂ).im)) := by
  simp [radialExtension, complexAngleMap, angleMap]

/-- The actual torus-valued restriction of the smooth extension. -/
def collarAmbient (p : Source) : Torus := complexAngleMap (radialPlane p)

theorem radius_add_duration_pos (t : Duration) : 0 < radius + (t : ℝ) := by
  linarith [radius_pos, t.property.1]

@[simp] theorem radialPlane_norm (p : Source) :
    ‖radialPlane p‖ = radius + (p.2 : ℝ) := by
  change ‖(radius + (p.2 : ℝ)) • (p.1 : ℂ)‖ = radius + (p.2 : ℝ)
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs]
  exact abs_of_pos (radius_add_duration_pos p.2)

theorem radialPlane_norm_lt_outerRadius (p : Source) : ‖radialPlane p‖ < outerRadius := by
  rw [radialPlane_norm]
  dsimp [outerRadius]
  linarith [p.2.property.2]

theorem complexAngleMap_injOn_closedBall_of_lt_pi {r : ℝ} (_hr : 0 ≤ r) (hrpi : r < Real.pi) :
    InjOn complexAngleMap (Metric.closedBall (0 : ℂ) r) := by
  intro w hw v hv h
  have hw' : ‖w‖ ≤ r := by simpa using hw
  have hv' : ‖v‖ ≤ r := by simpa using hv
  have hwr : w.re ∈ Icc (-r) r := abs_le.mp ((Complex.abs_re_le_norm w).trans hw')
  have hwi : w.im ∈ Icc (-r) r := abs_le.mp ((Complex.abs_im_le_norm w).trans hw')
  have hvr : v.re ∈ Icc (-r) r := abs_le.mp ((Complex.abs_re_le_norm v).trans hv')
  have hvi : v.im ∈ Icc (-r) r := abs_le.mp ((Complex.abs_im_le_norm v).trans hv')
  have hi : InjOn Circle.exp (Icc (-r) r) := Circle.exp_injOn_Icc (by linarith)
  exact Complex.ext (hi hwr hvr (congrArg Prod.fst h))
    (hi hwi hvi (congrArg Prod.snd h))

/-- Angular coordinates are open on the actual complex plane. -/
theorem complexAngleMap_isOpenMap : IsOpenMap complexAngleMap := by
  exact angleMap_isOpenMap.comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap

/-- The larger actual angular disk gives a genuine open chart image. -/
def outerImage : Set Torus := complexAngleMap '' Metric.ball (0 : ℂ) outerRadius

theorem outerImage_isOpen : IsOpen outerImage :=
  complexAngleMap_isOpenMap _ Metric.isOpen_ball

abbrev OuterBall := Metric.ball (0 : ℂ) outerRadius

/-- Restriction of the actual angle map to the larger ball. -/
def outerBallMap (w : OuterBall) : Torus := complexAngleMap w

theorem outerBallMap_isOpenEmbedding : IsOpenEmbedding outerBallMap := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact complexAngleMap_continuous.comp continuous_subtype_val
  · intro w v h
    apply Subtype.ext
    exact complexAngleMap_injOn_closedBall_of_lt_pi outerRadius_pos.le outerRadius_lt_pi
      (Metric.ball_subset_closedBall w.property) (Metric.ball_subset_closedBall v.property) h
  · exact complexAngleMap_isOpenMap.comp Metric.isOpen_ball.isOpenMap_subtype_val

/-- Actual positive radius corresponding to a duration parameter. -/
def durationRadius (t : Duration) : Ioi (0 : ℝ) :=
  ⟨radius + (t : ℝ), radius_add_duration_pos t⟩

theorem durationRadius_isEmbedding : IsEmbedding durationRadius := by
  have h : IsEmbedding (fun t : Duration => radius + (t : ℝ)) :=
    (Homeomorph.addLeft radius).isEmbedding.comp IsEmbedding.subtypeVal
  exact h.codRestrict (Ioi (0 : ℝ)) (fun t => radius_add_duration_pos t)

/-- Actual radial embedding, obtained from the standard sphere-times-radius homeomorphism. -/
theorem radialPlane_isEmbedding : IsEmbedding radialPlane := by
  have hf : radialPlane =
      ((Subtype.val : ({0}ᶜ : Set ℂ) → ℂ) ∘ (homeomorphUnitSphereProd ℂ).symm ∘
        Prod.map (id : Circle → Circle) durationRadius) := by
    funext p
    simp [radialPlane, Function.comp_def, durationRadius,
      homeomorphUnitSphereProd_symm_apply_coe]
  rw [hf]
  exact IsEmbedding.subtypeVal.comp
    ((homeomorphUnitSphereProd ℂ).symm.isEmbedding.comp
      (IsEmbedding.id.prodMap durationRadius_isEmbedding))

/-- The actual radial plane map lands inside the genuine larger angular ball. -/
def radialBallMap (p : Source) : OuterBall :=
  ⟨radialPlane p, by simpa using radialPlane_norm_lt_outerRadius p⟩

theorem radialBallMap_isEmbedding : IsEmbedding radialBallMap :=
  radialPlane_isEmbedding.codRestrict _ (fun p => by simpa using radialPlane_norm_lt_outerRadius p)

/-- Actual torus collar map is an embedding by composition of the two genuine embeddings. -/
theorem collarAmbient_isEmbedding : IsEmbedding collarAmbient :=
  outerBallMap_isOpenEmbedding.isEmbedding.comp radialBallMap_isEmbedding

/-- The outward radial collar misses the actual removed inner open disk. -/
theorem collarAmbient_mem_domain (p : Source) : collarAmbient p ∈ puncturedTorus := by
  change collarAmbient p ∉ puncture
  rw [puncture_eq_image_ball]
  rintro ⟨w, hw, heq⟩
  have hwlt : ‖w‖ < radius := by simpa using hw
  have hwr : w ∈ Metric.closedBall (0 : ℂ) outerRadius := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    change ‖w‖ ≤ radius + width
    linarith [width_pos]
  have hpr : radialPlane p ∈ Metric.closedBall (0 : ℂ) outerRadius := by
    exact Metric.ball_subset_closedBall (by simpa using radialPlane_norm_lt_outerRadius p)
  have he : w = radialPlane p :=
    complexAngleMap_injOn_closedBall_of_lt_pi outerRadius_pos.le outerRadius_lt_pi hwr hpr heq
  rw [he, radialPlane_norm] at hwlt
  linarith [p.2.property.1]

/-- Actual collar into the actual compact punctured-torus carrier. -/
def collar (p : Source) : Domain := ⟨collarAmbient p, collarAmbient_mem_domain p⟩

@[simp] theorem collar_coe (p : Source) : (collar p : Torus) =
    (Circle.exp ((radius + (p.2 : ℝ)) * (p.1 : ℂ).re),
     Circle.exp ((radius + (p.2 : ℝ)) * (p.1 : ℂ).im)) := by
  exact radialExtension_apply (p.1, (p.2 : ℝ))

/-- The previously proved actual boundary, viewed in its actual domain. -/
def boundary (z : Circle) : Domain := ⟨boundaryCircle z, boundaryCircle_mem_domain z⟩

/-- The actual initial duration, which belongs to the half-open interval by width positivity. -/
def initialDuration : Duration := ⟨0, ⟨le_rfl, width_pos⟩⟩

@[simp] theorem collar_boundary (z : Circle) : collar (z, initialDuration) = boundary z := by
  apply Subtype.ext
  simp [collar, collarAmbient, radialPlane, initialDuration, boundary, boundaryCircle]

/-- The collar has actual C∞ ambient extension in the product manifold. -/
theorem radialExtension_contMDiff :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞ radialExtension := by
  have hr : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : AmbientSource => radius + p.2) := contMDiff_const.add contMDiff_snd
  have hcoe : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun p : AmbientSource => (p.1 : ℂ)) := contMDiff_coe_sphere.comp contMDiff_fst
  have hre := Complex.reCLM.contMDiff.comp hcoe
  have him := Complex.imCLM.contMDiff.comp hcoe
  rw [show radialExtension = (fun p : AmbientSource =>
      (Circle.exp ((radius + p.2) * (p.1 : ℂ).re),
       Circle.exp ((radius + p.2) * (p.1 : ℂ).im))) from funext radialExtension_apply]
  exact (contMDiff_circleExp.comp (hr.mul hre)).prodMk
    (contMDiff_circleExp.comp (hr.mul him))

theorem radialExtension_continuous : Continuous radialExtension := radialExtension_contMDiff.continuous

theorem collarAmbient_continuous : Continuous collarAmbient := collarAmbient_isEmbedding.continuous

theorem collar_isEmbedding : IsEmbedding collar :=
  collarAmbient_isEmbedding.codRestrict _ collarAmbient_mem_domain

theorem collar_injective : Injective collar := collar_isEmbedding.injective

theorem collar_continuous : Continuous collar := collar_isEmbedding.continuous

/-- The literal collar image is exactly the preimage of the larger open angular image. -/
theorem range_collar : Set.range collar = ((↑) : Domain → Torus) ⁻¹' outerImage := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨radialPlane p, by simpa using radialPlane_norm_lt_outerRadius p, rfl⟩
  · rintro ⟨w, hw, heq⟩
    have hwlt : ‖w‖ < outerRadius := by simpa using hw
    have hwge : radius ≤ ‖w‖ := by
      by_contra h
      have hwin : w ∈ Metric.ball (0 : ℂ) radius := by
        simpa using lt_of_not_ge h
      have hy : (y : Torus) ∉ puncture := y.property
      apply hy
      rw [puncture_eq_image_ball]
      exact ⟨w, hwin, heq⟩
    have hwpos : 0 < ‖w‖ := lt_of_lt_of_le radius_pos hwge
    have hn : ‖‖w‖⁻¹ • w‖ = 1 := by
      simp [hwpos.ne']
    let z : Circle := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr hn⟩
    let t : Duration := ⟨‖w‖ - radius, ⟨sub_nonneg.mpr hwge, by
      dsimp [outerRadius] at hwlt
      linarith⟩⟩
    have hr : radialPlane (z, t) = w := by
      change (radius + (‖w‖ - radius)) • (‖w‖⁻¹ • w) = w
      rw [show radius + (‖w‖ - radius) = ‖w‖ by ring, smul_smul,
        mul_inv_cancel₀ hwpos.ne', one_smul]
    refine ⟨(z, t), ?_⟩
    apply Subtype.ext
    change complexAngleMap (radialPlane (z, t)) = (y : Torus)
    rw [hr]
    exact heq

/-- The actual half-open collar image is open relative to the actual punctured torus. -/
theorem range_collar_isOpen : IsOpen (Set.range collar) := by
  rw [range_collar]
  exact outerImage_isOpen.preimage continuous_subtype_val

/-- The actual collar is an open embedding into the actual compact domain. -/
theorem collar_isOpenEmbedding : IsOpenEmbedding collar :=
  ⟨collar_isEmbedding, range_collar_isOpen⟩

/-- Actual homeomorphism from the literal collar cylinder to its actual open image. -/
def collarHomeomorph : Source ≃ₜ Set.range collar := collar_isEmbedding.toHomeomorph

@[simp] theorem collarHomeomorph_coe (p : Source) : (collarHomeomorph p : Domain) = collar p := rfl

/-- The open collar image contains every actual boundary point. -/
theorem boundary_mem_range_collar (z : Circle) : boundary z ∈ Set.range collar :=
  ⟨(z, initialDuration), collar_boundary z⟩

end KnotHolonomy.Geometry.PuncturedTorusCollar


