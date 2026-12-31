import KnotHolonomy.Dots.Development.ImmersedCobordism.ComplexSourceImmersionTransport

/-! # Actual half-space normal charts for the retained complex-oriented exceptional sphere -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

/-- A literal complex translation restricted to the positive real half-plane. -/
def positiveComplexTranslation (a : ℂ) : OpenPartialHomeomorph ℂ ℂ where
  toFun z := a + z
  invFun z := -a + z
  source := {z | 0 < (a + z).re}
  target := {z | 0 < z.re}
  map_source' _ h := h
  map_target' z hz := by
    change 0 < (a + (-a + z)).re
    change 0 < z.re at hz
    simpa only [add_neg_cancel_left] using hz
  left_inv' z _ := by simp only [neg_add_cancel_left]
  right_inv' z _ := by simp only [add_neg_cancel_left]
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_lt continuous_const Complex.continuous_re
  continuousOn_toFun := (continuous_const.add continuous_id).continuousOn
  continuousOn_invFun := (continuous_const.add continuous_id).continuousOn

theorem positiveComplexTranslation_smooth (a : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (positiveComplexTranslation a) :=
  (contDiff_const.add contDiff_id).contMDiff

theorem positiveComplexTranslation_inverse_smooth (a : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (positiveComplexTranslation a).symm :=
  (contDiff_const.add contDiff_id).contMDiff

def exceptionalBaseChart (b : Bool) : OpenPartialHomeomorph BlowupSphere ℂ :=
  if b then southSphereChart else northSphereChart

theorem exceptionalBaseChart_mem_maximalAtlas (b : Bool) :
    exceptionalBaseChart b ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ BlowupSphere := by
  cases b
  · exact northSphereChart_mem_maximalAtlas
  · exact southSphereChart_mem_maximalAtlas

def exceptionalParameterShift (b : Bool) (p : BlowupSphere) : ℂ := 1 - exceptionalBaseChart b p

def exceptionalSourceNormalChart (b : Bool) (p : BlowupSphere) : OpenPartialHomeomorph BlowupSphere ℂ :=
  (exceptionalBaseChart b).trans (positiveComplexTranslation (exceptionalParameterShift b p))

theorem exceptionalSourceNormalChart_mem_maximalAtlas (b : Bool) (p : BlowupSphere) :
    exceptionalSourceNormalChart b p ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ BlowupSphere := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (positiveComplexTranslation_smooth _).comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas (exceptionalBaseChart_mem_maximalAtlas b)).mono inter_subset_left)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas (exceptionalBaseChart_mem_maximalAtlas b)).comp
      (positiveComplexTranslation_inverse_smooth _).contMDiffOn (fun _ hx => hx.2)

theorem exceptionalSourceNormalChart_mem_source (b : Bool) (p : BlowupSphere)
    (hp : p ∈ (exceptionalBaseChart b).source) : p ∈ (exceptionalSourceNormalChart b p).source := by
  refine ⟨hp, ?_⟩
  change 0 < (1 - exceptionalBaseChart b p + exceptionalBaseChart b p).re
  simp

def exceptionalEuclideanChart (b : Bool) : OpenPartialHomeomorph LocalBlowup (EuclideanSpace ℝ (Fin 4)) :=
  (sheetComplexChart b).trans complexFour.toHomeomorph.toOpenPartialHomeomorph

theorem exceptionalPoint_mem_complex_chart (b : Bool) (s : BlowupSphere)
    (hs : s ∈ (exceptionalBaseChart b).source) : exceptionalPoint s ∈ (sheetComplexChart b).source := by
  cases b <;> exact hs

theorem exceptionalEuclideanChart_zero_section (b : Bool) (s : BlowupSphere) :
    exceptionalEuclideanChart b (exceptionalPoint s) = complexFour (exceptionalBaseChart b s, 0) := by
  cases b <;> rfl

theorem exceptionalEuclideanChart_smooth (b : Bool) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (exceptionalEuclideanChart b) (exceptionalEuclideanChart b).source :=
  complexFour.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas (sheetComplexChart_mem_maximalAtlas b)).mono inter_subset_left)

theorem exceptionalEuclideanChart_inverse_smooth (b : Bool) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℂ × ℂ) ∞
      (exceptionalEuclideanChart b).symm (exceptionalEuclideanChart b).target :=
  (contMDiffOn_symm_of_mem_maximalAtlas (sheetComplexChart_mem_maximalAtlas b)).comp
    complexCoordinates.contDiff.contMDiff.contMDiffOn (fun _ hx => hx.2)

def exceptionalHalfspaceNormalChart (b : Bool) (p : BlowupSphere) :
    OpenPartialHomeomorph LocalBlowup (EuclideanHalfSpace 4) :=
  (exceptionalEuclideanChart b).trans (positiveHalfspaceChart (complexFour (exceptionalParameterShift b p, 0)))

theorem exceptionalHalfspace_shift_formula (b : Bool) (p s : BlowupSphere) :
    complexFour (exceptionalParameterShift b p, 0) + exceptionalEuclideanChart b (exceptionalPoint s) =
      complexFour (exceptionalSourceNormalChart b p s, 0) := by
  rw [exceptionalEuclideanChart_zero_section, ← map_add]
  change complexFour (exceptionalParameterShift b p + exceptionalBaseChart b s, (0 : ℂ) + 0) =
    complexFour (exceptionalParameterShift b p + exceptionalBaseChart b s, 0)
  rw [add_zero]

theorem exceptionalPoint_mem_halfspace_chart (b : Bool) (p s : BlowupSphere)
    (hs : s ∈ (exceptionalSourceNormalChart b p).source) :
    exceptionalPoint s ∈ (exceptionalHalfspaceNormalChart b p).source := by
  refine ⟨⟨exceptionalPoint_mem_complex_chart b s hs.1, mem_univ _⟩, ?_⟩
  change 0 < (complexFour (exceptionalParameterShift b p, 0) +
    exceptionalEuclideanChart b (exceptionalPoint s)) 0
  rw [exceptionalHalfspace_shift_formula, complexFour_coordinates]
  exact hs.2

/-- The actual target model coordinates are the corrected complex base coordinate followed by zero fiber. -/
theorem exceptionalHalfspaceNormalChart_zero_section (b : Bool) (p s : BlowupSphere)
    (hs : s ∈ (exceptionalSourceNormalChart b p).source) :
    (𝓡∂ 4) (exceptionalHalfspaceNormalChart b p (exceptionalPoint s)) =
      complexFour (exceptionalSourceNormalChart b p s, 0) :=
  (positiveHalfspaceChart_model_apply _ _ (exceptionalPoint_mem_halfspace_chart b p s hs).2).trans
    (exceptionalHalfspace_shift_formula b p s)

theorem exceptionalHalfspaceNormalChart_mem_maximalAtlas (b : Bool) (p : BlowupSphere) :
    exceptionalHalfspaceNormalChart b p ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ LocalBlowup := by
  have hf : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞
      (exceptionalHalfspaceNormalChart b p) (exceptionalHalfspaceNormalChart b p).source :=
    (positiveHalfspaceChart_smooth _).comp ((exceptionalEuclideanChart_smooth b).mono inter_subset_left)
      (fun _ hx => hx.2)
  have hi : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞
      (exceptionalHalfspaceNormalChart b p).symm (exceptionalHalfspaceNormalChart b p).target :=
    (exceptionalEuclideanChart_inverse_smooth b).comp (positiveHalfspaceChart_inverse_smooth _).contMDiffOn
      (fun _ hx => hx.2)
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact hf.comp localBlowup_model_inverse_smooth.contMDiffOn (fun _ hx => hx)
  · exact localBlowup_model_forward_smooth.comp_contMDiffOn hi

end KnotHolonomy.Dots.Development.ImmersedCobordism
