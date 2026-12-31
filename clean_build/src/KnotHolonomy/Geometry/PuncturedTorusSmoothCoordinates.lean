import KnotHolonomy.Geometry.PuncturedTorusCharts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Actual smooth angular and polar coordinates near the puncture

Principal argument is used only where both circle components lie in the
complex slit plane. The normalized complex direction is proved smooth on
its actual nonzero open domain. All inverses agree with the frozen literal
radial collar. No global continuity of principal argument is asserted.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Geometry.PuncturedTorusSmoothCoordinates
open PuncturedTorusDomain PuncturedTorusCollar PuncturedTorusCharts
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

abbrev torusModel := (𝓡 1).prod (𝓡 1)
abbrev productBoundaryH := ModelProd E1 (EuclideanHalfSpace 1)
abbrev productBoundaryE := E1 × E1
abbrev productBoundaryModel := (𝓡 1).prod (𝓡∂ 1)

/-- Literal radial-first conversion of the product model's ambient coordinates. -/
def productCoordinates : productBoundaryE ≃L[ℝ] E2 :=
  ((oneCoordinate.prodCongr oneCoordinate).trans
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).trans planeCoordinates

@[simp] theorem productCoordinates_first (p : productBoundaryE) :
    productCoordinates p 0 = oneCoordinate p.2 := by
  simp [productCoordinates]

@[simp] theorem productCoordinates_second (p : productBoundaryE) :
    productCoordinates p 1 = oneCoordinate p.1 := by
  simp [productCoordinates]

/-- An actual homeomorphism of the two genuine single-half-space models. -/
def productHalfSpaceHomeomorph : productBoundaryH ≃ₜ HalfSpace where
  toFun p := ⟨productCoordinates (p.1, p.2.val), by
    simpa [oneCoordinate] using p.2.property⟩
  invFun w := ((productCoordinates.symm w.val).1,
    ⟨(productCoordinates.symm w.val).2, by
      have h := congrArg (fun v : E2 => v 0) (productCoordinates.apply_symm_apply w.val)
      rw [productCoordinates_first] at h
      have hh : 0 ≤ oneCoordinate (productCoordinates.symm w.val).2 := by
        rw [h]
        exact w.property
      simpa [oneCoordinate] using hh⟩)
  left_inv p := by
    apply ModelProd.ext
    · exact congrArg (fun a : productBoundaryE => a.1) (productCoordinates.symm_apply_apply (p.1, p.2.val))
    · apply Subtype.ext
      exact congrArg (fun a : productBoundaryE => a.2) (productCoordinates.symm_apply_apply (p.1, p.2.val))
  right_inv w := by
    apply Subtype.ext
    exact productCoordinates.apply_symm_apply w.val
  continuous_toFun := (productCoordinates.continuous.comp
    (continuous_fst.prodMk continuous_snd.subtype_val)).subtype_mk (fun p => by
      change 0 ≤ productCoordinates (p.1, p.2.val) 0
      simpa [oneCoordinate] using p.2.property)
  continuous_invFun :=
    (productCoordinates.symm.continuous.comp continuous_subtype_val).fst.prodMk
      (((productCoordinates.symm.continuous.comp continuous_subtype_val).snd).subtype_mk (fun w => by
        have h := congrArg (fun v : E2 => v 0) (productCoordinates.apply_symm_apply w.val)
        rw [productCoordinates_first] at h
        have hh : 0 ≤ oneCoordinate (productCoordinates.symm w.val).2 := by
          rw [h]
          exact w.property
        simpa [oneCoordinate] using hh))

@[simp] theorem productHalfSpace_model (p : productBoundaryH) :
    (𝓡∂ 2) (productHalfSpaceHomeomorph p) = productCoordinates (productBoundaryModel p) := rfl

@[simp] theorem productHalfSpace_symm_model (w : HalfSpace) :
    productBoundaryModel (productHalfSpaceHomeomorph.symm w) = productCoordinates.symm ((𝓡∂ 2) w) := rfl

/-- The model conversion is proved smooth in both directions using the actual linear maps. -/
def productHalfSpaceDiffeomorph : Diffeomorph productBoundaryModel (𝓡∂ 2)
    productBoundaryH HalfSpace ∞ where
  toEquiv := productHalfSpaceHomeomorph.toEquiv
  contMDiff_toFun := by
    have h : ContMDiffOn productBoundaryModel (𝓡∂ 2) ∞
        ((𝓡∂ 2).symm ∘ productCoordinates ∘ productBoundaryModel) univ :=
      (𝓡∂ 2).contMDiffOn_symm.comp
      (productCoordinates.contDiff.contMDiff.comp productBoundaryModel.contMDiff).contMDiffOn
      (fun p _ => ⟨productHalfSpaceHomeomorph p, productHalfSpace_model p⟩)
    rw [contMDiffOn_univ] at h
    convert h using 1
    funext p
    simp only [Function.comp_apply]
    rw [← productHalfSpace_model]
    exact ((𝓡∂ 2).left_inv (productHalfSpaceHomeomorph p)).symm
  contMDiff_invFun := by
    have h : ContMDiffOn (𝓡∂ 2) productBoundaryModel ∞
        (productBoundaryModel.symm ∘ productCoordinates.symm ∘ (𝓡∂ 2)) univ :=
      productBoundaryModel.contMDiffOn_symm.comp
      (productCoordinates.symm.contDiff.contMDiff.comp (𝓡∂ 2).contMDiff).contMDiffOn
      (fun w _ => ⟨productHalfSpaceHomeomorph.symm w, productHalfSpace_symm_model w⟩)
    rw [contMDiffOn_univ] at h
    convert h using 1
    funext w
    simp only [Function.comp_apply]
    rw [← productHalfSpace_symm_model]
    exact (productBoundaryModel.left_inv (productHalfSpaceHomeomorph.symm w)).symm

/-- Local angular inverse; its smoothness is asserted only on the slit-plane region below. -/
def angularInverse (y : Torus) : ℂ :=
  Complex.equivRealProdCLM.symm (Complex.arg (y.1 : ℂ), Complex.arg (y.2 : ℂ))

def slitSet : Set Torus :=
  {y | (y.1 : ℂ) ∈ Complex.slitPlane ∧ (y.2 : ℂ) ∈ Complex.slitPlane}

theorem slitSet_isOpen : IsOpen slitSet :=
  (Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp continuous_snd))

theorem complexArg_contDiffAt {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg w := by
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using
    Complex.imCLM.contDiff.contDiffAt.comp w ((Complex.contDiffAt_log (n := ∞) hw).restrict_scalars ℝ)

theorem angularInverse_contMDiffAt (y : Torus) (hy : y ∈ slitSet) :
    ContMDiffAt torusModel 𝓘(ℝ, ℂ) ∞ angularInverse y := by
  have hc₁ : ContMDiff torusModel 𝓘(ℝ, ℂ) ∞ (fun y : Torus => (y.1 : ℂ)) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  have hc₂ : ContMDiff torusModel 𝓘(ℝ, ℂ) ∞ (fun y : Torus => (y.2 : ℂ)) :=
    contMDiff_coe_sphere.comp contMDiff_snd
  have h₁ := (complexArg_contDiffAt hy.1).contMDiffAt.comp y hc₁.contMDiffAt
  have h₂ := (complexArg_contDiffAt hy.2).contMDiffAt.comp y hc₂.contMDiffAt
  exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp y (h₁.prodMk_space h₂)
/-- The actual nonzero complex domain used for normalization. -/
def nonzeroComplex : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

def normalizedDirection (w : nonzeroComplex) : Circle :=
  ⟨‖(w : ℂ)‖⁻¹ • (w : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr w.property⟩

theorem normalizedDirection_contMDiff :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ normalizedDirection := by
  apply ContMDiff.codRestrict_sphere
  · intro w
    have hnorm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun w : nonzeroComplex => ‖(w : ℂ)‖) w :=
      (contDiffAt_norm ℝ w.property).contMDiffAt.comp w contMDiff_subtype_val.contMDiffAt
    exact (hnorm.inv₀ (norm_ne_zero_iff.mpr w.property)).smul contMDiff_subtype_val.contMDiffAt

/-- Total extension only for writing formulas; smoothness below is restricted to nonzero points. -/
def totalDirection (w : ℂ) : Circle :=
  if hw : w = 0 then 1 else normalizedDirection ⟨w, hw⟩

theorem totalDirection_contMDiffAt (w : ℂ) (hw : w ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ totalDirection w := by
  have he : (fun p : nonzeroComplex => totalDirection (p : ℂ)) = normalizedDirection := by
    funext p
    have hp : (p : ℂ) ≠ 0 := p.property
    simp only [totalDirection, dite_eq_right hp]
  have hc := normalizedDirection_contMDiff.contMDiffAt (x := (⟨w, hw⟩ : nonzeroComplex))
  rw [← he] at hc
  exact contMDiffAt_subtype_iff.mp hc

/-- Actual local polar inverse of the frozen radial extension. -/
def ambientInverse (y : Torus) : Circle × ℝ :=
  (totalDirection (angularInverse y), ‖angularInverse y‖ - radius)

def polarSet : Set Torus := slitSet ∩ angularInverse ⁻¹' ({0}ᶜ : Set ℂ)

theorem polarSet_isOpen : IsOpen polarSet := by
  have hc : ContinuousOn angularInverse slitSet :=
    fun y hy => (angularInverse_contMDiffAt y hy).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage slitSet_isOpen isOpen_compl_singleton

theorem ambientInverse_contMDiffAt (y : Torus) (hy : y ∈ polarSet) :
    ContMDiffAt torusModel ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ ambientInverse y := by
  have ha := angularInverse_contMDiffAt y hy.1
  exact ((totalDirection_contMDiffAt _ hy.2).comp y ha).prodMk
    (((contDiffAt_norm ℝ hy.2).contMDiffAt.comp y ha).sub contMDiffAt_const)

theorem angularInverse_complexAngleMap (w : ℂ) (hw : ‖w‖ < outerRadius) :
    angularInverse (complexAngleMap w) = w := by
  have hr := (Complex.abs_re_le_norm w).trans_lt (hw.trans outerRadius_lt_pi)
  have hi := (Complex.abs_im_le_norm w).trans_lt (hw.trans outerRadius_lt_pi)
  apply Complex.ext <;> simp only [angularInverse, complexAngleMap, angleMap,
    Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
    add_zero, zero_add, neg_zero]
  · exact Circle.arg_exp (neg_lt_of_abs_lt hr) (lt_of_abs_lt hr).le
  · exact Circle.arg_exp (neg_lt_of_abs_lt hi) (lt_of_abs_lt hi).le

theorem complexAngleMap_mem_slitSet (w : ℂ) (hw : ‖w‖ < outerRadius) :
    complexAngleMap w ∈ slitSet := by
  have hr := (Complex.abs_re_le_norm w).trans_lt (hw.trans outerRadius_lt_pi)
  have hi := (Complex.abs_im_le_norm w).trans_lt (hw.trans outerRadius_lt_pi)
  constructor
  · change (Circle.exp w.re : ℂ) ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff_arg, Circle.arg_exp (neg_lt_of_abs_lt hr) (lt_of_abs_lt hr).le]
    exact ⟨ne_of_lt (lt_of_abs_lt hr), Circle.coe_ne_zero _⟩
  · change (Circle.exp w.im : ℂ) ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff_arg, Circle.arg_exp (neg_lt_of_abs_lt hi) (lt_of_abs_lt hi).le]
    exact ⟨ne_of_lt (lt_of_abs_lt hi), Circle.coe_ne_zero _⟩
@[simp] theorem totalDirection_pos_smul (s : ℝ) (hs : 0 < s) (z : Circle) :
    totalDirection (s • (z : ℂ)) = z := by
  have hn : ‖s • (z : ℂ)‖ = s := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hs]
  have hw : s • (z : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact ne_of_gt hs)
  apply Subtype.ext
  simp only [totalDirection, dite_eq_right hw, normalizedDirection, hn, smul_smul,
    inv_mul_cancel₀ (ne_of_gt hs), one_smul]

@[simp] theorem ambientInverse_collar (p : Source) :
    ambientInverse (collarAmbient p) = (p.1, (p.2 : ℝ)) := by
  rw [ambientInverse, collarAmbient, angularInverse_complexAngleMap _ (radialPlane_norm_lt_outerRadius p)]
  apply Prod.ext
  · exact totalDirection_pos_smul _ (radius_add_duration_pos p.2) p.1
  · rw [radialPlane_norm]
    ring

theorem collarAmbient_mem_polarSet (p : Source) : collarAmbient p ∈ polarSet := by
  refine ⟨complexAngleMap_mem_slitSet _ (radialPlane_norm_lt_outerRadius p), ?_⟩
  change angularInverse (complexAngleMap (radialPlane p)) ≠ 0
  rw [angularInverse_complexAngleMap _ (radialPlane_norm_lt_outerRadius p)]
  exact norm_ne_zero_iff.mp (by rw [radialPlane_norm]; exact ne_of_gt (radius_add_duration_pos p.2))

end KnotHolonomy.Geometry.PuncturedTorusSmoothCoordinates





