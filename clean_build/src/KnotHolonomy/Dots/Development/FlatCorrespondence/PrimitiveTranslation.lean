import KnotHolonomy.Dots.Development.FlatCorrespondence.RelativeNormalPrimitive

/-! Actual deck increments of a constructed segment primitive. Closedness and
periodic coefficients make increments constant; base normalization cancels the
longitude increment and an exact additive normal period removes the other. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
open Set Topology Filter
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual lifted segment integral is zero at its starting point. -/
@[simp] theorem segmentPrimitive_base (α : V → V →L[ℝ] ℝ) (a : V) :
    segmentPrimitive α a a = 0 := by
  simp [segmentPrimitive, Path.segment_same, curveIntegral_refl]

/-- A periodic closed form has constant actual primitive increments, equal to
the genuine lifted one-period segment integral at the chosen basepoint. -/
theorem segmentPrimitive_translation_increment {S : Set V} (hS : Convex ℝ S) (ho : IsOpen S)
    (α : V → V →L[ℝ] ℝ) (hα : DifferentiableOn ℝ α S)
    (hclosed : ∀ x ∈ S, ∀ u v, fderiv ℝ α x u v = fderiv ℝ α x v u)
    (d : V) (hmap : ∀ x ∈ S, x + d ∈ S)
    (hperiodic : ∀ x ∈ S, α (x + d) = α x) {a x : V} (ha : a ∈ S) (hx : x ∈ S) :
    segmentPrimitive α a (x + d) - segmentPrimitive α a x = segmentPrimitive α a (a + d) := by
  let f := segmentPrimitive α a
  have hd (y : V) (hy : y ∈ S) : HasFDerivAt (fun z => f (z + d) - f z) (0 : V →L[ℝ] ℝ) y := by
    have h := (segmentPrimitive_hasFDerivAt hS ho α hα hclosed ha (hmap y hy)).comp y
      ((hasFDerivAt_id y).add_const d)
    have h' := h.sub (segmentPrimitive_hasFDerivAt hS ho α hα hclosed ha hy)
    simpa only [ContinuousLinearMap.comp_id, hperiodic y hy, sub_self, Function.comp_def, id_eq, Pi.sub_apply] using! h'
  have hc := ho.is_const_of_fderiv_eq_zero hS.isPreconnected
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).fderiv) hx ha
  simpa only [f, segmentPrimitive_base, sub_zero] using hc

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Set E} {T : Set F} (hS : Convex ℝ S) (hT : Convex ℝ T)
  (hoS : IsOpen S) (hoT : IsOpen T)
  (α : (E × F) → (E × F) →L[ℝ] ℝ)
  (hα : DifferentiableOn ℝ α (S ×ˢ T))
  (hclosed : ∀ x ∈ S ×ˢ T, ∀ u v, fderiv ℝ α x u v = fderiv ℝ α x v u)
  {a : E} {z₀ : F} (ha : a ∈ S) (hz₀ : z₀ ∈ T)
include hS hT hoS hoT hα hclosed ha hz₀

/-- Base/longitude deck increments cancel in the normalized primitive without
assuming the longitudinal period is zero. -/
theorem relativeNormalPrimitive_base_translation (d : E)
    (hmap : ∀ s ∈ S, s + d ∈ S)
    (hperiodic : ∀ x ∈ S ×ˢ T, α (x + (d, 0)) = α x)
    {x : E × F} (hx : x ∈ S ×ˢ T) :
    relativeNormalPrimitive α a z₀ (x + (d, 0)) = relativeNormalPrimitive α a z₀ x := by
  have hm : ∀ y ∈ S ×ˢ T, y + (d, 0) ∈ S ×ˢ T :=
    fun y hy => ⟨hmap y.1 hy.1, by simpa using hy.2⟩
  have h₁ := segmentPrimitive_translation_increment (hS.prod hT) (hoS.prod hoT) α hα hclosed
    (d, 0) hm hperiodic (a := (a, z₀)) ⟨ha, hz₀⟩ hx
  have h₂ := segmentPrimitive_translation_increment (hS.prod hT) (hoS.prod hoT) α hα hclosed
    (d, 0) hm hperiodic (a := (a, z₀)) ⟨ha, hz₀⟩ (x := (x.1, z₀)) ⟨hx.1, hz₀⟩
  have hr : ((x + (d, 0)).1, z₀) = (x.1, z₀) + (d, 0) := by ext <;> simp
  unfold relativeNormalPrimitive
  rw [hr]
  linarith

/-- Strict normal deck invariance follows from the actual zero additive
one-period segment integral, not from its exponential modulo integers. -/
theorem relativeNormalPrimitive_normal_translation (d : F)
    (hmap : ∀ z ∈ T, z + d ∈ T)
    (hperiodic : ∀ x ∈ S ×ˢ T, α (x + (0, d)) = α x)
    (hzero : segmentPrimitive α (a, z₀) ((a, z₀) + (0, d)) = 0)
    {x : E × F} (hx : x ∈ S ×ˢ T) :
    relativeNormalPrimitive α a z₀ (x + (0, d)) = relativeNormalPrimitive α a z₀ x := by
  have hm : ∀ y ∈ S ×ˢ T, y + (0, d) ∈ S ×ˢ T :=
    fun y hy => ⟨by simpa using hy.1, hmap y.2 hy.2⟩
  have h₁ := segmentPrimitive_translation_increment (hS.prod hT) (hoS.prod hoT) α hα hclosed
    (0, d) hm hperiodic (a := (a, z₀)) ⟨ha, hz₀⟩ hx
  rw [hzero] at h₁
  have he := sub_eq_zero.mp h₁
  simp only [relativeNormalPrimitive, Prod.fst_add, add_zero, he]

end KnotHolonomy.Dots.Development.FlatCorrespondence
