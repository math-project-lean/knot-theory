import KnotHolonomy.Unknotting.SphereChart
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# Explicit ambient motions of the three-sphere

The rational sphere boost moves a latitude circle to the corresponding
great circle. Its defining algebra is independent of the chosen pole.
-/

noncomputable section
open scoped Manifold ContDiff RealInnerProductSpace

namespace KnotHolonomy.Unknotting.DiagramEquivalence.SphereMotions

open SphereChart

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The denominator of the rational sphere boost. -/
def boostDen (p : S3) (t : ℝ) (x : E4) : ℝ :=
  1 + t ^ 2 + 2 * t * inner ℝ (p : E4) x

/-- Its ambient rational formula, before restriction to the unit sphere. -/
def boostVector (p : S3) (t : ℝ) (x : E4) : E4 :=
  (boostDen p t x)⁻¹ •
    ((1 - t ^ 2) • x + (2 * t * (1 + t * inner ℝ (p : E4) x)) • (p : E4))

theorem inner_abs_le_one (p x : S3) : |inner ℝ (p : E4) (x : E4)| ≤ 1 := by
  simpa [norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere x] using
    abs_real_inner_le_norm (p : E4) (x : E4)

theorem boostDen_pos (p x : S3) {t : ℝ} (ht : |t| < 1) :
    0 < boostDen p t x := by
  have hi := inner_abs_le_one p x
  have hm : |t * inner ℝ (p : E4) (x : E4)| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) hi
  have hl := neg_abs_le (t * inner ℝ (p : E4) (x : E4))
  have hsq : 0 < (1 - |t|) ^ 2 := sq_pos_of_pos (sub_pos.mpr ht)
  have hat : |t| ^ 2 = t ^ 2 := sq_abs t
  dsimp [boostDen]
  nlinarith

theorem boostVector_mem_sphere (p x : S3) {t : ℝ} (ht : |t| < 1) :
    boostVector p t x ∈ Metric.sphere (0 : E4) 1 := by
  have hd := boostDen_pos p x ht
  have hp := norm_eq_of_mem_sphere p
  have hx := norm_eq_of_mem_sphere x
  have hn : ‖(1 - t ^ 2) • (x : E4) +
      (2 * t * (1 + t * inner ℝ (p : E4) (x : E4))) • (p : E4)‖ = boostDen p t x := by
    apply (sq_eq_sq₀ (norm_nonneg _) hd.le).mp
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hp, hx,
      real_inner_smul_left, real_inner_smul_right]
    dsimp [boostDen]
    rw [real_inner_comm (p : E4) (x : E4)]
    ring
  rw [Metric.mem_sphere, dist_zero_right]
  simp only [boostVector, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hd, hn, inv_mul_cancel₀ hd.ne']

/-- A sphere map, with inverse given by reversing the parameter. -/
def boost (p : S3) (t : ℝ) (ht : |t| < 1) (x : S3) : S3 :=
  ⟨boostVector p t x, boostVector_mem_sphere p x ht⟩

@[simp] theorem boost_coe (p : S3) (t : ℝ) (ht : |t| < 1) (x : S3) :
    (boost p t ht x : E4) = boostVector p t x := rfl

@[simp] theorem boost_zero (p x : S3) (ht : |(0 : ℝ)| < 1) :
    boost p 0 ht x = x := by
  apply Subtype.ext
  simp [boost, boostVector, boostDen]

theorem boostVector_inner (p x : S3) (t : ℝ) :
    inner ℝ (p : E4) (boostVector p t x) =
      ((1 + t ^ 2) * inner ℝ (p : E4) (x : E4) + 2 * t) / boostDen p t x := by
  have hp : inner ℝ (p : E4) (p : E4) = 1 := by
    simp [norm_eq_of_mem_sphere p]
  simp only [boostVector, inner_smul_right, inner_add_right, hp]
  ring

theorem boostDen_neg_boost (p x : S3) {t : ℝ} (ht : |t| < 1) :
    boostDen p (-t) (boostVector p t x) =
      (1 - t ^ 2) ^ 2 / boostDen p t x := by
  have hd := (boostDen_pos p x ht).ne'
  change 1 + (-t) ^ 2 + 2 * (-t) * inner ℝ (p : E4) (boostVector p t x) = _
  rw [boostVector_inner]
  apply (eq_div_iff hd).2
  have he := div_mul_cancel₀ ((1 + t ^ 2) * inner ℝ (p : E4) (x : E4) + 2 * t) hd
  dsimp [boostDen] at *
  linear_combination -(2 * t) * he


/-- Reversing the boost parameter reverses the sphere map. -/
theorem boost_neg_boost (p x : S3) {t : ℝ} (ht : |t| < 1) :
    boost p (-t) (by simpa using ht) (boost p t ht x) = x := by
  have hd : boostDen p t x ≠ 0 := (boostDen_pos p x ht).ne'
  have ha : 1 - t ^ 2 ≠ 0 := by
    have hlt := abs_lt.mp ht
    nlinarith [sq_nonneg t]
  apply Subtype.ext
  change boostVector p (-t) (boostVector p t x) = (x : E4)
  rw [boostVector, boostDen_neg_boost p x ht, boostVector_inner]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  change ((1 - t ^ 2) ^ 2 / boostDen p t x)⁻¹ *
    ((1 - (-t) ^ 2) * (boostVector p t x) i +
      (2 * (-t) * (1 + (-t) *
        (((1 + t ^ 2) * inner ℝ (p : E4) (x : E4) + 2 * t) / boostDen p t x))) * (p : E4) i) = _
  simp only [boostVector, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  field_simp [hd, ha]
  dsimp [boostDen]
  ring


theorem boostParameter_lt (c : ℝ) (hc : |c| < 1) (t : unitInterval) :
    |c * (t : ℝ)| < 1 := by
  rw [abs_mul, abs_of_nonneg t.property.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg c) t.property.2) hc

/-- The spatial part of a boost with linearly varying parameter. -/
def boostPath (p : S3) (c : ℝ) (hc : |c| < 1) (y : unitInterval × S3) : S3 :=
  boost p (c * (y.1 : ℝ)) (boostParameter_lt c hc y.1) y.2

theorem boostPath_contMDiff (p : S3) (c : ℝ) (hc : |c| < 1) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3) ∞ (boostPath p c hc) := by
  have ht : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun y : unitInterval × S3 => c * (y.1 : ℝ)) :=
    contMDiff_const.mul (contMDiff_subtypeVal_Icc.comp contMDiff_fst)
  have hx : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
      (fun y : unitInterval × S3 => (y.2 : E4)) :=
    contMDiff_coe_sphere.comp contMDiff_snd
  have hs : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun y : unitInterval × S3 => inner ℝ (p : E4) (y.2 : E4)) :=
    (innerSL ℝ (p : E4)).contMDiff.comp hx
  have hd : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun y : unitInterval × S3 => boostDen p (c * (y.1 : ℝ)) (y.2 : E4)) := by
    unfold boostDen
    exact (contMDiff_const.add (ht.pow 2)).add ((contMDiff_const.mul ht).mul hs)
  have hi := hd.inv₀ (fun y => (boostDen_pos p y.2 (boostParameter_lt c hc y.1)).ne')
  have hf : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
      (fun y : unitInterval × S3 => boostVector p (c * (y.1 : ℝ)) (y.2 : E4)) := by
    unfold boostVector
    exact hi.smul (((contMDiff_const.sub (ht.pow 2)).smul hx).add
      (((contMDiff_const.mul ht).mul (contMDiff_const.add (ht.mul hs))).smul contMDiff_const))
  exact hf.codRestrict_sphere (fun y => boostVector_mem_sphere p y.2 (boostParameter_lt c hc y.1))

/-- A genuine smooth ambient isotopy with the rational boost as its endpoint. -/
def boostDiffeotopy (p : S3) (c : ℝ) (hc : |c| < 1) :
    TauCeti.Diffeotopy (𝓡 3) ∞ S3 where
  toDiffeomorph :=
    { toEquiv :=
        { toFun := fun y => (y.1, boostPath p c hc y)
          invFun := fun y => (y.1, boostPath p (-c) (by simpa using hc) y)
          left_inv := fun y => by
            apply Prod.ext
            · rfl
            · simpa only [boostPath, neg_mul] using
                boost_neg_boost p y.2 (boostParameter_lt c hc y.1)
          right_inv := fun y => by
            apply Prod.ext
            · rfl
            · simpa only [boostPath, neg_mul, neg_neg] using
                boost_neg_boost p y.2 (boostParameter_lt (-c) (by simpa using hc) y.1) }
      contMDiff_toFun := contMDiff_fst.prodMk (boostPath_contMDiff p c hc)
      contMDiff_invFun := contMDiff_fst.prodMk (boostPath_contMDiff p (-c) (by simpa using hc)) }
  fst_apply _ := rfl
  snd_apply_zero' x := by
    change boost p (c * (0 : ℝ)) (boostParameter_lt c hc 0) x = x
    simp

@[simp] theorem boostDiffeotopy_final (p : S3) (c : ℝ) (hc : |c| < 1) (x : S3) :
    (boostDiffeotopy p c hc).final x = boost p c hc x := by
  change boost p (c * (1 : ℝ)) (boostParameter_lt c hc 1) x = _
  simp


/-- Reflection in a line, restricted to the unit sphere. -/
def lineReflection (u : E4) (x : S3) : S3 :=
  ⟨(ℝ ∙ u).reflection (x : E4), by simp [norm_eq_of_mem_sphere x]⟩

@[simp] theorem lineReflection_twice (u : E4) (x : S3) :
    lineReflection u (lineReflection u x) = x := by
  apply Subtype.ext
  exact (ℝ ∙ u).reflection_reflection (x : E4)

/-- A smoothly moving nonzero line gives a jointly smooth reflection map. -/
theorem lineReflection_contMDiff
    (u : unitInterval × S3 → E4) (x : unitInterval × S3 → S3)
    (hu : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞ u)
    (hx : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3) ∞ x)
    (hzero : ∀ y, u y ≠ 0) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3) ∞ (fun y => lineReflection (u y) (x y)) := by
  have hxc := contMDiff_coe_sphere.comp hx
  have hi : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun y => inner ℝ (u y) (x y : E4)) :=
    (contDiff_inner (𝕜 := ℝ) (E := E4)).contMDiff.comp (hu.prodMk_space hxc)
  have hn : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun y => ‖u y‖ ^ 2) := by
    simpa only [Function.comp_def, real_inner_self_eq_norm_sq] using
      (contDiff_inner (𝕜 := ℝ) (E := E4)).contMDiff.comp (hu.prodMk_space hu)
  have hf : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
      (fun y => (ℝ ∙ u y).reflection (x y : E4)) := by
    simp only [Submodule.reflection_singleton_apply, two_smul]
    have hq := hi.div₀ hn (fun y => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hzero y)))
    exact ((hq.smul hu).add (hq.smul hu)).sub hxc
  exact hf.codRestrict_sphere (fun y => by simp [norm_eq_of_mem_sphere (x y)])

/-- A line joining a unit vector to its bisector with another unit vector. -/
def reflectionNormal (u v : S3) (t : unitInterval) : E4 :=
  (u : E4) + (t : ℝ) • (v : E4)

theorem reflectionNormal_ne_zero (u v : S3)
    (h : 0 ≤ inner ℝ (u : E4) (v : E4)) (t : unitInterval) :
    reflectionNormal u v t ≠ 0 := by
  intro hz
  have hh := congrArg (fun a : E4 => inner ℝ (u : E4) a) hz
  simp only [reflectionNormal, inner_add_right, inner_smul_right, inner_zero_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u] at hh
  have hp := mul_nonneg t.property.1 h
  norm_num at hh
  linarith

private theorem reflectionNormal_contMDiff (u v : S3) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
      (fun y : unitInterval × S3 => reflectionNormal u v y.1) :=
  contMDiff_const.add ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).smul contMDiff_const)

/-- An actual sphere diffeotopy rotating one unit vector to a nonobtuse target. -/
def reflectionDiffeotopy (u v : S3) (h : 0 ≤ inner ℝ (u : E4) (v : E4)) :
    TauCeti.Diffeotopy (𝓡 3) ∞ S3 where
  toDiffeomorph :=
    { toEquiv :=
        { toFun := fun y => (y.1,
            lineReflection (reflectionNormal u v y.1) (lineReflection (u : E4) y.2))
          invFun := fun y => (y.1,
            lineReflection (u : E4) (lineReflection (reflectionNormal u v y.1) y.2))
          left_inv := fun y => by
            apply Prod.ext
            · rfl
            · exact (congrArg (lineReflection (u : E4))
                (lineReflection_twice (reflectionNormal u v y.1) (lineReflection (u : E4) y.2))).trans
                (lineReflection_twice (u : E4) y.2)
          right_inv := fun y => by
            apply Prod.ext
            · rfl
            · exact (congrArg (lineReflection (reflectionNormal u v y.1))
                (lineReflection_twice (u : E4) (lineReflection (reflectionNormal u v y.1) y.2))).trans
                (lineReflection_twice (reflectionNormal u v y.1) y.2) }
      contMDiff_toFun := contMDiff_fst.prodMk
        (lineReflection_contMDiff _ _ (reflectionNormal_contMDiff u v)
          (lineReflection_contMDiff _ _ contMDiff_const contMDiff_snd
            (fun _ => ne_zero_of_mem_unit_sphere u))
          (fun y => reflectionNormal_ne_zero u v h y.1))
      contMDiff_invFun := contMDiff_fst.prodMk
        (lineReflection_contMDiff _ _ contMDiff_const
          (lineReflection_contMDiff _ _ (reflectionNormal_contMDiff u v) contMDiff_snd
            (fun y => reflectionNormal_ne_zero u v h y.1))
          (fun _ => ne_zero_of_mem_unit_sphere u)) }
  fst_apply _ := rfl
  snd_apply_zero' x := by
    change lineReflection (reflectionNormal u v 0) (lineReflection (u : E4) x) = x
    simpa [reflectionNormal] using lineReflection_twice (u : E4) x

/-- The final orthogonal linear map of the reflection motion. -/
def reflectionEndpoint (u v : S3) : E4 ≃ₗᵢ[ℝ] E4 :=
  (ℝ ∙ (u : E4)).reflection.trans (ℝ ∙ ((u : E4) + (v : E4))).reflection

@[simp] theorem reflectionDiffeotopy_final_coe (u v : S3)
    (h : 0 ≤ inner ℝ (u : E4) (v : E4)) (x : S3) :
    ((reflectionDiffeotopy u v h).final x : E4) = reflectionEndpoint u v (x : E4) := by
  change (ℝ ∙ reflectionNormal u v 1).reflection ((ℝ ∙ (u : E4)).reflection (x : E4)) = _
  simp [reflectionNormal, reflectionEndpoint]

/-- The endpoint sends the first vector to the chosen target. -/
theorem reflectionEndpoint_apply (u v : S3) :
    reflectionEndpoint u v (u : E4) = (v : E4) := by
  change (ℝ ∙ ((u : E4) + (v : E4))).reflection
    ((ℝ ∙ (u : E4)).reflection (u : E4)) = _
  rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)]
  have h := Submodule.reflection_sub (v := (u : E4)) (w := -(v : E4))
    (by simp [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v])
  rw [sub_neg_eq_add, Submodule.reflection_orthogonal_apply] at h
  exact neg_injective h

/-- The endpoint fixes vectors orthogonal to both vectors that determine the rotation. -/
theorem reflectionEndpoint_fix (u v : S3) (x : E4)
    (hu : inner ℝ (u : E4) x = 0) (hv : inner ℝ (v : E4) x = 0) :
    reflectionEndpoint u v x = x := by
  change (ℝ ∙ ((u : E4) + (v : E4))).reflection ((ℝ ∙ (u : E4)).reflection x) = x
  simp [Submodule.reflection_singleton_apply, inner_add_left, hu, hv]

end KnotHolonomy.Unknotting.DiagramEquivalence.SphereMotions











