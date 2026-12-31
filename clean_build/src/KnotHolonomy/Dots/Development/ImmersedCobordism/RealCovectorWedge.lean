import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalSphereAreaForm

/-! # Actual bounded bilinear wedge of real one-covectors -/
noncomputable section
open scoped ContDiff
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
section Topological
variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [Module ℝ V]

def realCovectorWedge (a b : V →L[ℝ] ℝ) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  exceptionalComplexArea.compContinuousLinearMap
    (Complex.ofRealCLM.comp a + Complex.I • Complex.ofRealCLM.comp b)

theorem realCovectorWedge_apply (a b : V →L[ℝ] ℝ) (v : Fin 2 → V) :
    realCovectorWedge a b v = a (v 0) * b (v 1) - b (v 0) * a (v 1) := by
  rw [realCovectorWedge, ContinuousAlternatingMap.compContinuousLinearMap_apply, exceptionalComplexArea_apply]
  simp [Complex.mul_re, Complex.mul_im]

theorem realCovectorWedge_zero_left (b : V →L[ℝ] ℝ) : realCovectorWedge 0 b = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp [realCovectorWedge_apply]

theorem realCovectorWedge_zero_right (a : V →L[ℝ] ℝ) : realCovectorWedge a 0 = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp [realCovectorWedge_apply]


theorem realCovectorWedge_comp {W : Type*} [AddCommGroup W] [TopologicalSpace W] [Module ℝ W]
    (a b : V →L[ℝ] ℝ) (L : W →L[ℝ] V) :
    (realCovectorWedge a b).compContinuousLinearMap L = realCovectorWedge (a.comp L) (b.comp L) := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, realCovectorWedge_apply,
    Function.comp_apply, ContinuousLinearMap.comp_apply]

end Topological

section Normed
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem realCovectorWedge_norm_le (a b : V →L[ℝ] ℝ) :
    ‖realCovectorWedge a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  apply ContinuousAlternatingMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [realCovectorWedge_apply]
  calc
    ‖a (v 0) * b (v 1) - b (v 0) * a (v 1)‖ ≤
        ‖a (v 0) * b (v 1)‖ + ‖b (v 0) * a (v 1)‖ := norm_sub_le _ _
    _ = ‖a (v 0)‖ * ‖b (v 1)‖ + ‖b (v 0)‖ * ‖a (v 1)‖ := by rw [norm_mul, norm_mul]
    _ ≤ (‖a‖ * ‖v 0‖) * (‖b‖ * ‖v 1‖) + (‖b‖ * ‖v 0‖) * (‖a‖ * ‖v 1‖) := by
      gcongr
      · exact a.le_opNorm _
      · exact b.le_opNorm _
      · exact b.le_opNorm _
      · exact a.le_opNorm _
    _ = (2 * ‖a‖ * ‖b‖) * ∏ i : Fin 2, ‖v i‖ := by rw [Fin.prod_univ_two]; ring

def realCovectorWedgeLinear (a : V →L[ℝ] ℝ) :
    (V →L[ℝ] ℝ) →ₗ[ℝ] (V [⋀^Fin 2]→L[ℝ] ℝ) where
  toFun b := realCovectorWedge a b
  map_add' b c := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [realCovectorWedge_apply, ContinuousAlternatingMap.add_apply, add_apply]
    ring
  map_smul' c b := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [realCovectorWedge_apply, ContinuousAlternatingMap.smul_apply, smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def realCovectorWedgeLeft (a : V →L[ℝ] ℝ) :
    (V →L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin 2]→L[ℝ] ℝ) :=
  (realCovectorWedgeLinear a).mkContinuous (2 * ‖a‖) (fun b => realCovectorWedge_norm_le a b)

def realCovectorWedgeCurriedLinear :
    (V →L[ℝ] ℝ) →ₗ[ℝ] ((V →L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin 2]→L[ℝ] ℝ)) where
  toFun a := realCovectorWedgeLeft a
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro c
    apply ContinuousAlternatingMap.ext
    intro v
    change realCovectorWedge (a + b) c v = realCovectorWedge a c v + realCovectorWedge b c v
    simp only [realCovectorWedge_apply, add_apply]
    ring
  map_smul' c a := by
    apply ContinuousLinearMap.ext
    intro b
    apply ContinuousAlternatingMap.ext
    intro v
    change realCovectorWedge (c • a) b v = c • realCovectorWedge a b v
    simp only [realCovectorWedge_apply, smul_apply, smul_eq_mul]
    ring

def realCovectorWedgeBilinear :
    (V →L[ℝ] ℝ) →L[ℝ] ((V →L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin 2]→L[ℝ] ℝ)) := by
  let f : (V →L[ℝ] ℝ) →ₗ[ℝ] ((V →L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin 2]→L[ℝ] ℝ)) :=
    realCovectorWedgeCurriedLinear
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ)
    (E := V →L[ℝ] ℝ) (F := (V →L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin 2]→L[ℝ] ℝ)) f 2 ?_
  intro a
  change ‖realCovectorWedgeLeft a‖ ≤ 2 * ‖a‖
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro b
  exact realCovectorWedge_norm_le a b

theorem realCovectorWedgeBilinear_apply (a b : V →L[ℝ] ℝ) :
    realCovectorWedgeBilinear a b = realCovectorWedge a b := rfl

theorem realCovectorWedge_contDiffAt {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (a b : U → V →L[ℝ] ℝ) (x : U) (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun u => realCovectorWedge (a u) (b u)) x := by
  change ContDiffAt ℝ ∞ (fun u => realCovectorWedgeBilinear (a u) (b u)) x
  have h0 : ContDiff ℝ ∞
      (realCovectorWedgeBilinear (V := V) : (V →L[ℝ] ℝ) → ((V →L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin 2]→L[ℝ] ℝ))) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V →L[ℝ] ℝ)
      (F := (V →L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin 2]→L[ℝ] ℝ))
      (realCovectorWedgeBilinear (V := V))
  have hf : ContDiffAt ℝ ∞ (fun u => realCovectorWedgeBilinear (a u)) x :=
    h0.contDiffAt.comp x ha
  exact hf.clm_apply hb


end Normed

end KnotHolonomy.Dots.Development.ImmersedCobordism
