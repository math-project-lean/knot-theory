import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3000000

open Set MeasureTheory
open scoped ENNReal BigOperators
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
local notation "E4" => AffineSpace4

namespace KnotHolonomy.ProofExecution20261113.OriginalOneAffineWindowCarriesTheFullSignedDeckSum

/-- Restricting the affine map on its source gives the actual image measure.
The inverse determinant here acts on measures, before any real integral. -/
private theorem affine_image_measure
    (b : E4) (L : E4 ≃L[ℝ] E4) (V : Set E4) :
    let α := actualAffineCoordinateEquiv b L
    let J := |LinearMap.det L.toLinearEquiv.toLinearMap|
    Measure.map α (volume.restrict V) =
      ENNReal.ofReal J⁻¹ • (volume.restrict (α '' V)) := by
  intro α J
  let e := α.toMeasurableEquiv
  have hvol : Measure.map e (volume : Measure E4) =
      ENNReal.ofReal J⁻¹ • volume :=
    same_affine_coordinate_pushes_volume_by_its_original_determinant b L
  have hr := (e.restrict_map (volume : Measure E4) (e '' V)).symm
  rw [Set.preimage_image_eq _ e.injective, hvol, Measure.restrict_smul] at hr
  exact hr

/-- Transfer both integrability and the signed value. The determinant factor
is inverted only after the scalar on the restricted measure is evaluated. -/
private theorem affine_image_integral
    (b : E4) (L : E4 ≃L[ℝ] E4) (V : Set E4) (g : E4 → ℝ) :
    let α := actualAffineCoordinateEquiv b L
    let J := |LinearMap.det L.toLinearEquiv.toLinearMap|
    IntegrableOn (fun z => g (α z)) V →
    IntegrableOn g (α '' V) ∧
    (∫ y in α '' V, g y) = J * ∫ z in V, g (α z) := by
  intro α J h
  have hJ : 0 < J := abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  have hmap : Measure.map α.toMeasurableEquiv (volume.restrict V) =
      ENNReal.ofReal J⁻¹ • (volume.restrict (α '' V)) :=
    affine_image_measure b L V
  have hpush : Integrable g (Measure.map α.toMeasurableEquiv (volume.restrict V)) :=
    (integrable_map_equiv α.toMeasurableEquiv g).mpr h
  rw [hmap] at hpush
  have hc : ENNReal.ofReal J⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hJ)).ne'
  refine ⟨(integrable_smul_measure hc ENNReal.ofReal_ne_top).mp hpush, ?_⟩
  have heq : (∫ z in V, g (α z)) = J⁻¹ * ∫ y in α '' V, g y := by
    calc
      _ = ∫ y, g y ∂Measure.map α.toMeasurableEquiv (volume.restrict V) :=
        (integral_map_equiv α.toMeasurableEquiv g).symm
      _ = _ := by
        rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hJ).le,
          smul_eq_mul]
  rw [heq, ← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]

/-- Extend by the already given zero values of the integrand. Neither set
needs a measurable boundary or even a measurability assumption. -/
private theorem extend_window
    (W Ω : Set E4) (g : E4 → ℝ)
    (hsub : W ⊆ Ω) (hz : ∀ y, y ∉ W → g y = 0)
    (hi : IntegrableOn g W) :
    IntegrableOn g Ω ∧ (∫ y in Ω, g y) = ∫ y in W, g y := by
  have hall : Integrable g volume := hi.integrable_of_forall_notMem_eq_zero hz
  have hout : ∀ y, y ∉ Ω → g y = 0 :=
    fun y hy => hz y (fun hw => hy (hsub hw))
  refine ⟨hall.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]

/-- Restrict a single volume preserving transformation to the original
domain. No invariance of the affine window is required. -/
private theorem deck_restricted_map
    (Ω : Set E4) (o : E4 ≃ₜ E4)
    (hp : MeasurePreserving o volume volume) (ho : o '' Ω = Ω) :
    Measure.map o.toMeasurableEquiv (volume.restrict Ω) = volume.restrict Ω := by
  let e := o.toMeasurableEquiv
  have hi : e '' Ω = Ω := ho
  have hm : Measure.map e (volume : Measure E4) = volume := hp.map_eq
  have hr := (e.restrict_map (volume : Measure E4) (e '' Ω)).symm
  rw [Set.preimage_image_eq _ e.injective, hm, hi] at hr
  exact hr

private theorem deck_integral
    (Ω : Set E4) (o : E4 ≃ₜ E4) (g : E4 → ℝ)
    (hp : MeasurePreserving o volume volume) (ho : o '' Ω = Ω)
    (hi : IntegrableOn g Ω) :
    IntegrableOn (fun y => g (o y)) Ω ∧
    (∫ y in Ω, g (o y)) = ∫ y in Ω, g y := by
  have hm := deck_restricted_map Ω o hp ho
  have hmapped : Integrable g (Measure.map o.toMeasurableEquiv (volume.restrict Ω)) := by
    rw [hm]
    exact hi
  refine ⟨(integrable_map_equiv o.toMeasurableEquiv g).mp hmapped, ?_⟩
  have heq := integral_map_equiv (μ := volume.restrict Ω) o.toMeasurableEquiv g
  rw [hm] at heq
  exact heq.symm

/-- Transport one term. After the deck substitution the weight must be
read at the inverse deck point, while the test is read at the image. -/
private theorem one_term
    (b : E4) (L : E4 ≃L[ℝ] E4) (Ω V : Set E4)
    (o : E4 ≃ₜ E4) (d l : E4 → ℝ) :
    let α := actualAffineCoordinateEquiv b L
    let J := |LinearMap.det L.toLinearEquiv.toLinearMap|
    α '' V ⊆ Ω →
    MeasurePreserving o volume volume →
    o '' Ω = Ω →
    (∀ y, y ∉ α '' V → l y = 0) →
    IntegrableOn (fun z => d (o.symm (α z)) * l (α z)) V →
    IntegrableOn (fun y => d y * l (o y)) Ω ∧
    (∫ y in Ω, d y * l (o y)) = J * ∫ z in V, d (o.symm (α z)) * l (α z) := by
  intro α J hsub hp ho hz hi
  let g : E4 → ℝ := fun y => d (o.symm y) * l y
  have hzero : ∀ y, y ∉ α '' V → g y = 0 := by
    intro y hy
    change d (o.symm y) * l y = 0
    rw [hz y hy, mul_zero]
  obtain ⟨hiW, hW⟩ := affine_image_integral b L V g hi
  obtain ⟨hiΩ, hΩ⟩ := extend_window (α '' V) Ω g hsub hzero hiW
  obtain ⟨hio, heqo⟩ := deck_integral Ω o g hp ho hiΩ
  have hcomp : (fun y => g (o y)) = fun y => d y * l (o y) := by
    funext y
    change d (o.symm (o y)) * l (o y) = _
    rw [o.symm_apply_apply]
  rw [hcomp] at hio heqo
  exact ⟨hio, heqo.trans (hΩ.trans hW)⟩

/-- Sum on the two different restricted measures only after establishing
integrability of every signed term on each side. -/
private theorem sum_terms
    (Γ : Type) [Fintype Γ] (Ω V : Set E4) (J : ℝ)
    (p q : Γ → E4 → ℝ)
    (hp : ∀ δ, IntegrableOn (p δ) Ω)
    (hq : ∀ δ, IntegrableOn (q δ) V)
    (he : ∀ δ, (∫ y in Ω, p δ y) = J * ∫ z in V, q δ z) :
    IntegrableOn (fun y => ∑ δ, p δ y) Ω ∧
    (∫ y in Ω, ∑ δ, p δ y) = J * ∫ z in V, ∑ δ, q δ z := by
  have hi : ∀ δ ∈ (Finset.univ : Finset Γ), Integrable (p δ) (volume.restrict Ω) :=
    fun δ _ => hp δ
  have hj : ∀ δ ∈ (Finset.univ : Finset Γ), Integrable (q δ) (volume.restrict V) :=
    fun δ _ => hq δ
  refine ⟨integrable_finsetSum Finset.univ hi, ?_⟩
  rw [integral_finsetSum Finset.univ hi, integral_finsetSum Finset.univ hj,
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun δ _ => he δ)

/-- Integrate the full deck test on the original domain from just the
restricted signed integrands on the single affine window. -/
theorem one_affine_window_carries_the_full_signed_deck_sum :
    ∀ (Γ : Type) [Fintype Γ] (b : E4) (L : E4 ≃L[ℝ] E4)
      (Ω V : Set E4) (O : Γ → E4 ≃ₜ E4) (d l : E4 → ℝ),
    let α := actualAffineCoordinateEquiv b L
    let J := |LinearMap.det L.toLinearEquiv.toLinearMap|
    let D := fun z => ∑ δ, d ((O δ).symm (α z))
    α '' V ⊆ Ω →
    (∀ δ, MeasurePreserving (O δ) volume volume) →
    (∀ δ, (O δ) '' Ω = Ω) →
    (∀ y, y ∉ α '' V → l y = 0) →
    (∀ δ, IntegrableOn (fun z => d ((O δ).symm (α z)) * l (α z)) V) →
    IntegrableOn (fun y => d y * ∑ δ, l (O δ y)) Ω ∧
    (∫ y in Ω, d y * ∑ δ, l (O δ y)) = J * ∫ z in V, D z * l (α z) := by
  intro Γ inst b L Ω V O d l α J D hsub hp ho hz hi
  let p : Γ → E4 → ℝ := fun δ y => d y * l (O δ y)
  let q : Γ → E4 → ℝ := fun δ z => d ((O δ).symm (α z)) * l (α z)
  have each : ∀ δ, IntegrableOn (p δ) Ω ∧
      (∫ y in Ω, p δ y) = J * ∫ z in V, q δ z :=
    fun δ => one_term b L Ω V (O δ) d l hsub (hp δ) (ho δ) hz (hi δ)
  have physical : (fun y => ∑ δ, p δ y) = fun y => d y * ∑ δ, l (O δ y) := by
    funext y
    dsimp only [p]
    rw [Finset.mul_sum]
  have chart : (fun z => ∑ δ, q δ z) = fun z => D z * l (α z) := by
    funext z
    dsimp only [D, q]
    rw [Finset.sum_mul]
  have result := sum_terms Γ Ω V J p q (fun δ => (each δ).1) hi (fun δ => (each δ).2)
  rw [physical, chart] at result
  exact result

private theorem checkedExpected :
  ∀ (Γ : Type) [Fintype Γ] (b : E4) (L : E4 ≃L[ℝ] E4)
      (Ω V : Set E4) (O : Γ → E4 ≃ₜ E4) (d l : E4 → ℝ),
    let α := actualAffineCoordinateEquiv b L
    let J := |LinearMap.det L.toLinearEquiv.toLinearMap|
    let D := fun z => ∑ δ, d ((O δ).symm (α z))
    α '' V ⊆ Ω →
    (∀ δ, MeasurePreserving (O δ) volume volume) →
    (∀ δ, (O δ) '' Ω = Ω) →
    (∀ y, y ∉ α '' V → l y = 0) →
    (∀ δ, IntegrableOn (fun z => d ((O δ).symm (α z)) * l (α z)) V) →
    IntegrableOn (fun y => d y * ∑ δ, l (O δ y)) Ω ∧
    (∫ y in Ω, d y * ∑ δ, l (O δ y)) = J * ∫ z in V, D z * l (α z) := one_affine_window_carries_the_full_signed_deck_sum

end KnotHolonomy.ProofExecution20261113.OriginalOneAffineWindowCarriesTheFullSignedDeckSum
