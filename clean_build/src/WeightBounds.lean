import ZeroEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000
set_option maxRecDepth 10000

open MeasureTheory
open scoped BigOperators

namespace Knot036.NativeGraph

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalTargetDensity P043ChannelMeasureTransport
open NativePositiveWeights

universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})

local notation "W" => coreEquiv (D.ordered 1).toNativeLinearTransport D.weight
local notation "V" => targetEquiv (D.ordered 0) D.alternating2 D.hodge D.weight

private theorem squared_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (hr : 0 ≤ r) (a : E) : ‖r • a‖ ^ 2 = r ^ 2 * ‖a‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow]


private theorem source_weight (s : D.SourceCore) (p : D.Base) :
    sourceEnergy D 0 ((W) s) p = D.weight.val p ^ 2 * sourceEnergy D 0 s p := by
  obtain ⟨i, z, hz, rfl⟩ := D.atlas.covers p
  let r := D.weight.val (D.atlas.projection i z)
  have hr : 0 ≤ r := (D.weight.pos (D.atlas.projection i z)).le
  let F := Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
  refine (Knot036.Cutoff.source_zero_energy D ((W) s) i z hz).trans ?_
  rw [Knot036.Cutoff.source_zero_energy D s i z hz, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ‖r • s.val i z ![F j]‖ ^ 2 = r ^ 2 * ‖s.val i z ![F j]‖ ^ 2
  exact squared_smul r hr _


private theorem target_weight (t : D.TargetCore) (p : D.Base) :
    targetEnergy D 0 ((V) t) p = D.weight.val p ^ 2 * targetEnergy D 0 t p := by
  obtain ⟨i, z, hz, rfl⟩ := D.atlas.covers p
  let r := D.weight.val (D.atlas.projection i z)
  have hr : 0 ≤ r := (D.weight.pos (D.atlas.projection i z)).le
  let F := Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
  have hZero : ‖((V) t).1.val i z Fin.elim0‖ ^ 2 = r ^ 2 * ‖t.1.val i z Fin.elim0‖ ^ 2 := by
    change ‖r • t.1.val i z Fin.elim0‖ ^ 2 = _
    exact squared_smul r hr _
  have hTwo : (∑ s : Fin 2 → Fin D.atlas.dimension,
      ‖((V) t).2.val.val i z ![F (s 0), F (s 1)]‖ ^ 2) =
      r ^ 2 * ∑ s : Fin 2 → Fin D.atlas.dimension, ‖t.2.val.val i z ![F (s 0), F (s 1)]‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    change ‖r • t.2.val.val i z ![F (s 0), F (s 1)]‖ ^ 2 = _
    exact squared_smul r hr _
  have hCombine := congrArg₂ (fun a b : ℝ => a + (1 / 2 : ℝ) * b) hZero hTwo
  refine (Knot036.Cutoff.target_zero_energy D ((V) t) i z hz).trans (hCombine.trans ?_)
  rw [Knot036.Cutoff.target_zero_energy D t i z hz]
  change r ^ 2 * ‖t.1.val i z Fin.elim0‖ ^ 2 + (1 / 2 : ℝ) * (r ^ 2 *
      ∑ s : Fin 2 → Fin D.atlas.dimension, ‖t.2.val.val i z ![F (s 0), F (s 1)]‖ ^ 2) =
    r ^ 2 * (‖t.1.val i z Fin.elim0‖ ^ 2 + (1 / 2 : ℝ) *
      ∑ s : Fin 2 → Fin D.atlas.dimension, ‖t.2.val.val i z ![F (s 0), F (s 1)]‖ ^ 2)
  ring

private theorem compare_norm {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (c x y : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (e f : M → ℝ)
    (he : Integrable e μ) (hf : Integrable f μ)
    (hex : x ^ 2 = ∫ p, e p ∂μ) (hfy : y ^ 2 = ∫ p, f p ∂μ)
    (h : ∀ p, e p ≤ c ^ 2 * f p) : x ≤ c * y := by
  apply (sq_le_sq₀ hx (mul_nonneg hc hy)).mp
  calc
    x ^ 2 = ∫ p, e p ∂μ := hex
    _ ≤ ∫ p, c ^ 2 * f p ∂μ := integral_mono he (hf.const_mul (c ^ 2)) h
    _ = c ^ 2 * (∫ p, f p ∂μ) := integral_const_mul _ _
    _ = (c * y) ^ 2 := by rw [← hfy, mul_pow]

private theorem norm_bounds_of_weight {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (c x y : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (ρ e f : M → ℝ)
    (hρ : ∀ p, 0 ≤ ρ p) (hu : ∀ p, ρ p ≤ c) (hl : ∀ p, 1 ≤ c * ρ p)
    (he₀ : ∀ p, 0 ≤ e p) (he : Integrable e μ) (hf : Integrable f μ)
    (hex : x ^ 2 = ∫ p, e p ∂μ) (hfy : y ^ 2 = ∫ p, f p ∂μ)
    (h : ∀ p, f p = ρ p ^ 2 * e p) : y ≤ c * x ∧ x ≤ c * y := by
  constructor
  · refine compare_norm μ c y x hc hy hx f e hf he hfy hex (fun p => ?_)
    rw [h p]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (hρ p) hc).mpr (hu p)) (he₀ p)
  · refine compare_norm μ c x y hc hx hy e f he hf hex hfy (fun p => ?_)
    have hSq : (1 : ℝ) ^ 2 ≤ (c * ρ p) ^ 2 :=
      (sq_le_sq₀ zero_le_one (mul_nonneg hc (hρ p))).mpr (hl p)
    calc
      e p = (1 : ℝ) ^ 2 * e p := by simp
      _ ≤ (c * ρ p) ^ 2 * e p := mul_le_mul_of_nonneg_right hSq (he₀ p)
      _ = c ^ 2 * f p := by rw [h p, mul_pow, mul_assoc]


theorem weight_bounds (c : ℝ) (hc : 0 ≤ c)
    (hu : ∀ p, D.weight.val p ≤ c) (hl : ∀ p, 1 ≤ c * D.weight.val p) :
    (∀ s : D.SourceCore, ‖D.sourceInsertion 0 ((W) s)‖ ≤ c * ‖D.sourceInsertion 0 s‖ ∧
      ‖D.sourceInsertion 0 s‖ ≤ c * ‖D.sourceInsertion 0 ((W) s)‖) ∧
    (∀ t : D.TargetCore, ‖D.targetInsertion 0 ((V) t)‖ ≤ c * ‖D.targetInsertion 0 t‖ ∧
      ‖D.targetInsertion 0 t‖ ≤ c * ‖D.targetInsertion 0 ((V) t)‖) := by
  have hρ (p : D.Base) : 0 ≤ D.weight.val p := (D.weight.pos p).le
  constructor
  · intro s
    have h₀ (p : D.Base) : 0 ≤ sourceEnergy D 0 s p := by
      obtain ⟨i, z, hz, rfl⟩ := D.atlas.covers p
      rw [Knot036.Cutoff.source_zero_energy D s i z hz]
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact norm_bounds_of_weight D.measure c _ _ hc (norm_nonneg _) (norm_nonneg _)
      D.weight.val (sourceEnergy D 0 s) (sourceEnergy D 0 ((W) s)) hρ hu hl h₀
      (sourceEnergy_integrable D 0 s) (sourceEnergy_integrable D 0 ((W) s))
      (source_norm_sq_integral D 0 s) (source_norm_sq_integral D 0 ((W) s)) (source_weight D s)
  · intro t
    have h₀ (p : D.Base) : 0 ≤ targetEnergy D 0 t p := by
      obtain ⟨i, z, hz, rfl⟩ := D.atlas.covers p
      rw [Knot036.Cutoff.target_zero_energy D t i z hz]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact norm_bounds_of_weight D.measure c _ _ hc (norm_nonneg _) (norm_nonneg _)
      D.weight.val (targetEnergy D 0 t) (targetEnergy D 0 ((V) t)) hρ hu hl h₀
      (targetEnergy_integrable D 0 t) (targetEnergy_integrable D 0 ((V) t))
      (target_norm_sq_integral D 0 t) (target_norm_sq_integral D 0 ((V) t)) (target_weight D t)

#print axioms weight_bounds


end Knot036.NativeGraph
end
