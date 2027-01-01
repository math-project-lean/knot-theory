import PlaneMass
import SurfaceSplit036

noncomputable section

open Set
open Filter
open Topology
open MeasureTheory
open scoped BigOperators

open MeasureTheory.Measure
namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open private join_preserving from SurfaceSplit036

def axisMajorant (M B c : ℝ) (p : Axis2 × Axis2) : ℝ :=
  if ‖p.1‖ ≤ M then B * (1 + ‖p.2‖) ^ 3 * Real.exp (-c * ‖p.2‖ ^ 2) else 0

private theorem axis_gaussian_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun z : Axis2 => Real.exp (-a * ‖z‖ ^ 2)) volume := by
  let e : Axis2 ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hE : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin 2)
  have heq : (fun z : Axis2 => Real.exp (-a * ‖z‖ ^ 2)) = Gaussian.planeGaussian a ∘ e := by
    funext z
    change Real.exp (-a * ‖z‖ ^ 2) = Gaussian.planeGaussian a z.ofLp
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Gaussian.planeGaussian, Gaussian.planeQuadratic, Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact (hE.integrable_comp_emb e.measurableEmbedding).2 (Gaussian.planeGaussian_integrable a ha)

private theorem cubic_gaussian_bound (c : ℝ) (hc : 0 < c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r : ℝ, 0 ≤ r →
      (1 + r) ^ 3 * Real.exp (-c * r ^ 2) ≤ A * Real.exp (-(c / 2) * r ^ 2) := by
  let a := c / 6
  let D := 2 + a⁻¹
  have ha : 0 < a := div_pos hc (by norm_num)
  have hD₂ : 2 ≤ D := le_add_of_nonneg_right (inv_nonneg.mpr ha.le)
  have hD : 0 ≤ D := (by norm_num : (0 : ℝ) ≤ 2).trans hD₂
  have hDa : D * a = 2 * a + 1 := by
    dsimp only [D]
    rw [add_mul, inv_mul_cancel₀ ha.ne']
  refine ⟨D ^ 3, pow_nonneg hD _, ?_⟩
  intro r hr
  have hBase : 1 + r ≤ D * Real.exp (a * r ^ 2) := by
    calc
      _ ≤ 2 + r ^ 2 := by nlinarith only [sq_nonneg (r - (1 / 2 : ℝ))]
      _ ≤ D + (2 * a + 1) * r ^ 2 := by
        apply add_le_add hD₂
        nlinarith only [mul_nonneg ha.le (sq_nonneg r)]
      _ = D * (a * r ^ 2 + 1) := by rw [← hDa] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hD
  have hExp : ((3 : ℕ) : ℝ) * (a * r ^ 2) + -c * r ^ 2 = -(c / 2) * r ^ 2 := by
    norm_num [a] <;> ring
  calc
    _ ≤ (D * Real.exp (a * r ^ 2)) ^ 3 * Real.exp (-c * r ^ 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hBase 3) (Real.exp_nonneg _)
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, hExp]

private theorem axis_cubic_integrable (c : ℝ) (hc : 0 < c) :
    Integrable (fun z : Axis2 => (1 + ‖z‖) ^ 3 * Real.exp (-c * ‖z‖ ^ 2)) volume := by
  obtain ⟨A, _, hA⟩ := cubic_gaussian_bound c hc
  have hCont : Continuous (fun z : Axis2 => (1 + ‖z‖) ^ 3 * Real.exp (-c * ‖z‖ ^ 2)) := by
    fun_prop
  refine ((axis_gaussian_integrable (c / 2) (half_pos hc)).const_mul A).mono'
    hCont.aestronglyMeasurable (Eventually.of_forall (fun z => ?_))
  have hz : 0 ≤ (1 + ‖z‖) ^ 3 * Real.exp (-c * ‖z‖ ^ 2) := by positivity
  rw [Real.norm_of_nonneg hz]
  exact hA ‖z‖ (norm_nonneg z)

theorem axisMajorant_integrable (M B c : ℝ) (hc : 0 < c) :
    Integrable (axisMajorant M B c) volume := by
  let A := Metric.closedBall (0 : Axis2) M
  have hA : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hMass : (volume : Measure Axis2) A ≠ ⊤ :=
    (measure_closedBall_lt_top (μ := (volume : Measure Axis2)) (x := 0) (r := M)).ne
  have hInd : Integrable (A.indicator (fun _ : Axis2 => (1 : ℝ))) volume :=
    (integrable_indicator_iff hA).2 (integrableOn_const hMass)
  have hEq : axisMajorant M B c = fun p : Axis2 × Axis2 =>
      A.indicator (fun _ : Axis2 => (1 : ℝ)) p.1 *
        (B * ((1 + ‖p.2‖) ^ 3 * Real.exp (-c * ‖p.2‖ ^ 2))) := by
    funext p
    have hBall : p.1 ∈ A ↔ ‖p.1‖ ≤ M := by
      simp only [A, Metric.mem_closedBall, dist_zero_right]
    by_cases hp : ‖p.1‖ ≤ M
    · rw [axisMajorant, ite_eq_left hp, Set.indicator_of_mem (hBall.mpr hp), one_mul]
      ring
    · rw [axisMajorant, ite_eq_right hp, Set.indicator_of_notMem (hp ∘ hBall.mp), zero_mul]
  rw [hEq]
  exact hInd.mul_prod ((axis_cubic_integrable c hc).const_mul B)

private theorem scaled_join_quasi (h : ℝ) (hh : h ≠ 0) :
    QuasiMeasurePreserving (fun p : Axis2 × Axis2 => join2 p.1 (h • p.2)) volume volume := by
  let μ : Measure Axis2 := volume
  have hJoin : MeasurePreserving (fun p : Axis2 × Axis2 => join2 p.1 p.2) volume volume :=
    join_preserving
  let g (z : Axis2) := h • z
  have hg : Measurable g := ((continuous_const (y := h)).smul (continuous_id : Continuous (id : Axis2 → Axis2))).measurable
  have hq : QuasiMeasurePreserving (Prod.map (id : Axis2 → Axis2) g) (μ.prod μ) (μ.prod μ) := by
    refine ⟨measurable_id.prodMap hg,?_⟩
    rw [← Measure.map_prod_map μ μ measurable_id hg, Measure.map_id]
    unfold g
    rw [Measure.map_addHaar_smul μ hh, Measure.prod_smul_right]
    exact fun s hs => by rw [Measure.smul_apply,hs,smul_zero]
  exact hJoin.quasiMeasurePreserving.comp hq

theorem split_domination (F : ℝ → Plane → ℝ) (L : Axis2 × Axis2 → ℝ) (M B c : ℝ)
    (hc : 0 < c) (hs : ∀ h ∈ Ioc (0 : ℝ) 1, AEStronglyMeasurable (F h) volume)
    (hb : ∀ h ∈ Ioc (0 : ℝ) 1, ∀ p : Axis2 × Axis2,
      |h ^ 2 * F h (join2 p.1 (h • p.2))| ≤ axisMajorant M B c p)
    (hl : ∀ p : Axis2 × Axis2, Tendsto (fun h : ℝ => h ^ 2 * F h (join2 p.1 (h • p.2)))
      (𝓝[>] (0 : ℝ)) (𝓝 (L p))) :
    Tendsto (fun h : ℝ => ∫ y, F h y) (𝓝[>] (0 : ℝ)) (𝓝 (∫ p, L p)) := by
  let G (h : ℝ) (p : Axis2 × Axis2) := h ^ 2 * F h (join2 p.1 (h • p.2))
  have hPos : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hLe : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hNear : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h ∈ Ioc (0 : ℝ) 1 := hPos.and hLe
  have hMeas : ∀ᶠ h in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G h) volume := by
    filter_upwards [hNear] with h hh
    exact (aestronglyMeasurable_const : AEStronglyMeasurable
      (fun _ : Axis2 × Axis2 => h ^ 2) volume).mul
        ((hs h hh).comp_quasiMeasurePreserving (scaled_join_quasi h hh.1.ne'))
  have hDom : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂volume, ‖G h p‖ ≤ axisMajorant M B c p := by
    filter_upwards [hNear] with h hh
    exact Eventually.of_forall (fun p => by simpa only [G, Real.norm_eq_abs] using hb h hh p)
  have hLim : Tendsto (fun h : ℝ => ∫ p, G h p) (𝓝[>] (0 : ℝ)) (𝓝 (∫ p, L p)) :=
    tendsto_integral_filter_of_dominated_convergence (axisMajorant M B c) hMeas hDom
      (axisMajorant_integrable M B c hc) (Eventually.of_forall hl)
  refine hLim.congr' ?_
  filter_upwards [hPos] with h hh
  simp only [G, integral_const_mul]
  exact (split_plane (F h) h hh).symm

#print axioms Knot036.Chart.axisMajorant
#print axioms Knot036.Chart.axisMajorant_integrable
#print axioms Knot036.Chart.split_domination

end Knot036.Chart
