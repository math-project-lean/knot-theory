import KnotHolonomy.ContractRevision20261029.OriginalWeightAxisLocalProfile
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
The SAME global axis factor has divergent radial logarithmic energy along
every original unit normal ray through the inner axis center. The radial
Jacobian r is retained. This is a genuine one-dimensional radial integral,
not yet the original four-dimensional volume/core-output counterexample.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.OriginalWeightAxisRadialEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarBumps
open KnotHolonomy.ContractRevision20261029.OriginalWeightAxisFactor
open KnotHolonomy.ContractRevision20261029.OriginalWeightAxisLocalProfile

theorem radialLog_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => Real.log (s^2 / (1+s^2))) (2 / (r*(1+r^2))) r := by
  have hd : (1+r^2) ≠ 0 := by positivity
  have hn : r^2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hp := (hasDerivAt_id r).pow 2
  have hq := hp.div ((hasDerivAt_const r (1 : ℝ)).add hp) hd
  have hl := hq.log (div_ne_zero hn hd)
  dsimp only [Pi.pow_apply,Pi.div_apply,Pi.add_apply,id_eq] at hl
  simp only [Nat.cast_ofNat,mul_one,zero_add] at hl
  convert hl using 1
  field_simp [hr.ne',hd]
  <;> ring

/-- The polar radial Jacobian is included: the actual squared logarithmic
derivative still has the critical 1/r divergence at every positive radius. -/
theorem radialLog_energy_not_integrable (R : ℝ) (hR : 0 < R) :
    ¬ IntegrableOn (fun r : ℝ => r * (2 / (r*(1+r^2)))^2) (Ioo 0 R) := by
  intro h
  let t := min 1 R
  have ht : 0 < t := lt_min zero_lt_one hR
  have hsmall : IntegrableOn (fun r : ℝ => r * (2 / (r*(1+r^2)))^2) (Ioo 0 t) :=
    h.mono (Ioo_subset_Ioo le_rfl (min_le_right 1 R)) le_rfl
  have hinv : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo 0 t) := by
    apply hsmall.mono' measurable_inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr1 : r < 1 := hr.2.trans_le (min_le_left 1 R)
    have hs : r^2 ≤ 1 := by nlinarith [hr.1]
    have hs2 : (1+r^2)^2 ≤ 4 := by nlinarith [sq_nonneg (r^2)]
    have hr0 : 0 < r := hr.1
    have hd : 0 < r*(1+r^2)^2 := by positivity
    have he : r * (2 / (r*(1+r^2)))^2 = 4 / (r*(1+r^2)^2) := by
      field_simp [hr.1.ne']
      <;> ring
    rw [he,norm_inv,Real.norm_eq_abs,abs_of_pos hr.1]
    have hbound : 1/r ≤ 4/(r*(1+r^2)^2) := by
      apply (div_le_div_iff₀ hr.1 hd).mpr
      nlinarith [mul_le_mul_of_nonneg_left hs2 hr.1.le]
    simpa only [one_div] using hbound
  have hi : IntervalIntegrable (fun r : ℝ => r⁻¹) volume 0 t := by
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
  simp [intervalIntegrable_inv_iff,ne_of_lt ht] at hi

def normalRay (c : Model 4) (u : Model 2) (r : ℝ) : Model 4 :=
  c + r • ASDGeometry.normalInclusion u

theorem normalRay_projection (c : Model 4) (hc : ASDGeometry.normalProjection c = 0)
    (u : Model 2) (r : ℝ) : ASDGeometry.normalProjection (normalRay c u r) = r • u := by
  simp only [normalRay,map_add,map_smul,hc,actualNormalProjection_normalInclusion,zero_add]

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The ray interval is obtained from the original open cover source and
actual inner bump neighborhood. Its existence is not an analytic premise. -/
theorem exists_original_normalRay_interval
    (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (c : Model 4)
    (hc : ASDGeometry.normalProjection c = 0)
    (hcs : c ∈ ASDGeometry.uniformizingSource G nu C)
    {innerSq : ℝ} (hinner : 0 < innerSq) (u : Model 2) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Ioo (0 : ℝ) R,
      normalRay c u r ∈ ASDGeometry.uniformizingSource G nu C ∧
      actualAxisSquaredDistance c (normalRay c u r) < innerSq := by
  have hcont : Continuous (normalRay c u) := continuous_const.add (continuous_id.smul continuous_const)
  have hcenter : normalRay c u 0 = c := by simp only [normalRay,zero_smul,add_zero]
  have hd0 : actualAxisSquaredDistance c c = 0 := by
    rw [actualAxisSquaredDistance_eq_norm_sub_sq c c hc]
    simp
  have hopen : IsOpen (ASDGeometry.uniformizingSource G nu C ∩
      {z : Model 4 | actualAxisSquaredDistance c z < innerSq}) :=
    (ASDGeometry.uniformizingSource_isOpen G nu C).inter
      (isOpen_lt (actualAxisSquaredDistance_contDiff c).continuous continuous_const)
  have hn : (normalRay c u) ⁻¹' (ASDGeometry.uniformizingSource G nu C ∩
      {z : Model 4 | actualAxisSquaredDistance c z < innerSq}) ∈ 𝓝 (0 : ℝ) :=
    (hopen.preimage hcont).mem_nhds (by
      change normalRay c u 0 ∈ ASDGeometry.uniformizingSource G nu C ∧
        actualAxisSquaredDistance c (normalRay c u 0) < innerSq
      rw [hcenter,hd0]
      exact ⟨hcs,hinner⟩)
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨R,hR,?_⟩
  intro r hr
  apply hball
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1] using hr.2

/-- Divergence for the actual global factor and the actual original cover,
not merely for an independently introduced scalar example. -/
theorem globalAxisFactor_has_divergent_normalRay_energy
    (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (c : Model 4)
    (hc : ASDGeometry.normalProjection c = 0)
    (hcs : c ∈ ASDGeometry.uniformizingSource G nu C)
    {innerSq outerSq : ℝ} (hi : 0 < innerSq) (hio : innerSq < outerSq)
    (u : Model 2) (hu : ‖u‖ = 1) :
    ∃ R : ℝ, 0 < R ∧
      ¬ IntegrableOn (fun r : ℝ => r *
        (deriv (fun s : ℝ => Real.log (globalAxisFactor G C c innerSq outerSq
          (ASDGeometry.uniformizingMap G nu C (normalRay c u s)))) r)^2) (Ioo 0 R) := by
  obtain ⟨R,hR,hsource⟩ := exists_original_normalRay_interval G nu C c hc hcs hi u
  have he (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) R) :
      globalAxisFactor G C c innerSq outerSq
        (ASDGeometry.uniformizingMap G nu C (normalRay c u r)) = r^2/(1+r^2) := by
    rw [globalAxisFactor_inner_uniformizing G nu C c hio _
      (hsource r hr).1 (hsource r hr).2.le,normalRay_projection c hc]
    simp only [norm_smul,Real.norm_eq_abs,hu,mul_one,sq_abs]
  have hd (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) R) :
      deriv (fun s : ℝ => Real.log (globalAxisFactor G C c innerSq outerSq
        (ASDGeometry.uniformizingMap G nu C (normalRay c u s)))) r = 2/(r*(1+r^2)) := by
    have hg : (fun s : ℝ => Real.log (globalAxisFactor G C c innerSq outerSq
        (ASDGeometry.uniformizingMap G nu C (normalRay c u s)))) =ᶠ[𝓝 r]
        (fun s : ℝ => Real.log (s^2/(1+s^2))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      rw [he s hs]
    rw [hg.deriv_eq]
    exact (radialLog_hasDerivAt hr.1).deriv
  refine ⟨R,hR,?_⟩
  intro h
  apply radialLog_energy_not_integrable R hR
  apply h.congr_fun _ measurableSet_Ioo
  intro r hr
  dsimp only
  rw [hd r hr]

#print axioms radialLog_energy_not_integrable
#print axioms exists_original_normalRay_interval
#print axioms globalAxisFactor_has_divergent_normalRay_energy
end KnotHolonomy.ContractRevision20261029.OriginalWeightAxisRadialEnergy
