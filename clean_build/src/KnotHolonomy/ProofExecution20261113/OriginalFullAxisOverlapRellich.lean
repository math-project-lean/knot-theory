import KnotHolonomy.ProofExecution20261113.OriginalAxisASDWeakAdjointDomain
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateLocalSmoothRellich
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich
universe u v w z

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"AGY14:{stage}:NOT_PASS {stamp}"
  IO.FS.withFile "AGY14_BOUNDARIES.log" .append fun out => do
    out.putStrLn message
    out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem eLpNorm_two_add_le {G : Type*} [NormedAddCommGroup G] {μ : Measure E4}
    {f g : E4 → G} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x + g x) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ := by
  have hfg : AEStronglyMeasurable (fun x => f x + g x) μ := hf.add hg
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hfg,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    ENNReal.toReal_ofNat]
  calc
    (∫⁻ x, ‖f x + g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
        ≤ (∫⁻ x, ((fun y => ‖f y‖ₑ) + (fun y => ‖g y‖ₑ)) x ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
          refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          change ‖f x + g x‖ₑ ≤ ‖f x‖ₑ + ‖g x‖ₑ
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_add_le (f x) (g x))
    _ ≤ (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) +
          (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
          ENNReal.lintegral_Lp_add_le hf.enorm hg.enorm (by norm_num : (1 : ℝ) ≤ 2)

private theorem eLpNorm_two_finset_sum_le {ι : Type*} {G : Type*} [NormedAddCommGroup G]
    {μ : Measure E4} (s : Finset ι) {f : ι → E4 → G}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    eLpNorm (fun x => ∑ i ∈ s, f i x) 2 μ ≤ ∑ i ∈ s, eLpNorm (f i) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : (fun _ : E4 => (0 : G)) = 0 := rfl
      rw [h0, eLpNorm_zero]
  | @insert a t hat ih =>
      have ha : AEStronglyMeasurable (f a) μ := hf a (Finset.mem_insert_self a t)
      have ht : ∀ i ∈ t, AEStronglyMeasurable (f i) μ :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hsum_meas : AEStronglyMeasurable (fun x => ∑ i ∈ t, f i x) μ :=
        Finset.aestronglyMeasurable_fun_sum t ht
      have heq : (fun x => ∑ i ∈ insert a t, f i x) =
          fun x => f a x + ∑ i ∈ t, f i x := by
        funext x
        exact Finset.sum_insert hat
      rw [heq, Finset.sum_insert hat]
      exact (eLpNorm_two_add_le ha hsum_meas).trans (add_le_add le_rfl (ih ht))

private theorem eLpNorm_withDensity_restrict_le
    {U L : Set E4} {ρ : E4 → ℝ} {Mρ : ℝ}
    (hU : IsOpen U) (hρ_meas : Measurable ρ)
    (hρ_le : ∀ x ∈ L, ρ x ≤ Mρ)
    {G : Type*} [NormedAddCommGroup G] {g : E4 → G}
    (hg_meas_v : AEStronglyMeasurable g (volume : Measure E4))
    (hg_supp : ∀ x ∉ L, g x = 0) :
    eLpNorm g 2 (((volume : Measure E4).withDensity fun x : E4 => ENNReal.ofReal (ρ x)).restrict U) ≤
      (ENNReal.ofReal Mρ) ^ (1 / 2 : ℝ) * eLpNorm g 2 (volume : Measure E4) := by
  let μ := ((volume : Measure E4).withDensity fun x : E4 => ENNReal.ofReal (ρ x)).restrict U
  have hg_meas_μ : AEStronglyMeasurable g μ :=
    (hg_meas_v.mono_ac (withDensity_absolutelyContinuous _ _)).restrict
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_meas_μ,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_meas_v,
    ENNReal.toReal_ofNat]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  change (∫⁻ x in U, ‖g x‖ₑ ^ (2 : ℝ) ∂((volume : Measure E4).withDensity fun x : E4 =>
    ENNReal.ofReal (ρ x))) ≤ _
  have hρ_enn : Measurable (fun x : E4 => ENNReal.ofReal (ρ x)) := ENNReal.measurable_ofReal.comp hρ_meas
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable (volume : Measure E4)
    hρ_enn (fun x => ‖g x‖ₑ ^ (2 : ℝ))
    hU.measurableSet (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    (∫⁻ x in U, ((fun x : E4 => ENNReal.ofReal (ρ x)) * fun x => ‖g x‖ₑ ^ (2 : ℝ)) x ∂volume)
        ≤ ∫⁻ x in U, ENNReal.ofReal Mρ * ‖g x‖ₑ ^ (2 : ℝ) ∂volume := by
          refine setLIntegral_mono' hU.measurableSet fun x _ => ?_
          change ENNReal.ofReal (ρ x) * ‖g x‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal Mρ * ‖g x‖ₑ ^ (2 : ℝ)
          by_cases hxL : x ∈ L
          · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hρ_le x hxL)) zero_le
          · simp [hg_supp x hxL]
    _ ≤ ∫⁻ x : E4, ENNReal.ofReal Mρ * ‖g x‖ₑ ^ (2 : ℝ) ∂volume :=
          setLIntegral_le_lintegral U _
    _ = ENNReal.ofReal Mρ * ∫⁻ x : E4, ‖g x‖ₑ ^ (2 : ℝ) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem memLp_withDensity_restrict_of_memLp
    {U L : Set E4} {ρ : E4 → ℝ} {Mρ : ℝ}
    (hU : IsOpen U) (hρ_meas : Measurable ρ)
    (hρ_le : ∀ x ∈ L, ρ x ≤ Mρ)
    {G : Type*} [NormedAddCommGroup G] {g : E4 → G}
    (hg : MemLp g 2 (volume : Measure E4))
    (hg_supp : ∀ x ∉ L, g x = 0) :
    MemLp g 2 (((volume : Measure E4).withDensity fun x : E4 => ENNReal.ofReal (ρ x)).restrict U) := by
  have hle := eLpNorm_withDensity_restrict_le hU hρ_meas hρ_le hg.aestronglyMeasurable hg_supp
  exact lt_of_le_of_lt hle
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      hg.eLpNorm_lt_top)


private theorem compact_density_lower_bound {U L : Set E4} {ρ : E4 → ℝ}
    (hL : IsCompact L) (hLU : L ⊆ U) (hρ : ContinuousOn ρ U)
    (hpos : ∀ x ∈ U, 0 < ρ x) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ L, 1 ≤ D * ρ x := by
  have hc : ContinuousOn (fun x => (ρ x)⁻¹) L :=
    (hρ.mono hLU).inv₀ (fun x hx => (hpos x (hLU hx)).ne')
  obtain ⟨D₀, hD₀⟩ := hL.exists_bound_of_continuousOn hc
  refine ⟨max D₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  have hρx := hpos x (hLU hx)
  have hle : (ρ x)⁻¹ ≤ max D₀ 1 :=
    (le_abs_self _).trans ((hD₀ x hx).trans (le_max_left _ _))
  simpa [hρx.ne'] using mul_le_mul_of_nonneg_right hle hρx.le

private theorem eLpNorm_volume_le_weighted {U L : Set E4} {ρ : E4 → ℝ} {D : ℝ}
    (hU : IsOpen U) (hρ : Measurable ρ) (hLU : L ⊆ U)
    (hD : 0 ≤ D) (hbound : ∀ x ∈ L, 1 ≤ D * ρ x)
    {G : Type*} [NormedAddCommGroup G] {f : E4 → G}
    (hf : AEStronglyMeasurable f volume) (hs : Function.support f ⊆ L) :
    eLpNorm f 2 volume ≤ (ENNReal.ofReal D) ^ (1 / 2 : ℝ) *
      eLpNorm f 2 (((volume : Measure E4).withDensity fun x => ENNReal.ofReal (ρ x)).restrict U) := by
  have hμ : AEStronglyMeasurable f
      (((volume : Measure E4).withDensity fun x => ENNReal.ofReal (ρ x)).restrict U) :=
    (hf.mono_ac (withDensity_absolutelyContinuous _ _)).restrict
  rw [← eLpNorm_restrict_eq_of_support_subset hf (hs.trans hLU)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.restrict,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hμ,
    ENNReal.toReal_ofNat, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply ENNReal.rpow_le_rpow _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  change (∫⁻ x in U, ‖f x‖ₑ ^ (2 : ℝ) ∂volume) ≤ _
  have hρenn : Measurable (fun x => ENNReal.ofReal (ρ x)) := ENNReal.measurable_ofReal.comp hρ
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable (volume : Measure E4)
    hρenn _ hU.measurableSet
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hU.measurableSet fun x hx => ?_
  change ‖f x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal D * (ENNReal.ofReal (ρ x) * ‖f x‖ₑ ^ (2 : ℝ))
  by_cases hxL : x ∈ L
  · have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal D * ENNReal.ofReal (ρ x) := by
      rw [← ENNReal.ofReal_mul hD]
      exact_mod_cast ENNReal.ofReal_le_ofReal (hbound x hxL)
    simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hle (by positivity)
  · have hf0 : f x = 0 := Function.notMem_support.mp (fun h => hxL (hs h))
    simp [hf0]

private theorem smooth_direction_norm_sum (u : E4 → EuclideanSpace ℂ (Fin 2 × Fin 2))
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Real.sqrt (∫ x : E4, ‖fderiv ℝ u x‖ ^ 2 ∂volume) ≤
      ∑ i : Fin 4, (eLpNorm (fun x => fderiv ℝ u x (basis i)) 2 volume).toReal := by
  let d := fderiv ℝ u
  have hd : Continuous d := hu.continuous_fderiv (by simp)
  have hdc : HasCompactSupport d := HasCompactSupport.fderiv ℝ hc
  have hdm : MemLp d 2 volume := hd.memLp_of_hasCompactSupport hdc
  have hi : ∀ i : Fin 4, MemLp (fun x => d x (basis i)) 2 volume := fun i =>
    (hd.clm_apply continuous_const).memLp_of_hasCompactSupport
      (by
        apply hdc.mono
        intro x hx
        by_contra h
        have he : d x = 0 := Function.notMem_support.mp h
        exact hx (by simp [he]))
  have hpoint (x : E4) : ‖d x‖ ≤ ∑ i : Fin 4, ‖d x (basis i)‖ := by
    apply (d x).opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _) (fun y => ?_)
    have hrep : (∑ i : Fin 4, y i • basis i) = y := by
      simpa [basis, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr y
    conv_lhs => rw [← hrep, map_sum]
    calc
      ‖∑ i : Fin 4, (d x) (y i • basis i)‖ ≤ ∑ i : Fin 4, ‖(d x) (y i • basis i)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 4, ‖y‖ * ‖d x (basis i)‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le y i) (norm_nonneg _)
      _ = (∑ i : Fin 4, ‖d x (basis i)‖) * ‖y‖ := by rw [← Finset.mul_sum, mul_comm]
  have hsmeas : AEStronglyMeasurable (fun x => ∑ i : Fin 4, ‖d x (basis i)‖) volume :=
    Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (hi i).aestronglyMeasurable.norm)
  have hs : MemLp (fun x => ∑ i : Fin 4, ‖d x (basis i)‖) 2 volume :=
    memLp_finsetSum _ (fun i _ => (hi i).norm)
  have hineq := (eLpNorm_mono_ae (p := (2 : ℝ≥0∞)) hdm.aestronglyMeasurable
      (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)] using hpoint x))).trans
    (eLpNorm_two_finset_sum_le Finset.univ (fun i _ => (hi i).aestronglyMeasurable.norm))
  have ht : (eLpNorm d 2 volume).toReal ≤
      (∑ i : Fin 4, eLpNorm (fun x => ‖d x (basis i)‖) 2 volume).toReal :=
    ENNReal.toReal_mono (by
      apply ENNReal.sum_ne_top.mpr
      intro i _
      exact (hi i).norm.eLpNorm_ne_top) hineq
  rw [ENNReal.toReal_sum (fun i _ => (hi i).norm.eLpNorm_ne_top)] at ht
  simp only [eLpNorm_norm _ (hi _).aestronglyMeasurable] at ht
  have heq' : (eLpNorm d 2 volume).toReal = Real.sqrt (∫ x : E4, ‖d x‖ ^ 2 ∂volume) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hdm]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun x : E4 => sq_nonneg ‖d x‖)) _)]
    rw [Real.sqrt_eq_rpow]
    congr 1
    norm_num
  rwa [heq'] at ht

private theorem totallyBounded_range_of_dist_control {I E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    (v : I → E) (w : I → F) (D : ℝ) (hD : 0 < D)
    (h : ∀ i j, dist (w i) (w j) ≤ D * dist (v i) (v j))
    (hv : TotallyBounded (Set.range v)) : TotallyBounded (Set.range w) := by
  classical
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨F, hFsub, hFfin, hFcover⟩ := Metric.finite_approx_of_totallyBounded hv (ε/D) (div_pos hε hD)
  have hchoose : ∀ c : F, ∃ i, v i = c.1 := fun c => hFsub c.2
  choose ix hix using hchoose
  letI : Finite F := hFfin.to_subtype
  refine ⟨Set.range (fun c : F => w (ix c)), Set.finite_range _, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨c, hc, hclose⟩ := Set.mem_iUnion₂.mp (hFcover (Set.mem_range_self i))
  refine Set.mem_iUnion₂.mpr ⟨w (ix ⟨c,hc⟩), Set.mem_range_self _, Metric.mem_ball.mpr ?_⟩
  have he := Metric.mem_ball.mp hclose
  have heq : v (ix ⟨c,hc⟩) = c := hix ⟨c,hc⟩
  rw [← heq] at he
  exact (h i (ix ⟨c,hc⟩)).trans_lt ((mul_lt_mul_of_pos_left he hD).trans_eq (by field_simp))

private theorem supported_sub {E F : Type*} [AddGroup F] {L : Set E} {f g : E → F}
    (hf : Function.support f ⊆ L) (hg : Function.support g ⊆ L) :
    Function.support (fun x => f x - g x) ⊆ L := by
  intro x hx
  by_contra h
  exact hx (by
    change f x - g x = 0
    rw [Function.notMem_support.mp (fun hx => h (hf hx)),
    Function.notMem_support.mp (fun hx => h (hg hx)), sub_self])

private theorem norm_weighted_le {U L : Set E4} {ρ : E4 → ℝ} {D : ℝ}
    (hU : IsOpen U) (hρ : Measurable ρ) (hb : ∀ x ∈ L, ρ x ≤ D)
    {G : Type*} [NormedAddCommGroup G] {f : E4 → G}
    (hf : MemLp f 2 volume) (hs : Function.support f ⊆ L)
    (hw : MemLp f 2 (((volume : Measure E4).withDensity fun x => ENNReal.ofReal (ρ x)).restrict U)) :
    ‖hw.toLp f‖ ≤ ((ENNReal.ofReal D) ^ (1 / 2 : ℝ)).toReal * ‖hf.toLp f‖ := by
  have he := eLpNorm_withDensity_restrict_le hU hρ hb hf.aestronglyMeasurable
    (fun x hx => Function.notMem_support.mp fun hf => hx (hs hf))
  have hfin : (ENNReal.ofReal D) ^ (1 / 2 : ℝ) * eLpNorm f 2 volume ≠ (⊤ : ℝ≥0∞) :=
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hf.eLpNorm_lt_top).ne
  have ht := ENNReal.toReal_mono hfin he
  simpa only [Lp.norm_toLp, ENNReal.toReal_mul] using ht

private theorem norm_volume_le {U L : Set E4} {ρ : E4 → ℝ} {D : ℝ}
    (hU : IsOpen U) (hρ : Measurable ρ) (hLU : L ⊆ U)
    (hD : 0 ≤ D) (hb : ∀ x ∈ L, 1 ≤ D * ρ x)
    {G : Type*} [NormedAddCommGroup G] {f : E4 → G}
    (hf : MemLp f 2 volume) (hs : Function.support f ⊆ L)
    (hw : MemLp f 2 (((volume : Measure E4).withDensity fun x => ENNReal.ofReal (ρ x)).restrict U)) :
    ‖hf.toLp f‖ ≤ ((ENNReal.ofReal D) ^ (1 / 2 : ℝ)).toReal * ‖hw.toLp f‖ := by
  have he := eLpNorm_volume_le_weighted hU hρ hLU hD hb hf.aestronglyMeasurable hs
  have hfin : (ENNReal.ofReal D) ^ (1 / 2 : ℝ) *
      eLpNorm f 2 (((volume : Measure E4).withDensity fun x => ENNReal.ofReal (ρ x)).restrict U) ≠ (⊤ : ℝ≥0∞) :=
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hw.eLpNorm_lt_top).ne
  have ht := ENNReal.toReal_mono hfin he
  simpa only [Lp.norm_toLp, ENNReal.toReal_mul] using ht

private theorem norm_memLp_sub {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    {μ : Measure E} {f g : E → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖ = (eLpNorm (fun x => f x - g x) 2 μ).toReal := by
  rw [← hf.toLp_sub hg, Lp.norm_toLp]
  rfl

private theorem eLpNorm_nested_restrict {G : Type*} [NormedAddCommGroup G]
    {U W : Set E4} {μ : Measure E4} {f : E4 → G} (hWU : W ⊆ U)
    (hf : AEStronglyMeasurable f (μ.restrict U)) (hs : Function.support f ⊆ W) :
    eLpNorm f 2 (μ.restrict W) = eLpNorm f 2 (μ.restrict U) := by
  simpa only [Measure.restrict_restrict_of_subset hWU] using
    (eLpNorm_restrict_eq_of_support_subset hf hs)

private structure SmoothPacket (L : Set E4) (μ : Measure E4) (R₀ R₁ : ℝ) where
  fn : E4 → EuclideanSpace ℂ (Fin 2 × Fin 2)
  smooth : ContDiff ℝ ∞ fn
  supp : Function.support fn ⊆ L
  hv : MemLp fn 2 volume
  hw : MemLp fn 2 μ
  bound : ‖hv.toLp fn‖ ≤ R₀
  deriv : Real.sqrt (∫ x : E4, ‖fderiv ℝ fn x‖ ^ 2 ∂volume) ≤ R₁


run_cmd recordBoundary "AGY14_DECL_0_BEGIN"

 theorem bounded_compact_full_axis_weak_graph_has_weighted_rellich :
∀ (I : Type u),
  let E := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let b := fun (i : Fin 4) => EuclideanSpace.single i (1 : ℝ);
  let V := (volume : Measure E);
  let T := EuclideanSpace ℝ (Fin 2);
  let P := WithLp 2 (T × ℂ);
  ∀ (split : E ≃ₗᵢ[ℝ] P) (U K : Set E) (ρ : E → ℝ),
    IsOpen U → IsCompact K → K ⊆ U →
    Measurable ρ → ContinuousOn ρ U → (∀ x ∈ U, 0 < ρ x) →
    let Z := {x : E | (WithLp.ofLp (split x)).2 = 0};
    let μ := (V.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict U;
    ∀ (f : I → E → C) (g : I → Fin 4 → E → C),
      (∀ a, Function.support (f a) ⊆ K ∧ ∀ i, Function.support (g a i) ⊆ K) →
      (∀ a, MemLp (f a) 2 V ∧ ∀ i, MemLp (g a i) 2 V) →
      (∀ a (i : Fin 4) (φ : E → C), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ U \ Z →
        Integrable (fun x => inner ℂ (φ x) (g a i x)) V ∧
        Integrable (fun x => inner ℂ (fderiv ℝ φ x (b i)) (f a x)) V ∧
        (∫ x, inner ℂ (φ x) (g a i x) ∂V) =
          -(∫ x, inner ℂ (fderiv ℝ φ x (b i)) (f a x) ∂V)) →
      ∀ (hf : ∀ a, MemLp (f a) 2 μ) (hg : ∀ a i, MemLp (g a i) 2 μ) (M : ℝ), 0 ≤ M →
        (∀ a, ‖(hf a).toLp (f a)‖ + ∑ i : Fin 4, ‖(hg a i).toLp (g a i)‖ ≤ M) →
        let A := Set.range (fun a => (hf a).toLp (f a));
        TotallyBounded A ∧ IsCompact (closure A)
 := by
  classical
  intro I E C b V T Prod split U K ρ hU hK hKU hρ hcρ hpρ Z μ f g hs hm hw hf hg M hM hbound A
  obtain ⟨Ω,hΩ,hKΩ,hΩU,hL⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  let L := closure Ω
  have hLU : L ⊆ U := hΩU
  have hΩU' : Ω ⊆ U := subset_closure.trans hΩU
  obtain ⟨D,hD,hDb⟩ := compact_density_lower_bound hL hLU hcρ hpρ
  obtain ⟨B,hB⟩ := hL.exists_bound_of_continuousOn (hcρ.mono hLU)
  have hρB : ∀ x ∈ L, ρ x ≤ B := fun x hx => (le_abs_self _).trans (hB x hx)
  let c := ((ENNReal.ofReal D) ^ (1/2 : ℝ)).toReal
  let d := ((ENNReal.ofReal B) ^ (1/2 : ℝ)).toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  let R := c * (M+1)
  have hR : 0 ≤ R := mul_nonneg hc (by linarith)
  let S := SmoothPacket L μ R (4*R)
  let v : S → Lp C 2 V := fun s => s.hv.toLp s.fn
  let w : S → Lp C 2 μ := fun s => s.hw.toLp s.fn
  have hvTB : TotallyBounded (Set.range v) := by
    apply (S4FourCoordinateLocalSmoothRellich.actual_four_coordinate_supported_smooth_rellich
      L R (4*R) hL hR (mul_nonneg (by norm_num) hR)).1.subset
    rintro _ ⟨s,rfl⟩
    exact ⟨s.fn,s.hv,s.smooth,s.supp,s.bound,s.deriv,rfl⟩
  have hdist (s t : S) : dist (w s) (w t) ≤ (d+1)*dist (v s) (v t) := by
    rw [dist_eq_norm,dist_eq_norm]
    have he := norm_weighted_le hU hρ hρB (s.hv.sub t.hv)
      (supported_sub s.supp t.supp) (s.hw.sub t.hw)
    rw [s.hw.toLp_sub t.hw,s.hv.toLp_sub t.hv] at he
    exact he.trans (mul_le_mul_of_nonneg_right (by dsimp only [d]; linarith) (norm_nonneg _))
  have hwTB := totallyBounded_range_of_dist_control v w (d+1) (by linarith) hdist hvTB
  have hsub : A ⊆ closure (Set.range w) := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨L',ψ,hL',hKL',hLΩ,hzero,hfa,hga,hpa,hψ,htf,htg,htp⟩ :=
      OriginalAxisASDWeakAdjointDomain.compact_maximal_first_weak_graph_has_deleted_axis_smooth_core
        split Ω ρ hΩ hρ (hcρ.mono hΩU') (fun x hx => hpρ x (hΩU' hx))
        K hK hKΩ (f a) (g a) (hs a).1 (hs a).2 (hm a).1 (hm a).2
        (fun i φ hφ hcφ hφsupp => hw a i φ hφ hcφ
          (hφsupp.trans (fun x hx => ⟨hΩU' hx.1,hx.2⟩)))
        (fun _ _ => 0) (fun _ => 0) (fun _ => continuousOn_const) continuousOn_const
    let μΩ := (V.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict Ω
    have hψs (n : ℕ) : ContDiff ℝ ∞ (ψ n) := (hψ n).1
    have hψc (n : ℕ) : HasCompactSupport (ψ n) := (hψ n).2.1
    have hψΩ (n : ℕ) : Function.support (ψ n) ⊆ Ω :=
      (subset_tsupport _).trans ((hψ n).2.2.1.trans hLΩ)
    have hψL (n : ℕ) : Function.support (ψ n) ⊆ L := (hψΩ n).trans subset_closure
    let dv := fun n (i : Fin 4) x => fderiv ℝ (ψ n) x (b i)
    have hdΩ (n : ℕ) (i : Fin 4) : Function.support (dv n i) ⊆ Ω := by
      apply (subset_tsupport _).trans
      exact (tsupport_fderiv_apply_subset ℝ (b i)).trans ((hψ n).2.2.1.trans hLΩ)
    have hdL (n : ℕ) (i : Fin 4) : Function.support (dv n i) ⊆ L :=
      (hdΩ n i).trans subset_closure
    have hψv (n : ℕ) : MemLp (ψ n) 2 V :=
      (hψs n).continuous.memLp_of_hasCompactSupport (hψc n)
    have hdv (n : ℕ) (i : Fin 4) : MemLp (dv n i) 2 V :=
      (((hψs n).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (HasCompactSupport.fderiv_apply ℝ (hψc n) (b i))
    have hψw (n : ℕ) : MemLp (ψ n) 2 μ := memLp_withDensity_restrict_of_memLp
      hU hρ hρB (hψv n) (fun x hx => Function.notMem_support.mp fun h => hx (hψL n h))
    have hdw (n : ℕ) (i : Fin 4) : MemLp (dv n i) 2 μ := memLp_withDensity_restrict_of_memLp
      hU hρ hρB (hdv n i) (fun x hx => Function.notMem_support.mp fun h => hx (hdL n i h))
    have hef (n : ℕ) : ‖(hψw n).toLp (ψ n) - (hf a).toLp (f a)‖ =
        (eLpNorm (fun x => ψ n x - f a x) 2 μΩ).toReal := by
      rw [norm_memLp_sub]
      congr 1
      exact (eLpNorm_nested_restrict hΩU' ((hψw n).sub (hf a)).aestronglyMeasurable
        (supported_sub (hψΩ n) ((hs a).1.trans hKΩ))).symm
    have heg (n : ℕ) (i : Fin 4) : ‖(hdw n i).toLp (dv n i) - (hg a i).toLp (g a i)‖ =
        (eLpNorm (fun x => dv n i x - g a i x) 2 μΩ).toReal := by
      rw [norm_memLp_sub]
      congr 1
      exact (eLpNorm_nested_restrict hΩU' ((hdw n i).sub (hg a i)).aestronglyMeasurable
        (supported_sub (hdΩ n i) (((hs a).2 i).trans hKΩ))).symm
    have htf' : Tendsto (fun n => ‖(hψw n).toLp (ψ n) - (hf a).toLp (f a)‖) atTop (𝓝 0) := by
      simp_rw [hef]
      exact (ENNReal.tendsto_toReal_zero_iff
        (fun n => (((hψ n).2.2.2.2.1).sub hfa).eLpNorm_ne_top)).mpr htf
    have htg' (i : Fin 4) : Tendsto
        (fun n => ‖(hdw n i).toLp (dv n i) - (hg a i).toLp (g a i)‖) atTop (𝓝 0) := by
      simp_rw [heg]
      exact (ENNReal.tendsto_toReal_zero_iff
        (fun n => ((((hψ n).2.2.2.2.2.1) i).sub (hga i)).eLpNorm_ne_top)).mpr (htg i)
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hefsmall := htf'.eventually_lt_const (lt_min zero_lt_one hε)
    have hegsmall : ∀ᶠ n in atTop, ∀ i : Fin 4,
        ‖(hdw n i).toLp (dv n i) - (hg a i).toLp (g a i)‖ < 1 :=
      eventually_all.mpr (fun i => (htg' i).eventually_lt_const zero_lt_one)
    obtain ⟨n,hnf,hng⟩ := (hefsmall.and hegsmall).exists
    have hfu : ‖(hf a).toLp (f a)‖ ≤ M :=
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg _)).trans (hbound a)
    have hgu (i : Fin 4) : ‖(hg a i).toLp (g a i)‖ ≤ M := by
      have hle := Finset.single_le_sum (fun j _ => norm_nonneg ((hg a j).toLp (g a j))) (Finset.mem_univ i)
      linarith [hbound a, norm_nonneg ((hf a).toLp (f a))]
    have hnfw : ‖(hψw n).toLp (ψ n)‖ ≤ M+1 := by
      have he := norm_le_norm_add_norm_sub ((hf a).toLp (f a)) ((hψw n).toLp (ψ n))
      rw [norm_sub_rev] at he
      linarith [(lt_min_iff.mp hnf).1]
    have hngw (i : Fin 4) : ‖(hdw n i).toLp (dv n i)‖ ≤ M+1 := by
      have he := norm_le_norm_add_norm_sub ((hg a i).toLp (g a i)) ((hdw n i).toLp (dv n i))
      rw [norm_sub_rev] at he
      linarith [hng i, hgu i]
    have hnV : ‖(hψv n).toLp (ψ n)‖ ≤ R :=
      (norm_volume_le hU hρ hLU hD.le hDb (hψv n) (hψL n) (hψw n)).trans
        (mul_le_mul_of_nonneg_left hnfw hc)
    have hdV (i : Fin 4) : (eLpNorm (dv n i) 2 V).toReal ≤ R := by
      rw [← Lp.norm_toLp _ (hdv n i)]
      exact (norm_volume_le hU hρ hLU hD.le hDb (hdv n i) (hdL n i) (hdw n i)).trans
        (mul_le_mul_of_nonneg_left (hngw i) hc)
    have hDer : Real.sqrt (∫ x : E4, ‖fderiv ℝ (ψ n) x‖ ^ 2 ∂volume) ≤ 4*R := by
      apply (smooth_direction_norm_sum (ψ n) (hψs n) (hψc n)).trans
      calc
        (∑ i : Fin 4, (eLpNorm (fun x => fderiv ℝ (ψ n) x (basis i)) 2 volume).toReal)
            ≤ ∑ _i : Fin 4, R := Finset.sum_le_sum (fun i _ => hdV i)
        _ = 4*R := by simp [mul_comm]
    let s : S := ⟨ψ n,hψs n,hψL n,hψv n,hψw n,hnV,hDer⟩
    refine ⟨w s,Set.mem_range_self s,?_⟩
    rw [dist_comm,dist_eq_norm]
    exact (lt_min_iff.mp hnf).2
  have hTot : TotallyBounded A := (totallyBounded_closure.mpr hwTB).subset hsub
  exact ⟨hTot,(totallyBounded_closure.mpr hTot).isCompact_of_isClosed isClosed_closure⟩


run_cmd recordBoundary "AGY14_DECL_1_BEGIN"

 theorem original_full_axis_graph_cutoff_readout_is_compact :
∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
  let E := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let b := fun (i : Fin 4) => EuclideanSpace.single i (1 : ℝ);
  let V := (volume : Measure E);
  let T := EuclideanSpace ℝ (Fin 2);
  let P := WithLp 2 (T × ℂ);
  ∀ (split : E ≃ₗᵢ[ℝ] P) (U K : Set E) (ρ : E → ℝ),
    IsOpen U → IsCompact K → K ⊆ U →
    Measurable ρ → ContinuousOn ρ U → (∀ x ∈ U, 0 < ρ x) →
    let Z := {x : E | (WithLp.ofLp (split x)).2 = 0};
    let μ := (V.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict U;
    ∀ (J : X →L[ℝ] Lp C 2 μ)
      (f : Metric.closedBall (0 : X) 1 → E → C)
      (g : Metric.closedBall (0 : X) 1 → Fin 4 → E → C),
      (∀ a, Function.support (f a) ⊆ K ∧ ∀ i, Function.support (g a i) ⊆ K) →
      (∀ a, MemLp (f a) 2 V ∧ ∀ i, MemLp (g a i) 2 V) →
      (∀ a (i : Fin 4) (φ : E → C), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ U \ Z →
        Integrable (fun x => inner ℂ (φ x) (g a i x)) V ∧
        Integrable (fun x => inner ℂ (fderiv ℝ φ x (b i)) (f a x)) V ∧
        (∫ x, inner ℂ (φ x) (g a i x) ∂V) =
          -(∫ x, inner ℂ (fderiv ℝ φ x (b i)) (f a x) ∂V)) →
      ∀ (hf : ∀ a, MemLp (f a) 2 μ) (hg : ∀ a i, MemLp (g a i) 2 μ) (M : ℝ), 0 ≤ M →
        (∀ a, ‖(hf a).toLp (f a)‖ + ∑ i : Fin 4, ‖(hg a i).toLp (g a i)‖ ≤ M) →
      (∀ a, J a.1 = (hf a).toLp (f a)) →
      IsCompactOperator (J : X → Lp C 2 μ) ∧
      ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        (R : Lp C 2 μ →L[ℝ] Y), IsCompactOperator (R.comp J : X → Y)
 := by
  intro X iX sX E C b V T Prod split U K ρ hU hK hKU hρ hcρ hpρ Z μ J f g hs hm hw hf hg M hM hb hJ
  have hRel := bounded_compact_full_axis_weak_graph_has_weighted_rellich
    (Metric.closedBall (0 : X) 1) split U K ρ hU hK hKU hρ hcρ hpρ
    f g hs hm hw hf hg M hM hb
  have hcompact := hRel.2
  have hJcompact : IsCompactOperator (J : X → Lp C 2 μ) := by
    apply (isCompactOperator_iff_image_closedBall_subset_compact J.toLinearMap (by norm_num : (0 : ℝ) < 1)).mpr
    refine ⟨_, hcompact, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact subset_closure ⟨⟨x,hx⟩, (hJ ⟨x,hx⟩).symm⟩
  exact ⟨hJcompact, fun Y _ _ R => hJcompact.clm_comp R⟩


run_cmd recordBoundary "AGY14_DECL_2_BEGIN"

 theorem actual_finite_overlap_read_multiply_return_remainder_is_compact :
∀ (X : Type u) (Y : Type v) (I : Type w) [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y],
  ∀ (L : I → Type z) [∀ i, NormedAddCommGroup (L i)] [∀ i, NormedSpace ℝ (L i)],
    ∀ (readCore : (i : I) → X →L[ℝ] L i)
      (mulBefore mulAfter : (i : I) → L i →L[ℝ] L i)
      (toTarget : (i : I) → L i →L[ℝ] Y),
      (∀ i, IsCompactOperator (readCore i : X → L i)) →
      let P := fun i => (toTarget i).comp ((mulAfter i).comp ((mulBefore i).comp (readCore i)));
      (∀ i, IsCompactOperator (P i : X → Y)) ∧
      ∀ (c : I → ℝ) (J : X →L[ℝ] Y), (∀ x, J x = ∑ i : I, c i • P i x) →
        IsCompactOperator (J : X → Y)
 := by
  intro X Y I fi iX sX iY sY L iL sL readCore mulBefore mulAfter toTarget hread P
  have hP : ∀ i, IsCompactOperator (P i : X → Y) := fun i =>
    (((hread i).clm_comp (mulBefore i)).clm_comp (mulAfter i)).clm_comp (toTarget i)
  refine ⟨hP, ?_⟩
  intro c J hJ
  have heq : J = ∑ i : I, c i • P i := by
    ext x
    simpa using hJ x
  rw [heq]
  exact (compactOperator (RingHom.id ℝ) X Y).sum_mem (fun i _ => (hP i).smul (c i))




run_cmd recordBoundary "AGY14_SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich
