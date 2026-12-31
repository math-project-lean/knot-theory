import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich
import KnotHolonomy.ProofExecution20261113.OriginalAxisASDWeakAdjointDomain
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap
open scoped Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDCutoffCommutatorRealization
universe u v w z

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"AGY16:{stage}:NOT_PASS {stamp}"
  IO.FS.withFile "AGY16_BOUNDARIES.log" .append fun out => do
    out.putStrLn message
    out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Domain4 := EuclideanSpace ℝ (Fin 4)
private abbrev Fibre4 := EuclideanSpace ℂ (Fin 2 × Fin 2)

private theorem bounded_operator_multiplier {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (Q : E → Fibre4 →L[ℝ] Fibre4) (hQ : Measurable Q)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖Q x‖ ≤ M) :
    ∃ R : Lp Fibre4 2 μ →L[ℝ] Lp Fibre4 2 μ, ‖R‖ ≤ M ∧
      ∀ u, (fun x => R u x) =ᵐ[μ] fun x => Q x (u x) := by
  have hm (u : Lp Fibre4 2 μ) : MemLp (fun x => Q x (u x)) 2 μ :=
    (Lp.memLp u).of_le_mul
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Fibre4) (F := Fibre4)).continuous.comp_aestronglyMeasurable
        (hQ.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u)))
      (Eventually.of_forall fun x => ((Q x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)))
  let m : Lp Fibre4 2 μ → Lp Fibre4 2 μ := fun u => (hm u).toLp _
  have hv (u : Lp Fibre4 2 μ) : (fun x => m u x) =ᵐ[μ] fun x => Q x (u x) := (hm u).coeFn_toLp
  let q : Lp Fibre4 2 μ →ₗ[ℝ] Lp Fibre4 2 μ := {
    toFun := m
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [hv (u+v),hv u,hv v,Lp.coeFn_add u v,Lp.coeFn_add (m u) (m v)]
        with x h1 h2 h3 h4 h5
      change m (u+v) x = (m u + m v) x
      simp only [Pi.add_apply] at h4 h5
      rw [h1,h5,h4,map_add,h2,h3]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [hv (c • u),hv u,Lp.coeFn_smul c u,Lp.coeFn_smul c (m u)]
        with x h1 h2 h3 h4
      change m (c • u) x = (c • m u) x
      simp only [Pi.smul_apply] at h3 h4
      rw [h1,h4,h3,map_smul,h2] }
  have hnorm (u : Lp Fibre4 2 μ) : ‖q u‖ ≤ M * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv u] with x hx
    rw [show q u x = m u x from rfl,hx]
    exact ((Q x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
  exact ⟨q.mkContinuous M hnorm, q.mkContinuous_norm_le hM hnorm,hv⟩

private theorem eLpNorm_withDensity_restrict_le
    {U L : Set Domain4} {ρ : Domain4 → ℝ} {Mρ : ℝ}
    (hU : IsOpen U) (hρ_meas : Measurable ρ)
    (hρ_le : ∀ x ∈ L, ρ x ≤ Mρ)
    {G : Type*} [NormedAddCommGroup G] {g : Domain4 → G}
    (hg_meas_v : AEStronglyMeasurable g (volume : Measure Domain4))
    (hg_supp : ∀ x ∉ L, g x = 0) :
    eLpNorm g 2 (((volume : Measure Domain4).withDensity fun x : Domain4 => ENNReal.ofReal (ρ x)).restrict U) ≤
      (ENNReal.ofReal Mρ) ^ (1 / 2 : ℝ) * eLpNorm g 2 (volume : Measure Domain4) := by
  let μ := ((volume : Measure Domain4).withDensity fun x : Domain4 => ENNReal.ofReal (ρ x)).restrict U
  have hg_meas_μ : AEStronglyMeasurable g μ :=
    (hg_meas_v.mono_ac (withDensity_absolutelyContinuous _ _)).restrict
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_meas_μ,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_meas_v,
    ENNReal.toReal_ofNat]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  change (∫⁻ x in U, ‖g x‖ₑ ^ (2 : ℝ) ∂((volume : Measure Domain4).withDensity fun x : Domain4 =>
    ENNReal.ofReal (ρ x))) ≤ _
  have hρ_enn : Measurable (fun x : Domain4 => ENNReal.ofReal (ρ x)) := ENNReal.measurable_ofReal.comp hρ_meas
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable (volume : Measure Domain4)
    hρ_enn (fun x => ‖g x‖ₑ ^ (2 : ℝ))
    hU.measurableSet (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    (∫⁻ x in U, ((fun x : Domain4 => ENNReal.ofReal (ρ x)) * fun x => ‖g x‖ₑ ^ (2 : ℝ)) x ∂volume)
        ≤ ∫⁻ x in U, ENNReal.ofReal Mρ * ‖g x‖ₑ ^ (2 : ℝ) ∂volume := by
          refine setLIntegral_mono' hU.measurableSet fun x _ => ?_
          change ENNReal.ofReal (ρ x) * ‖g x‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal Mρ * ‖g x‖ₑ ^ (2 : ℝ)
          by_cases hxL : x ∈ L
          · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hρ_le x hxL)) zero_le
          · simp [hg_supp x hxL]
    _ ≤ ∫⁻ x : Domain4, ENNReal.ofReal Mρ * ‖g x‖ₑ ^ (2 : ℝ) ∂volume :=
          setLIntegral_le_lintegral U _
    _ = ENNReal.ofReal Mρ * ∫⁻ x : Domain4, ‖g x‖ₑ ^ (2 : ℝ) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem memLp_withDensity_restrict_of_memLp
    {U L : Set Domain4} {ρ : Domain4 → ℝ} {Mρ : ℝ}
    (hU : IsOpen U) (hρ_meas : Measurable ρ)
    (hρ_le : ∀ x ∈ L, ρ x ≤ Mρ)
    {G : Type*} [NormedAddCommGroup G] {g : Domain4 → G}
    (hg : MemLp g 2 (volume : Measure Domain4))
    (hg_supp : ∀ x ∉ L, g x = 0) :
    MemLp g 2 (((volume : Measure Domain4).withDensity fun x : Domain4 => ENNReal.ofReal (ρ x)).restrict U) := by
  have hle := eLpNorm_withDensity_restrict_le hU hρ_meas hρ_le hg.aestronglyMeasurable hg_supp
  exact lt_of_le_of_lt hle
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      hg.eLpNorm_lt_top)



private theorem smooth_compact_memLp_weighted
    {U : Set Domain4} {ρ : Domain4 → ℝ} (hU : IsOpen U) (hρ : Continuous ρ)
    {f : Domain4 → Fibre4} (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp f 2 (((volume : Measure Domain4).withDensity fun x => ENNReal.ofReal (ρ x)).restrict U) := by
  obtain ⟨M,hM⟩ := hc.isCompact.exists_bound_of_continuousOn hρ.continuousOn
  exact memLp_withDensity_restrict_of_memLp hU hρ.measurable
    (fun x hx => (le_abs_self _).trans (hM x hx))
    (hf.memLp_of_hasCompactSupport hc)
    (fun x hx => Function.notMem_support.mp fun h => hx (subset_tsupport f h))

private theorem integrable_inner_of_memLp {μ : Measure Domain4}
    {f g : Domain4 → Fibre4} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℂ (f x) (g x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  change inner ℂ ((hf.toLp f) x) ((hg.toLp g) x) = _
  rw [hx,hy]


run_cmd recordBoundary "AGY16_DECL_0_BEGIN"

 theorem physical_squared_cutoff_partition_has_exact_values_and_derivative_cancellation :
  let E := EuclideanSpace ℝ (Fin 4);
  let d := fun (i : Fin 4) => EuclideanSpace.single i (1 : ℝ);
  ∀ (I : Type u) [Fintype I] (U : Set E) (b : I → E → ℝ),
    IsOpen U → (∀ j, ContDiffOn ℝ ∞ (b j) U) →
    (∀ x ∈ U, 0 < ∑ j : I, (b j x) ^ 2) →
    let r := fun x : E => Real.sqrt (∑ j : I, (b j x) ^ 2);
    let χ := fun (j : I) (x : E) => b j x / r x;
    (∀ j, ContDiffOn ℝ ∞ (χ j) U ∧ tsupport (χ j) ⊆ tsupport (b j)) ∧
    (∀ x ∈ U, (∑ j : I, (χ j x) ^ 2) = 1) ∧
    (∀ i x, x ∈ U → (∑ j : I, χ j x * fderiv ℝ (χ j) x (d i)) = 0) ∧
    (∀ (j : I) x, x ∈ U → 0 < b j x → (∀ k : I, k ≠ j → b k x = 0) →
      χ j x = 1 ∧ ∀ k : I, k ≠ j → χ k x = 0)
 := by
  classical
  intro E d I fi U b hU hb hpos r χ
  have hs : ContDiffOn ℝ ∞ (fun x => ∑ j : I, (b j x)^2) U :=
    ContDiffOn.sum (fun j _ => (hb j).pow 2)
  have hr : ContDiffOn ℝ ∞ r U := hs.sqrt (fun x hx => (hpos x hx).ne')
  have hrpos (x : E) (hx : x ∈ U) : 0 < r x := Real.sqrt_pos.mpr (hpos x hx)
  have hχ (j : I) : ContDiffOn ℝ ∞ (χ j) U := (hb j).div hr (fun x hx => (hrpos x hx).ne')
  have hsum (x : E) (hx : x ∈ U) : (∑ j : I, χ j x ^ 2) = 1 := by
    simp only [χ,div_pow,← Finset.sum_div]
    rw [show r x ^ 2 = ∑ j : I, b j x ^ 2 from Real.sq_sqrt (hpos x hx).le]
    exact div_self (hpos x hx).ne'
  refine ⟨?_,hsum,?_,?_⟩
  · intro j
    refine ⟨hχ j,?_⟩
    apply closure_mono
    intro x hx
    change b j x / r x ≠ 0 at hx
    exact fun h => hx (by simp [h])
  · intro i x hx
    have hd (j : I) : DifferentiableAt ℝ (χ j) x :=
      ((hχ j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have he : (fun y => ∑ j : I, (χ j y)^2) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact hsum y hy
    have hde := congrArg (fun L : E →L[ℝ] ℝ => L (d i)) he.fderiv_eq
    rw [fderiv_fun_sum (u := Finset.univ) (A := fun j y => (χ j y)^2) (fun j _ => (hd j).pow 2)] at hde
    simp only [ContinuousLinearMap.sum_apply,fderiv_fun_pow 2 (hd _),
      ContinuousLinearMap.smul_apply,smul_eq_mul,nsmul_eq_mul,pow_one,Nat.reduceSub,Nat.cast_ofNat,fderiv_const,
      ContinuousLinearMap.zero_apply] at hde
    have heq : (∑ j : I, 2 * χ j x * fderiv ℝ (χ j) x (d i)) =
        2 * (∑ j : I, χ j x * fderiv ℝ (χ j) x (d i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hdz : fderiv ℝ (fun _ : E => (1 : ℝ)) x (d i) = 0 := by simp
    rw [hdz] at hde
    nlinarith [hde,heq]
  · intro j x hx hj hothers
    have hsingle : (∑ k : I, b k x ^ 2) = b j x ^ 2 := by
      apply Finset.sum_eq_single j
      · intro k _ hkj
        simp [hothers k hkj]
      · simp
    have hrx : r x = b j x := by
      dsimp only [r]
      rw [hsingle,Real.sqrt_sq_eq_abs,abs_of_pos hj]
    exact ⟨by simp [χ,hrx,hj.ne'],fun k hk => by simp [χ,hothers k hk]⟩


run_cmd recordBoundary "AGY16_DECL_1_BEGIN"

 theorem actual_first_order_local_cutoff_commutator_is_bounded_and_compact_on_the_overlap :
  let E := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let CM := C →L[ℝ] C;
  let d := fun (i : Fin 4) => EuclideanSpace.single i (1 : ℝ);
  ∀ (U : Set E) (μ : Measure E)
    (χ : E → ℝ) (A : Fin 4 → E → CM) (B : E → CM),
    IsOpen U → ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
    (∀ i, ContinuousOn (A i) U ∧ Measurable (A i)) →
    let Act := fun (f : E → C) (x : E) =>
      (∑ i : Fin 4, A i x (fderiv ℝ f x (d i))) + B x (f x);
    let Cχ := fun x : E => (∑ i : Fin 4, (fderiv ℝ χ x (d i)) • A i x : CM);
    (∀ f : E → C, ContDiffOn ℝ ∞ f U → ∀ x ∈ U,
      Act (fun y : E => χ y • f y) x = χ x • Act f x + Cχ x (f x)) ∧
    (∀ x ∉ tsupport χ, Cχ x = 0) ∧
    ∃ (M : ℝ) (R : Lp C 2 μ →L[ℝ] Lp C 2 μ), 0 ≤ M ∧
      (∀ x, ‖Cχ x‖ ≤ M) ∧ ‖R‖ ≤ M ∧
      (∀ f : Lp C 2 μ, (fun x => R f x) =ᵐ[μ] fun x => Cχ x (f x)) ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (J : X →L[ℝ] Lp C 2 μ), IsCompactOperator (J : X → Lp C 2 μ) →
        IsCompactOperator (R.comp J : X → Lp C 2 μ)
 := by
  intro E C CM d U μ χ A B hU hχ hcχ hχU hA Act Cχ
  have hprod (f : E → C) (hf : ContDiffOn ℝ ∞ f U) (x : E) (hx : x ∈ U) (i : Fin 4) :
      fderiv ℝ (fun y => χ y • f y) x (d i) =
      χ x • fderiv ℝ f x (d i) + fderiv ℝ χ x (d i) • f x := by
    rw [fderiv_fun_smul ((hχ.differentiable (by simp)) x)
      ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
    rfl
  have hcomm (f : E → C) (hf : ContDiffOn ℝ ∞ f U) (x : E) (hx : x ∈ U) :
      Act (fun y => χ y • f y) x = χ x • Act f x + Cχ x (f x) := by
    simp only [Act,Cχ,hprod f hf x hx,map_add,map_smul,Finset.sum_add_distrib,
      ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_add,Finset.smul_sum]
    abel
  have hout (x : E) (hx : x ∉ tsupport χ) : Cχ x = 0 := by
    have he : fderiv ℝ χ x = 0 := fderiv_of_notMem_tsupport ℝ hx
    dsimp only [Cχ]
    apply Finset.sum_eq_zero
    intro i _
    rw [he]
    change (0 : ℝ) • A i x = 0
    exact zero_smul ℝ (A i x)
  have hcont : ContinuousOn Cχ U := by
    apply continuousOn_finsetSum
    intro i _
    exact (((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).smul (hA i).1
  have hmeas : Measurable Cχ := by
    apply Finset.measurable_sum
    intro i _
    exact (((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).measurable).smul (hA i).2
  obtain ⟨M₀,hM₀⟩ := hcχ.isCompact.exists_bound_of_continuousOn (hcont.mono hχU)
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hb (x : E) : ‖Cχ x‖ ≤ M := by
    by_cases hx : x ∈ tsupport χ
    · exact (hM₀ x hx).trans (le_max_left _ _)
    · rw [hout x hx,norm_zero]
      exact hM
  obtain ⟨R,hR,hval⟩ := bounded_operator_multiplier μ Cχ hmeas M hM hb
  exact ⟨hcomm,hout,M,R,hM,hb,hR,hval,fun X _ _ J hJ => hJ.clm_comp R⟩


run_cmd recordBoundary "AGY16_DECL_2_BEGIN"

 theorem original_full_axis_weighted_weak_graph_has_exact_smooth_cutoff_jet :
  let E := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let d := fun (i : Fin 4) => EuclideanSpace.single i (1 : ℝ);
  ∀ (U : Set E) (ρ : E → ℝ), IsOpen U → ContDiff ℝ ∞ ρ → (∀ x ∈ U, 0 < ρ x) →
    let μ := ((volume : Measure E).withDensity fun x => ENNReal.ofReal (ρ x)).restrict U;
    let W := fun (u : E → C) (g : Fin 4 → E → C) =>
      ∀ (i : Fin 4) (φ : E → C), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      let adj := fun x => fderiv ℝ φ x (d i) + (fderiv ℝ ρ x (d i) / ρ x) • φ x;
      Integrable (fun x => inner ℂ (φ x) (g i x)) μ ∧
      Integrable (fun x => inner ℂ (adj x) (u x)) μ ∧
      (∫ x, inner ℂ (φ x) (g i x) ∂μ) = -(∫ x, inner ℂ (adj x) (u x) ∂μ);
    ∀ (u : E → C) (g : Fin 4 → E → C),
      MemLp u 2 μ → (∀ i, MemLp (g i) 2 μ) → W u g →
      ∀ χ : E → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
        let uχ := fun x : E => χ x • u x;
        let gχ := fun (i : Fin 4) (x : E) => χ x • g i x + (fderiv ℝ χ x (d i)) • u x;
        MemLp uχ 2 μ ∧ (∀ i, MemLp (gχ i) 2 μ) ∧
        Function.support uχ ⊆ tsupport χ ∧ (∀ i, Function.support (gχ i) ⊆ tsupport χ) ∧
        W uχ gχ
 := by
  intro E C d U ρ hU hρ hp μ W u g hu hg hw χ hχ hcχ hχU uχ gχ
  have hχtop : MemLp χ ∞ μ := hχ.continuous.memLp_top_of_hasCompactSupport hcχ μ
  have hdχtop (i : Fin 4) : MemLp (fun x => fderiv ℝ χ x (d i)) ∞ μ :=
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
      (HasCompactSupport.fderiv_apply ℝ hcχ (d i)) μ
  have huχ : MemLp uχ 2 μ := hχtop.smul hu
  have hgχ (i : Fin 4) : MemLp (gχ i) 2 μ := (hχtop.smul (hg i)).add ((hdχtop i).smul hu)
  have hs0 : Function.support uχ ⊆ tsupport χ := by
    intro x hx
    by_contra h
    have he : χ x = 0 := Function.notMem_support.mp (fun hh => h (subset_tsupport χ hh))
    exact hx (by simp [uχ,he])
  have hs1 (i : Fin 4) : Function.support (gχ i) ⊆ tsupport χ := by
    intro x hx
    by_contra h
    have he : χ x = 0 := Function.notMem_support.mp (fun hh => h (subset_tsupport χ hh))
    have hd : fderiv ℝ χ x = 0 := fderiv_of_notMem_tsupport ℝ h
    exact hx (by simp [gχ,he,hd])
  refine ⟨huχ,hgχ,hs0,hs1,?_⟩
  intro i φ hφ hcφ hφU adj
  let ψ := fun x : E => χ x • φ x
  have hψs : ContDiff ℝ ∞ ψ := hχ.smul hφ
  have hψc : HasCompactSupport ψ := hcχ.isCompact.of_isClosed_subset
    (isClosed_tsupport _) (tsupport_smul_subset_left χ φ)
  have hψU : tsupport ψ ⊆ U := (tsupport_smul_subset_left χ φ).trans hχU
  have htest := hw i ψ hψs hψc hψU
  have hbase := hw i φ hφ hcφ hφU
  let adjψ := fun x : E => fderiv ℝ ψ x (d i) + (fderiv ℝ ρ x (d i) / ρ x) • ψ x
  change Integrable (fun x => inner ℂ (ψ x) (g i x)) μ ∧
    Integrable (fun x => inner ℂ (adjψ x) (u x)) μ ∧
    (∫ x, inner ℂ (ψ x) (g i x) ∂μ) = -(∫ x, inner ℂ (adjψ x) (u x) ∂μ) at htest
  have hφLp : MemLp φ 2 μ := smooth_compact_memLp_weighted hU hρ.continuous hφ.continuous hcφ
  have hdφLp : MemLp (fun x => fderiv ℝ χ x (d i) • φ x) 2 μ := (hdχtop i).smul hφLp
  have hIb : Integrable (fun x => inner ℂ (fderiv ℝ χ x (d i) • φ x) (u x)) μ :=
    integrable_inner_of_memLp hdφLp hu
  have hχbase : Integrable (fun x => χ x • inner ℂ (adj x) (u x)) μ :=
    memLp_one_iff_integrable.mp (hχtop.smul (memLp_one_iff_integrable.mpr hbase.2.1))
  have hRfun : (fun x => inner ℂ (adj x) (uχ x)) =
      fun x => χ x • inner ℂ (adj x) (u x) := by
    funext x
    exact inner_smul_right_eq_smul (adj x) (u x) (χ x)
  have hIntR : Integrable (fun x => inner ℂ (adj x) (uχ x)) μ := by
    rw [hRfun]
    exact hχbase
  have hLfun : (fun x => inner ℂ (φ x) (gχ i x)) =
      fun x => inner ℂ (ψ x) (g i x) + inner ℂ (fderiv ℝ χ x (d i) • φ x) (u x) := by
    funext x
    simp only [gχ,ψ,inner_add_right,inner_smul_left_eq_smul,inner_smul_right_eq_smul]
  have hIntL : Integrable (fun x => inner ℂ (φ x) (gχ i x)) μ := by
    rw [hLfun]
    exact htest.1.add hIb
  have hRψfun : (fun x => inner ℂ (adjψ x) (u x)) =
      fun x => inner ℂ (adj x) (uχ x) + inner ℂ (fderiv ℝ χ x (d i) • φ x) (u x) := by
    funext x
    have hprod : fderiv ℝ ψ x (d i) =
        χ x • fderiv ℝ φ x (d i) + fderiv ℝ χ x (d i) • φ x := by
      rw [fderiv_fun_smul ((hχ.differentiable (by simp)) x) ((hφ.differentiable (by simp)) x)]
      rfl
    dsimp only [adjψ,adj,uχ]
    rw [hprod]
    simp only [ψ,inner_add_left,inner_smul_left_eq_smul,inner_smul_right_eq_smul,
      smul_add,smul_smul]
    rw [mul_comm (fderiv ℝ ρ x (d i) / ρ x) (χ x)]
    abel
  have heq := htest.2.2
  rw [hRψfun,integral_add hIntR hIb] at heq
  refine ⟨hIntL,hIntR,?_⟩
  rw [hLfun,integral_add htest.1 hIb,heq]
  abel




run_cmd recordBoundary "AGY16_SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCutoffCommutatorRealization
