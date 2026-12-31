import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallActualWeakJetsHaveSmoothCoreDensity
import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian
import KnotHolonomy.ProofExecution20261113.OriginalSphereCollarHasTheActualEvenEllipticWeakCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereCollarPullsBackTheSameWeakH1Jet
import KnotHolonomy.ProofExecution20261113.OriginalNormalReflectionPreservesTheWeakNeumannEquation
import KnotHolonomy.ProofExecution20261113.OriginalSphereCollarExtendsTheActualPhysicalTestFunction

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalHomogeneousNeumannWeakEquationOnItsActualReflectedCollar

#eval IO.eprintln "B970:START:NOT_PASS"

-- The local pull and pairing estimates follow the published B963 proof.
private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev N : X := b n
private abbrev OMap := X ≃ₗᵢ[ℝ] X
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev t (z : X) := inner ℝ z N
private abbrev tang (z : X) := z - t z • N
private abbrev U : Set X := {z | ‖tang z‖ < 1 ∧ t z < 1}
private abbrev B := Metric.ball (0 : X) 1
private abbrev P (r : ℝ) : Set X := Metric.ball (0 : X) r ∩ {z | 0 < t z}
private abbrev K (r : ℝ) : Set X := Metric.closedBall (0 : X) r
private abbrev vol : Measure X := volume
private abbrev μ : Measure X := vol.restrict B
private abbrev ν (r : ℝ) : Measure X := vol.restrict (P r)
private abbrev L := Lp ℝ 2 μ
private abbrev T := PiLp 2 (fun _ : Fin 5 => L)
private abbrev θ (O : OMap) (z : X) :=
  O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • N)
private abbrev F (O : OMap) (z : X) := (1 - t z) • θ O z
private abbrev D (O : OMap) (z : X) := fderiv ℝ (F O) z
private abbrev G (O : OMap) (z : X) : Mat :=
  fun i j => inner ℝ (D O z (b i)) (D O z (b j))
private abbrev d (f : X → ℝ) (i : Fin 4) (z : X) := fderiv ℝ f z (b i)
private abbrev Jvol (O : OMap) (z : X) := Real.sqrt (Matrix.det (G O z))
private abbrev weighted (O : OMap) (r : ℝ) : Measure X :=
  (ν r).withDensity (fun z => ENNReal.ofReal (Jvol O z))
private abbrev onb := EuclideanSpace.basisFun (Fin 4) ℝ

private def W (Ω : Set X) (u : X → ℝ) (g : Fin 4 → X → ℝ) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ j : Fin 4, (∫ x, g j x * φ x ∂(vol.restrict Ω)) =
      -(∫ x, u x * d φ j x ∂(vol.restrict Ω))

private theorem onb_apply (i : Fin 4) : onb i = b i := by
  rw [onb, EuclideanSpace.basisFun_apply]
  rfl

private theorem b_norm (i : Fin 4) : ‖b i‖ = 1 := by
  rw [← onb_apply]
  exact onb.orthonormal.norm_eq_one i

private theorem inner_b (i j : Fin 4) :
    inner ℝ (b i) (b j) = if i = j then 1 else 0 := by
  simpa only [onb_apply] using orthonormal_iff_ite.mp onb.orthonormal i j

private theorem chart_data (O : OMap) :
    ContDiffOn ℝ ∞ (F O) U ∧ InjOn (F O) U ∧
    (∀ z ∈ U, (F O z ∈ B ↔ 0 < t z) ∧ 0 < Jvol O z ∧
      |(D O z).toLinearMap.det| = Jvol O z) ∧ ContinuousOn (G O) U ∧
    ∀ O' : OMap, ∀ z ∈ U, G O z = G O' z := by
  obtain ⟨_, hF, _, _, _, hInv, _, hPoints, _, hG, _, hAll, _⟩ :=
    OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume.2.2.1 O
  refine ⟨hF, ?_, ?_, hG, hAll⟩
  · intro x hx y hy h
    exact (hInv x hx).symm.trans ((congrArg
      (fun z : X => tang (O.symm (‖z‖⁻¹ • z)) + (1 - ‖z‖) • N) h).trans (hInv y hy))
  · intro z hz
    have h := hPoints z hz
    exact ⟨h.2.2.1, Real.sqrt_pos.2 h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

private theorem U_open : IsOpen U :=
  OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume.1

private theorem P_open (r : ℝ) : IsOpen (P r) :=
  Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.inner continuous_const))

private theorem P_sub_K (r : ℝ) : P r ⊆ K r := inter_subset_left.trans Metric.ball_subset_closedBall

private theorem F_global (O : OMap) : Continuous (F O) := by
  have ht : Continuous t := continuous_id.inner continuous_const
  have hτ : Continuous tang := continuous_id.sub (ht.smul continuous_const)
  have hh : Continuous (fun z => Real.sqrt (1 - ‖tang z‖ ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hτ.norm.pow 2))
  exact (continuous_const.sub ht).smul
    (O.continuous.comp (hτ.add (hh.smul continuous_const)))

private theorem has_D (O : OMap) {z : X} (hz : z ∈ U) : HasFDerivAt (F O) (D O z) z :=
  ((((chart_data O).1 z hz).contDiffAt (U_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt

private theorem D_cont (O : OMap) : ContinuousOn (D O) U :=
  (chart_data O).1.continuousOn_fderiv_of_isOpen U_open (by simp)



private theorem pull_bound {O : OMap} {r C : ℝ} (hC : 1 ≤ C)
    (hLow : ∀ z ∈ K r, C⁻¹ ≤ Jvol O z)
    (hB : F O '' P r ⊆ B)
    (hMap : Measure.map (F O) (weighted O r) = vol.restrict (F O '' P r))
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun z => f (F O z)) 2 (ν r) ∧
      eLpNorm (fun z => f (F O z)) 2 (ν r) ≤ ENNReal.ofReal C * eLpNorm f 2 μ := by
  have hC0 := zero_lt_one.trans_le hC
  let c := ENNReal.ofReal C
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hDom' : (ν r).withDensity (fun _ => 1) ≤
      (ν r).withDensity (fun z => c * ENNReal.ofReal (Jvol O z)) := by
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (P_open r).measurableSet] with z hz
    calc
      _ = ENNReal.ofReal (C * C⁻¹) := by rw [mul_inv_cancel₀ hC0.ne', ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (C * Jvol O z) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hLow z (P_sub_K r hz)) hC0.le)
      _ = _ := ENNReal.ofReal_mul hC0.le
  have hDom : ν r ≤ c • weighted O r := by
    rw [withDensity_const, one_smul] at hDom'
    rw [weighted, ← withDensity_smul' c _ hc]
    rw [show (c • (fun z => ENNReal.ofReal (Jvol O z))) =
        (fun z => c * ENNReal.ofReal (Jvol O z)) from funext fun z => by
      rw [Pi.smul_apply, smul_eq_mul]]
    exact hDom'
  have hRestr : vol.restrict (F O '' P r) ≤ μ := Measure.restrict_mono hB le_rfl
  have hMapF : MemLp f 2 (Measure.map (F O) (weighted O r)) := by
    rw [hMap]
    exact hf.mono_measure hRestr
  have hPull : MemLp (fun z => f (F O z)) 2 (weighted O r) :=
    hMapF.comp_of_map (F_global O).measurable.aemeasurable
  refine ⟨(hPull.smul_measure hc).mono_measure hDom, ?_⟩
  have hNorm : eLpNorm (fun z => f (F O z)) 2 (weighted O r) ≤ eLpNorm f 2 μ := by
    change eLpNorm (f ∘ F O) 2 (weighted O r) ≤ _
    rw [← eLpNorm_map_measure (p := 2) hMapF.aestronglyMeasurable (F_global O).measurable.aemeasurable, hMap]
    exact eLpNorm_mono_measure _ hRestr
  have h1 : 1 ≤ c := ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal hC)
  have hPow : c ^ (1 / (2 : ℝ≥0∞)).toReal ≤ c := by
    calc
      _ ≤ c ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = c := ENNReal.rpow_one _
  calc
    _ ≤ eLpNorm (fun z => f (F O z)) 2 (c • weighted O r) := eLpNorm_mono_measure _ hDom
    _ ≤ c ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm (fun z => f (F O z)) 2 (weighted O r) :=
      eLpNorm_smul_measure_le _ _ _ _
    _ ≤ _ := mul_le_mul' hPow hNorm

private theorem squeeze_zero {f g : ℕ → ℝ≥0∞} (hg : Tendsto g atTop (𝓝 0)) (h : ∀ n, f n ≤ g n) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => zero_le) h

private theorem scale_zero {f : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun n => ENNReal.ofReal c * f n) atTop (𝓝 0) := by
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul hf
    (a := ENNReal.ofReal c) (Or.inr ENNReal.ofReal_ne_top)

private theorem bounded_product {m : Measure X} {f a : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : MemLp f 2 m) (ha : AEStronglyMeasurable a m)
    (hBound : ∀ᵐ z ∂m, |a z| ≤ C) :
    MemLp (fun z => f z * a z) 2 m ∧
      eLpNorm (fun z => f z * a z) 2 m ≤ ENNReal.ofReal C * eLpNorm f 2 m := by
  have hMeas := hf.aestronglyMeasurable.mul ha
  have hb : ∀ᵐ z ∂m, ‖f z * a z‖ ≤ ‖(C • f) z‖ := by
    filter_upwards [hBound] with z hz
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC, norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  have hN := eLpNorm_mono_ae (p := 2) hMeas hb
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC] at hN
  exact ⟨(hf.const_smul C).mono hMeas hb, hN⟩

private abbrev coord (O : OMap) (i j : Fin 4) (z : X) :=
  inner ℝ (D O z (b j)) (b i)

private theorem coord_bound {O : OMap} {r C : ℝ} (hK : K r ⊆ U)
    (hD : ∀ z ∈ K r, ‖D O z‖ ≤ C) (i j : Fin 4) :
    AEStronglyMeasurable (coord O i j) (ν r) ∧ ∀ᵐ z ∂(ν r), |coord O i j z| ≤ C := by
  have hP := (P_open r).measurableSet
  have hCont : ContinuousOn (coord O i j) U :=
    ((D_cont O).clm_apply continuousOn_const).inner continuousOn_const
  refine ⟨(hCont.mono ((P_sub_K r).trans hK)).aestronglyMeasurable hP, ?_⟩
  filter_upwards [ae_restrict_mem hP] with z hz
  calc
    _ ≤ ‖D O z (b j)‖ * ‖b i‖ := abs_real_inner_le_norm _ _
    _ ≤ C := by
      rw [b_norm i, mul_one]
      simpa only [b_norm j, mul_one] using ((D O z).le_opNorm (b j)).trans
        (mul_le_mul_of_nonneg_right (hD z (P_sub_K r hz)) (norm_nonneg (b j)))

private theorem chain_jet {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (O : OMap) {z : X}
    (hz : z ∈ U) (j : Fin 4) :
    d (u ∘ F O) j z = ∑ i : Fin 4, d u i (F O z) * coord O i j z := by
  have hDf := ((hu.differentiable (by simp) (F O z)).hasFDerivAt.comp z (has_D O hz)).fderiv
  have hBasis : ∑ i : Fin 4, inner ℝ (b i) (D O z (b j)) • b i = D O z (b j) := by
    simpa only [onb_apply] using onb.sum_repr' (D O z (b j))
  change fderiv ℝ (u ∘ F O) z (b j) = _
  rw [hDf]
  change fderiv ℝ u (F O z) (D O z (b j)) = _
  nth_rw 1 [← hBasis]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul]
  change inner ℝ (b i) (D O z (b j)) * d u i (F O z) =
    d u i (F O z) * inner ℝ (D O z (b j)) (b i)
  rw [real_inner_comm (D O z (b j)) (b i), mul_comm]

private abbrev components (u : X → ℝ) : Fin 5 → X → ℝ := Fin.cases u (d u)

private theorem physical_approx (a : T)
    (ha : W B ((a 0 : L) : X → ℝ) (fun j => ((a j.succ : L) : X → ℝ))) :
    ∃ u : ℕ → X → ℝ, (∀ k, ContDiff ℝ ∞ (u k)) ∧
      (∀ k i, MemLp (components (u k) i) 2 μ) ∧
      ∀ i : Fin 5, Tendsto
        (fun k => eLpNorm (fun x => components (u k) i x - (a i : L) x) 2 μ) atTop (𝓝 0) := by
  let Smooth : Set T := {v | ∃ u : X → ℝ, ContDiff ℝ ∞ u ∧
    ((v 0 : L) : X → ℝ) =ᵐ[μ] u ∧ ∀ i : Fin 4, ((v i.succ : L) : X → ℝ) =ᵐ[μ] d u i}
  have hc : a ∈ closure Smooth :=
    OriginalUnitBallActualWeakJetsHaveSmoothCoreDensity.the_same_unit_ball_distributional_H1_jet_is_in_its_smooth_core_closure ha
  obtain ⟨s, hs, hLim⟩ := mem_closure_iff_seq_limit.mp hc
  have hRep (k : ℕ) : ∃ u : X → ℝ, ContDiff ℝ ∞ u ∧
      ((s k 0 : L) : X → ℝ) =ᵐ[μ] u ∧ ∀ i : Fin 4, ((s k i.succ : L) : X → ℝ) =ᵐ[μ] d u i :=
    hs k
  choose u hu hz hd using hRep
  have hRead (k : ℕ) (i : Fin 5) : ((s k i : L) : X → ℝ) =ᵐ[μ] components (u k) i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hz k
    · exact hd k j
  refine ⟨u, hu, fun k i => MemLp.ae_eq (hRead k i) (Lp.memLp _), ?_⟩
  intro i
  let p : T →L[ℝ] L := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 5 => L) i
  have hL : Tendsto (fun k => s k i) atTop (𝓝 (a i)) :=
    (p.continuous.tendsto a).comp hLim
  have hD := tendsto_iff_edist_tendsto_0.mp hL
  have hEquality (k : ℕ) :
      eLpNorm (fun x => components (u k) i x - (a i : L) x) 2 μ = edist (s k i) (a i) := by
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((hRead k i).symm.sub (EventuallyEq.rfl))
  simpa only [hEquality] using hD

private abbrev value (a : T) (O : OMap) (z : X) := (a 0 : L) (F O z)
private abbrev jet (a : T) (O : OMap) (j : Fin 4) (z : X) :=
  ∑ i : Fin 4, (a i.succ : L) (F O z) * coord O i j z

private theorem approximate_both_jets {r C : ℝ} {O : OMap} (hC : 1 ≤ C) (hK : K r ⊆ U)
    (hBound : ∀ z ∈ K r, C⁻¹ ≤ Jvol O z ∧ Jvol O z ≤ C ∧ ‖D O z‖ ≤ C)
    (hB : F O '' P r ⊆ B)
    (hMap : Measure.map (F O) (weighted O r) = vol.restrict (F O '' P r))
    (a : T) (ha : W B ((a 0 : L) : X → ℝ) (fun j => ((a j.succ : L) : X → ℝ))) :
    ∃ u : ℕ → X → ℝ, (∀ k, ContDiff ℝ ∞ (u k)) ∧
      (∀ k i, MemLp (components (u k) i) 2 μ) ∧
      (∀ i : Fin 5, Tendsto
        (fun k => eLpNorm (fun x => components (u k) i x - (a i : L) x) 2 μ) atTop (𝓝 0)) ∧
      Tendsto (fun k => eLpNorm (fun z => u k (F O z) - value a O z) 2 (ν r)) atTop (𝓝 0) ∧
      ∀ j : Fin 4, Tendsto
        (fun k => eLpNorm (fun z => d (u k ∘ F O) j z - jet a O j z) 2 (ν r)) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hPull {f : X → ℝ} (hf : MemLp f 2 μ) :=
    pull_bound hC (fun z hz => (hBound z hz).1) hB hMap hf
  have hCoef (i j : Fin 4) := coord_bound hK (fun z hz => (hBound z hz).2.2) i j
  obtain ⟨u, hu, hMem, hNorm⟩ := physical_approx a ha
  let e (k : ℕ) (i : Fin 5) (z : X) := components (u k) i (F O z) - (a i : L) (F O z)
  have hE (k : ℕ) (i : Fin 5) : MemLp (e k i) 2 (ν r) :=
    (hPull ((hMem k i).sub (Lp.memLp (a i)))).1
  have hET (i : Fin 5) : Tendsto (fun k => eLpNorm (e k i) 2 (ν r)) atTop (𝓝 0) :=
    squeeze_zero (scale_zero (hNorm i) C) (fun k => (hPull ((hMem k i).sub (Lp.memLp (a i)))).2)
  refine ⟨u, hu, hMem, hNorm, hET 0, ?_⟩
  intro j
  let err (i : Fin 4) (k : ℕ) (z : X) := e k i.succ z * coord O i j z
  have hErr (i : Fin 4) : Tendsto (fun k => eLpNorm (err i k) 2 (ν r)) atTop (𝓝 0) :=
    squeeze_zero (scale_zero (hET i.succ) C) (fun k =>
      (bounded_product hC0 (hE k i.succ) (hCoef i j).1 (hCoef i j).2).2)
  have hSum : Tendsto (fun k => ∑ i : Fin 4, eLpNorm (err i k) 2 (ν r)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hErr i)
  apply squeeze_zero hSum
  intro k
  have he : (fun z => d (u k ∘ F O) j z - jet a O j z) =ᵐ[ν r]
      (fun z => ∑ i : Fin 4, err i k z) := by
    filter_upwards [ae_restrict_mem (P_open r).measurableSet] with z hz
    rw [chain_jet (hu k) O (hK (P_sub_K r hz)), jet, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [err, e, components]
    ring
  rw [eLpNorm_congr_ae he]
  have hfn : (∑ i : Fin 4, err i k) = fun z => ∑ i : Fin 4, err i k z := by
    funext z
    exact Finset.sum_apply z _ _
  rw [← hfn]
  exact (eLpNorm_sum_le (f := fun i : Fin 4 => err i k) (s := Finset.univ) (μ := ν r)
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num))

private theorem pairing_value {m : Measure X} {f a : X → ℝ}
    (hf : MemLp f 2 m) (ha : MemLp a 2 m) :
    inner ℝ (ha.toLp a) (hf.toLp f) = ∫ x, f x * a x ∂m := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, ha.coeFn_toLp] with x hx hy
  change hf.toLp f x * ha.toLp a x = _
  rw [hx, hy]

private theorem pairing_limit {m : Measure X} {g : ℕ → X → ℝ} {f a : X → ℝ}
    (hg : ∀ k, MemLp (g k) 2 m) (hf : MemLp f 2 m) (ha : MemLp a 2 m)
    (h : Tendsto (fun k => eLpNorm (fun x => g k x - f x) 2 m) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, g k x * a x ∂m) atTop (𝓝 (∫ x, f x * a x ∂m)) := by
  let G (k : ℕ) := (hg k).toLp (g k)
  let F := hf.toLp f
  have hEdist : (fun k => edist (G k) F) =
      (fun k => eLpNorm (fun x => g k x - f x) 2 m) := by
    funext k
    exact Lp.edist_toLp_toLp (g k) f (hg k) hf
  have hLp : Tendsto G atTop (𝓝 F) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    rw [hEdist]
    exact h
  have hPair := ((innerSL ℝ (ha.toLp a)).continuous.tendsto F).comp hLp
  change Tendsto (fun k => inner ℝ (ha.toLp a) (G k)) atTop
    (𝓝 (inner ℝ (ha.toLp a) F)) at hPair
  simpa only [F, G, pairing_value] using hPair

private abbrev Q (r : ℝ) := Metric.ball (0 : X) r
private abbrev A (O : OMap) (z : X) : Mat :=
  fun i j => Jvol O z * ((G O z)⁻¹) i j
private abbrev fold (z : X) := z - (t z - |t z|) • N
private abbrev Ae (O : OMap) (z : X) := A O (fold z)

private theorem compact_half_L2 {r : ℝ} {f : X → ℝ} (hf : ContinuousOn f (K r)) :
    MemLp f 2 (ν r) := by
  have hm := (P_open r).measurableSet
  let _ : IsFiniteMeasure (ν r) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_left).trans_lt measure_ball_lt_top⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : X) r).exists_bound_of_continuousOn hf
  apply (memLp_const C).mono' ((hf.mono (P_sub_K r)).aestronglyMeasurable hm)
  filter_upwards [ae_restrict_mem hm] with z hz
  exact hC z (P_sub_K r hz)

private theorem physical_test_L2 {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (hC : HasCompactSupport f) (i : Fin 4) : MemLp (d f i) 2 μ :=
  (((hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := b i))).memLp_of_hasCompactSupport
    (hC.fderiv_apply ℝ (b i))).mono_measure Measure.restrict_le_self

private theorem weighted_force_L2 {r C : ℝ} {O : OMap} (hC : 1 ≤ C) (hK : K r ⊆ U)
    (hHigh : ∀ z ∈ K r, Jvol O z ≤ C) {f : X → ℝ}
    (hf : MemLp (fun z => f (F O z)) 2 (ν r)) :
    MemLp (fun z => Jvol O z * f (F O z)) 2 (ν r) := by
  have hDet : Continuous (fun M : Mat => M.det) :=
    (show Continuous (id : Mat → Mat) from continuous_id).matrix_det
  have hCont : ContinuousOn (Jvol O) U :=
    Real.continuous_sqrt.comp_continuousOn (hDet.comp_continuousOn (chart_data O).2.2.2.1)
  have hMeas := (P_open r).measurableSet
  have hMeasJ : AEStronglyMeasurable (Jvol O) (ν r) := (hCont.mono ((P_sub_K r).trans hK)).aestronglyMeasurable hMeas
  have hBound : ∀ᵐ z ∂(ν r), |Jvol O z| ≤ C := by
    filter_upwards [ae_restrict_mem hMeas] with z hz
    exact (abs_of_nonneg (Real.sqrt_nonneg _)).le.trans (hHigh z (P_sub_K r hz))
  simpa only [mul_comm] using (bounded_product (zero_le_one.trans hC) hf hMeasJ hBound).1

private theorem pointwise_bound {r L₀ : ℝ} (hr : 0 < r) (hL : 0 ≤ L₀)
    {f : X → ℝ} (hzero : |f 0| ≤ 1)
    (hlip : ∀ z y : X, z ∈ Q r → y ∈ Q r → |f z - f y| ≤ L₀ * ‖z-y‖)
    {z : X} (hz : z ∈ Q r) : |f z| ≤ 1 + L₀ * r := by
  have hrad : ‖z‖ < r := by simpa only [Q, Metric.mem_ball, dist_zero_right] using hz
  have h0 : (0 : X) ∈ Q r := Metric.mem_ball_self hr
  calc
    |f z| = |(f z - f 0) + f 0| := by rw [sub_add_cancel]
    _ ≤ |f z - f 0| + |f 0| := abs_add_le _ _
    _ ≤ L₀ * ‖z - 0‖ + 1 := add_le_add (hlip z 0 hz h0) hzero
    _ ≤ 1 + L₀ * r := by
      rw [sub_zero]
      simpa only [add_comm] using
        add_le_add_left (mul_le_mul_of_nonneg_left hrad.le hL) 1

private theorem pull_test_finite_energy {r : ℝ} {O : OMap} (hK : K r ⊆ U)
    {a ψ φ : X → ℝ} (ha : ContDiff ℝ ∞ a)
    (hMem : ∀ i : Fin 4, MemLp (d a i) 2 μ)
    (hψ : ContDiff ℝ ∞ ψ) (hψC : HasCompactSupport ψ)
    (hOff : ∀ x ∈ B, x ∉ F O '' P r → ψ x = 0 ∧ ∀ i : Fin 4, d ψ i x = 0)
    (hDer : ∀ i : Fin 4, EqOn (d (ψ ∘ F O) i) (d φ i) U)
    (hImage : (F O '' P r) ⊆ B)
    (hSymm : ∀ z ∈ K r, ∀ i j : Fin 4, A O z i j = A O z j i)
    (hTest : ∀ i j : Fin 4, MemLp (fun z => A O z i j * d φ i z) 2 (ν r))
    (hEnergy :
      (∫ x in F O '' P r, (∑ i : Fin 4, d a i x * d ψ i x) ∂vol) =
        ∫ z in P r, (∑ i : Fin 4, ∑ j : Fin 4,
          A O z i j * d (a ∘ F O) i z * d (ψ ∘ F O) j z) ∂vol) :
    (∑ i : Fin 4, ∫ x, d a i x * d ψ i x ∂μ) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∫ z, d (a ∘ F O) j z * (A O z i j * d φ i z) ∂(ν r) := by
  have hP := (P_open r).measurableSet
  have hGrad (j : Fin 4) : MemLp (d (a ∘ F O) j) 2 (ν r) := by
    have hSmooth := ha.comp_contDiffOn (chart_data O).1
    exact compact_half_L2 (((hSmooth.continuousOn_fderiv_of_isOpen U_open (by simp)).clm_apply
      continuousOn_const).mono hK)
  have hVanishing : ∀ᵐ x ∂μ, x ∉ F O '' P r → (∑ i : Fin 4, d a i x * d ψ i x) = 0 := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hNot
    simp only [(hOff x hx hNot).2, mul_zero, Finset.sum_const_zero]
  have hRestr : (∫ x in F O '' P r, (∑ i : Fin 4, d a i x * d ψ i x) ∂μ) =
      ∫ x, (∑ i : Fin 4, d a i x * d ψ i x) ∂μ :=
    setIntegral_eq_integral_of_ae_compl_eq_zero hVanishing
  rw [show μ.restrict (F O '' P r) = vol.restrict (F O '' P r) from
    Measure.restrict_restrict_of_subset hImage] at hRestr
  have hInt (i j : Fin 4) : Integrable
      (fun z => d (a ∘ F O) j z * (A O z i j * d φ i z)) (ν r) :=
    (hGrad j).integrable_mul (hTest i j)
  calc
    _ = ∫ x, (∑ i : Fin 4, d a i x * d ψ i x) ∂μ :=
      (integral_finsetSum Finset.univ (fun i _ => (hMem i).integrable_mul
        (physical_test_L2 hψ hψC i))).symm
    _ = ∫ x in F O '' P r, (∑ i : Fin 4, d a i x * d ψ i x) ∂vol := hRestr.symm
    _ = _ := hEnergy
    _ = ∫ z in P r, (∑ i : Fin 4, ∑ j : Fin 4,
        d (a ∘ F O) j z * (A O z i j * d φ i z)) ∂vol := by
      apply setIntegral_congr_fun hP
      intro z hz
      have hzK := P_sub_K r hz
      change (∑ i : Fin 4, ∑ j : Fin 4,
        A O z i j * d (a ∘ F O) i z * d (ψ ∘ F O) j z) =
          ∑ i : Fin 4, ∑ j : Fin 4, d (a ∘ F O) j z * (A O z i j * d φ i z)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hSymm z hzK j i, hDer i (hK hzK)]
      ring
    _ = _ := by
      rw [integral_finsetSum Finset.univ (fun i _ =>
        integrable_finsetSum _ (fun j _ => hInt i j))]
      exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hInt i j))

#eval IO.eprintln "B970:PHYSICAL_SMOOTH_ENERGY_ON_THE_SAME_HALF:NOT_PASS"

private theorem collar_weak_equation {r : ℝ} {O : OMap} (hr : 0 < r) (hK : K r ⊆ U)
    (hImage : F O '' P r ⊆ B)
    (hA : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun z => A O z i j) U)
    (hSymm : ∀ z ∈ K r, ∀ i j : Fin 4, A O z i j = A O z j i)
    (hEnergy : ∀ S : Set X, MeasurableSet S → S ⊆ K r →
      ∀ a ψ : X → ℝ, ContDiff ℝ 1 a → ContDiff ℝ 1 ψ →
        (∫ x in F O '' S, (∑ i : Fin 4, d a i x * d ψ i x) ∂vol) =
          ∫ z in S, (∑ i : Fin 4, ∑ j : Fin 4,
            A O z i j * d (a ∘ F O) i z * d (ψ ∘ F O) j z) ∂vol)
    (u : T) (f : L)
    (hEq : ∀ v : T, W B ((v 0 : L) : X → ℝ) (fun j => ((v j.succ : L) : X → ℝ)) →
      (∑ i : Fin 4, ∫ x, (u i.succ : L) x * (v i.succ : L) x ∂μ) =
        -(∫ x, f x * (v 0 : L) x ∂μ))
    (hJet : ∀ j : Fin 4, MemLp (jet u O j) 2 (ν r))
    (a : ℕ → X → ℝ) (ha : ∀ k, ContDiff ℝ ∞ (a k))
    (hMem : ∀ k i, MemLp (d (a k) i) 2 μ)
    (hPhys : ∀ i : Fin 4, Tendsto
      (fun k => eLpNorm (fun x => d (a k) i x - (u i.succ : L) x) 2 μ) atTop (𝓝 0))
    (hChart : ∀ j : Fin 4, Tendsto
      (fun k => eLpNorm (fun z => d (a k ∘ F O) j z - jet u O j z) 2 (ν r)) atTop (𝓝 0)) :
    ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q r →
      (∑ i : Fin 4, ∑ j : Fin 4, ∫ z, A O z i j * jet u O j z * d φ i z ∂(ν r)) =
        -(∫ z, Jvol O z * f (F O z) * φ z ∂(ν r)) := by
  intro φ hφ hφC hφQ
  let ψ : X → ℝ := fun x => if 0 < inner ℝ x (O N) then
    φ (tang (O.symm (‖x‖⁻¹ • x)) + (1 - ‖x‖) • N) else 0
  obtain ⟨hψ, hψC, _, hOff, _, hDer, hForce, v, hVeq, hGeq, hWeak⟩ :=
    OriginalSphereCollarExtendsTheActualPhysicalTestFunction.the_actual_normal_inverse_chart_extends_its_compact_physical_test
      r hr hK O φ hφ hφC hφQ
  have hψ₀ : ContDiff ℝ ∞ ψ := hψ
  have hTest (i j : Fin 4) : MemLp (fun z => A O z i j * d φ i z) 2 (ν r) :=
    compact_half_L2 (((hA i j).continuousOn.mono hK).mul
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn))
  have hPhysLimit :
      Tendsto (fun k => ∑ i : Fin 4, ∫ x, d (a k) i x * d ψ i x ∂μ) atTop
        (𝓝 (∑ i : Fin 4, ∫ x, (u i.succ : L) x * d ψ i x ∂μ)) :=
    tendsto_finsetSum Finset.univ (fun i _ => pairing_limit (fun k => hMem k i)
      (Lp.memLp (u i.succ)) (physical_test_L2 hψ₀ hψC i) (hPhys i))
  have hChartLimit :
      Tendsto (fun k => ∑ i : Fin 4, ∑ j : Fin 4,
        ∫ z, d (a k ∘ F O) j z * (A O z i j * d φ i z) ∂(ν r)) atTop
        (𝓝 (∑ i : Fin 4, ∑ j : Fin 4, ∫ z, jet u O j z * (A O z i j * d φ i z) ∂(ν r))) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    have hGrad (k : ℕ) : MemLp (d (a k ∘ F O) j) 2 (ν r) := by
      have hS := (ha k).comp_contDiffOn (chart_data O).1
      exact compact_half_L2 (((hS.continuousOn_fderiv_of_isOpen U_open (by simp)).clm_apply
        continuousOn_const).mono hK)
    exact pairing_limit hGrad (hJet j) (hTest i j) (hChart j)
  have hSame : (fun k => ∑ i : Fin 4, ∫ x, d (a k) i x * d ψ i x ∂μ) =
      (fun k => ∑ i : Fin 4, ∑ j : Fin 4,
        ∫ z, d (a k ∘ F O) j z * (A O z i j * d φ i z) ∂(ν r)) := by
    funext k
    exact pull_test_finite_energy hK (ha k) (hMem k) hψ₀ hψC hOff hDer hImage hSymm hTest
      (hEnergy (P r) (P_open r).measurableSet (P_sub_K r) (a k) ψ
        ((ha k).of_le (by simp)) (hψ₀.of_le (by simp)))
  rw [hSame] at hPhysLimit
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4,
        ∫ z, jet u O j z * (A O z i j * d φ i z) ∂(ν r) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      funext z
      ring
    _ = ∑ i : Fin 4, ∫ x, (u i.succ : L) x * d ψ i x ∂μ :=
      tendsto_nhds_unique hChartLimit hPhysLimit
    _ = ∑ i : Fin 4, ∫ x, (u i.succ : L) x * (v i.succ : L) x ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_congr_ae (EventuallyEq.rfl.mul (hGeq i).symm)
    _ = -(∫ x, f x * (v 0 : L) x ∂μ) := hEq v hWeak
    _ = -(∫ x, f x * ψ x ∂μ) :=
      congrArg Neg.neg (integral_congr_ae (EventuallyEq.rfl.mul hVeq))
    _ = _ := congrArg Neg.neg (hForce f)

#eval IO.eprintln "B970:WEAK_PULLBACK_AND_ORIGINAL_FORCING:NOT_PASS"

theorem the_original_zero_flux_neumann_jet_obeys_the_same_reflected_collar_equation :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let U : Set E4 := {z | ‖tang z‖ < 1 ∧ t z < 1};
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  let D := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => fderiv ℝ (F O) z;
  let G : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j => inner ℝ (D O z (b i)) (D O z (b j));
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let A : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j =>
      Real.sqrt (Matrix.det (G O z)) *
        (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G O z)) i j;
  let fold := fun z : E4 => z - (t z - |t z|) • b n;
  let Ae : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ := fun O z => A O (fold z);
  let m : Measure E4 := volume;
  let B := Metric.ball (0 : E4) 1;
  let μ := m.restrict B;
  let LpB := Lp ℝ 2 μ;
  let T := PiLp 2 (fun _ : Fin 5 => LpB);
  let V := fun (a : T) => ((a 0 : LpB) : E4 → ℝ);
  let H := fun (a : T) (j : Fin 4) => ((a j.succ : LpB) : E4 → ℝ);
  let W := fun (Ω : Set E4) (v : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict Ω)) =
        -(∫ x : E4, v x * d φ j x ∂(m.restrict Ω));
  let R := fun x : E4 => x - (2 * t x) • b n;
  let s := fun j : Fin 4 => if j = n then (-1 : ℝ) else 1;
  let E := fun (ε : ℝ) (v : E4 → ℝ) (x : E4) =>
    if 0 ≤ t x then v x else ε * v (R x);
  ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧
    let K := Metric.closedBall (0 : E4) r;
    let Q := Metric.ball (0 : E4) r;
    let P : Set E4 := Q ∩ {z | 0 < t z};
    let ν := m.restrict Q;
    K ⊆ U ∧
    ∀ O : E4 ≃ₗᵢ[ℝ] E4,
      (∀ i j : Fin 4, ContinuousOn (fun z => Ae O z i j) Q) ∧
      (∀ z ∈ Q, ∀ i j : Fin 4, |Ae O z i j| ≤ 1 + L*r) ∧
      (∀ z ∈ Q, ∀ y ∈ Q, ∀ i j : Fin 4, |Ae O z i j - Ae O y i j| ≤ L*‖z-y‖) ∧
      (∀ z ∈ Q, ∀ ξ : Fin 4 → ℝ,
        (1/2 : ℝ) * (∑ i, (ξ i)^2) ≤ ∑ i, ∑ j, ξ i * Ae O z i j * ξ j) ∧
      ∀ (u : T) (f : LpB), W B (V u) (H u) →
        (∀ v : T, W B (V v) (H v) →
          (∑ i : Fin 4, ∫ x : E4, H u i x * H v i x ∂μ) =
            -(∫ x : E4, f x * V v x ∂μ)) →
        let vp := fun z : E4 => V u (F O z);
        let gp := fun (j : Fin 4) (z : E4) =>
          ∑ i : Fin 4, H u i (F O z) * inner ℝ (D O z (b j)) (b i);
        let fp := fun z : E4 => Real.sqrt (Matrix.det (G O z)) * f (F O z);
        let ve := E 1 vp;
        let ge := fun j : Fin 4 => E (s j) (gp j);
        let fe := E 1 fp;
        W P vp gp ∧
        MemLp ve 2 ν ∧ MemLp fe 2 ν ∧ (∀ j : Fin 4, MemLp (ge j) 2 ν) ∧ W Q ve ge ∧
        ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
          (∑ i : Fin 4, ∑ j : Fin 4, ∫ z : E4, Ae O z i j * ge j z * d φ i z ∂ν) =
            -(∫ z : E4, fe z * φ z ∂ν)
:= by
  intro E4 b₀ n₀ t₀ tang₀ U₀ θ₀ F₀ D₀ G₀ d₀ A₀ fold₀ Ae₀ m₀ B₀ μ₀ LpB₀ T₀ V₀ H₀ W₀ R₀ s₀ E₀
  obtain ⟨r, L₀, hr, hL, hK, _, _, hFoldPos, _, hCoeffs⟩ :=
    OriginalSphereCollarHasTheActualEvenEllipticWeakCoefficients.the_actual_sphere_collar_weak_coefficients_are_lipschitz_and_elliptic_after_even_reflection
  obtain ⟨C, hC, hPull⟩ :=
    OriginalUnitSphereCollarPullsBackTheSameWeakH1Jet.the_actual_normal_collar_pulls_back_the_same_unit_ball_weak_jet
      r hr hK
  refine ⟨r, L₀, hr, hL, hK, ?_⟩
  intro O
  obtain ⟨hA0, hA, hPoint, hLip, hEnergy⟩ := hCoeffs O
  have hAeLip (z y : X) (hz : z ∈ Q r) (hy : y ∈ Q r) (i j : Fin 4) :
      |Ae O z i j - Ae O y i j| ≤ L₀ * ‖z-y‖ :=
    (hLip z y (Metric.ball_subset_closedBall hz) (Metric.ball_subset_closedBall hy) i j).2
  have hAeCont (i j : Fin 4) : ContinuousOn (fun z => Ae O z i j) (Q r) := by
    refine (show LipschitzOnWith ⟨L₀, hL⟩ (fun z => Ae O z i j) (Q r) from ?_).continuousOn
    exact lipschitzOnWith_iff_dist_le_mul.mpr fun z hz y hy => by
      change dist (Ae O z i j) (Ae O y i j) ≤ L₀ * dist z y
      rw [Real.dist_eq, dist_eq_norm]
      exact hAeLip z y hz hy i j
  have hZero : Ae O 0 = (1 : Mat) := by
    have hfix : fold 0 = 0 := hFoldPos 0 (by simp)
    exact (congrArg (A O) hfix).trans hA0
  have hAeBound (z : X) (hz : z ∈ Q r) (i j : Fin 4) :
      |Ae O z i j| ≤ 1 + L₀ * r := by
    apply pointwise_bound hr hL ?_ (fun y w hy hw => hAeLip y w hy hw i j) hz
    rw [hZero, Matrix.one_apply]
    split <;> norm_num
  refine ⟨hAeCont, hAeBound, fun z hz y hy => hAeLip z y hz hy, ?_, ?_⟩
  · intro z hz ξ
    exact (hPoint z (Metric.ball_subset_closedBall hz)).2.2.2 ξ
  intro u f hu hEq vp gp fp ve ge fe
  obtain ⟨_, hImage, hBounds, hMap, hPullValue, hPullJet⟩ := hPull O
  obtain ⟨hV, hG, hW, _⟩ := hPullJet u hu
  have hF := weighted_force_L2 hC hK (fun z hz => (hBounds z hz).2.1) (hPullValue f).1
  obtain ⟨a, ha, hMem, hPhys, hValue, hChart⟩ :=
    approximate_both_jets hC hK hBounds hImage hMap u hu
  have hSymm (z : X) (hz : z ∈ K r) (i j : Fin 4) : A O z i j = A O z j i :=
    ((hPoint z hz).1 i j).1
  have hHalf :=
    collar_weak_equation hr hK hImage hA hSymm hEnergy u f hEq hG a ha
      (fun k i => hMem k i.succ) (fun i => hPhys i.succ) hChart
  have hABound (z : X) (hz : z ∈ P r) (i j : Fin 4) : |A O z i j| ≤ 1 + L₀ * r := by
    have h := hAeBound z hz.1 i j
    have hfix : fold z = z := hFoldPos z hz.2.le
    exact (congrArg (fun x : X => |A O x i j|) hfix).symm.le.trans h
  have hBlock (z : X) (hz : z ∈ P r) (i : Fin 4) (hi : i ≠ n) :
      A O z i n = 0 ∧ A O z n i = 0 := by
    have h := (hPoint z (P_sub_K r hz)).2.1 i hi
    exact ⟨h.1, h.2.1⟩
  have hACont (i j : Fin 4) : ContinuousOn (fun z => A O z i j) (Q r) :=
    (hA i j).continuousOn.mono (Metric.ball_subset_closedBall.trans hK)
  have hM : 0 ≤ 1 + L₀ * r := add_nonneg zero_le_one (mul_nonneg hL hr.le)
  have hReflect :=
    OriginalNormalReflectionPreservesTheWeakNeumannEquation.the_same_neumann_weak_jet_and_forcing_have_their_even_reflected_equation
      r hr (A O) (1 + L₀ * r) hM hACont hABound hBlock
      (value u O) (fun z => Jvol O z * f (F O z)) (jet u O)
      hV hF hG ⟨fun k => a k ∘ F O,
        fun k => ((ha k).comp_contDiffOn (chart_data O).1).mono
          (Metric.ball_subset_closedBall.trans hK), hValue, hChart⟩ hHalf
  obtain ⟨hVe, hFe, hGe, _, _, _, hFull⟩ := hReflect
  exact ⟨hW, hVe, hFe, hGe, fun φ hφ hφC hφQ => (hFull φ hφ hφC hφQ).1,
    fun φ hφ hφC hφQ => (hFull φ hφ hφC hφQ).2⟩

#eval IO.eprintln "B970:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalHomogeneousNeumannWeakEquationOnItsActualReflectedCollar
