import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallActualWeakJetsHaveSmoothCoreDensity
import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitSphereCollarPullsBackTheSameWeakH1Jet

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B963:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_PUBLISHED_COLLAR_AND_PHYSICAL_H1"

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
private abbrev idO : OMap := LinearIsometryEquiv.refl ℝ X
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

private theorem D_le_rotate (O : OMap) {z : X} (hz : z ∈ U) :
    ‖D O z‖ ≤ ‖D idO z‖ := by
  have hF : F O = (O.toLinearIsometry.toContinuousLinearMap : X → X) ∘ F idO := by
    funext y
    exact (O.map_smul (1 - t y) (tang y + Real.sqrt (1 - ‖tang y‖ ^ 2) • N)).symm
  have hD : D O z = O.toLinearIsometry.toContinuousLinearMap.comp (D idO z) := by
    change fderiv ℝ (F O) z = _
    rw [hF]
    exact (O.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp z (has_D idO hz)).fderiv
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (D idO z))
  intro x
  rw [hD, ContinuousLinearMap.comp_apply]
  change ‖O (D idO z x)‖ ≤ ‖D idO z‖ * ‖x‖
  rw [O.norm_map]
  exact (D idO z).le_opNorm x

private theorem Jvol_cont (O : OMap) : ContinuousOn (Jvol O) U := by
  have hDet : Continuous (fun A : Mat => A.det) :=
    (show Continuous (id : Mat → Mat) from continuous_id).matrix_det
  exact Real.continuous_sqrt.comp_continuousOn (hDet.comp_continuousOn (chart_data O).2.2.2.1)

private theorem uniform (r : ℝ) (hr : 0 < r) (hK : K r ⊆ U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ O : OMap, ∀ z ∈ K r, C⁻¹ ≤ Jvol O z ∧ Jvol O z ≤ C ∧ ‖D O z‖ ≤ C := by
  have hc : IsCompact (K r) := isCompact_closedBall _ _
  have hne : (K r).Nonempty := ⟨0, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨z₀, hz₀, hMin⟩ := hc.exists_isMinOn hne ((Jvol_cont idO).mono hK)
  obtain ⟨cJ, hJ⟩ := hc.exists_bound_of_continuousOn ((Jvol_cont idO).mono hK)
  obtain ⟨cD, hD⟩ := hc.exists_bound_of_continuousOn ((D_cont idO).mono hK)
  let C := max 1 (max (Jvol idO z₀)⁻¹ (max cJ cD))
  have h1 : 1 ≤ C := le_max_left _ _
  have hC : 0 < C := zero_lt_one.trans_le h1
  have hJ₀ := ((chart_data idO).2.2.1 z₀ (hK hz₀)).2.1
  have hLower : C⁻¹ ≤ Jvol idO z₀ := (inv_le_comm₀ hC hJ₀).mpr
    ((le_max_left _ _).trans (le_max_right _ _))
  have hJbound : cJ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDbound : cD ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, h1, fun O z hz => ?_⟩
  have he : Jvol O z = Jvol idO z :=
    congrArg (fun A : Mat => Real.sqrt (Matrix.det A)) ((chart_data O).2.2.2.2 idO z (hK hz))
  rw [he]
  exact ⟨hLower.trans (hMin hz), (le_abs_self _).trans ((hJ z hz).trans hJbound),
    (D_le_rotate O (hK hz)).trans ((hD z hz).trans hDbound)⟩

private theorem chart_measure (O : OMap) (r : ℝ) (hK : K r ⊆ U) :
    MeasurableSet (F O '' P r) ∧ F O '' P r ⊆ B ∧
      Measure.map (F O) (weighted O r) = vol.restrict (F O '' P r) := by
  have hP := (P_open r).measurableSet
  have hPU := (P_sub_K r).trans hK
  have hInj := (chart_data O).2.1.mono hPU
  have hDer (z : X) (hz : z ∈ P r) : HasFDerivWithinAt (F O) (D O z) (P r) z :=
    (has_D O (hPU hz)).hasFDerivWithinAt
  refine ⟨measurable_image_of_fderivWithin hP hDer hInj, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ((chart_data O).2.2.1 z (hPU hz)).1.mpr hz.2
  · have hW : weighted O r =
        (ν r).withDensity (fun z => ENNReal.ofReal |(D O z).toLinearMap.det|) := by
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem hP] with z hz
      rw [((chart_data O).2.2.1 z (hPU hz)).2.2]
    rw [hW]
    exact map_withDensity_abs_det_fderiv_eq_addHaar vol hP.nullMeasurableSet hDer hInj

run_cmd recordBoundary "SAME_NORMAL_COLLAR_AND_POSITIVE_DENSITY"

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

private theorem pull_jets {r C : ℝ} {O : OMap} (hC : 1 ≤ C) (hK : K r ⊆ U)
    (hBound : ∀ z ∈ K r, C⁻¹ ≤ Jvol O z ∧ Jvol O z ≤ C ∧ ‖D O z‖ ≤ C)
    (hB : F O '' P r ⊆ B)
    (hMap : Measure.map (F O) (weighted O r) = vol.restrict (F O '' P r))
    (a : T) (ha : W B ((a 0 : L) : X → ℝ) (fun j => ((a j.succ : L) : X → ℝ))) :
    MemLp (value a O) 2 (ν r) ∧ (∀ j : Fin 4, MemLp (jet a O j) 2 (ν r)) ∧
      ∃ u : ℕ → X → ℝ, (∀ k, ContDiff ℝ ∞ (u k)) ∧
        Tendsto (fun k => eLpNorm (fun z => u k (F O z) - value a O z) 2 (ν r)) atTop (𝓝 0) ∧
        ∀ j : Fin 4, Tendsto
          (fun k => eLpNorm (fun z => d (u k ∘ F O) j z - jet a O j z) 2 (ν r)) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hPull {f : X → ℝ} (hf : MemLp f 2 μ) :=
    pull_bound hC (fun z hz => (hBound z hz).1) hB hMap hf
  have hCoef (i j : Fin 4) := coord_bound hK (fun z hz => (hBound z hz).2.2) i j
  have hJ (j : Fin 4) : MemLp (jet a O j) 2 (ν r) :=
    memLp_finsetSum Finset.univ (fun i _ =>
      (bounded_product hC0 (hPull (Lp.memLp (a i.succ))).1 (hCoef i j).1 (hCoef i j).2).1)
  obtain ⟨u, hu, hMem, hNorm⟩ := physical_approx a ha
  let e (k : ℕ) (i : Fin 5) (z : X) := components (u k) i (F O z) - (a i : L) (F O z)
  have hE (k : ℕ) (i : Fin 5) : MemLp (e k i) 2 (ν r) :=
    (hPull ((hMem k i).sub (Lp.memLp (a i)))).1
  have hET (i : Fin 5) : Tendsto (fun k => eLpNorm (e k i) 2 (ν r)) atTop (𝓝 0) :=
    squeeze_zero (scale_zero (hNorm i) C) (fun k => (hPull ((hMem k i).sub (Lp.memLp (a i)))).2)
  refine ⟨(hPull (Lp.memLp (a 0))).1, hJ, u, hu, hET 0, ?_⟩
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

private theorem compact_memLp {r : ℝ} {f : X → ℝ} (hf : ContinuousOn f (K r)) : MemLp f 2 (ν r) := by
  have hm := (P_open r).measurableSet
  let _ : IsFiniteMeasure (ν r) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_left).trans_lt measure_ball_lt_top⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : X) r).exists_bound_of_continuousOn hf
  apply (memLp_const C).mono' ((hf.mono (P_sub_K r)).aestronglyMeasurable hm)
  filter_upwards [ae_restrict_mem hm] with z hz
  exact hC z (P_sub_K r hz)

private theorem test_memLp {r : ℝ} {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ) :
    MemLp φ 2 (ν r) ∧ ∀ j : Fin 4, MemLp (d φ j) 2 (ν r) := by
  refine ⟨(hφ.continuous.memLp_of_hasCompactSupport hC).mono_measure Measure.restrict_le_self, ?_⟩
  intro j
  have h := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := b j))
  exact (h.memLp_of_hasCompactSupport (hC.fderiv_apply ℝ (b j))).mono_measure Measure.restrict_le_self

private theorem classical_weak {r : ℝ} (hPU : P r ⊆ U) {f : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hLf : MemLp f 2 (ν r))
    (hLd : ∀ j : Fin 4, MemLp (d f j) 2 (ν r)) : W (P r) f (d f) := by
  intro φ hφ hComp hSupp j
  let q (z : X) := f z * φ z
  have hqSupport : Function.support q ⊆ tsupport φ := by
    intro x hx
    by_contra h
    have hφ0 : φ x = 0 := Function.notMem_support.mp (fun he => h (subset_closure he))
    exact hx (show f x * φ x = 0 by rw [hφ0, mul_zero])
  have hqTs : tsupport q ⊆ tsupport φ := closure_minimal hqSupport (isClosed_tsupport _)
  have hqDiff : ContDiff ℝ ∞ q := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact ((hf x hx).contDiffAt (U_open.mem_nhds hx)).mul hφ.contDiffAt
    · have hx' : x ∈ (tsupport φ)ᶜ := fun h => hx (hPU (hSupp h))
      have he : q =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx'] with y hy
        exact Function.notMem_support.mp (fun h => hy (hqSupport h))
      exact contDiffAt_const.congr_of_eventuallyEq he
  let Z (z : X) := q z • b j
  have hZ : ContDiff ℝ 1 Z := (hqDiff.smul contDiff_const).of_le (by simp)
  have hZComp : HasCompactSupport Z := by
    apply hComp.mono'
    intro x hx
    by_contra h
    have hq0 : q x = 0 := Function.notMem_support.mp (fun he => h (hqSupport he))
    exact hx (show q x • b j = 0 by rw [hq0, zero_smul])
  have hDiv (x : X) :
      (∑ i : Fin 4, inner ℝ (fderiv ℝ Z x (b i)) (b i)) = d q j x := by
    have hZ' := ((hqDiff.differentiable (by simp) x).hasFDerivAt.smul_const (b j)).fderiv
    change (∑ i : Fin 4,
      inner ℝ (fderiv ℝ (fun z => q z • b j) x (b i)) (b i)) = _
    rw [hZ']
    simp only [ContinuousLinearMap.smulRight_apply, real_inner_smul_left, inner_b, mul_ite, mul_one,
      mul_zero, Fintype.sum_ite_eq, d]
  have hIntegral : (∫ x, d q j x ∂vol) = 0 := by
    simpa only [hDiv] using S4ChartCompactlySupportedDivergence.chart_integral_divergence_eq_zero_of_compactSupport Z hZ hZComp
  have hZero (x : X) (hx : x ∉ P r) : d q j x = 0 := by
    have hn : x ∉ tsupport q := fun h => hx (hSupp (hqTs h))
    rw [d, fderiv_of_notMem_tsupport ℝ hn, zero_apply]
  have hLocal : (∫ x, d q j x ∂(ν r)) = 0 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hZero).trans hIntegral
  have hProd : (fun x => d q j x) =ᵐ[ν r] (fun x => d f j x * φ x + f x * d φ j x) := by
    filter_upwards [ae_restrict_mem (P_open r).measurableSet] with x hx
    have hfx := ((hf x (hPU hx)).contDiffAt (U_open.mem_nhds (hPU hx))).differentiableAt (by simp)
    change fderiv ℝ (fun z => f z * φ z) x (b j) = _
    rw [fderiv_fun_mul hfx (hφ.differentiable (by simp) x)]
    simp only [d, add_apply, smul_apply, smul_eq_mul]
    ring
  have hTests := test_memLp (r := r) hφ hComp
  rw [integral_congr_ae hProd] at hLocal
  change (∫ x, (d f j * φ) x + (f * d φ j) x ∂(ν r)) = 0 at hLocal
  rw [integral_add ((hLd j).integrable_mul hTests.1)
    (hLf.integrable_mul (hTests.2 j))] at hLocal
  exact eq_neg_of_add_eq_zero_left hLocal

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

private theorem W_limit {r : ℝ} {O : OMap} (hK : K r ⊆ U) (a : T)
    (hm : MemLp (value a O) 2 (ν r)) (hj : ∀ j : Fin 4, MemLp (jet a O j) 2 (ν r))
    (u : ℕ → X → ℝ) (hu : ∀ k, ContDiff ℝ ∞ (u k))
    (hvLim : Tendsto (fun k => eLpNorm (fun z => u k (F O z) - value a O z) 2 (ν r)) atTop (𝓝 0))
    (hjLim : ∀ j : Fin 4, Tendsto
      (fun k => eLpNorm (fun z => d (u k ∘ F O) j z - jet a O j z) 2 (ν r)) atTop (𝓝 0)) :
    W (P r) (value a O) (jet a O) := by
  let f (k : ℕ) := u k ∘ F O
  have hs (k : ℕ) : ContDiffOn ℝ ∞ (f k) U := (hu k).comp_contDiffOn (chart_data O).1
  have hM (k : ℕ) : MemLp (f k) 2 (ν r) := compact_memLp ((hs k).continuousOn.mono hK)
  have hJ (k : ℕ) (j : Fin 4) : MemLp (d (f k) j) 2 (ν r) :=
    compact_memLp ((((hs k).continuousOn_fderiv_of_isOpen U_open (by simp)).clm_apply
      continuousOn_const).mono hK)
  have hW (k : ℕ) : W (P r) (f k) (d (f k)) :=
    classical_weak ((P_sub_K r).trans hK) (hs k) (hM k) (hJ k)
  intro φ hφ hc hp j
  have hTests := test_memLp (r := r) hφ hc
  have h₁ := pairing_limit (fun k => hJ k j) (hj j) hTests.1 (hjLim j)
  have h₂ := pairing_limit hM hm (hTests.2 j) hvLim
  have he : (fun k => ∫ x, d (f k) j x * φ x ∂(ν r)) =
      (fun k => -(∫ x, f k x * d φ j x ∂(ν r))) :=
    funext fun k => hW k φ hφ hc hp j
  rw [he] at h₁
  exact tendsto_nhds_unique h₁ h₂.neg

theorem the_actual_normal_collar_pulls_back_the_same_unit_ball_weak_jet :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let U : Set E4 := {z | ‖tang z‖ < 1 ∧ t z < 1};
  let B := Metric.ball (0 : E4) 1;
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  let D := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => fderiv ℝ (F O) z;
  let G : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j => inner ℝ (D O z (b i)) (D O z (b j));
  let m : Measure E4 := volume;
  let μ := m.restrict B;
  let V := Lp ℝ 2 μ;
  let T := PiLp 2 (fun _ : Fin 5 => V);
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let W := fun (Ω : Set E4) (u : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict Ω)) =
        -(∫ x : E4, u x * d φ j x ∂(m.restrict Ω));
  let Jvol := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => Real.sqrt (Matrix.det (G O z));
  ∀ r : ℝ, 0 < r →
    let K := Metric.closedBall (0 : E4) r;
    K ⊆ U →
    let P : Set E4 := Metric.ball (0 : E4) r ∩ {z | 0 < t z};
    let ν := m.restrict P;
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ O : E4 ≃ₗᵢ[ℝ] E4,
        MeasurableSet (F O '' P) ∧ (F O '' P) ⊆ B ∧
        (∀ z ∈ K, C⁻¹ ≤ Jvol O z ∧ Jvol O z ≤ C ∧ ‖D O z‖ ≤ C) ∧
        Measure.map (F O) (ν.withDensity (fun z => ENNReal.ofReal (Jvol O z))) =
          m.restrict (F O '' P) ∧
        (∀ f : V, MemLp (fun z => f (F O z)) 2 ν ∧
          eLpNorm (fun z => f (F O z)) 2 ν ≤ ENNReal.ofReal C * eLpNorm (f : E4 → ℝ) 2 μ) ∧
        ∀ a : T, W B ((a 0 : V) : E4 → ℝ) (fun j => ((a j.succ : V) : E4 → ℝ)) →
          let value := fun z : E4 => (a 0 : V) (F O z);
          let jet := fun (j : Fin 4) (z : E4) =>
            ∑ i : Fin 4, (a i.succ : V) (F O z) * inner ℝ (D O z (b j)) (b i);
          MemLp value 2 ν ∧ (∀ j : Fin 4, MemLp (jet j) 2 ν) ∧ W P value jet ∧
          ∃ u : ℕ → E4 → ℝ, (∀ k : ℕ, ContDiff ℝ ∞ (u k)) ∧
            Tendsto (fun k => eLpNorm (fun z => u k (F O z) - value z) 2 ν) atTop (𝓝 0) ∧
            ∀ j : Fin 4, Tendsto (fun k => eLpNorm (fun z => d (u k ∘ F O) j z - jet j z) 2 ν)
              atTop (𝓝 0) := by
  intro E4 b₀ n₀ t₀ tang₀ U₀ B₀ θ₀ F₀ D₀ G₀ m₀ μ₀ V₀ T₀ d₀ W₀ Jvol₀ r hr K₀ hK P₀ ν₀
  obtain ⟨C, hC, hBound⟩ := uniform r hr hK
  refine ⟨C, hC, fun O => ?_⟩
  obtain ⟨hMeas, hB, hMap⟩ := chart_measure O r hK
  refine ⟨hMeas, hB, hBound O, hMap, fun f => ?_, ?_⟩
  · exact pull_bound hC (fun z hz => (hBound O z hz).1) hB hMap (Lp.memLp f)
  · intro a ha
    obtain ⟨hm, hj, u, hu, hV, hJ⟩ := pull_jets hC hK (hBound O) hB hMap a ha
    exact ⟨hm, hj, W_limit hK a hm hj u hu hV hJ, u, hu, hV, hJ⟩

run_cmd recordBoundary "SAME_L2_PULLBACK_AND_DISTRIBUTIONAL_LIMIT"

end KnotHolonomy.ProofExecution20261113.OriginalUnitSphereCollarPullsBackTheSameWeakH1Jet
