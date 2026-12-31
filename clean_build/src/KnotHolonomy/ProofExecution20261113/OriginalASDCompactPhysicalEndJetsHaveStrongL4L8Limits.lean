import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactPhysicalEndJetsHaveStrongL4L8Limits

open scoped NNReal

private abbrev Body := EuclideanSpace ℝ (Fin 4)
private abbrev Val (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev dir (i : Fin 4) : Body := EuclideanSpace.single i (1 : ℝ)
private abbrev D {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (i : Fin 4) (v : Body → A) (x : Body) : A :=
  fderiv ℝ v x (dir i)
private abbrev DW {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (w : List (Fin 4)) (v : Body → A) := w.foldr D v
private abbrev ball (R : ℝ) := Metric.ball (0 : Body) R
private abbrev closedBall (R : ℝ) := Metric.closedBall (0 : Body) R
private abbrev flat (R : ℝ) := (volume : Measure Body).restrict (ball R)
private abbrev measured (R : ℝ) (ρ : Body → ℝ) :=
  (flat R).withDensity (fun x => ENNReal.ofReal (ρ x))

private theorem direction_smooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {v : Body → A} (hv : ContDiff ℝ ∞ v) (i : Fin 4) : ContDiff ℝ ∞ (D i v) := by
  exact (hv.fderiv_right (by simp)).clm_apply contDiff_const

private theorem smooth_ordered_jets {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {v : Body → A} (hv : ContDiff ℝ ∞ v) (w : List (Fin 4)) :
    ContDiff ℝ ∞ (DW w v) ∧ tsupport (DW w v) ⊆ tsupport v := by
  induction w with
  | nil => exact ⟨hv, Subset.rfl⟩
  | cons i w ih =>
    exact ⟨direction_smooth ih.1 i, (tsupport_fderiv_apply_subset ℝ (dir i)).trans ih.2⟩

private theorem direction_sub {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {v w : Body → A} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (i : Fin 4) :
    D i (v - w) = D i v - D i w := by
  funext x
  change fderiv ℝ (v-w) x (dir i) = fderiv ℝ v x (dir i) - fderiv ℝ w x (dir i)
  rw [fderiv_sub (hv.differentiable (by simp) x) (hw.differentiable (by simp) x), sub_apply]

private theorem opNorm_le_directions {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (L : Body →L[ℝ] A) :
    ‖L‖ ≤ ∑ i : Fin 4, ‖L (dir i)‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro x
  have hBasis : ∑ i : Fin 4, (WithLp.ofLp x i) • dir i = x := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x
  have hL : L x = ∑ i : Fin 4, (WithLp.ofLp x i) • L (dir i) := by
    calc
      L x = L (∑ i : Fin 4, (WithLp.ofLp x i) • dir i) := congrArg L hBasis.symm
      _ = _ := by simp only [map_sum, map_smul]
  calc
    ‖L x‖ ≤ ∑ i : Fin 4, ‖WithLp.ofLp x i‖ * ‖L (dir i)‖ := by
      rw [hL]
      simpa only [norm_smul] using norm_sum_le Finset.univ
        (fun i : Fin 4 => (WithLp.ofLp x i) • L (dir i))
    _ ≤ ∑ i : Fin 4, ‖x‖ * ‖L (dir i)‖ :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

private theorem fderivLp_le_directions {r : ℕ} {v : Body → Val r}
    (hv : ContDiff ℝ ∞ v) (p : ℝ≥0∞) (hp : 1 ≤ p) (μ : Measure Body) :
    eLpNorm (fderiv ℝ v) p μ ≤ ∑ i : Fin 4, eLpNorm (D i v) p μ := by
  let norms (i : Fin 4) (x : Body) := ‖D i v x‖
  have hBound : eLpNorm (fderiv ℝ v) p μ ≤ eLpNorm (fun x => ∑ i, norms i x) p μ :=
    eLpNorm_mono_real (hv.continuous_fderiv (by simp)).aestronglyMeasurable
      (fun x => opNorm_le_directions (fderiv ℝ v x))
  have hApp : (fun x => ∑ i, norms i x) = ∑ i, norms i := by
    funext x
    simp only [Finset.sum_apply]
  rw [hApp] at hBound
  refine hBound.trans ((eLpNorm_sum_le (f := norms) (s := Finset.univ) (μ := μ) hp).trans_eq ?_)
  apply Finset.sum_congr rfl
  intro i _
  exact eLpNorm_norm _ (direction_smooth hv i).continuous.aestronglyMeasurable

/-- Apply the Euclidean Haar GNS inequality and read every first derivative
in the fixed standard directions on the same ball. -/
private theorem flat_GNS {r : ℕ} (R : ℝ) {v : Body → Val r}
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ ball R)
    {p q : ℝ≥0} (hp : 1 ≤ p)
    (hEq : (q : ℝ)⁻¹ = p⁻¹ - (Module.finrank ℝ Body : ℝ)⁻¹) :
    eLpNorm v q (flat R) ≤
      SNormLESNormFDerivOfEqConst (Val r) (volume : Measure Body) p *
        ∑ i : Fin 4, eLpNorm (D i v) p (flat R) := by
  have hdim : Module.finrank ℝ Body = 4 := by simp [Body]
  have hG := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure Body)
    (hv.of_le (by simp) : ContDiff ℝ 1 v) hc hp (by rw [hdim]; decide) hEq
  have hD (i : Fin 4) : eLpNorm (D i v) p (volume : Measure Body) =
      eLpNorm (D i v) p (flat R) :=
    (eLpNorm_restrict_eq_of_support_subset (direction_smooth hv i).continuous.aestronglyMeasurable
      (fun x hx => hs ((tsupport_fderiv_apply_subset ℝ (dir i)) (subset_closure hx)))).symm
  calc
    _ ≤ eLpNorm v q (volume : Measure Body) := eLpNorm_mono_measure v Measure.restrict_le_self
    _ ≤ _ := hG.trans (by
      have hP : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
      simpa only [hD] using mul_le_mul_right (fderivLp_le_directions hv p hP volume) _)

private theorem ball_flat_finite (R : ℝ) : flat R Set.univ < ⊤ := by
  rw [flat, Measure.restrict_apply_univ]
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt
    (isCompact_closedBall (0 : Body) R).measure_lt_top

/-- The same positive physical density compares the two measures in both directions. -/
private theorem compact_density_comparison (R : ℝ) (hR : 0 < R) (ρ : Body → ℝ)
    (hρ : ContinuousOn ρ (closedBall R)) (hPos : ∀ x ∈ closedBall R, 0 < ρ x) :
    ∃ (a b : ℝ≥0∞), a ≠ ⊤ ∧ b ≠ ⊤ ∧
      flat R ≤ a • measured R ρ ∧ measured R ρ ≤ b • flat R := by
  have hc : IsCompact (closedBall R) := isCompact_closedBall _ _
  have hne : (closedBall R).Nonempty := ⟨0,Metric.mem_closedBall_self hR.le⟩
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hne hρ
  obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn hne hρ
  let l := ENNReal.ofReal (ρ x)
  let u := ENNReal.ofReal (ρ y)
  have hl0 : l ≠ 0 := (ENNReal.ofReal_pos.mpr (hPos x hx)).ne'
  have hlt : l ≠ ⊤ := ENNReal.ofReal_ne_top
  have hLow : l • flat R ≤ measured R ρ := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Body))
      (Metric.isOpen_ball.measurableSet : MeasurableSet (ball R))] with z hz
    exact ENNReal.ofReal_le_ofReal (hmin (Metric.ball_subset_closedBall hz))
  have hHigh : measured R ρ ≤ u • flat R := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Body))
      (Metric.isOpen_ball.measurableSet : MeasurableSet (ball R))] with z hz
    exact ENNReal.ofReal_le_ofReal (hmax (Metric.ball_subset_closedBall hz))
  refine ⟨l⁻¹,u,ENNReal.inv_ne_top.mpr hl0,ENNReal.ofReal_ne_top,?_,hHigh⟩
  refine Measure.le_iff.mpr fun s hs => ?_
  have hk := Measure.le_iff.mp hLow s hs
  simp only [Measure.smul_apply, smul_eq_mul] at hk ⊢
  calc
    flat R s = l⁻¹ * (l * flat R s) := by rw [← mul_assoc,ENNReal.inv_mul_cancel hl0 hlt,one_mul]
    _ ≤ _ := mul_le_mul_right hk _

private theorem scaled_measure_norm {A : Type*} [NormedAddCommGroup A]
    (v : Body → A) {μ ν : Measure Body} {c p : ℝ≥0∞}
    (hle : μ ≤ c • ν) (hp : p ≠ 0) (ht : p ≠ ⊤) :
    eLpNorm v p μ ≤ c ^ (1 / p).toReal * eLpNorm v p ν := by
  exact (eLpNorm_mono_measure v hle).trans_eq
    (by rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top hp ht, smul_eq_mul])

private theorem ofReal_succ_toReal_bound {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    x ≤ ENNReal.ofReal (x.toReal + 1) := by
  calc
    x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

private theorem smooth_compact_gains (r : ℕ) (R : ℝ) (hR : 0 < R) (ρ : Body → ℝ)
    (_ : Measurable ρ) (hρ : ContinuousOn ρ (closedBall R))
    (hPos : ∀ x ∈ closedBall R, 0 < ρ x) :
    ∃ C₄ C₈ : ℝ, 0 < C₄ ∧ 0 < C₈ ∧
      ∀ v : Body → Val r, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ ball R →
        MemLp v 4 (measured R ρ) ∧ MemLp v 8 (measured R ρ) ∧
        eLpNorm v 4 (measured R ρ) ≤ ENNReal.ofReal C₄ *
          ∑ i : Fin 4, eLpNorm (D i v) 2 (measured R ρ) ∧
        eLpNorm v 8 (measured R ρ) ≤ ENNReal.ofReal C₈ *
          ∑ i : Fin 4, ∑ j : Fin 4, eLpNorm (D j (D i v)) 2 (measured R ρ) := by
  obtain ⟨a,b,ha,hb,hLo,hHi⟩ := compact_density_comparison R hR ρ hρ hPos
  let ν := flat R
  let μ := measured R ρ
  have hμu : μ Set.univ ≤ b * ν Set.univ := by
    simpa only [Measure.smul_apply, smul_eq_mul] using Measure.le_iff.mp hHi Set.univ MeasurableSet.univ
  have : IsFiniteMeasure μ :=
    ⟨hμu.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hb) (ball_flat_finite R))⟩
  let p₈ : ℝ≥0 := 8/3
  let g₄ : ℝ≥0∞ := SNormLESNormFDerivOfEqConst (Val r) (volume : Measure Body) 2
  let g₈ : ℝ≥0∞ := SNormLESNormFDerivOfEqConst (Val r) (volume : Measure Body) p₈
  let γ : ℝ := 1 / (p₈ : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal
  let M := ν Set.univ ^ γ
  let up₄ := b ^ (1 / (4 : ℝ≥0∞)).toReal
  let up₈ := b ^ (1 / (8 : ℝ≥0∞)).toReal
  let down := a ^ (1 / (2 : ℝ≥0∞)).toReal
  let C₄ := up₄ * g₄ * down
  let C₈ := up₈ * (g₈ * (M * g₄)) * down
  have hγ : 0 ≤ γ := by norm_num [γ,p₈]
  have hM : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hγ (ball_flat_finite R).ne
  have hg₄ : g₄ ≠ ⊤ := ENNReal.coe_ne_top
  have hg₈ : g₈ ≠ ⊤ := ENNReal.coe_ne_top
  have hUp₄ : up₄ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hb
  have hUp₈ : up₈ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hb
  have hDown : down ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ha
  have hC₄ : C₄ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hUp₄ hg₄) hDown
  have hC₈ : C₈ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hUp₈ (ENNReal.mul_ne_top hg₈
      (ENNReal.mul_ne_top hM hg₄))) hDown
  have hdim : Module.finrank ℝ Body = 4 := by simp [Body]
  have flat₄ {v : Body → Val r} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
      (hs : tsupport v ⊆ ball R) :
      eLpNorm v 4 ν ≤ g₄ * ∑ j : Fin 4, eLpNorm (D j v) 2 ν :=
    flat_GNS R hv hc hs (p := 2) (q := 4) (by norm_num) (by norm_num [hdim])
  have flat₈ {v : Body → Val r} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
      (hs : tsupport v ⊆ ball R) :
      eLpNorm v 8 ν ≤ (g₈ * (M * g₄)) *
        ∑ i : Fin 4, ∑ j : Fin 4, eLpNorm (D j (D i v)) 2 ν := by
    have hp : 1 ≤ p₈ := by
      exact_mod_cast (show (1 : ℝ) ≤ (p₈ : ℝ) from by norm_num [p₈])
    have hP4 : p₈ ≤ 4 := by
      exact_mod_cast (show (p₈ : ℝ) ≤ (4 : ℝ) from by norm_num [p₈])
    have hp' : (p₈ : ℝ≥0∞) ≤ 4 := by exact_mod_cast hP4
    have hSob := flat_GNS R hv hc hs (p := p₈) (q := 8) hp (by norm_num [hdim,p₈])
    have hd (i : Fin 4) : eLpNorm (D i v) p₈ ν ≤
        (M * g₄) * ∑ j : Fin 4, eLpNorm (D j (D i v)) 2 ν := by
      have hDi := direction_smooth hv i
      have hSupp := (tsupport_fderiv_apply_subset ℝ (dir i) (f := v)).trans hs
      calc
        _ ≤ eLpNorm (D i v) 4 ν * M :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp' hDi.continuous.aestronglyMeasurable
        _ ≤ (g₄ * ∑ j : Fin 4, eLpNorm (D j (D i v)) 2 ν) * M :=
          mul_le_mul_left (flat₄ hDi (HasCompactSupport.fderiv_apply ℝ hc (dir i)) hSupp) _
        _ = _ := by ac_rfl
    refine hSob.trans ?_
    calc
      _ ≤ g₈ * ∑ i : Fin 4, (M * g₄) * ∑ j : Fin 4, eLpNorm (D j (D i v)) 2 ν :=
        mul_le_mul_right (Finset.sum_le_sum (fun i _ => hd i)) _
      _ = _ := by simp only [Finset.mul_sum, mul_assoc]
  have scaledL2 (v : Body → Val r) : eLpNorm v 2 ν ≤ down * eLpNorm v 2 μ :=
    scaled_measure_norm v hLo (by norm_num) (by simp)
  have scaledL4 (v : Body → Val r) : eLpNorm v 4 μ ≤ up₄ * eLpNorm v 4 ν :=
    scaled_measure_norm v hHi (by norm_num) (by simp)
  have scaledL8 (v : Body → Val r) : eLpNorm v 8 μ ≤ up₈ * eLpNorm v 8 ν :=
    scaled_measure_norm v hHi (by norm_num) (by simp)
  refine ⟨C₄.toReal+1,C₈.toReal+1,by positivity,by positivity,?_⟩
  intro v hv hc hs
  refine ⟨hv.continuous.memLp_of_hasCompactSupport hc,
    hv.continuous.memLp_of_hasCompactSupport hc,?_,?_⟩
  · calc
      _ ≤ up₄ * eLpNorm v 4 ν := scaledL4 v
      _ ≤ up₄ * (g₄ * ∑ i : Fin 4, eLpNorm (D i v) 2 ν) :=
        mul_le_mul_right (flat₄ hv hc hs) _
      _ ≤ up₄ * (g₄ * ∑ i : Fin 4, down * eLpNorm (D i v) 2 μ) :=
        mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum (fun i _ => scaledL2 _)) _) _
      _ = C₄ * ∑ i : Fin 4, eLpNorm (D i v) 2 μ := by
        simp only [C₄, Finset.mul_sum, mul_assoc]
      _ ≤ _ := mul_le_mul_left (ofReal_succ_toReal_bound hC₄) _
  · calc
      _ ≤ up₈ * eLpNorm v 8 ν := scaledL8 v
      _ ≤ up₈ * ((g₈ * (M * g₄)) *
          ∑ i : Fin 4, ∑ j : Fin 4, eLpNorm (D j (D i v)) 2 ν) :=
        mul_le_mul_right (flat₈ hv hc hs) _
      _ ≤ up₈ * ((g₈ * (M * g₄)) *
          ∑ i : Fin 4, ∑ j : Fin 4, down * eLpNorm (D j (D i v)) 2 μ) :=
        mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum
          (fun i _ => Finset.sum_le_sum (fun j _ => scaledL2 _))) _) _
      _ = C₈ * ∑ i : Fin 4, ∑ j : Fin 4, eLpNorm (D j (D i v)) 2 μ := by
        simp only [C₈, Finset.mul_sum, mul_assoc]
      _ ≤ _ := mul_le_mul_left (ofReal_succ_toReal_bound hC₈) _

private theorem norm_from_measured_bound {r : ℕ} {ι : Type*} [Fintype ι]
    {μ : Measure Body} {p : ℝ≥0∞} [Fact (1 ≤ p)] (C : ℝ) (hC : 0 ≤ C)
    (u : Lp (Val r) p μ) (f : Body → Val r) (hu : (fun x => u x) =ᵐ[μ] f)
    (v : ι → Lp (Val r) 2 μ) (d : ι → Body → Val r)
    (hv : ∀ i, (fun x => v i x) =ᵐ[μ] d i)
    (hBound : eLpNorm f p μ ≤ ENNReal.ofReal C * ∑ i, eLpNorm (d i) 2 μ) :
    ‖u‖ ≤ C * ∑ i, ‖v i‖ := by
  have hE (i : ι) : eLpNorm (d i) 2 μ = ENNReal.ofReal ‖v i‖ := by
    rw [ofReal_norm,Lp.enorm_def,eLpNorm_congr_ae (hv i)]
  have hU : ENNReal.ofReal ‖u‖ = eLpNorm f p μ := by
    rw [ofReal_norm,Lp.enorm_def,eLpNorm_congr_ae hu]
  rw [← hU] at hBound
  simp_rw [hE] at hBound
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), ← ENNReal.ofReal_mul hC] at hBound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Finset.sum_nonneg fun _ _ => norm_nonneg _))).1 hBound

/-- The higher-norm approximants are the literal supplied smooth functions.
The common L² limit therefore has the same value almost everywhere. -/
private theorem strong_limit_of_smooth_gain
    {r : ℕ} {ι : Type*} [Fintype ι] {μ : Measure Body} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R : ℝ} {K : Set Body} (hK : IsCompact K) (hKB : K ⊆ ball R)
    (C : ℝ) (hC : 0 < C)
    (Dlist : ι → (Body → Val r) → Body → Val r)
    (hDsub : ∀ i (f g : Body → Val r), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      Dlist i (f - g) = Dlist i f - Dlist i g)
    (gain : ∀ f : Body → Val r, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ ball R →
      MemLp f p μ ∧ eLpNorm f p μ ≤ ENNReal.ofReal C * ∑ i, eLpNorm (Dlist i f) 2 μ)
    (f : ℕ → Body → Val r) (hf : ∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ K)
    (f₂ : ℕ → Lp (Val r) 2 μ) (u₂ : Lp (Val r) 2 μ)
    (read₂ : ∀ n, (fun x => f₂ n x) =ᵐ[μ] f n) (t₂ : Tendsto f₂ atTop (𝓝 u₂))
    (next : ι → ℕ → Lp (Val r) 2 μ) (nextLimit : ι → Lp (Val r) 2 μ)
    (hNext : ∀ i n, (fun x => next i n x) =ᵐ[μ] Dlist i (f n))
    (tNext : ∀ i, Tendsto (next i) atTop (𝓝 (nextLimit i))) :
    ∃ (u : Lp (Val r) p μ) (app : ℕ → Lp (Val r) p μ),
      ((fun x => u x) =ᵐ[μ] fun x => u₂ x) ∧
      (∀ n, (fun x => app n x) =ᵐ[μ] f n) ∧
      Tendsto app atTop (𝓝 u) ∧
      ‖u‖ ≤ C * ∑ i, ‖nextLimit i‖ := by
  have hs (n : ℕ) : HasCompactSupport (f n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hf n).2
  have hg (n : ℕ) := gain (f n) (hf n).1 (hs n) ((hf n).2.trans hKB)
  let app (n : ℕ) := (hg n).1.toLp (f n)
  have hRead (n : ℕ) : (fun x => app n x) =ᵐ[μ] f n := (hg n).1.coeFn_toLp
  have hAppBound (n : ℕ) : ‖app n‖ ≤ C * ∑ i, ‖next i n‖ :=
    norm_from_measured_bound C hC.le (app n) (f n) (hRead n)
      (fun i => next i n) (fun i => Dlist i (f n)) (fun i => hNext i n) (hg n).2
  have hDiff (n m : ℕ) : ‖app n - app m‖ ≤ C * ∑ i, ‖next i n - next i m‖ := by
    have hSm := (hf n).1.sub (hf m).1
    have hSupp : tsupport (f n - f m) ⊆ K :=
      (tsupport_sub (f n) (f m)).trans (union_subset (hf n).2 (hf m).2)
    have hd := gain (f n - f m) hSm ((hs n).sub (hs m)) (hSupp.trans hKB)
    have hApp : ((fun x => (app n-app m) x) =ᵐ[μ] f n - f m) :=
      (Lp.coeFn_sub (app n) (app m)).trans ((hRead n).sub (hRead m))
    have hReadDiff (i : ι) :
        (fun x => (next i n - next i m) x) =ᵐ[μ] Dlist i (f n-f m) := by
      rw [hDsub i (f n) (f m) (hf n).1 (hf m).1]
      exact (Lp.coeFn_sub (next i n) (next i m)).trans ((hNext i n).sub (hNext i m))
    exact norm_from_measured_bound C hC.le _ _ hApp _ _ hReadDiff hd.2
  let err (n : ℕ) : ℝ := C * ∑ i, ‖next i n - nextLimit i‖
  have tErr : Tendsto err atTop (𝓝 0) := by
    have t : Tendsto (fun n => ∑ i, ‖next i n-nextLimit i‖) atTop
        (𝓝 (∑ i, ‖nextLimit i - nextLimit i‖)) :=
      tendsto_finsetSum _ (fun i _ => ((tNext i).sub tendsto_const_nhds).norm)
    simpa only [err,sub_self,norm_zero,Finset.sum_const_zero,mul_zero] using t.const_mul C
  have hEx : ∃ u : Lp (Val r) p μ, Tendsto app atTop (𝓝 u) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 tErr).2 (ε/2) (by positivity))
    refine ⟨N,fun n hn m hm => ?_⟩
    have hTerm (i : ι) : ‖next i n-next i m‖ ≤
        ‖next i n-nextLimit i‖ + ‖next i m-nextLimit i‖ := by
      rw [show next i n-next i m = (next i n-nextLimit i)-(next i m-nextLimit i) by abel]
      exact norm_sub_le _ _
    have hSum : C * ∑ i, ‖next i n-next i m‖ ≤ err n + err m := by
      calc
        _ ≤ C * ∑ i, (‖next i n-nextLimit i‖ + ‖next i m-nextLimit i‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hTerm i)) hC.le
        _ = _ := by rw [Finset.sum_add_distrib,mul_add]
    rw [dist_eq_norm]
    exact (hDiff n m).trans_lt (hSum.trans_lt (by linarith [hN n hn,hN m hm]))
  obtain ⟨u,hu⟩ := hEx
  refine ⟨u,app,?_,hRead,hu,?_⟩
  · apply tendstoInMeasure_ae_unique (u := atTop) (f := fun n x => app n x)
    · exact tendstoInMeasure_of_tendsto_Lp hu
    · exact (tendstoInMeasure_of_tendsto_Lp t₂).congr_left
        (fun n => ((hRead n).trans (read₂ n).symm).symm)
  · have hSum : Tendsto (fun n => ∑ i, ‖next i n‖) atTop
          (𝓝 (∑ i, ‖nextLimit i‖)) :=
      tendsto_finsetSum _ (fun i _ => (tNext i).norm)
    exact le_of_tendsto_of_tendsto hu.norm (hSum.const_mul C) (Eventually.of_forall hAppBound)

theorem the_same_compact_physical_end_jets_have_strong_fourth_and_eighth_norm_limits :
∀ (r : ℕ) (radius : ℝ), 0 < radius →
  let E := EuclideanSpace ℝ (Fin 4);
  let A := EuclideanSpace ℝ (Fin r);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (i : Fin 4) (v : E → A) x => fderiv ℝ v x (dir i);
  let δword := fun (word : List (Fin 4)) (v : E → A) => word.foldr δ v;
  let B := Metric.ball (0 : E) radius;
  let closedB := Metric.closedBall (0 : E) radius;
  ∀ (ρ : E → ℝ), Measurable ρ → ContinuousOn ρ closedB → (∀ x ∈ closedB, 0 < ρ x) →
  let phys := ((volume : Measure E).restrict B).withDensity (fun x => ENNReal.ofReal (ρ x));
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩;
  letI : Fact (1 ≤ (8 : ℝ≥0∞)) := ⟨by norm_num⟩;
  ∃ (C₄ C₈ : ℝ), 0 < C₄ ∧ 0 < C₈ ∧
    (∀ (v : E → A), ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ B →
      MemLp v 4 phys ∧ MemLp v 8 phys ∧
      eLpNorm v 4 phys ≤ ENNReal.ofReal C₄ * ∑ i : Fin 4, eLpNorm (δ i v) 2 phys ∧
      eLpNorm v 8 phys ≤ ENNReal.ofReal C₈ * ∑ i : Fin 4, ∑ j : Fin 4, eLpNorm (δ j (δ i v)) 2 phys) ∧
    ∀ (m : ℕ) (K : Set E), IsCompact K → K ⊆ B →
    ∀ (v : ℕ → E → A) (jets : List (Fin 4) → Lp A 2 phys) (approx : List (Fin 4) → ℕ → Lp A 2 phys),
      (∀ n, ContDiff ℝ ∞ (v n) ∧ tsupport (v n) ⊆ K) →
      (∀ word, word.length ≤ m →
        (∀ n, (fun x => approx word n x) =ᵐ[phys] δword word (v n)) ∧
        Tendsto (approx word) atTop (nhds (jets word))) →
      (∀ word, word.length + 1 ≤ m →
        ∃ (u : Lp A 4 phys) (app : ℕ → Lp A 4 phys),
          ((fun x => u x) =ᵐ[phys] fun x => jets word x) ∧
          (∀ n, (fun x => app n x) =ᵐ[phys] δword word (v n)) ∧
          Tendsto app atTop (nhds u) ∧
          ‖u‖ ≤ C₄ * ∑ i : Fin 4, ‖jets (i :: word)‖) ∧
      ∀ word, word.length + 2 ≤ m →
        ∃ (u : Lp A 8 phys) (app : ℕ → Lp A 8 phys),
          ((fun x => u x) =ᵐ[phys] fun x => jets word x) ∧
          (∀ n, (fun x => app n x) =ᵐ[phys] δword word (v n)) ∧
          Tendsto app atTop (nhds u) ∧
          ‖u‖ ≤ C₈ * ∑ i : Fin 4, ∑ j : Fin 4, ‖jets (j :: i :: word)‖ := by
  classical
  intro r radius hR E A d δ δword B closedB ρ hρm hρ hPos phys
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact (1 ≤ (8 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨C₄,C₈,hC₄,hC₈,hGain⟩ := smooth_compact_gains r radius hR ρ hρm hρ hPos
  refine ⟨C₄,C₈,hC₄,hC₈,hGain,?_⟩
  intro m K hK hKB v jets approx hV hSlots
  have hReg (word : List (Fin 4)) (n : ℕ) :
      ContDiff ℝ ∞ (δword word (v n)) ∧ tsupport (δword word (v n)) ⊆ K := by
    obtain ⟨h1,h2⟩ := smooth_ordered_jets (hV n).1 word
    exact ⟨h1,h2.trans (hV n).2⟩
  constructor
  · intro word hWord
    have hw : word.length ≤ m := (Nat.le_succ _).trans hWord
    have hNext (i : Fin 4) : (i::word).length ≤ m := hWord
    have gain₄ (f : Body → Val r) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
        (hs : tsupport f ⊆ ball radius) :
        MemLp f 4 phys ∧
          eLpNorm f 4 phys ≤ ENNReal.ofReal C₄ * ∑ i : Fin 4, eLpNorm (D i f) 2 phys :=
      ⟨(hGain f hf hc hs).1,(hGain f hf hc hs).2.2.1⟩
    exact strong_limit_of_smooth_gain hK hKB C₄ hC₄ (fun i => D i)
      (fun i _ _ hf hg => direction_sub hf hg i)
      gain₄ (fun n => δword word (v n)) (hReg word)
      (approx word) (jets word) (hSlots word hw).1 (hSlots word hw).2
      (fun i => approx (i::word)) (fun i => jets (i::word))
      (fun i n => (hSlots (i::word) (hNext i)).1 n)
      (fun i => (hSlots (i::word) (hNext i)).2)
  · intro word hWord
    have hw : word.length ≤ m := (Nat.le_add_right _ _).trans hWord
    have hNext (i j : Fin 4) : (j::i::word).length ≤ m := hWord
    let second (ij : Fin 4 × Fin 4) (f : Body → Val r) := D ij.2 (D ij.1 f)
    have hSub (ij : Fin 4 × Fin 4) (f g : Body → Val r)
        (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
        second ij (f-g) = second ij f - second ij g := by
      change D ij.2 (D ij.1 (f-g)) = D ij.2 (D ij.1 f) - D ij.2 (D ij.1 g)
      rw [direction_sub hf hg ij.1,
        direction_sub (direction_smooth hf ij.1) (direction_smooth hg ij.1) ij.2]
    have gain₈ (f : Body → Val r) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
        (hs : tsupport f ⊆ ball radius) :
        MemLp f 8 phys ∧
          eLpNorm f 8 phys ≤ ENNReal.ofReal C₈ * ∑ ij : Fin 4 × Fin 4, eLpNorm (second ij f) 2 phys := by
      rw [Fintype.sum_prod_type]
      exact ⟨(hGain f hf hc hs).2.1,(hGain f hf hc hs).2.2.2⟩
    obtain ⟨u,app,hu,happ,ht,hNorm⟩ := strong_limit_of_smooth_gain hK hKB C₈ hC₈
      second hSub gain₈ (fun n => δword word (v n)) (hReg word)
      (approx word) (jets word) (hSlots word hw).1 (hSlots word hw).2
      (fun ij => approx (ij.2::ij.1::word)) (fun ij => jets (ij.2::ij.1::word))
      (fun ij n => (hSlots (ij.2::ij.1::word) (hNext ij.1 ij.2)).1 n)
      (fun ij => (hSlots (ij.2::ij.1::word) (hNext ij.1 ij.2)).2)
    exact ⟨u,app,hu,happ,ht,by simpa only [Fintype.sum_prod_type] using hNorm⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactPhysicalEndJetsHaveStrongL4L8Limits
