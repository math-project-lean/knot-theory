import KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombNeumannInverseWithItsActualSmallBracket

noncomputable section
open Filter Set MeasureTheory KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 250000
namespace KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombInverseAlongItsActualCoefficientFamily

private abbrev E4 := S4StereographicMetric.E4
private abbrev B : Set E4 := Metric.ball (0 : E4) 1
private abbrev S := ↥(Metric.sphere (0 : E4) 1)
private abbrev μ : Measure E4 := (volume : Measure E4).restrict B
private abbrev σ : Measure S := (volume : Measure E4).toSphere
private abbrev b := S4StereographicMetric.basis
private abbrev C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel

private lemma finite_volume : IsFiniteMeasure μ := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt
    (isCompact_closedBall (0 : E4) 1).measure_lt_top

private lemma flux_linear_continuous
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Fact (1 ≤ (4 : ℝ≥0∞))]
    {Bfun : D → D → D}
    (hB_cont : Continuous (fun q : D × D => Bfun q.1 q.2))
    (hB_add_left : ∀ x₁ x₂ y : D, Bfun (x₁ + x₂) y = Bfun x₁ y + Bfun x₂ y)
    (hB_smul_left : ∀ (r : ℝ) (x y : D), Bfun (r • x) y = r • Bfun x y)
    {Mbr : ℝ} (hMbr_nn : 0 ≤ Mbr) (hB_bound : ∀ x y : D, ‖Bfun x y‖ ≤ Mbr * ‖x‖ * ‖y‖)
    (u : E4 → D) (hu : ContDiff ℝ ∞ u) :
    ∃ flux : (Fin 4 → Lp D 4 μ) →L[ℝ] D,
      ∀ c : Fin 4 → Lp D 4 μ,
        flux c = ∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (fderiv ℝ u x (b i))) ∂μ := by
  have : IsFiniteMeasure μ := finite_volume
  let du : Fin 4 → E4 → D := fun i x => fderiv ℝ u x (b i)
  have hdu_cont : ∀ i : Fin 4, Continuous (du i) := fun i =>
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdu_bound : ∀ i : Fin 4, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Metric.closedBall (0 : E4) 1, ‖du i x‖ ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn
      (hdu_cont i).continuousOn
    exact ⟨max 0 M, le_max_left _ _, fun x hx => (hM x hx).trans (le_max_right _ _)⟩
  let Mu : Fin 4 → ℝ := fun i => (hdu_bound i).choose
  have hMu_nn : ∀ i : Fin 4, 0 ≤ Mu i := fun i => (hdu_bound i).choose_spec.1
  have hMu : ∀ i : Fin 4, ∀ x ∈ Metric.closedBall (0 : E4) 1, ‖du i x‖ ≤ Mu i :=
    fun i => (hdu_bound i).choose_spec.2
  have h1_le_4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  let volPow : ℝ≥0∞ := μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal)
  have hExp_nn : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal := by norm_num
  have hVol_ne_top : volPow ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hExp_nn (measure_ne_top μ Set.univ)
  have hTerm : ∀ (c : Fin 4 → Lp D 4 μ) (i : Fin 4),
      Integrable (fun x : E4 => Bfun (c i x) (du i x)) μ ∧
      ‖∫ x : E4, Bfun (c i x) (du i x) ∂μ‖ ≤ (Mbr * Mu i * volPow.toReal) * ‖c i‖ := by
    intro c i
    have hMeas : AEStronglyMeasurable (fun x : E4 => Bfun (c i x) (du i x)) μ :=
      hB_cont.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (c i)).prodMk (hdu_cont i).aestronglyMeasurable)
    have hPt : ∀ᵐ x : E4 ∂μ,
        ‖Bfun (c i x) (du i x)‖ₑ ≤ ENNReal.ofReal (Mbr * Mu i) * ‖c i x‖ₑ := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have h1 : ‖Bfun (c i x) (du i x)‖ ≤ (Mbr * Mu i) * ‖c i x‖ := by
        calc
          ‖Bfun (c i x) (du i x)‖ ≤ Mbr * ‖c i x‖ * ‖du i x‖ := hB_bound _ _
          _ ≤ Mbr * ‖c i x‖ * Mu i :=
              mul_le_mul_of_nonneg_left (hMu i x (Metric.ball_subset_closedBall hx))
                (mul_nonneg hMbr_nn (norm_nonneg _))
          _ = (Mbr * Mu i) * ‖c i x‖ := by ring
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg hMbr_nn (hMu_nn i))]
      exact ENNReal.ofReal_le_ofReal h1
    have hLint : ∫⁻ x : E4, ‖Bfun (c i x) (du i x)‖ₑ ∂μ ≤
        ENNReal.ofReal (Mbr * Mu i) * (eLpNorm (c i) 4 μ * volPow) := by
      calc
        ∫⁻ x : E4, ‖Bfun (c i x) (du i x)‖ₑ ∂μ
            ≤ ∫⁻ x : E4, ENNReal.ofReal (Mbr * Mu i) * ‖c i x‖ₑ ∂μ := lintegral_mono_ae hPt
        _ = ENNReal.ofReal (Mbr * Mu i) * ∫⁻ x : E4, ‖c i x‖ₑ ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (Mbr * Mu i) * eLpNorm (c i) 1 μ := by
            rw [eLpNorm_one_eq_lintegral_enorm]
            exact Lp.aestronglyMeasurable (c i)
        _ ≤ ENNReal.ofReal (Mbr * Mu i) * (eLpNorm (c i) 4 μ * volPow) :=
            mul_le_mul_of_nonneg_left
              (eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1_le_4 (Lp.aestronglyMeasurable (c i)))
              bot_le
    have hRHS_ne_top : ENNReal.ofReal (Mbr * Mu i) * (eLpNorm (c i) 4 μ * volPow) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (Lp.memLp (c i)).eLpNorm_lt_top.ne hVol_ne_top)
    have hInt : Integrable (fun x : E4 => Bfun (c i x) (du i x)) μ :=
      ⟨hMeas, hLint.trans_lt hRHS_ne_top.lt_top⟩
    have hEn : ‖∫ x : E4, Bfun (c i x) (du i x) ∂μ‖ₑ ≤
        ENNReal.ofReal (Mbr * Mu i) * (eLpNorm (c i) 4 μ * volPow) :=
      (enorm_integral_le_lintegral_enorm _).trans hLint
    have hToReal := ENNReal.toReal_mono hRHS_ne_top hEn
    rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg hMbr_nn (hMu_nn i)), ← Lp.norm_def] at hToReal
    exact ⟨hInt, hToReal.trans_eq (by ring)⟩
  let fluxLin : (Fin 4 → Lp D 4 μ) →ₗ[ℝ] D :=
    { toFun := fun c => ∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (du i x)) ∂μ
      map_add' := fun c₁ c₂ => by
        have hInt1 : Integrable (fun x : E4 => ∑ i : Fin 4, Bfun (c₁ i x) (du i x)) μ :=
          integrable_finsetSum Finset.univ fun i _ => (hTerm c₁ i).1
        have hInt2 : Integrable (fun x : E4 => ∑ i : Fin 4, Bfun (c₂ i x) (du i x)) μ :=
          integrable_finsetSum Finset.univ fun i _ => (hTerm c₂ i).1
        have hStep : ∀ i : Fin 4, (fun x : E4 => (c₁ + c₂) i x) =ᵐ[μ]
            fun x : E4 => c₁ i x + c₂ i x := fun i => Lp.coeFn_add (c₁ i) (c₂ i)
        rw [← integral_add hInt1 hInt2]
        refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.mpr hStep] with x hx
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hx i, hB_add_left]
      map_smul' := fun r c => by
        change (∫ x : E4, (∑ i : Fin 4, Bfun ((r • c) i x) (du i x)) ∂μ) =
          r • ∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (du i x)) ∂μ
        have hStep : ∀ i : Fin 4, (fun x : E4 => (r • c) i x) =ᵐ[μ]
            fun x : E4 => r • c i x := fun i => Lp.coeFn_smul r (c i)
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.mpr hStep] with x hx
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hx i, hB_smul_left] }
  let Kflux : ℝ := ∑ i : Fin 4, Mbr * Mu i * volPow.toReal
  have hBound : ∀ c : Fin 4 → Lp D 4 μ, ‖fluxLin c‖ ≤ Kflux * ‖c‖ := by
    intro c
    change ‖∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (du i x)) ∂μ‖ ≤ Kflux * ‖c‖
    rw [integral_finsetSum Finset.univ fun i _ => (hTerm c i).1]
    calc
      ‖∑ i : Fin 4, ∫ x : E4, Bfun (c i x) (du i x) ∂μ‖
          ≤ ∑ i : Fin 4, ‖∫ x : E4, Bfun (c i x) (du i x) ∂μ‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 4, (Mbr * Mu i * volPow.toReal) * ‖c i‖ :=
          Finset.sum_le_sum fun i _ => (hTerm c i).2
      _ ≤ ∑ i : Fin 4, (Mbr * Mu i * volPow.toReal) * ‖c‖ :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (norm_le_pi_norm c i)
              (mul_nonneg (mul_nonneg hMbr_nn (hMu_nn i)) ENNReal.toReal_nonneg)
      _ = Kflux * ‖c‖ := (Finset.sum_mul _ _ _).symm
  exact ⟨fluxLin.mkContinuous Kflux hBound, fun _ => rfl⟩

private lemma build_gate_submodule
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Fact (1 ≤ (4 : ℝ≥0∞))]
    {Bfun : D → D → D}
    (hB_cont : Continuous (fun q : D × D => Bfun q.1 q.2))
    (hB_add_left : ∀ x₁ x₂ y : D, Bfun (x₁ + x₂) y = Bfun x₁ y + Bfun x₂ y)
    (hB_smul_left : ∀ (r : ℝ) (x y : D), Bfun (r • x) y = r • Bfun x y)
    {Mbr : ℝ} (hMbr_nn : 0 ≤ Mbr) (hB_bound : ∀ x y : D, ‖Bfun x y‖ ≤ Mbr * ‖x‖ * ‖y‖) :
    let Coeff := Fin 4 → Lp D 4 μ
    let NoFlux := fun (c : Coeff) =>
      ∀ u : E4 → D, ContDiff ℝ ∞ u → HasCompactSupport u →
        (∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (fderiv ℝ u x (b i))) ∂μ) = 0
    ∃ Gate : Submodule ℝ Coeff,
      (Gate : Set Coeff) = {c | NoFlux c} ∧ IsClosed (Gate : Set Coeff) := by
  intro Coeff NoFlux
  let TestU := {u : E4 → D // ContDiff ℝ ∞ u ∧ HasCompactSupport u}
  let fluxOf : TestU → Coeff →L[ℝ] D := fun u =>
    (flux_linear_continuous hB_cont hB_add_left hB_smul_left hMbr_nn hB_bound u.1 u.2.1).choose
  have hFluxVal : ∀ (u : TestU) (c : Coeff),
      fluxOf u c = ∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (fderiv ℝ u.1 x (b i))) ∂μ :=
    fun u => (flux_linear_continuous hB_cont hB_add_left hB_smul_left hMbr_nn hB_bound
      u.1 u.2.1).choose_spec
  let Gate : Submodule ℝ Coeff := ⨅ u : TestU, LinearMap.ker (fluxOf u).toLinearMap
  have hGateSet : (Gate : Set Coeff) = {c | NoFlux c} := by
    ext c
    simp only [Gate, SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, mem_ofPred_eq, NoFlux]
    constructor
    · intro h u hcd hcs
      simpa only [hFluxVal ⟨u, hcd, hcs⟩ c] using h ⟨u, hcd, hcs⟩
    · intro h u
      rw [hFluxVal u c]
      exact h u.1 u.2.1 u.2.2
  have hGateClosed : IsClosed (Gate : Set Coeff) := by
    have hInter : (Gate : Set Coeff) = ⋂ u : TestU, (fluxOf u) ⁻¹' {0} := by
      ext c
      simp only [Gate, SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    rw [hInter]
    exact isClosed_iInter fun u => isClosed_singleton.preimage (fluxOf u).continuous
  exact ⟨Gate, hGateSet, hGateClosed⟩

private lemma submodule_resolvent_stability_and_derivatives
    {ECoeff EW EData : Type*}
    [NormedAddCommGroup ECoeff] [NormedSpace ℝ ECoeff]
    [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [NormedAddCommGroup EData] [NormedSpace ℝ EData]
    (Gate : Submodule ℝ ECoeff)
    (Wa : Submodule ℝ EW)
    (Ya : Submodule ℝ EData)
    (csum : Gate → ℝ)
    (hcsum_nn : ∀ h : Gate, 0 ≤ csum h)
    (hcsum_le : ∀ h : Gate, csum h ≤ 4 * ‖h‖)
    {Cbr K : ℝ} (hCbr_pos : 0 < Cbr) (hK_nn : 0 ≤ K)
    (Small : Set Gate) (hSmall_open : IsOpen Small)
    (J : Ya →L[ℝ] Wa)
    (P : Gate → Wa →L[ℝ] Ya)
    (hP_add : ∀ c d : Gate, P (c + d) = P c + P d)
    (hP_smul : ∀ (r : ℝ) (c : Gate), P (r • c) = r • P c)
    (hP_norm : ∀ (c : Gate) (x : Wa), ‖P c x‖ ≤ Cbr * csum c * ‖x‖)
    (N : Gate → Wa →L[ℝ] Wa)
    (Sol : Gate → Ya →L[ℝ] Wa)
    (hNL : ∀ c ∈ Small, ∀ x : Wa, N c (x + J (P c x)) = x)
    (hSolEq : ∀ c ∈ Small, Sol c = (N c).comp J)
    (hSolNorm : ∀ c ∈ Small, ∀ y : Ya, ‖Sol c y‖ ≤ K * ‖y‖)
    (hFix : ∀ c ∈ Small, ∀ y : Ya, Sol c y = J (y - P c (Sol c y))) :
    (∀ a ∈ Small, ∀ c ∈ Small,
      Sol a - Sol c = (Sol a).comp ((P c - P a).comp (Sol c)) ∧
      ∀ y : Ya,
        ‖Sol a y - Sol c y‖ ≤ K ^ 2 * Cbr * csum (c - a) * ‖y‖ ∧
        ‖Sol c y - Sol a y + Sol a (P (c - a) (Sol a y))‖ ≤
          K ^ 3 * Cbr ^ 2 * (csum (c - a)) ^ 2 * ‖y‖) ∧
    (∀ a ∈ Small, ∀ y : Ya, ∃ dSol : Gate →L[ℝ] Wa,
      (∀ h : Gate, dSol h = -(Sol a (P h (Sol a y)))) ∧
      HasFDerivAt (fun c => Sol c y) dSol a) ∧
    ∀ (c : ℝ → Gate) (y : ℝ → Ya) (t : ℝ) (hc : Gate) (hy : Ya),
      c t ∈ Small → HasDerivAt c hc t → HasDerivAt y hy t →
      HasDerivAt (fun s => Sol (c s) (y s))
        (Sol (c t) (hy - P hc (Sol (c t) (y t)))) t := by
  have hP_sub : ∀ c₁ c₂ : Gate, P (c₁ - c₂) = P c₁ - P c₂ := by
    intro c₁ c₂
    have hneg : P (-c₂) = -P c₂ := by
      rw [← neg_one_smul ℝ c₂, hP_smul (-1) c₂]
      exact neg_one_smul ℝ (P c₂)
    rw [sub_eq_add_neg, hP_add, hneg, ← sub_eq_add_neg]
  have hRes : ∀ a ∈ Small, ∀ c ∈ Small,
      Sol a - Sol c = (Sol a).comp ((P c - P a).comp (Sol c)) := by
    intro a ha c hc
    ext y : 1
    let u : Wa := Sol c y
    change Sol a y - u = Sol a ((P c - P a) u)
    have hu : u = J (y - P c u) := hFix c hc y
    have hStep : u + J (P a u) = J (y - (P c - P a) u) := by
      calc
        u + J (P a u) = J (y - P c u) + J (P a u) := congrArg (· + J (P a u)) hu
        _ = J (y - P c u + P a u) := (map_add J _ _).symm
        _ = J (y - (P c - P a) u) := by
            congr 1
            change y - P c u + P a u = y - (P c u - P a u)
            abel
    have hApply := congrArg (N a) hStep
    rw [hNL a ha u] at hApply
    have hRHS : N a (J (y - (P c - P a) u)) = Sol a y - Sol a ((P c - P a) u) := by
      have hComp : N a (J (y - (P c - P a) u)) = Sol a (y - (P c - P a) u) := by
        rw [hSolEq a ha]; rfl
      rw [hComp]
      exact map_sub (Sol a) y ((P c - P a) u)
    rw [hRHS] at hApply
    calc
      Sol a y - u = Sol a y - (Sol a y - Sol a ((P c - P a) u)) := congrArg (Sol a y - ·) hApply
      _ = Sol a ((P c - P a) u) := sub_sub_cancel _ _
  have hLip : ∀ a ∈ Small, ∀ c ∈ Small, ∀ y : Ya,
      ‖Sol a y - Sol c y‖ ≤ K ^ 2 * Cbr * csum (c - a) * ‖y‖ := by
    intro a ha c hc y
    have hDiff : Sol a y - Sol c y = Sol a (P (c - a) (Sol c y)) := by
      have h1 := congrArg (fun T : Ya →L[ℝ] Wa => T y) (hRes a ha c hc)
      change Sol a y - Sol c y = Sol a ((P c - P a) (Sol c y)) at h1
      rwa [← hP_sub c a] at h1
    calc
      ‖Sol a y - Sol c y‖
          = ‖Sol a (P (c - a) (Sol c y))‖ := by rw [hDiff]
      _ ≤ K * ‖P (c - a) (Sol c y)‖ := hSolNorm a ha _
      _ ≤ K * (Cbr * csum (c - a) * ‖Sol c y‖) :=
          mul_le_mul_of_nonneg_left (hP_norm (c - a) _) hK_nn
      _ ≤ K * (Cbr * csum (c - a) * (K * ‖y‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hSolNorm c hc y)
              (mul_nonneg hCbr_pos.le (hcsum_nn _))) hK_nn
      _ = K ^ 2 * Cbr * csum (c - a) * ‖y‖ := by ring
  have hQuad : ∀ a ∈ Small, ∀ c ∈ Small, ∀ y : Ya,
      ‖Sol c y - Sol a y + Sol a (P (c - a) (Sol a y))‖ ≤
        K ^ 3 * Cbr ^ 2 * (csum (c - a)) ^ 2 * ‖y‖ := by
    intro a ha c hc y
    have hDiff : Sol a y - Sol c y = Sol a (P (c - a) (Sol c y)) := by
      have h1 := congrArg (fun T : Ya →L[ℝ] Wa => T y) (hRes a ha c hc)
      change Sol a y - Sol c y = Sol a ((P c - P a) (Sol c y)) at h1
      rwa [← hP_sub c a] at h1
    have hQuadEq : Sol c y - Sol a y + Sol a (P (c - a) (Sol a y)) =
        Sol a (P (c - a) (Sol a y - Sol c y)) := by
      have hNeg : Sol c y - Sol a y = -(Sol a (P (c - a) (Sol c y))) := by
        rw [← neg_sub, hDiff]
      rw [hNeg, neg_add_eq_sub, ← map_sub (Sol a), ← map_sub (P (c - a))]
    calc
      ‖Sol c y - Sol a y + Sol a (P (c - a) (Sol a y))‖
          = ‖Sol a (P (c - a) (Sol a y - Sol c y))‖ := by rw [hQuadEq]
      _ ≤ K * ‖P (c - a) (Sol a y - Sol c y)‖ := hSolNorm a ha _
      _ ≤ K * (Cbr * csum (c - a) * ‖Sol a y - Sol c y‖) :=
          mul_le_mul_of_nonneg_left (hP_norm (c - a) _) hK_nn
      _ ≤ K * (Cbr * csum (c - a) * (K ^ 2 * Cbr * csum (c - a) * ‖y‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hLip a ha c hc y)
              (mul_nonneg hCbr_pos.le (hcsum_nn _))) hK_nn
      _ = K ^ 3 * Cbr ^ 2 * (csum (c - a)) ^ 2 * ‖y‖ := by ring
  have hFDeriv : ∀ a ∈ Small, ∀ y : Ya, ∃ dSol : Gate →L[ℝ] Wa,
      (∀ h : Gate, dSol h = -(Sol a (P h (Sol a y)))) ∧
      HasFDerivAt (fun c => Sol c y) dSol a := by
    intro a ha y
    let dSolLin : Gate →ₗ[ℝ] Wa :=
      { toFun := fun h => -(Sol a (P h (Sol a y)))
        map_add' := fun h₁ h₂ => by
          rw [hP_add]
          change -(Sol a (P h₁ (Sol a y) + P h₂ (Sol a y))) = _
          rw [map_add, neg_add]
        map_smul' := fun r h => by
          change -(Sol a (P (r • h) (Sol a y))) = r • -(Sol a (P h (Sol a y)))
          rw [hP_smul]
          change -(Sol a (r • P h (Sol a y))) = _
          rw [map_smul, smul_neg] }
    have hBound : ∀ h : Gate, ‖dSolLin h‖ ≤ (4 * K * Cbr * ‖Sol a y‖) * ‖h‖ := by
      intro h
      change ‖-(Sol a (P h (Sol a y)))‖ ≤ (4 * K * Cbr * ‖Sol a y‖) * ‖h‖
      rw [norm_neg]
      calc
        ‖Sol a (P h (Sol a y))‖ ≤ K * ‖P h (Sol a y)‖ := hSolNorm a ha _
        _ ≤ K * (Cbr * csum h * ‖Sol a y‖) :=
            mul_le_mul_of_nonneg_left (hP_norm h _) hK_nn
        _ ≤ K * (Cbr * (4 * ‖h‖) * ‖Sol a y‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hcsum_le h) hCbr_pos.le) (norm_nonneg _)) hK_nn
        _ = (4 * K * Cbr * ‖Sol a y‖) * ‖h‖ := by ring
    let dSol : Gate →L[ℝ] Wa :=
      ⟨dSolLin, AddMonoidHomClass.continuous_of_bound dSolLin (4 * K * Cbr * ‖Sol a y‖) hBound⟩
    refine ⟨dSol, fun _ => rfl, ?_⟩
    rw [hasFDerivAt_iff_tendsto]
    let M₂ : ℝ := 16 * K ^ 3 * Cbr ^ 2 * ‖y‖
    have hM₂_nn : 0 ≤ M₂ := by positivity
    have hLim : Tendsto (fun c : Gate => M₂ * ‖c - a‖) (𝓝 a) (𝓝 0) := by
      have h0 : Tendsto (fun c : Gate => ‖c - a‖) (𝓝 a) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
      simpa only [mul_zero] using (tendsto_const_nhds (x := M₂)).mul h0
    refine squeeze_zero' (Eventually.of_forall fun c => mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (norm_nonneg _)) ?_ hLim
    filter_upwards [hSmall_open.mem_nhds ha] with c hc
    have hRem : ‖Sol c y - Sol a y - dSol (c - a)‖ ≤ M₂ * ‖c - a‖ ^ 2 := by
      have hEq : Sol c y - Sol a y - dSol (c - a) =
          Sol c y - Sol a y + Sol a (P (c - a) (Sol a y)) := by
        change Sol c y - Sol a y - -(Sol a (P (c - a) (Sol a y))) = _
        rw [sub_neg_eq_add]
      rw [hEq]
      have hSq : (csum (c - a)) ^ 2 ≤ (4 * ‖c - a‖) ^ 2 := by
        have hle := hcsum_le (c - a)
        have hnn := hcsum_nn (c - a)
        nlinarith
      calc
        ‖Sol c y - Sol a y + Sol a (P (c - a) (Sol a y))‖
            ≤ K ^ 3 * Cbr ^ 2 * (csum (c - a)) ^ 2 * ‖y‖ := hQuad a ha c hc y
        _ ≤ K ^ 3 * Cbr ^ 2 * (4 * ‖c - a‖) ^ 2 * ‖y‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)
            exact mul_le_mul_of_nonneg_left hSq (by positivity)
        _ = M₂ * ‖c - a‖ ^ 2 := by dsimp only [M₂]; ring
    by_cases h0 : ‖c - a‖ = 0
    · rw [h0, inv_zero, zero_mul, mul_zero]
    · calc
        ‖c - a‖⁻¹ * ‖Sol c y - Sol a y - dSol (c - a)‖
            ≤ ‖c - a‖⁻¹ * (M₂ * ‖c - a‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hRem (inv_nonneg.mpr (norm_nonneg _))
        _ = M₂ * ‖c - a‖ := by field_simp [h0]
  refine ⟨fun a ha c hc => ⟨hRes a ha c hc, fun y => ⟨hLip a ha c hc y, hQuad a ha c hc y⟩⟩,
    hFDeriv, ?_⟩
  intro c y t hc hy hct hc_deriv hy_deriv
  let a : Gate := c t
  let y₀ : Ya := y t
  obtain ⟨dSol, hdSol_val, hdSol⟩ := hFDeriv a hct y₀
  have h1 : HasDerivAt (fun s => Sol a (y s)) (Sol a hy) t :=
    (Sol a).hasFDerivAt.comp_hasDerivAt t hy_deriv
  have h2 : HasDerivAt (fun s => Sol (c s) y₀) (dSol hc) t :=
    hdSol.comp_hasDerivAt t hc_deriv
  let g : ℝ → Wa := fun s => Sol (c s) (y s - y₀) - Sol a (y s - y₀)
  have hg_zero : HasDerivAt g 0 t := by
    rw [hasDerivAt_iff_tendsto]
    have hgt : g t = 0 := by simp [g, a, y₀]
    have hC_lim : Tendsto (fun s => ‖c s - a‖) (𝓝 t) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hc_deriv.continuousAt
    have hY_rem : Tendsto (fun s => ‖s - t‖⁻¹ * ‖y s - y₀ - (s - t) • hy‖) (𝓝 t) (𝓝 0) :=
      hasDerivAt_iff_tendsto.mp hy_deriv
    let M₁ : ℝ := 4 * K ^ 2 * Cbr
    have hM₁_nn : 0 ≤ M₁ := by positivity
    have hUpperLim : Tendsto
        (fun s => M₁ * ‖c s - a‖ * (‖s - t‖⁻¹ * ‖y s - y₀ - (s - t) • hy‖ + ‖hy‖))
        (𝓝 t) (𝓝 0) := by
      have hLeft : Tendsto (fun s => M₁ * ‖c s - a‖) (𝓝 t) (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := M₁)).mul hC_lim
      have hRight : Tendsto (fun s => ‖s - t‖⁻¹ * ‖y s - y₀ - (s - t) • hy‖ + ‖hy‖)
          (𝓝 t) (𝓝 (0 + ‖hy‖)) := hY_rem.add tendsto_const_nhds
      simpa only [zero_mul] using hLeft.mul hRight
    refine squeeze_zero' (Eventually.of_forall fun s =>
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_ hUpperLim
    filter_upwards [hc_deriv.continuousAt.preimage_mem_nhds (hSmall_open.mem_nhds hct)] with s hs
    rw [hgt, sub_zero, smul_zero, sub_zero]
    have hg_bound : ‖g s‖ ≤ M₁ * ‖c s - a‖ * ‖y s - y₀‖ := by
      have hL := hLip a hct (c s) hs (y s - y₀)
      rw [norm_sub_rev] at hL
      calc
        ‖g s‖ ≤ K ^ 2 * Cbr * csum (c s - a) * ‖y s - y₀‖ := hL
        _ ≤ K ^ 2 * Cbr * (4 * ‖c s - a‖) * ‖y s - y₀‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hcsum_le (c s - a)) (by positivity))
              (norm_nonneg _)
        _ = M₁ * ‖c s - a‖ * ‖y s - y₀‖ := by dsimp only [M₁]; ring
    have hy_tri : ‖s - t‖⁻¹ * ‖y s - y₀‖ ≤
        ‖s - t‖⁻¹ * ‖y s - y₀ - (s - t) • hy‖ + ‖hy‖ := by
      have h1 : ‖y s - y₀‖ ≤ ‖y s - y₀ - (s - t) • hy‖ + ‖s - t‖ * ‖hy‖ := by
        calc
          ‖y s - y₀‖ = ‖(y s - y₀ - (s - t) • hy) + (s - t) • hy‖ := by rw [sub_add_cancel]
          _ ≤ ‖y s - y₀ - (s - t) • hy‖ + ‖(s - t) • hy‖ := norm_add_le _ _
          _ = ‖y s - y₀ - (s - t) • hy‖ + ‖s - t‖ * ‖hy‖ := by rw [norm_smul]
      by_cases hst : ‖s - t‖ = 0
      · rw [hst, inv_zero, zero_mul, zero_mul, zero_add]
        exact norm_nonneg hy
      · calc
          ‖s - t‖⁻¹ * ‖y s - y₀‖
              ≤ ‖s - t‖⁻¹ * (‖y s - y₀ - (s - t) • hy‖ + ‖s - t‖ * ‖hy‖) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (norm_nonneg _))
          _ = ‖s - t‖⁻¹ * ‖y s - y₀ - (s - t) • hy‖ + ‖hy‖ := by field_simp [hst]
    calc
      ‖s - t‖⁻¹ * ‖g s‖
          ≤ ‖s - t‖⁻¹ * (M₁ * ‖c s - a‖ * ‖y s - y₀‖) :=
            mul_le_mul_of_nonneg_left hg_bound (inv_nonneg.mpr (norm_nonneg _))
      _ = M₁ * ‖c s - a‖ * (‖s - t‖⁻¹ * ‖y s - y₀‖) := by ring
      _ ≤ M₁ * ‖c s - a‖ * (‖s - t‖⁻¹ * ‖y s - y₀ - (s - t) • hy‖ + ‖hy‖) :=
          mul_le_mul_of_nonneg_left hy_tri (mul_nonneg hM₁_nn (norm_nonneg _))
  have hComb : HasDerivAt (fun s => g s + Sol a (y s) + (Sol (c s) y₀ - Sol a y₀))
      (0 + Sol a hy + (dSol hc - 0)) t :=
    (hg_zero.add h1).add (h2.sub (hasDerivAt_const t (Sol a y₀)))
  have hFunEq : (fun s => g s + Sol a (y s) + (Sol (c s) y₀ - Sol a y₀)) =
      (fun s => Sol (c s) (y s)) := by
    funext s
    dsimp only [g]
    rw [map_sub (Sol (c s)), map_sub (Sol a)]
    abel
  have hDerivEq : (0 : Wa) + Sol a hy + (dSol hc - 0) = Sol a (hy - P hc (Sol a y₀)) := by
    rw [zero_add, sub_zero, hdSol_val hc, ← sub_eq_add_neg, ← map_sub (Sol a)]
  rw [hFunEq, hDerivEq] at hComb
  exact hComb

private lemma family_from_opaque_submodules
    {D EW EData T VTest : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [NormedAddCommGroup EData] [NormedSpace ℝ EData]
    [AddCommMonoid T] [Module ℝ T]
    (ep : ℝ≥0∞) [Fact (1 ≤ ep)]
    (Wa : Submodule ℝ EW)
    (Ya : Submodule ℝ EData)
    (fstYa : Ya →ₗ[ℝ] Lp D ep μ)
    (sndYa : Ya →ₗ[ℝ] T)
    (hYa_ext : ∀ y₁ y₂ : Ya, fstYa y₁ = fstYa y₂ → sndYa y₁ = sndYa y₂ → y₁ = y₂)
    (gradWa : Wa → Fin 4 → Lp D ep μ)
    (lapWa : Wa → Lp D ep μ)
    (traceYa : Ya → S → D)
    (normWa : Wa → ℝ) (hNormWa : ∀ x : Wa, normWa x = ‖x‖)
    (normYa : Ya → ℝ) (hNormYa : ∀ y : Ya, normYa y = ‖y‖)
    (pair : D → D → ℝ)
    (valTest : VTest → E4 → D) (gradTest : VTest → Fin 4 → E4 → D) (traceTest : VTest → S → D)
    (J : Ya →L[ℝ] Wa)
    {K : ℝ} (hK_nn : 0 ≤ K)
    (Bfun : D → D → D)
    (hB_cont : Continuous (fun q : D × D => Bfun q.1 q.2))
    (hB_add_left : ∀ x₁ x₂ y : D, Bfun (x₁ + x₂) y = Bfun x₁ y + Bfun x₂ y)
    (hB_smul_left : ∀ (r : ℝ) (x y : D), Bfun (r • x) y = r • Bfun x y)
    {Mbr : ℝ} (hMbr_nn : 0 ≤ Mbr) (hB_bound : ∀ x y : D, ‖Bfun x y‖ ≤ Mbr * ‖x‖ * ‖y‖)
    (hPointwise :
      let R := fun (c : Fin 4 → Lp D 4 μ) (a : Wa) (x : E4) =>
        ∑ i : Fin 4, Bfun (c i x) (gradWa a i x)
      let NoFlux := fun (c : Fin 4 → Lp D 4 μ) =>
        ∀ u : E4 → D, ContDiff ℝ ∞ u → HasCompactSupport u →
          (∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (fderiv ℝ u x (b i))) ∂μ) = 0
      ∃ Cbr > (0 : ℝ), ∃ ε > (0 : ℝ),
        ∀ c : Fin 4 → Lp D 4 μ, NoFlux c →
          ∃ Pa : Wa →L[ℝ] Ya,
            (∀ a : Wa, MemLp (R c a) ep μ ∧ Integrable (R c a) μ ∧
              (∫ x : E4, R c a x ∂μ) = 0 ∧
              (fun x : E4 => fstYa (Pa a) x) =ᵐ[μ] R c a ∧
              sndYa (Pa a) = 0) ∧
            (∀ x : Wa, normYa (Pa x) ≤ Cbr * (∑ i : Fin 4, ‖c i‖) * normWa x) ∧
            ((∑ i : Fin 4, ‖c i‖) < ε →
              ∃ (N : Wa →L[ℝ] Wa) (Ja : Ya →L[ℝ] Wa),
                (∀ x : Wa, N (x + J (Pa x)) = x ∧ N x + J (Pa (N x)) = x) ∧
                (∀ x : Wa, normWa (N x) ≤ 2 * normWa x) ∧
                Ja = N.comp J ∧
                (∀ y : Ya, normWa (Ja y) ≤ K * normYa y) ∧
                ∀ y : Ya,
                  let a := Ja y
                  a = J (y - Pa a) ∧
                  lapWa a + fstYa (Pa a) = fstYa y ∧
                  (∀ a' : Wa, a' = J (y - Pa a') → a' = a) ∧
                  ∀ v : VTest,
                    (∑ i : Fin 4, ∫ x : E4, pair (gradWa a i x) (gradTest v i x) ∂μ) =
                      -(∫ θ : S, pair (traceYa y θ) (traceTest v θ) ∂σ) -
                      (∫ x : E4, pair (fstYa y x - R c a x) (valTest v x) ∂μ))) :
    let R := fun (c : Fin 4 → Lp D 4 μ) (a : Wa) (x : E4) =>
      ∑ i : Fin 4, Bfun (c i x) (gradWa a i x)
    let NoFlux := fun (c : Fin 4 → Lp D 4 μ) =>
      ∀ u : E4 → D, ContDiff ℝ ∞ u → HasCompactSupport u →
        (∫ x : E4, (∑ i : Fin 4, Bfun (c i x) (fderiv ℝ u x (b i))) ∂μ) = 0
    letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
    letI : NormedAddCommGroup Ya := inferInstance
    letI : NormedAddCommGroup Wa := inferInstance
    let Coeff := Fin 4 → Lp D 4 μ
    letI : NormedAddCommGroup Coeff := inferInstance
    letI : NormedSpace ℝ Coeff := inferInstance
    let coeffSum := fun c : Coeff => ∑ i : Fin 4, ‖c i‖
    ∃ Gate : Submodule ℝ Coeff,
      letI : NormedAddCommGroup Gate := inferInstance
      letI : NormedSpace ℝ Gate := inferInstance
      (Gate : Set Coeff) = {c | NoFlux c} ∧ IsClosed (Gate : Set Coeff) ∧
      ∃ Cbr > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ P : Gate → Wa →L[ℝ] Ya,
        (∀ c d : Gate, P (c + d) = P c + P d) ∧
        (∀ (r : ℝ) (c : Gate), P (r • c) = r • P c) ∧
        (∀ (c : Gate) (a : Wa), MemLp (R c.val a) ep μ ∧ Integrable (R c.val a) μ ∧
          (∫ x : E4, R c.val a x ∂μ) = 0 ∧
          (fun x : E4 => fstYa (P c a) x) =ᵐ[μ] R c.val a ∧
          sndYa (P c a) = 0) ∧
        (∀ (c : Gate) (x : Wa), normYa (P c x) ≤ Cbr * coeffSum c.val * normWa x) ∧
        let Small : Set Gate := {c | coeffSum c.val < ε}
        IsOpen Small ∧
        ∃ (N : Gate → Wa →L[ℝ] Wa) (Sol : Gate → Ya →L[ℝ] Wa),
          (∀ c ∈ Small,
            (∀ x : Wa, N c (x + J (P c x)) = x ∧ N c x + J (P c (N c x)) = x) ∧
            (∀ x : Wa, normWa (N c x) ≤ 2 * normWa x) ∧ Sol c = (N c).comp J ∧
            (∀ y : Ya, normWa (Sol c y) ≤ K * normYa y) ∧
            ∀ y : Ya,
              let a := Sol c y
              a = J (y - P c a) ∧
              lapWa a + fstYa (P c a) = fstYa y ∧
              (∀ a' : Wa, a' = J (y - P c a') → a' = a) ∧
              ∀ v : VTest,
                (∑ i : Fin 4, ∫ x : E4, pair (gradWa a i x) (gradTest v i x) ∂μ) =
                  -(∫ θ : S, pair (traceYa y θ) (traceTest v θ) ∂σ) -
                  (∫ x : E4, pair (fstYa y x - R c.val a x) (valTest v x) ∂μ)) ∧
          (∀ a ∈ Small, ∀ c ∈ Small,
            Sol a - Sol c = (Sol a).comp ((P c - P a).comp (Sol c)) ∧
            ∀ y : Ya,
            normWa (Sol a y - Sol c y) ≤ K ^ 2 * Cbr * coeffSum (c.val - a.val) * normYa y ∧
            normWa (Sol c y - Sol a y + Sol a (P (c - a) (Sol a y))) ≤
              K ^ 3 * Cbr ^ 2 * (coeffSum (c.val - a.val)) ^ 2 * normYa y) ∧
          (∀ a ∈ Small, ∀ y : Ya, ∃ dSol : Gate →L[ℝ] Wa,
            (∀ h : Gate, dSol h = -(Sol a (P h (Sol a y)))) ∧
            HasFDerivAt (fun c => Sol c y) dSol a) ∧
          ∀ (c : ℝ → Gate) (y : ℝ → Ya) (t : ℝ) (hc : Gate) (hy : Ya),
            c t ∈ Small → HasDerivAt c hc t → HasDerivAt y hy t →
            HasDerivAt (fun s => Sol (c s) (y s))
              (Sol (c t) (hy - P hc (Sol (c t) (y t)))) t := by
  intro R NoFlux Coeff coeffSum
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨Gate, hGateSet, hGateClosed⟩ :=
    build_gate_submodule (D := D) hB_cont hB_add_left hB_smul_left hMbr_nn hB_bound
  have hGateNoFlux : ∀ c : Gate, NoFlux c.val := by
    intro c
    have hc : c.val ∈ (Gate : Set Coeff) := c.property
    rwa [hGateSet] at hc
  obtain ⟨Cbr, hCbr_pos, ε, hε_pos, hAGY⟩ := hPointwise
  let P : Gate → Wa →L[ℝ] Ya := fun c => (hAGY c.val (hGateNoFlux c)).choose
  have hP_props : ∀ (c : Gate) (a : Wa),
      MemLp (R c.val a) ep μ ∧ Integrable (R c.val a) μ ∧
      (∫ x : E4, R c.val a x ∂μ) = 0 ∧
      (fun x : E4 => fstYa (P c a) x) =ᵐ[μ] R c.val a ∧
      sndYa (P c a) = 0 := fun c => (hAGY c.val (hGateNoFlux c)).choose_spec.1
  have hP_norm : ∀ (c : Gate) (x : Wa), normYa (P c x) ≤ Cbr * coeffSum c.val * normWa x :=
    fun c => (hAGY c.val (hGateNoFlux c)).choose_spec.2.1
  have hP_small : ∀ (c : Gate), coeffSum c.val < ε →
      ∃ (Nc : Wa →L[ℝ] Wa) (Jc : Ya →L[ℝ] Wa),
        (∀ x : Wa, Nc (x + J (P c x)) = x ∧ Nc x + J (P c (Nc x)) = x) ∧
        (∀ x : Wa, normWa (Nc x) ≤ 2 * normWa x) ∧
        Jc = Nc.comp J ∧
        (∀ y : Ya, normWa (Jc y) ≤ K * normYa y) ∧
        ∀ y : Ya,
          let a := Jc y
          a = J (y - P c a) ∧
          lapWa a + fstYa (P c a) = fstYa y ∧
          (∀ a' : Wa, a' = J (y - P c a') → a' = a) ∧
          ∀ v : VTest,
            (∑ i : Fin 4, ∫ x : E4, pair (gradWa a i x) (gradTest v i x) ∂μ) =
              -(∫ θ : S, pair (traceYa y θ) (traceTest v θ) ∂σ) -
              (∫ x : E4, pair (fstYa y x - R c.val a x) (valTest v x) ∂μ) :=
    fun c => (hAGY c.val (hGateNoFlux c)).choose_spec.2.2
  have hP_add : ∀ c d : Gate, P (c + d) = P c + P d := by
    intro c d
    ext a : 1
    apply hYa_ext
    · rw [show fstYa ((P c + P d) a) = fstYa (P c a) + fstYa (P d a) from
        map_add fstYa (P c a) (P d a)]
      apply Lp.ext
      have hStep : ∀ i : Fin 4, (fun x : E4 => (c + d).val i x) =ᵐ[μ]
          fun x : E4 => c.val i x + d.val i x := fun i => Lp.coeFn_add (c.val i) (d.val i)
      filter_upwards [(hP_props (c + d) a).2.2.2.1, (hP_props c a).2.2.2.1,
        (hP_props d a).2.2.2.1, Lp.coeFn_add (fstYa (P c a)) (fstYa (P d a)),
        ae_all_iff.mpr hStep] with x hcd hc hd hadd hcomp
      simp only [Pi.add_apply] at hadd
      rw [hcd, hadd, hc, hd]
      dsimp only [R]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hcomp i, hB_add_left]
    · rw [show sndYa ((P c + P d) a) = sndYa (P c a) + sndYa (P d a) from
        map_add sndYa (P c a) (P d a),
        (hP_props (c + d) a).2.2.2.2, (hP_props c a).2.2.2.2, (hP_props d a).2.2.2.2, add_zero]
  have hP_smul : ∀ (r : ℝ) (c : Gate), P (r • c) = r • P c := by
    intro r c
    ext a : 1
    apply hYa_ext
    · rw [show fstYa ((r • P c) a) = r • fstYa (P c a) from map_smul fstYa r (P c a)]
      apply Lp.ext
      have hStep : ∀ i : Fin 4, (fun x : E4 => (r • c).val i x) =ᵐ[μ]
          fun x : E4 => r • c.val i x := fun i => Lp.coeFn_smul r (c.val i)
      filter_upwards [(hP_props (r • c) a).2.2.2.1, (hP_props c a).2.2.2.1,
        Lp.coeFn_smul r (fstYa (P c a)), ae_all_iff.mpr hStep] with x hrc hc hsm hcomp
      simp only [Pi.smul_apply] at hsm
      rw [hrc, hsm, hc]
      dsimp only [R]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hcomp i, hB_smul_left]
    · rw [show sndYa ((r • P c) a) = r • sndYa (P c a) from map_smul sndYa r (P c a),
        (hP_props (r • c) a).2.2.2.2, (hP_props c a).2.2.2.2, smul_zero]
  refine ⟨Gate, hGateSet, hGateClosed, Cbr, hCbr_pos, ε, hε_pos, P,
    hP_add, hP_smul, hP_props, hP_norm, ?_⟩
  intro Small
  have hSmall_open : IsOpen Small := by
    have hCont : Continuous (fun c : Gate => coeffSum c.val) :=
      continuous_finsetSum Finset.univ fun i _ =>
        continuous_norm.comp ((continuous_apply i).comp continuous_subtype_val)
    exact isOpen_Iio.preimage hCont
  classical
  let N : Gate → Wa →L[ℝ] Wa := fun c =>
    if hc : c ∈ Small then (hP_small c hc).choose else 0
  let Sol : Gate → Ya →L[ℝ] Wa := fun c =>
    if hc : c ∈ Small then (hP_small c hc).choose_spec.choose else 0
  have hSmallProps : ∀ c ∈ Small,
      (∀ x : Wa, N c (x + J (P c x)) = x ∧ N c x + J (P c (N c x)) = x) ∧
      (∀ x : Wa, normWa (N c x) ≤ 2 * normWa x) ∧ Sol c = (N c).comp J ∧
      (∀ y : Ya, normWa (Sol c y) ≤ K * normYa y) ∧
      ∀ y : Ya,
        let a := Sol c y
        a = J (y - P c a) ∧
        lapWa a + fstYa (P c a) = fstYa y ∧
        (∀ a' : Wa, a' = J (y - P c a') → a' = a) ∧
        ∀ v : VTest,
          (∑ i : Fin 4, ∫ x : E4, pair (gradWa a i x) (gradTest v i x) ∂μ) =
            -(∫ θ : S, pair (traceYa y θ) (traceTest v θ) ∂σ) -
            (∫ x : E4, pair (fstYa y x - R c.val a x) (valTest v x) ∂μ) := by
    intro c hc
    have hNc : N c = (hP_small c hc).choose := dite_eq_left hc
    have hSolc : Sol c = (hP_small c hc).choose_spec.choose := dite_eq_left hc
    rw [hNc, hSolc]
    exact (hP_small c hc).choose_spec.choose_spec
  refine ⟨hSmall_open, N, Sol, hSmallProps, ?_⟩
  have hDiffParts :=
    submodule_resolvent_stability_and_derivatives Gate Wa Ya
      (fun c : Gate => coeffSum c.val)
      (fun h => Finset.sum_nonneg fun i _ => norm_nonneg _)
      (fun h =>
        (Finset.sum_le_sum fun i _ => norm_le_pi_norm h.val i).trans_eq (by
          change (∑ _i : Fin 4, ‖h‖) = 4 * ‖h‖
          simp))
      hCbr_pos hK_nn Small hSmall_open J P hP_add hP_smul
      (fun c x => by rw [← hNormYa, ← hNormWa]; exact hP_norm c x)
      N Sol
      (fun c hc x => ((hSmallProps c hc).1 x).1)
      (fun c hc => (hSmallProps c hc).2.2.1)
      (fun c hc y => by rw [← hNormWa, ← hNormYa]; exact (hSmallProps c hc).2.2.2.1 y)
      (fun c hc y => ((hSmallProps c hc).2.2.2.2 y).1)
  refine ⟨?_, hDiffParts.2.1, hDiffParts.2.2⟩
  intro a ha c hc
  refine ⟨(hDiffParts.1 a ha c hc).1, fun y => ?_⟩
  have hPair := (hDiffParts.1 a ha c hc).2 y
  simp only [← hNormWa, ← hNormYa] at hPair
  exact hPair

set_option backward.isDefEq.respectTransparency false in
private lemma originalModelCommutatorBilinear_left_props :
    let bracket := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear
    Continuous (fun q : C₀ × C₀ => bracket q.1 q.2) ∧
    (∀ x₁ x₂ y : C₀, bracket (x₁ + x₂) y = bracket x₁ y + bracket x₂ y) ∧
    (∀ (r : ℝ) (x y : C₀), bracket (r • x) y = r • bracket x y) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : C₀, ‖bracket x y‖ ≤ M * ‖x‖ * ‖y‖ := by
  intro bracket
  obtain ⟨M, hM_pos, hM⟩ := bracket.isBoundedBilinearMap.bound
  exact ⟨bracket.isBoundedBilinearMap.continuous,
    fun x₁ x₂ y => by simp [map_add],
    fun r x y => by simp [map_smul],
    M, hM_pos.le, hM⟩

private def inheritedTerm (name : Lean.Name) (offset : Nat) (args : Array Lean.Name) :
    Lean.Elab.Tactic.TacticM Lean.Expr := do
  let ctx ← Lean.getLCtx
  let some decl := ctx.findFromUserName? name |
    throwError s!"Unknown inherited fact {name}"
  let mut value := Lean.Expr.fvar decl.fvarId
  for _ in [:offset] do
    value := Lean.Expr.proj ``And 1 value
  for arg in args do
    let some x := ctx.findFromUserName? arg |
      throwError s!"Unknown inherited argument {arg}"
    value := Lean.mkApp value (.fvar x.fvarId)
  return value

private def forwardConjuncts (name : Lean.Name) (offset count : Nat) :
    Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let mut target ← goal.getType
    let mut inherited ← inheritedTerm name offset #[]
    let mut fields : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
    for _ in [:count] do
      let targetHead ← Lean.Meta.whnf target
      let args := targetHead.getAppArgs
      unless targetHead.getAppFn.isConstOf ``And && args.size == 2 do
        throwError s!"Expected a conjunction while extending {name}"
      fields := fields.push (args[0]!, args[1]!, Lean.Expr.proj ``And 0 inherited)
      target := args[1]!
      inherited := Lean.Expr.proj ``And 1 inherited
    let rest ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar target
    let mut value := rest
    for (leftType, rightType, left) in fields.reverse do
      value := Lean.mkAppN (Lean.mkConst ``And.intro) #[leftType, rightType, left, value]
    goal.assign value
    Lean.Elab.Tactic.replaceMainGoal [rest.mvarId!]

private def forwardWitness (name : Lean.Name) (offset : Nat) (args : Array Lean.Name)
    (witness evidence : Lean.Name) : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let inherited ← inheritedTerm name offset args
    let src ← Lean.Meta.whnf (← Lean.Meta.inferType inherited)
    let dst ← Lean.Meta.whnf (← goal.getType)
    let sa := src.getAppArgs
    let da := dst.getAppArgs
    let .const n levels := dst.getAppFn |
      throwError s!"Expected an existential goal while extending {name}"
    unless n == ``Exists && src.getAppFn.isConstOf ``Exists && sa.size == 2 && da.size == 2 do
      throwError s!"Expected matched existential heads while extending {name}"
    Lean.Meta.withLocalDecl witness .default da[0]! fun x =>
      Lean.Meta.withLocalDecl evidence .default (Lean.mkApp sa[1]! x).headBeta fun h =>
      do
          let rest ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp da[1]! x).headBeta
          let fn ← Lean.Meta.mkLambdaFVars #[x, h] rest
          let value := Lean.mkAppN (Lean.mkConst ``Exists.imp levels)
            #[da[0]!, sa[1]!, da[1]!, fn, inherited]
          goal.assign value
          Lean.Elab.Tactic.replaceMainGoal [rest.mvarId!]

run_cmd IO.println "AGY40_HELPERS_ELABORATED"

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- Assemble the actual Coulomb Neumann inverse as a differentiable coefficient family. -/
theorem the_same_actual_coulomb_neumann_inverse_is_stable_along_its_coefficients :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let F := Lp ℝ 2 μ;
  let M := Lp ℝ 2 σ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let G := WithLp 2 (F × M);
  let V := (μ Set.univ).toReal;
  let b := S4StereographicMetric.basis;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let Weak : Set A := {a | ∀ φ : E4 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, (a i.succ : F) x * φ x ∂μ) =
      -(∫ x : E4, (a 0 : F) x * d φ i x ∂μ)};
  let C := Metric.closedBall (0 : E4) 1;
  let dc := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  let lapC := fun (u : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderivWithin ℝ (dc u i) C x (b i);
  let normalC := fun (u : E4 → ℝ) (θ : S) =>
    fderivWithin ℝ u C (θ : E4) (θ : E4);
  let normal := fun (u : E4 → ℝ) (θ : S) => fderiv ℝ u (θ : E4) (θ : E4);
  let lap := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, fderiv ℝ (d u i) x (b i);
  0 < V ∧
  ∃ (H : Submodule ℝ A) (avg : H →L[ℝ] ℝ) (constant : ℝ →L[ℝ] H) (trace : H →L[ℝ] M),
    (H : Set A) = Weak ∧ (H : Set A) = closure Smooth ∧ IsClosed (H : Set A) ∧
    (∀ u v : H, (u.val 0 : F) = v.val 0 → u = v) ∧
    (∀ u : H, avg u = (∫ x : E4, (u.val 0 : F) x ∂μ) / V) ∧
    (∀ (t : ℝ), avg (constant t) = t ∧
      (((constant t).val 0 : F) : E4 → ℝ) =ᵐ[μ] (fun _ => t) ∧
      ((trace (constant t) : M) : S → ℝ) =ᵐ[σ] (fun _ => t) ∧
      (∀ i : Fin 4, (constant t).val i.succ = 0)) ∧
    (∀ u : H, ‖trace u‖ ^ 2 ≤ 32 * ‖u‖ ^ 2) ∧
    (∀ u : H, avg u = 0 → ‖u‖ ^ 2 ≤ 65 * ∑ i : Fin 4, ‖u.val i.succ‖ ^ 2) ∧
    (∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] f →
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i) →
      ((trace v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : E4))) ∧
    let test := fun (d : G) (u v : H) =>
      (∑ i : Fin 4, ∫ x : E4, (u.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ * (trace v : M) θ ∂σ) -
          (∫ x : E4, ((WithLp.ofLp d).1 : F) x * (v.val 0 : F) x ∂μ);
    ∃ P : Submodule ℝ G,
      (P : Set G) = {d | (∫ x : E4, ((WithLp.ofLp d).1 : F) x ∂μ) =
                        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ ∂σ)} ∧
      IsClosed (P : Set G) ∧
      ∃ inverse : P →L[ℝ] LinearMap.ker avg.toLinearMap,
        (∀ d : P,
          let u : H := (inverse d).val;
          avg u = 0 ∧
          ‖u‖ ≤ (65 * (1 + Real.sqrt 32)) * ‖d‖ ∧
          (∀ v : H, test d.val u v) ∧
          (∀ u' : H, avg u' = 0 → (∀ v : H, test d.val u' v) → u' = u)) ∧
        (∀ (u : E4 → ℝ) (a : H), ContDiff ℝ ∞ u → avg a = 0 →
          ((a.val 0 : F) : E4 → ℝ) =ᵐ[μ] u →
          (∀ i : Fin 4, ((a.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d u i) →
          ∃ d₀ : P,
            (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] lap u ∧
            (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ] normal u ∧
            (inverse d₀).val = a) ∧
        ∀ (p : ℝ) (hp₂ : 2 < p),
          let ep := ENNReal.ofReal p;
          letI : Fact (1 ≤ ep) := ⟨by
            have h : (1 : ℝ) ≤ p := by linarith
            simpa [ep] using ENNReal.ofReal_le_ofReal h⟩;
          let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4));
          let surf := fun h : E4 → ℝ =>
            (∫⁻ x : S, ENNReal.ofReal (|h (x : E4)| ^ p) ∂σ) +
            ∫⁻ q : S × S, ENNReal.ofReal (|h (q.2 : E4) - h (q.1 : E4)| ^ p /
              (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
          let N := fun f : E4 → ℝ => (eLpNorm f ep μ).toReal;
          let W₂ := fun f : E4 → ℝ => N f + (∑ i : Fin 4, N (dc f i)) +
            ∑ i : Fin 4, ∑ j : Fin 4, N (dc (dc f i) j);
          ∃ Aₚ > (0 : ℝ),
            (∀ (d₀ : P) (fSmooth hSmooth : E4 → ℝ),
              ContDiff ℝ ∞ fSmooth → ContDiff ℝ ∞ hSmooth →
              surf hSmooth < ⊤ →
              (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] fSmooth →
              (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ]
                (fun θ : S => hSmooth (θ : E4)) →
              let u : H := (inverse d₀).val;
              ∃ (uSmooth : E4 → ℝ) (approximants : ℕ → E4 → ℝ),
                ContDiffOn ℝ ∞ uSmooth C ∧
                ((u.val 0 : F) : E4 → ℝ) =ᵐ[μ] uSmooth ∧
                (∀ i : Fin 4, ((u.val i.succ : F) : E4 → ℝ) =ᵐ[μ] dc uSmooth i) ∧
                EqOn (lapC uSmooth) fSmooth C ∧
                (∀ θ : S, normalC uSmooth θ = hSmooth (θ : E4)) ∧
                ((trace u : M) : S → ℝ) =ᵐ[σ] (fun θ : S => uSmooth (θ : E4)) ∧
                (∫ x : E4, uSmooth x ∂μ) = 0 ∧
                (∀ n, ContDiff ℝ ∞ (approximants n) ∧ HasCompactSupport (approximants n)) ∧
                TendstoUniformlyOn approximants uSmooth atTop C ∧
                (∀ i : Fin 4, TendstoUniformlyOn (fun n => d (approximants n) i) (dc uSmooth i) atTop C) ∧
                TendstoUniformlyOn (fun n => lap (approximants n)) (lapC uSmooth) atTop C ∧
                MemLp uSmooth ep μ ∧ (∀ i : Fin 4, MemLp (dc uSmooth i) ep μ) ∧
                (∀ i j : Fin 4, MemLp (dc (dc uSmooth i) j) ep μ) ∧
                W₂ uSmooth ≤ Aₚ * (N fSmooth + (surf hSmooth).toReal ^ (1 / p))) ∧
            let BN := fun h : S → ℝ =>
              (∫⁻ x : S, ENNReal.ofReal (|h x| ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (|h q.2 - h q.1| ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            let Jp := Lp ℝ ep μ;
            (∀ (data : P) (h : S → ℝ),
              let f : E4 → ℝ := (WithLp.ofLp data.val).1;
              MemLp f ep μ → Measurable h → BN h < ⊤ →
              (((WithLp.ofLp data.val).2 : M) : S → ℝ) =ᵐ[σ] h →
              let u : H := (inverse data).val;
              ∃ (U₀ : Jp) (U₁ : Fin 4 → Jp) (U₂ : Fin 4 → Fin 4 → Jp),
                (fun x : E4 => U₀ x) =ᵐ[μ] ((u.val 0 : F) : E4 → ℝ) ∧
                (∀ i : Fin 4, (fun x : E4 => U₁ i x) =ᵐ[μ] ((u.val i.succ : F) : E4 → ℝ)) ∧
                (∀ i j : Fin 4, ∀ ψ : E4 → ℝ,
                  ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, U₂ i j x * ψ x ∂μ) = -(∫ x : E4, U₁ i x * d ψ j x ∂μ)) ∧
                (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                N (fun x : E4 => U₀ x) + (∑ i : Fin 4, N (fun x : E4 => U₁ i x)) +
                  (∑ i : Fin 4, ∑ j : Fin 4, N (fun x : E4 => U₂ i j x)) ≤
                    Aₚ * (N f + (BN h).toReal ^ (1 / p))) ∧
            let C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel;
            letI : MeasurableSpace C₀ := borel C₀;
            letI : BorelSpace C₀ := ⟨rfl⟩;
            let I := Fin (Module.finrank ℝ C₀);
            let basis := stdOrthonormalBasis ℝ C₀;
            let coord := fun (a : I) (z : C₀) => (basis.repr z) a;
            let sumCoord := fun (v : I → ℝ) => ∑ a : I, v a • basis a;
            let VNorm := fun (f : E4 → C₀) => (eLpNorm f ep μ).toReal;
            let VB := fun h : S → C₀ =>
              (∫⁻ x : S, ENNReal.ofReal (‖h x‖ ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (‖h q.2 - h q.1‖ ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            ∃ lift : (I → P) →L[ℝ] (I → LinearMap.ker avg.toLinearMap),
              (∀ (datum : I → P) (a : I), lift datum a = inverse (datum a)) ∧
              (∀ (f : E4 → C₀) (h : S → C₀),
                MemLp f 2 μ → MemLp f ep μ → Measurable h → MemLp h 2 σ → VB h < ⊤ →
                (∫ x : E4, f x ∂μ) + (∫ θ : S, h θ ∂σ) = 0 →
                ∃ datum : I → P,
                  (∀ a : I, (((WithLp.ofLp (datum a).val).1 : F) : E4 → ℝ) =ᵐ[μ]
                    (fun x => coord a (f x))) ∧
                  (∀ a : I, (((WithLp.ofLp (datum a).val).2 : M) : S → ℝ) =ᵐ[σ]
                    (fun θ => -(coord a (h θ)))) ∧
                  let u := fun a : I => (lift datum a).val;
                  let J := fun (v : I → H) (k : Fin 5) (x : E4) =>
                    sumCoord (fun a => ((v a).val k : F) x);
                  let T := fun (v : I → H) (θ : S) => sumCoord (fun a => (trace (v a) : M) θ);
                  let testV := fun (w v : I → H) =>
                    (∑ i : Fin 4, ∫ x : E4, inner ℝ (J w i.succ x) (J v i.succ x) ∂μ) =
                      -(∫ θ : S, inner ℝ (h θ) (T v θ) ∂σ) -
                      (∫ x : E4, inner ℝ (f x) (J v 0 x) ∂μ);
                  (∀ a, avg (u a) = 0) ∧ (∫ x : E4, J u 0 x ∂μ) = 0 ∧
                  (∀ v : I → H, testV u v) ∧
                  (∀ w : I → H, (∀ a, avg (w a) = 0) → (∀ v : I → H, testV w v) → w = u) ∧
                  ∃ (U₀ : E4 → C₀) (U₁ : Fin 4 → E4 → C₀) (U₂ : Fin 4 → Fin 4 → E4 → C₀),
                    U₀ =ᵐ[μ] J u 0 ∧
                    (∀ i : Fin 4, U₁ i =ᵐ[μ] J u i.succ) ∧
                    MemLp U₀ ep μ ∧ (∀ i, MemLp (U₁ i) ep μ) ∧
                    (∀ i j, MemLp (U₂ i j) ep μ) ∧
                    (∀ i j, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                      tsupport ψ ⊆ B →
                      (∫ x : E4, ψ x • U₂ i j x ∂μ) = -(∫ x : E4, d ψ j x • U₁ i x ∂μ)) ∧
                    (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                    VNorm U₀ + (∑ i : Fin 4, VNorm (U₁ i)) +
                      (∑ i : Fin 4, ∑ j : Fin 4, VNorm (U₂ i j)) ≤
                        (Module.finrank ℝ C₀ : ℝ) * Aₚ *
                          (VNorm f + (VB h).toReal ^ (1 / p))) ∧
              let B₀ := Lp C₀ ep σ;
              let B₁ := Lp C₀ ep (σ.prod σ);
              let gap := fun (h : S → C₀) (q : S × S) =>
                ((dS q.1 q.2) ^ ((p + 2) / p))⁻¹ • (h q.2 - h q.1);
              let U := Lp C₀ ep μ;
              let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U));
              let Weak := fun (f g : U) (i : Fin 4) =>
                ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ);
              ∃ (Trace : Submodule ℝ (B₀ × B₁)) (W : Submodule ℝ Jets),
                (Trace : Set (B₀ × B₁)) =
                  {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ)} ∧
                (W : Set Jets) = {a | (∀ i : Fin 4, Weak a.1 (a.2.1 i) i) ∧
                  (∀ i j : Fin 4, Weak (a.2.1 i) (a.2.2 i j) j)} ∧
                IsClosed (Trace : Set (B₀ × B₁)) ∧ IsClosed (W : Set Jets) ∧
                CompleteSpace Trace ∧ CompleteSpace W ∧ Function.Injective (fun a : W => a.val.1) ∧
                let Data := U × Trace;
                ∃ (defect : Data →L[ℝ] C₀) (avgV : W →L[ℝ] C₀) (lapV : W →L[ℝ] U),
                  (∀ y : Data, defect y =
                    (∫ x : E4, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ)) ∧
                  (∀ a : W, avgV a = V⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) ∧
                  (∀ a : W, lapV a = ∑ i : Fin 4, a.val.2.2 i i) ∧
                  let Ya := LinearMap.ker defect.toLinearMap;
                  let Wa := LinearMap.ker avgV.toLinearMap;
                  IsClosed (Ya : Set Data) ∧ IsClosed (Wa : Set W) ∧
                  CompleteSpace Ya ∧ CompleteSpace Wa ∧
                  ∃ J : Ya →L[ℝ] Wa,
                    (∀ y : Ya, ‖(J y).val.val‖ ≤ 3 * (Module.finrank ℝ C₀ : ℝ) * Aₚ * ‖y.val‖) ∧
                    (∀ y : Ya,
                      let f : E4 → C₀ := y.val.1;
                      let h : S → C₀ := y.val.2.val.1;
                      let a : W := (J y).val;
                      lapV a = y.val.1 ∧
                      ∃ datum : I → P,
                        (∀ j : I, (((WithLp.ofLp (datum j).val).1 : F) : E4 → ℝ) =ᵐ[μ]
                          (fun x => coord j (f x))) ∧
                        (∀ j : I, (((WithLp.ofLp (datum j).val).2 : M) : S → ℝ) =ᵐ[σ]
                          (fun θ => -(coord j (h θ)))) ∧
                        let u := fun j : I => (lift datum j).val;
                        let JH := fun (v : I → H) (k : Fin 5) (x : E4) =>
                          sumCoord (fun j => ((v j).val k : F) x);
                        let TH := fun (v : I → H) (θ : S) => sumCoord (fun j => (trace (v j) : M) θ);
                        ((fun x : E4 => a.val.1 x) =ᵐ[μ] JH u 0) ∧
                        (∀ i : Fin 4, (fun x : E4 => a.val.2.1 i x) =ᵐ[μ] JH u i.succ) ∧
                        (∀ v : I → H,
                          (∑ i : Fin 4, ∫ x : E4, inner ℝ (a.val.2.1 i x) (JH v i.succ x) ∂μ) =
                            -(∫ θ : S, inner ℝ (h θ) (TH v θ) ∂σ) -
                            (∫ x : E4, inner ℝ (f x) (JH v 0 x) ∂μ))) ∧
                    (p < 4 →
                      let bracket := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear;
                      let R := fun (c : Fin 4 → Lp C₀ 4 μ) (a : Wa) (x : E4) =>
                        ∑ i : Fin 4, bracket (c i x) (a.val.val.2.1 i x);
                      let NoFlux := fun (c : Fin 4 → Lp C₀ 4 μ) =>
                        ∀ u : E4 → C₀, ContDiff ℝ ∞ u → HasCompactSupport u →
                          (∫ x : E4, (∑ i : Fin 4, bracket (c i x)
                            (fderiv ℝ u x (b i))) ∂μ) = 0;
                      letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩;
                      letI : NormedAddCommGroup Ya := inferInstance;
                      letI : NormedAddCommGroup Wa := inferInstance;
                      let Coeff := Fin 4 → Lp C₀ 4 μ;
                      letI : NormedAddCommGroup Coeff := inferInstance;
                      letI : NormedSpace ℝ Coeff := inferInstance;
                      let coeffSum := fun c : Coeff => ∑ i : Fin 4, ‖c i‖;
                      ∃ Gate : Submodule ℝ Coeff,
                        letI : NormedAddCommGroup Gate := inferInstance;
                        letI : NormedSpace ℝ Gate := inferInstance;
                        (Gate : Set Coeff) = {c | NoFlux c} ∧ IsClosed (Gate : Set Coeff) ∧
                        ∃ Cbr > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ P : Gate → Wa →L[ℝ] Ya,
                          (∀ c d : Gate, P (c + d) = P c + P d) ∧
                          (∀ (r : ℝ) (c : Gate), P (r • c) = r • P c) ∧
                          (∀ (c : Gate) (a : Wa), MemLp (R c.val a) ep μ ∧ Integrable (R c.val a) μ ∧
                            (∫ x : E4, R c.val a x ∂μ) = 0 ∧
                            (fun x : E4 => (P c a).val.1 x) =ᵐ[μ] R c.val a ∧
                            (P c a).val.2 = 0) ∧
                          (∀ (c : Gate) (x : Wa), ‖(P c x).val‖ ≤ Cbr * coeffSum c.val * ‖x.val.val‖) ∧
                          let Small : Set Gate := {c | coeffSum c.val < ε};
                          let K := 2 * (3 * (Module.finrank ℝ C₀ : ℝ) * Aₚ);
                          IsOpen Small ∧
                          ∃ (N : Gate → Wa →L[ℝ] Wa) (Sol : Gate → Ya →L[ℝ] Wa),
                            (∀ c ∈ Small,
                              (∀ x : Wa, N c (x + J (P c x)) = x ∧ N c x + J (P c (N c x)) = x) ∧
                              (∀ x : Wa, ‖(N c x).val.val‖ ≤ 2 * ‖x.val.val‖) ∧ Sol c = (N c).comp J ∧
                              (∀ y : Ya, ‖(Sol c y).val.val‖ ≤ K * ‖y.val‖) ∧
                              ∀ y : Ya,
                                let a := Sol c y;
                                a = J (y - P c a) ∧
                                lapV a.val + (P c a).val.1 = y.val.1 ∧
                                (∀ a' : Wa, a' = J (y - P c a') → a' = a) ∧
                                let JH := fun (v : I → H) (k : Fin 5) (x : E4) =>
                                  sumCoord (fun j => ((v j).val k : F) x);
                                let TH := fun (v : I → H) (θ : S) =>
                                  sumCoord (fun j => (trace (v j) : M) θ);
                                ∀ v : I → H,
                                  (∑ i : Fin 4, ∫ x : E4,
                                    inner ℝ (a.val.val.2.1 i x) (JH v i.succ x) ∂μ) =
                                    -(∫ θ : S, inner ℝ (y.val.2.val.1 θ) (TH v θ) ∂σ) -
                                    (∫ x : E4, inner ℝ (y.val.1 x - R c.val a x) (JH v 0 x) ∂μ)) ∧
                            (∀ a ∈ Small, ∀ c ∈ Small,
                              Sol a - Sol c = (Sol a).comp ((P c - P a).comp (Sol c)) ∧
                              ∀ y : Ya,
                              ‖(Sol a y - Sol c y).val.val‖ ≤ K ^ 2 * Cbr * coeffSum (c.val - a.val) * ‖y.val‖ ∧
                              ‖(Sol c y - Sol a y + Sol a (P (c - a) (Sol a y))).val.val‖ ≤
                                K ^ 3 * Cbr ^ 2 * (coeffSum (c.val - a.val)) ^ 2 * ‖y.val‖) ∧
                            (∀ a ∈ Small, ∀ y : Ya, ∃ dSol : Gate →L[ℝ] Wa,
                              (∀ h : Gate, dSol h = -(Sol a (P h (Sol a y)))) ∧
                              HasFDerivAt (fun c => Sol c y) dSol a) ∧
                            ∀ (c : ℝ → Gate) (y : ℝ → Ya) (t : ℝ) (hc : Gate) (hy : Ya),
                              c t ∈ Small → HasDerivAt c hc t → HasDerivAt y hy t →
                              HasDerivAt (fun s => Sol (c s) (y s))
                                (Sol (c t) (hy - P hc (Sol (c t) (y t)))) t) := by
  intro E4' B' S' μ' σ' F M A G V b' d Smooth Weak C dc lapC normalC normal lap
  have h0 :=
    OriginalCompactCoulombNeumannInverseWithItsActualSmallBracket.same_actual_compact_coulomb_inverse_persists_under_the_small_compatible_bracket
  refine ⟨h0.1, ?_⟩
  run_tac forwardWitness `h0 1 #[] `H `hH1
  run_tac forwardWitness `hH1 0 #[] `avg `hH2
  run_tac forwardWitness `hH2 0 #[] `constant `hH3
  run_tac forwardWitness `hH3 0 #[] `trace `hH
  run_tac forwardConjuncts `hH 0 9
  intro test
  run_tac forwardWitness `hH 9 #[] `P `hP
  run_tac forwardConjuncts `hP 0 2
  run_tac forwardWitness `hP 2 #[] `inverse `hInv
  run_tac forwardConjuncts `hInv 0 2
  intro p hp₂ ep dS surf N W₂
  let hExponent : Fact (1 ≤ ep) := ⟨by
    have h : (1 : ℝ) ≤ p := by linarith
    simpa [ep] using ENNReal.ofReal_le_ofReal h⟩
  run_tac forwardWitness `hInv 2 #[`p, `hp₂] `Aₚ `hA
  run_tac forwardConjuncts `hA 0 2
  intro BN Jp
  run_tac forwardConjuncts `hA 2 1
  have hAₚ_pos : 0 < Aₚ := hA.1
  intro C₀' I basis coord sumCoord VNorm VB
  run_tac forwardWitness `hA 3 #[] `lift `hLift
  run_tac forwardConjuncts `hLift 0 2
  intro B₀ B₁ gap U Jets WeakV
  run_tac forwardWitness `hLift 2 #[] `Trace `hT
  run_tac forwardWitness `hT 0 #[] `W `hW
  run_tac forwardConjuncts `hW 0 7
  intro Data
  run_tac forwardWitness `hW 7 #[] `defect `hD
  run_tac forwardWitness `hD 0 #[] `avgV `hAvg
  run_tac forwardWitness `hAvg 0 #[] `lapV `hLap
  run_tac forwardConjuncts `hLap 0 3
  intro Ya Wa
  run_tac forwardConjuncts `hLap 3 4
  run_tac forwardWitness `hLap 7 #[] `J `hJ
  run_tac forwardConjuncts `hJ 0 2
  intro hp₄
  let hBracket := originalModelCommutatorBilinear_left_props
  let hB_cont := hBracket.1
  let hB_add_left := hBracket.2.1
  let hB_smul_left := hBracket.2.2.1
  let Mbr : ℝ := hBracket.2.2.2.choose
  let hBound := hBracket.2.2.2.choose_spec
  let hMbr_nn := hBound.1
  let hB_bound := hBound.2
  let model : Type := C₀
  let modelGroup : NormedAddCommGroup model := inferInstanceAs (NormedAddCommGroup C₀)
  let modelSpace : NormedSpace ℝ model := inferInstanceAs (NormedSpace ℝ C₀)
  let T : Type := ↥Trace
  let instTAdd : AddCommMonoid T := Trace.addCommMonoid
  let instTMod : Module ℝ T := Trace.module
  let Test : Type := I → H
  let fstYa : Ya →ₗ[ℝ] Lp C₀ ep μ :=
    (LinearMap.fst ℝ (Lp C₀ ep μ) ↥Trace).comp Ya.subtype
  let sndYa : Ya →ₗ[ℝ] T :=
    (LinearMap.snd ℝ (Lp C₀ ep μ) ↥Trace).comp Ya.subtype
  have hYa_ext : ∀ y₁ y₂ : Ya, fstYa y₁ = fstYa y₂ → sndYa y₁ = sndYa y₂ → y₁ = y₂ :=
    fun _ _ h1 h2 => Subtype.ext (Prod.ext h1 h2)
  let gradWa : Wa → Fin 4 → Lp C₀ ep μ := fun a => a.val.val.2.1
  let lapWa : Wa → Lp C₀ ep μ := fun a => lapV a.val
  let traceYa : Ya → S → C₀ := fun y => (y.val.2.val.1 : S → C₀)
  let EW : Type := ↥W
  let instEWGroup : NormedAddCommGroup EW := Submodule.normedAddCommGroup W
  let instEWSpace : NormedSpace ℝ EW := Submodule.normedSpace W
  let instTrGroup : NormedAddCommGroup ↥Trace := Submodule.normedAddCommGroup Trace
  let instTrSpace : NormedSpace ℝ ↥Trace := Submodule.normedSpace Trace
  let EData : Type := Lp C₀ ep μ × ↥Trace
  let instEDataGroup : NormedAddCommGroup EData := Prod.normedAddCommGroup
  let instEDataSpace : NormedSpace ℝ EData := Prod.normedSpace
  let instWaNorm : NormedAddCommGroup ↥Wa := Submodule.normedAddCommGroup Wa
  let instYaNorm : NormedAddCommGroup ↥Ya := Submodule.normedAddCommGroup Ya
  let normWa : Wa → ℝ := fun a => ‖a.val.val‖
  have hNormWa : ∀ x : Wa, normWa x = ‖x‖ := fun _ => rfl
  let normYa : Ya → ℝ := fun y => ‖y.val‖
  have hNormYa : ∀ y : Ya, normYa y = ‖y‖ := fun _ => rfl
  let pair : C₀ → C₀ → ℝ := fun z w => inner ℝ z w
  let testVal : Test → E4 → C₀ := fun v x => sumCoord (fun j => ((v j).val 0 : F) x)
  let testGrad : Test → Fin 4 → E4 → C₀ :=
    fun v i x => sumCoord (fun j => ((v j).val i.succ : F) x)
  let testTrace : Test → S → C₀ := fun v θ => sumCoord (fun j => (trace (v j) : M) θ)
  let K : ℝ := 2 * (3 * (Module.finrank ℝ C₀ : ℝ) * Aₚ)
  have hK_nn : 0 ≤ K :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      hAₚ_pos.le)
  let br : C₀ → C₀ → C₀ :=
    fun x y => KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear x y
  run_tac Lean.Elab.Tactic.withMainContext do
    let ctx ← Lean.getLCtx
    let mut value := Lean.mkConst ``family_from_opaque_submodules []
    let args := #["model", "EW", "EData", "T", "Test",
      "modelGroup", "modelSpace", "instEWGroup", "instEWSpace",
      "instEDataGroup", "instEDataSpace", "instTAdd", "instTMod",
      "ep", "hExponent", "Wa", "Ya", "fstYa", "sndYa", "hYa_ext",
      "gradWa", "lapWa", "traceYa", "normWa", "hNormWa", "normYa", "hNormYa",
      "pair", "testVal", "testGrad", "testTrace", "J",
      "K", "hK_nn", "br", "hB_cont", "hB_add_left", "hB_smul_left",
      "Mbr", "hMbr_nn", "hB_bound"]
    for name in args do
      let some arg := ctx.findFromUserName? (Lean.Name.mkSimple name) |
        throwError s!"unknown family input {name}"
      value := Lean.Expr.app value (Lean.Expr.fvar arg.fvarId)
    value := Lean.mkApp value (← inheritedTerm `hJ 2 #[`hp₄])
    liftM (IO.println "AGY40_ASSIGNING")
    (← Lean.Elab.Tactic.getMainGoal).assign value
    Lean.Elab.Tactic.replaceMainGoal []

run_cmd IO.println "AGY40_SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombInverseAlongItsActualCoefficientFamily
