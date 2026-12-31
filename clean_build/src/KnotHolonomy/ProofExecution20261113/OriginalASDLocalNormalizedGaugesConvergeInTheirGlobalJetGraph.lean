import KnotHolonomy.ProofExecution20261113.OriginalASDEndGaugeHasItsSmoothGlobalNormalization
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
  KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
  KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
  ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
  KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLocalNormalizedGaugesConvergeInTheirGlobalJetGraph
universe u

private abbrev V := SU2Model
private abbrev X := ASDWeightedGauge.EndModel
private abbrev op := ASDAdjoint.FrobeniusEnd.toEnd V
private abbrev ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm

private def twoDet (v w : V) : ℂ := v 0 * w 1 - v 1 * w 0

private def OriginalSU2 (a : X) : Prop :=
  (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w

/-- Joint convergence on `ℕ × α` yields compact-open convergence of continuous maps. -/
private theorem compactOpen_of_joint_limit
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : ℕ → C(α, β)) (f₀ : C(α, β))
    (h : ∀ x : α, Tendsto (fun nx : ℕ × α => f nx.1 nx.2) (atTop ×ˢ 𝓝 x) (𝓝 (f₀ x))) :
    Tendsto f atTop (𝓝 f₀) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK W hW hKW
  have hh : ∀ x ∈ K, ∀ᶠ nx : ℕ × α in atTop ×ˢ 𝓝 x, f nx.1 nx.2 ∈ W :=
    fun x hx => h x (hW.mem_nhds (hKW hx))
  have hBoth : ∀ᶠ nx : ℕ × α in (atTop : Filter ℕ) ×ˢ 𝓝ˢ K, f nx.1 nx.2 ∈ W :=
    hK.mem_prod_nhdsSet_of_forall (l := (atTop : Filter ℕ))
      (s := {nx : ℕ × α | f nx.1 nx.2 ∈ W}) hh
  exact hBoth.curry.mono fun n hn x hx => hn.self_of_nhdsSet x hx

section AlternatingTwo

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem alt_add_left (D : F [⋀^Fin 2]→L[ℂ] ℂ) (a b c : F) :
    D ![a + b, c] = D ![a, c] + D ![b, c] := by
  have h := D.map_update_add (![a, c]) 0 a b
  have h1 : Function.update (![a, c]) 0 (a + b) = ![a + b, c] := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update (![a, c]) 0 a = ![a, c] := by
    ext i; fin_cases i <;> rfl
  have h3 : Function.update (![a, c]) 0 b = ![b, c] := by
    ext i; fin_cases i <;> rfl
  simpa only [h1, h2, h3] using h

private theorem alt_add_right (D : F [⋀^Fin 2]→L[ℂ] ℂ) (a b c : F) :
    D ![a, b + c] = D ![a, b] + D ![a, c] := by
  have h := D.map_update_add (![a, b]) 1 b c
  have h1 : Function.update (![a, b]) 1 (b + c) = ![a, b + c] := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update (![a, b]) 1 b = ![a, b] := by
    ext i; fin_cases i <;> rfl
  have h3 : Function.update (![a, b]) 1 c = ![a, c] := by
    ext i; fin_cases i <;> rfl
  simpa only [h1, h2, h3] using h

private theorem alt_smul_left (D : F [⋀^Fin 2]→L[ℂ] ℂ) (r : ℂ) (a b : F) :
    D ![r • a, b] = r * D ![a, b] := by
  have h := D.map_update_smul (![a, b]) 0 r a
  have h1 : Function.update (![a, b]) 0 (r • a) = ![r • a, b] := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update (![a, b]) 0 a = ![a, b] := by
    ext i; fin_cases i <;> rfl
  simpa only [h1, h2, smul_eq_mul] using h

private theorem alt_smul_right (D : F [⋀^Fin 2]→L[ℂ] ℂ) (r : ℂ) (a b : F) :
    D ![a, r • b] = r * D ![a, b] := by
  have h := D.map_update_smul (![a, b]) 1 r b
  have h1 : Function.update (![a, b]) 1 (r • b) = ![a, r • b] := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update (![a, b]) 1 b = ![a, b] := by
    ext i; fin_cases i <;> rfl
  simpa only [h1, h2, smul_eq_mul] using h

private theorem alt_self (D : F [⋀^Fin 2]→L[ℂ] ℂ) (a : F) :
    D ![a, a] = 0 :=
  D.map_eq_zero_of_eq (![a, a]) (i := 0) (j := 1) rfl (by decide)

private theorem alt_swap (D : F [⋀^Fin 2]→L[ℂ] ℂ) (a b : F) :
    D ![b, a] = -D ![a, b] := by
  have h := alt_self D (a + b)
  rw [alt_add_left, alt_add_right, alt_add_right, alt_self, alt_self] at h
  linear_combination h

private theorem alternating_two_eval (D : F [⋀^Fin 2]→L[ℂ] ℂ) (T : V →ₗ[ℂ] F) (v w : V) :
    D ![T v, T w] =
      twoDet v w * D ![T (EuclideanSpace.basisFun (Fin 2) ℂ 0),
        T (EuclideanSpace.basisFun (Fin 2) ℂ 1)] := by
  let e₀ := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let e₁ := EuclideanSpace.basisFun (Fin 2) ℂ 1
  have hExpand (u : V) : u = u 0 • e₀ + u 1 • e₁ := by
    ext i
    fin_cases i <;> simp [e₀, e₁]
  have hv : T v = v 0 • T e₀ + v 1 • T e₁ := by
    conv_lhs => rw [hExpand v]
    rw [map_add, map_smul, map_smul]
  have hw : T w = w 0 • T e₀ + w 1 • T e₁ := by
    conv_lhs => rw [hExpand w]
    rw [map_add, map_smul, map_smul]
  rw [hv, hw, alt_add_left, alt_add_right, alt_add_right,
    alt_smul_left, alt_smul_right, alt_smul_left, alt_smul_right,
    alt_smul_left, alt_smul_right, alt_smul_left, alt_smul_right,
    alt_self, alt_self, alt_swap]
  unfold twoDet
  ring

end AlternatingTwo

/-- A countable open cover turns local L² error budgets into a global L² bound. -/
private theorem global_eLpNorm_le_of_cover
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    (μ : Measure α) (U : ℕ → Set α) (hCover : (⋃ i, U i) = Set.univ)
    (f : α → F) (hf : AEStronglyMeasurable f μ)
    (c : ℝ) (hc : 0 ≤ c) (δ : ℕ → ℝ) (hδ0 : ∀ i, 0 ≤ δ i) (hδ : Summable δ)
    (hLoc : ∀ i, eLpNorm f 2 (μ.restrict (U i)) ≤ ENNReal.ofReal (c * δ i)) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (c * ∑' i, δ i) := by
  have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h2_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hEq (ν : Measure α) (hν : AEStronglyMeasurable f ν) :
      eLpNorm f 2 ν = (∫⁻ q, ‖f q‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
    simpa only [h2_toReal] using eLpNorm_eq_lintegral_rpow_enorm_toReal h2_ne_zero h2_ne_top hν
  have hLocSq (i : ℕ) :
      ∫⁻ q in U i, ‖f q‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal ((c * δ i) ^ 2) := by
    have h1 := ENNReal.rpow_le_rpow (hLoc i) (by norm_num : (0 : ℝ) ≤ 2)
    rw [hEq (μ.restrict (U i)) hf.restrict, ← ENNReal.rpow_mul] at h1
    have hexp : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [hexp, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc (hδ0 i)) (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_two] at h1
    exact h1
  have hSumInt :
      ∫⁻ q, ‖f q‖ₑ ^ (2 : ℝ) ∂μ ≤ ∑' i, ENNReal.ofReal ((c * δ i) ^ 2) := by
    calc
      ∫⁻ q, ‖f q‖ₑ ^ (2 : ℝ) ∂μ
        = ∫⁻ q in Set.univ, ‖f q‖ₑ ^ (2 : ℝ) ∂μ := by rw [Measure.restrict_univ]
      _ = ∫⁻ q in ⋃ i, U i, ‖f q‖ₑ ^ (2 : ℝ) ∂μ := by rw [hCover]
      _ ≤ ∑' i, ∫⁻ q in U i, ‖f q‖ₑ ^ (2 : ℝ) ∂μ := lintegral_iUnion_le _ _
      _ ≤ ∑' i, ENNReal.ofReal ((c * δ i) ^ 2) := ENNReal.tsum_le_tsum hLocSq
  have hSumBudget :
      ∑' i, ENNReal.ofReal ((c * δ i) ^ 2) ≤ ENNReal.ofReal ((c * ∑' i, δ i) ^ 2) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hsq : ∑ i ∈ s, (c * δ i) ^ 2 ≤ (∑ i ∈ s, c * δ i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => mul_nonneg hc (hδ0 j)) hi)
        (mul_nonneg hc (hδ0 i))
    have hle : ∑ i ∈ s, c * δ i ≤ c * ∑' i, δ i := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hδ.sum_le_tsum s (fun i _ => hδ0 i)) hc
    exact hsq.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg hc (hδ0 i)) hle 2)
  have hMain := ENNReal.rpow_le_rpow (hSumInt.trans hSumBudget) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← hEq μ hf] at hMain
  refine hMain.trans_eq ?_
  have hNonneg : 0 ≤ c * ∑' i, δ i := mul_nonneg hc (tsum_nonneg hδ0)
  rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg hNonneg (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul]
  norm_num

/-- Positive jet L² convergence in `PiLp 2` from a vanishing `eLpNorm` bound on every slot. -/
private theorem positiveJet_tendsto_of_eLpNorm_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : ℕ}
    {F : Fin m → Type*} [∀ j, NormedAddCommGroup (F j)]
    (x : ℕ → PiLp 2 (fun j : Fin m => Lp (F j) 2 μ))
    (y : PiLp 2 (fun j : Fin m => Lp (F j) 2 μ))
    (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) (hb : Tendsto b atTop (𝓝 0))
    (hBound : ∀ n (j : Fin m),
      eLpNorm (fun q : α => WithLp.ofLp (x n) j q - WithLp.ofLp y j q) 2 μ ≤
        ENNReal.ofReal (b n)) :
    Tendsto x atTop (𝓝 y) := by
  have hSlot (j : Fin m) :
      Tendsto (fun n => ‖WithLp.ofLp (x n) j - WithLp.ofLp y j‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hb
    rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub (WithLp.ofLp (x n) j) (WithLp.ofLp y j))]
    calc
      (eLpNorm (fun q => WithLp.ofLp (x n) j q - WithLp.ofLp y j q) 2 μ).toReal
        ≤ (ENNReal.ofReal (b n)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBound n j)
      _ = b n := ENNReal.toReal_ofReal (hb0 n)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hSq : Tendsto (fun n => ‖x n - y‖ ^ 2) atTop (𝓝 0) := by
    have hSum : Tendsto (fun n => ∑ j : Fin m, ‖WithLp.ofLp (x n) j - WithLp.ofLp y j‖ ^ 2)
        atTop (𝓝 0) := by
      have h := tendsto_finsetSum Finset.univ fun (j : Fin m) _ => (hSlot j).pow 2
      simpa using h
    refine hSum.congr fun n => ?_
    exact (PiLp.norm_sq_eq_of_L2 (fun j : Fin m => Lp (F j) 2 μ) (x n - y)).symm
  have hSqrt := (Real.continuous_sqrt.tendsto 0).comp hSq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hSqrt

/-- Continuity of the Hermitian fiber norm on the pulled-back total space. -/
private theorem originalTotal_norm_continuous
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    Continuous (fun z : ASDWeightedGauge.OriginalTotal E => ‖z.snd‖) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hLift : Continuous (fun z : ASDWeightedGauge.OriginalTotal E =>
      (⟨z.proj.val, z.snd⟩ : TotalSpace SU2Model E.AmbientFiber)) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨(continuous_subtype_val.comp (FiberBundle.continuous_proj SU2Model E.Fiber)).continuousAt, ?_⟩
    exact ((trivializationAt SU2Model E.Fiber z₀.proj).continuousAt
      FiberBundle.mem_trivializationAt_proj_source).snd
  have hSq : Continuous (fun z : ASDWeightedGauge.OriginalTotal E => ‖z.snd‖ ^ 2) :=
    E.bundle.normSquare_smooth.continuous.comp hLift
  have hSqrt := Real.continuous_sqrt.comp hSq
  exact hSqrt.congr fun z => Real.sqrt_sq (norm_nonneg _)

set_option backward.isDefEq.respectTransparency true in
/-- Every complex vector-bundle trivialization with a continuous fiber norm controls
local fiber coordinates linearly in terms of the fiber norm. -/
private theorem trivialization_local_norm_bound
    {B W : Type*} [TopologicalSpace B]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [ProperSpace W]
    {F : B → Type*} [∀ b, NormedAddCommGroup (F b)] [∀ b, NormedSpace ℂ (F b)]
    [TopologicalSpace (TotalSpace W F)] [FiberBundle W F]
    (e : Trivialization W (TotalSpace.proj : TotalSpace W F → B)) [e.IsLinear ℂ]
    (hNorm : Continuous (fun z : TotalSpace W F => ‖z.snd‖))
    (e₀ : W) (he₀Norm : ‖e₀‖ = 1)
    (q₀ : B) (hq₀ : q₀ ∈ e.baseSet) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ᶠ q in 𝓝 q₀, q ∈ e.baseSet ∧ ∀ v : F q, ‖e.continuousLinearMapAt ℂ q v‖ ≤ C₀ * ‖v‖ := by
  let S : Set W := Metric.sphere (0 : W) 1
  have hS : IsCompact S := isCompact_sphere (0 : W) 1
  have he₀ : e₀ ∈ S := by
    simp [S, he₀Norm]
  let dom : Set (B × W) := e.baseSet ×ˢ Set.univ
  have hDomOpen : IsOpen dom := e.open_baseSet.prod isOpen_univ
  let ψ : B × W → ℝ := fun p => ‖e.symm p.1 p.2‖
  have hψ : ContinuousOn ψ dom :=
    hNorm.comp_continuousOn e.continuousOn_symm
  have hSlice : ContinuousOn (fun ξ : W => ψ (q₀, ξ)) S := by
    have hMap : ContinuousOn (fun ξ : W => (q₀, ξ)) S :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact hψ.comp hMap fun ξ _ => ⟨hq₀, trivial⟩
  obtain ⟨ξm, hξmS, hξmMin⟩ := hS.exists_isMinOn ⟨e₀, he₀⟩ hSlice
  have hSymmVal (q : B) (hq : q ∈ e.baseSet) (ξ : W) :
      ψ (q, ξ) = ‖e.symmL ℂ q ξ‖ := by
    change ‖e.symm q ξ‖ = ‖e.symmL ℂ q ξ‖
    rw [e.symmL_apply hq]
  have hPos : 0 < ψ (q₀, ξm) := by
    rw [hSymmVal q₀ hq₀ ξm, norm_pos_iff]
    intro hz
    have hEq := congrArg (e.continuousLinearMapAt ℂ q₀) hz
    rw [map_zero, e.continuousLinearMapAt_symmL hq₀] at hEq
    have hnorm : ‖ξm‖ = 1 := by simpa [S] using hξmS
    rw [hEq, norm_zero] at hnorm
    norm_num at hnorm
  let c : ℝ := ψ (q₀, ξm) / 2
  have hc : 0 < c := half_pos hPos
  let O : Set (B × W) := dom ∩ ψ ⁻¹' Ioi c
  have hO : IsOpen O := hψ.isOpen_inter_preimage hDomOpen isOpen_Ioi
  have hSub : ({q₀} : Set B) ×ˢ S ⊆ O := by
    rintro ⟨q, ξ⟩ ⟨hq, hξ⟩
    rw [mem_singleton_iff] at hq
    subst hq
    exact ⟨⟨hq₀, trivial⟩, lt_of_lt_of_le (half_lt_self hPos) (hξmMin hξ)⟩
  obtain ⟨V₀, W₀, hV₀Open, _, hqV₀, hSW₀, hProd⟩ :=
    generalized_tube_lemma isCompact_singleton hS hO hSub
  exists c⁻¹
  constructor
  · exact inv_pos.mpr hc
  · apply Filter.mem_of_superset (hV₀Open.mem_nhds (hqV₀ rfl))
    intro q hqV
    have hqBase : q ∈ e.baseSet :=
      (hProd (show (q, e₀) ∈ V₀ ×ˢ W₀ from ⟨hqV, hSW₀ he₀⟩)).1.1
    constructor
    · exact hqBase
    · intro v
      let ξ : W := e.continuousLinearMapAt ℂ q v
      by_cases hξ : ξ = 0
      · rw [show e.continuousLinearMapAt ℂ q v = 0 from hξ, norm_zero]
        exact mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _)
      · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        let r : ℝ := ‖ξ‖⁻¹
        let u : W := (r : ℂ) • ξ
        have hr : ‖(r : ℂ)‖ = ‖ξ‖⁻¹ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hξpos.le)]
        have huS : u ∈ S := by
          simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, hr]
          exact inv_mul_cancel₀ hξpos.ne'
        have hlt : c < ψ (q, u) :=
          (hProd (show (q, u) ∈ V₀ ×ˢ W₀ from ⟨hqV, hSW₀ huS⟩)).2
        rw [hSymmVal q hqBase u] at hlt
        have hScaled : e.symmL ℂ q u = (r : ℂ) • v := by
          change e.symmL ℂ q ((r : ℂ) • e.continuousLinearMapAt ℂ q v) = _
          rw [map_smul, e.symmL_continuousLinearMapAt hqBase]
        rw [hScaled, norm_smul, hr] at hlt
        have hmul : c * ‖ξ‖ < ‖v‖ := by
          have h1 := mul_lt_mul_of_pos_left hlt hξpos
          rwa [mul_comm ‖ξ‖ c, mul_inv_cancel_left₀ hξpos.ne'] at h1
        have hle : ‖ξ‖ ≤ c⁻¹ * ‖v‖ := by
          have h2 := mul_le_mul_of_nonneg_left hmul.le (inv_nonneg.mpr hc.le)
          rwa [inv_mul_cancel_left₀ hc.ne'] at h2
        exact hle

/-- Pointwise frame reads of an original `ContinuousGauge` satisfy `OriginalSU2`. -/
private theorem originalGauge_read_is_SU2
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    let E := S.bundle;
    let H := S.endGeometry;
    let Y := ASDWeightedGauge.EndFiber E;
    letI := H.fiberBundle;
    letI := H.vectorBundle;
    let frame := fun (a : M) => trivializationAt X Y a;
    let read := fun (a : M) (h : ASDWeightedGauge.ContinuousGauge E) (q : M) =>
      (frame a).continuousLinearMapAt ℝ q
        (show Y q from (h.map q).toContinuousLinearMap);
    ∀ (a q : M), q ∈ (frame a).baseSet →
      ∀ (h : ASDWeightedGauge.ContinuousGauge E), OriginalSU2 (read a h q) := by
  intro G M E H Y
  let _ := G.ambientCharts
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  intro frame read a q hq h
  let U := H.unitaryFrame a q hq
  have hOp : op (read a h q) =
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((h.map q).toContinuousLinearMap.comp
          U.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    have hL := (frame a).coe_continuousLinearEquivAt_eq' (R := ℝ) hq
    have hEq : read a h q =
        (frame a).continuousLinearEquivAt ℝ q hq
          (show Y q from (h.map q).toContinuousLinearMap) := by
      change (frame a).continuousLinearMapAt ℝ q _ = _
      rw [← hL]
      rfl
    rw [hEq]
    exact H.frame_conjugation a q hq (show Y q from (h.map q).toContinuousLinearMap)
  have hEval (v : V) : op (read a h q) v = U (h.map q (U.symm v)) := by
    rw [hOp]
    rfl
  constructor
  · intro v w
    rw [hEval v, hEval w, U.inner_map_map]
    exact (h.hermitian q (U.symm v) (U.symm w)).trans (U.symm.inner_map_map v w)
  · intro v w
    let D := E.bundle.determinant q.val
    let e₀ := EuclideanSpace.basisFun (Fin 2) ℂ 0
    let e₁ := EuclideanSpace.basisFun (Fin 2) ℂ 1
    let c : ℂ := D ![U.symm.toLinearMap e₀, U.symm.toLinearMap e₁]
    have hc : c ≠ 0 := by
      intro hcz
      have hNorm := E.bundle.determinant_normalized q.val (U.symm e₀) (U.symm e₁)
      change ‖c‖ ^ 2 = ‖U.symm e₀‖ ^ 2 * ‖U.symm e₁‖ ^ 2 -
        ‖inner ℂ (U.symm e₀) (U.symm e₁)‖ ^ 2 at hNorm
      rw [hcz, U.symm.norm_map, U.symm.norm_map, U.symm.inner_map_map] at hNorm
      have h0 : ‖e₀‖ = 1 := by simp [e₀]
      have h1 : ‖e₁‖ = 1 := by simp [e₁]
      have h01 : inner ℂ e₀ e₁ = 0 :=
        (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.inner_eq_zero Fin.zero_ne_one
      rw [h0, h1, h01] at hNorm
      norm_num at hNorm
    apply mul_right_cancel₀ hc
    rw [show twoDet (op (read a h q) v) (op (read a h q) w) * c =
        D ![U.symm.toLinearMap (op (read a h q) v), U.symm.toLinearMap (op (read a h q) w)] from
      (alternating_two_eval D U.symm.toLinearMap (op (read a h q) v) (op (read a h q) w)).symm]
    rw [show twoDet v w * c = D ![U.symm.toLinearMap v, U.symm.toLinearMap w] from
      (alternating_two_eval D U.symm.toLinearMap v w).symm]
    have hv' : U.symm.toLinearMap (op (read a h q) v) = h.map q (U.symm v) := by
      change U.symm (op (read a h q) v) = _
      rw [hEval v, LinearIsometryEquiv.symm_apply_apply]
    have hw' : U.symm.toLinearMap (op (read a h q) w) = h.map q (U.symm w) := by
      change U.symm (op (read a h q) w) = _
      rw [hEval w, LinearIsometryEquiv.symm_apply_apply]
    rw [hv', hw']
    exact h.determinant q (U.symm v) (U.symm w)

/-- Pointwise forward and inverse fiber differences are both controlled by the End frame difference. -/
private theorem originalGauge_fiber_diff_bounds
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    let E := S.bundle;
    let H := S.endGeometry;
    let Y := ASDWeightedGauge.EndFiber E;
    letI := H.fiberBundle;
    letI := H.vectorBundle;
    let frame := fun (a : M) => trivializationAt X Y a;
    let read := fun (a : M) (h : ASDWeightedGauge.ContinuousGauge E) (q : M) =>
      (frame a).continuousLinearMapAt ℝ q
        (show Y q from (h.map q).toContinuousLinearMap);
    let Cop : ℝ := ‖(ASDAdjoint.FrobeniusEnd.operatorEquiv V).toContinuousLinearMap‖;
    ∀ (a q : M), q ∈ (frame a).baseSet →
      ∀ (h₁ h₂ : ASDWeightedGauge.ContinuousGauge E) (ξ : E.Fiber q),
        ‖h₁.map q ξ - h₂.map q ξ‖ ≤ Cop * ‖read a h₁ q - read a h₂ q‖ * ‖ξ‖ ∧
        ‖(h₁.map q).symm ξ - (h₂.map q).symm ξ‖ ≤ Cop * ‖read a h₁ q - read a h₂ q‖ * ‖ξ‖ := by
  intro G M E H Y
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  intro frame read Cop a q hq h₁ h₂ ξ
  let U := H.unitaryFrame a q hq
  have hOp (h : ASDWeightedGauge.ContinuousGauge E) (w : E.Fiber q) :
      op (read a h q) (U w) = U (h.map q w) := by
    have hConj : op (read a h q) =
        U.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((h.map q).toContinuousLinearMap.comp
            U.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
      have hL := (frame a).coe_continuousLinearEquivAt_eq' (R := ℝ) hq
      have hEq : read a h q =
          (frame a).continuousLinearEquivAt ℝ q hq
            (show Y q from (h.map q).toContinuousLinearMap) := by
        change (frame a).continuousLinearMapAt ℝ q _ = _
        rw [← hL]
        rfl
      rw [hEq]
      exact H.frame_conjugation a q hq (show Y q from (h.map q).toContinuousLinearMap)
    rw [hConj]
    change U (h.map q (U.symm (U w))) = U (h.map q w)
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hFwd (w : E.Fiber q) :
      ‖h₁.map q w - h₂.map q w‖ ≤ Cop * ‖read a h₁ q - read a h₂ q‖ * ‖w‖ := by
    calc
      ‖h₁.map q w - h₂.map q w‖
        = ‖U (h₁.map q w - h₂.map q w)‖ := (U.norm_map _).symm
      _ = ‖op (read a h₁ q - read a h₂ q) (U w)‖ := by
          rw [map_sub, ← hOp h₁ w, ← hOp h₂ w]
          rfl
      _ ≤ ‖op (read a h₁ q - read a h₂ q)‖ * ‖U w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(ASDAdjoint.FrobeniusEnd.operatorEquiv V).toContinuousLinearMap
            (read a h₁ q - read a h₂ q)‖ * ‖w‖ := by
          rw [U.norm_map]
          rfl
      _ ≤ (Cop * ‖read a h₁ q - read a h₂ q‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            ((ASDAdjoint.FrobeniusEnd.operatorEquiv V).toContinuousLinearMap.le_opNorm _)
            (norm_nonneg w)
  have hIsom (h : ASDWeightedGauge.ContinuousGauge E) (w : E.Fiber q) :
      ‖h.map q w‖ = ‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg Complex.re (h.hermitian q w w)
  refine ⟨hFwd ξ, ?_⟩
  let w := (h₂.map q).symm ξ
  have hwNorm : ‖w‖ = ‖ξ‖ := by
    calc
      ‖w‖ = ‖h₂.map q w‖ := (hIsom h₂ w).symm
      _ = ‖ξ‖ := by simp [w]
  calc
    ‖(h₁.map q).symm ξ - (h₂.map q).symm ξ‖
      = ‖h₁.map q ((h₁.map q).symm ξ - w)‖ := (hIsom h₁ _).symm
    _ = ‖ξ - h₁.map q w‖ := by rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
    _ = ‖h₂.map q w - h₁.map q w‖ := by simp [w]
    _ = ‖h₁.map q w - h₂.map q w‖ := norm_sub_rev _ _
    _ ≤ Cop * ‖read a h₁ q - read a h₂ q‖ * ‖w‖ := hFwd w
    _ = Cop * ‖read a h₁ q - read a h₂ q‖ * ‖ξ‖ := by rw [hwNorm]

private def ExpectedContract : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  letI : MeasurableSpace M := borel M;
  let μ := S.measure;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let DE := S.nativeEnd;
  let m := S.order;
  let frame := fun (a : M) => trivializationAt X Y a;
  let Gauge := ASDWeightedGauge.ContinuousGauge E;
  let J := ASDWeightedGauge.PositiveJetSpace μ m;
  let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A DE m;
  let graph := ASDWeightedGauge.coreGraphMap E H S.atlas g μ A DE m;
  let pos := ASDWeightedGauge.positiveJetMap E H S.atlas g μ A DE m;
  let read := fun (a : M) (h : Gauge) (q : M) =>
    (frame a).continuousLinearMapAt ℝ q
      (show Y q from (h.map q).toContinuousLinearMap);
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let I : X := ofOp (ContinuousLinearMap.id ℂ V);
  let adj := fun a : X => ofOp (op a).adjoint;
  let trace := ASDAdjoint.FrobeniusEnd.trace V;
  let skew := fun a : X => (1/2 : ℝ) • (a - adj a);
  let removeTrace := fun a : X => a - (((trace a) / 2 : ℂ) • I);
  ∃ (P : X →L[ℝ] X) (R : X → X) (χ : ℝ → ℝ) (C : ℝ),
    (∀ a, P a = ((trace a).re / 2) • I + removeTrace (skew a)) ∧
    (∀ a, R a = (Real.sqrt (‖P a‖ ^ 2 + χ (‖P a‖ ^ 2)))⁻¹ • P a) ∧
    0 < C ∧ (∀ a b, ‖R a - R b‖ ≤ C * ‖a - b‖) ∧
    ∀ (center : ℕ → M) (U : ℕ → Set M),
      (∀ i, IsOpen (U i) ∧ U i ⊆ (frame (center i)).baseSet) →
      (⋃ i, U i) = (Set.univ : Set M) →
      ∀ (u : Gauge) (jets : J) (v : ℕ → Core) (raw : ℕ → ℕ → M → X),
      ∀ (ε δ : ℕ → ℝ), (∀ n, 0 ≤ ε n) → Tendsto ε atTop (nhds 0) →
        (∀ i, 0 ≤ δ i) → Summable δ →
        (∀ i n q, q ∈ U i → read (center i) ((graph (v n)).1) q = R (raw i n q)) →
        (∀ i, TendstoUniformlyOn (raw i) (read (center i) u) atTop (U i)) →
        (∀ n i (j : Fin m),
          eLpNorm (fun q : M => WithLp.ofLp (pos (v n)) j q - WithLp.ofLp jets j q)
            2 (μ.restrict (U i)) ≤ ENNReal.ofReal (ε n * δ i)) →
        (∀ n (j : Fin m),
          eLpNorm (fun q : M => WithLp.ofLp (pos (v n)) j q - WithLp.ofLp jets j q) 2 μ ≤
            ENNReal.ofReal (ε n * ∑' i, δ i)) ∧
        Tendsto (fun n => graph (v n)) atTop (nhds (u, jets)) ∧
        (u, jets) ∈ ASDWeightedGauge.GaugeJetSet E H S.atlas g μ A DE m

/-- Locally normalized smooth original gauges with summable chartwise positive-jet L²
errors converge in the original compact-open gauge topology and global positive-jet space,
yielding membership in the fixed `GaugeJetSet` closure. -/
theorem the_same_locally_normalized_original_gauges_converge_in_their_global_positive_jet_graph :
    ExpectedContract.{u} := by
  intro K disk ν omega S
  dsimp only
  let G := S.completion
  let M := ASDGeometry.Complement G
  let E := S.bundle
  let H := S.endGeometry
  let Y := ASDWeightedGauge.EndFiber E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : MeasurableSpace M := borel M
  let μ := S.measure
  let g := S.metricData.metric
  let A := S.reference.val.val
  let DE := S.nativeEnd
  let m := S.order
  let frame := fun (a : M) => trivializationAt X Y a
  let Gauge := ASDWeightedGauge.ContinuousGauge E
  let J := ASDWeightedGauge.PositiveJetSpace μ m
  let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A DE m
  let graph := ASDWeightedGauge.coreGraphMap E H S.atlas g μ A DE m
  let pos := ASDWeightedGauge.positiveJetMap E H S.atlas g μ A DE m
  let read := fun (a : M) (h : Gauge) (q : M) =>
    (frame a).continuousLinearMapAt ℝ q
      (show Y q from (h.map q).toContinuousLinearMap)
  have hParent :=
    OriginalASDEndGaugeHasItsSmoothGlobalNormalization.the_same_original_end_gauge_has_its_global_smooth_normalization_and_ordered_chain
  obtain ⟨P, _retract, R, χ, C, hP, _, _, _, _, _, hR, _, hC, hLip, _, _, hFix, _⟩ := hParent
  refine ⟨P, R, χ, C, hP, hR, hC, hLip, ?_⟩
  intro center U hU hCover u jets v raw ε δ hε0 hε hδ0 hδ hNorm hRaw hLoc
  let gn (n : ℕ) : Gauge := (graph (v n)).1
  have hUnif (i : ℕ) : TendstoUniformlyOn (fun n => read (center i) (gn n))
      (read (center i) u) atTop (U i) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have hRaw' := Metric.tendstoUniformlyOn_iff.mp (hRaw i) (η / C) (div_pos hη hC)
    filter_upwards [hRaw'] with n hn q hq
    have hSU : OriginalSU2 (read (center i) u q) :=
      originalGauge_read_is_SU2 S (center i) q ((hU i).2 hq) u
    have hFixU : R (read (center i) u q) = read (center i) u q := hFix _ hSU
    have hSmall : ‖raw i n q - read (center i) u q‖ < η / C := by
      have h := hn q hq
      change dist (read (center i) u q) (raw i n q) < η / C at h
      simpa only [dist_comm (read (center i) u q), dist_eq_norm] using h
    have hBound : ‖read (center i) (gn n) q - read (center i) u q‖ ≤
        C * ‖raw i n q - read (center i) u q‖ := by
      have hN : read (center i) (gn n) q = R (raw i n q) := hNorm i n q hq
      rw [hN]
      simpa only [hFixU] using hLip (raw i n q) (read (center i) u q)
    have hLt : C * ‖raw i n q - read (center i) u q‖ < η := by
      simpa only [mul_comm C] using (lt_div_iff₀ hC).mp hSmall
    simpa only [dist_comm (read (center i) u q), dist_eq_norm] using hBound.trans_lt hLt
  let Cop : ℝ := ‖(ASDAdjoint.FrobeniusEnd.operatorEquiv V).toContinuousLinearMap‖
  let B := ASDWeightedGauge.OriginalTotal E
  have hCompactOpen (φ : ℕ → ∀ q : M, E.Fiber q → E.Fiber q)
      (φ₀ : ∀ q : M, E.Fiber q → E.Fiber q)
      (F : ℕ → C(B, B)) (F₀ : C(B, B))
      (hF : ∀ n z, F n z = ⟨z.proj, φ n z.proj z.snd⟩)
      (hF₀ : ∀ z, F₀ z = ⟨z.proj, φ₀ z.proj z.snd⟩)
      (hDiff : ∀ i n q (ξ : E.Fiber q), q ∈ U i →
        ‖φ n q ξ - φ₀ q ξ‖ ≤
          Cop * ‖read (center i) (gn n) q - read (center i) u q‖ * ‖ξ‖) :
      Tendsto F atTop (𝓝 F₀) := by
    apply compactOpen_of_joint_limit
    intro z₀
    have hCoverMem : z₀.proj ∈ ⋃ i, U i := by rw [hCover]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hCoverMem
    let e := trivializationAt SU2Model E.Fiber z₀.proj
    have hzBase : z₀.proj ∈ e.baseSet :=
      FiberBundle.mem_baseSet_trivializationAt SU2Model E.Fiber z₀.proj
    have hF₀Src : F₀ z₀ ∈ e.source := by
      rw [e.mem_source, hF₀ z₀]
      exact hzBase
    obtain ⟨C₀, hC₀, hLocalNorm⟩ :=
      trivialization_local_norm_bound e (originalTotal_norm_continuous E)
        (EuclideanSpace.basisFun (Fin 2) ℂ 0) (by simp) z₀.proj hzBase
    have hProjTend : Tendsto (fun nz : ℕ × B => (F nz.1 nz.2).proj)
        (atTop ×ˢ 𝓝 z₀) (𝓝 (F₀ z₀).proj) := by
      have hEq1 : (fun nz : ℕ × B => (F nz.1 nz.2).proj) = fun nz => nz.2.proj := by
        funext nz; rw [hF]
      have hEq2 : (F₀ z₀).proj = z₀.proj := by rw [hF₀]
      rw [hEq1, hEq2]
      exact (FiberBundle.continuous_proj SU2Model E.Fiber).continuousAt.tendsto.comp tendsto_snd
    apply (e.tendsto_nhds_iff hF₀Src).mpr
    refine ⟨hProjTend, ?_⟩
    have hF₀Coord : Tendsto (fun nz : ℕ × B => (e (F₀ nz.2)).2)
        (atTop ×ˢ 𝓝 z₀) (𝓝 (e (F₀ z₀)).2) :=
      (((e.continuousAt hF₀Src).snd.comp F₀.continuous.continuousAt).tendsto).comp tendsto_snd
    have hDiffZero : Tendsto (fun nz : ℕ × B => (e (F nz.1 nz.2)).2 - (e (F₀ nz.2)).2)
        (atTop ×ˢ 𝓝 z₀) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      let Mz : ℝ := ‖z₀.snd‖ + 1
      have hMz : 0 < Mz := by positivity
      have hCop1 : 0 < Cop + 1 := by positivity
      have hDen : 0 < C₀ * (Cop + 1) * Mz := by positivity
      let δu : ℝ := η / (C₀ * (Cop + 1) * Mz)
      have hδu : 0 < δu := div_pos hη hDen
      have hN : ∀ᶠ n in atTop, ∀ q ∈ U i,
          ‖read (center i) (gn n) q - read (center i) u q‖ < δu := by
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hUnif i) δu hδu] with n hn q hq
        simpa only [dist_comm (read (center i) u q), dist_eq_norm] using hn q hq
      have hZ₁ : ∀ᶠ z : B in 𝓝 z₀, z.proj ∈ U i :=
        (FiberBundle.continuous_proj SU2Model E.Fiber).continuousAt ((hU i).1.mem_nhds hi)
      have hZ₂ : ∀ᶠ z : B in 𝓝 z₀,
          z.proj ∈ e.baseSet ∧ ∀ w : E.Fiber z.proj, ‖e.continuousLinearMapAt ℂ z.proj w‖ ≤ C₀ * ‖w‖ :=
        (FiberBundle.continuous_proj SU2Model E.Fiber).continuousAt hLocalNorm
      have hZ₃ : ∀ᶠ z : B in 𝓝 z₀, ‖z.snd‖ < Mz :=
        (originalTotal_norm_continuous E).continuousAt
          ((isOpen_Iio (a := Mz)).mem_nhds (show ‖z₀.snd‖ < Mz by dsimp [Mz]; linarith))
      have hZ : ∀ᶠ z : B in 𝓝 z₀,
          z.proj ∈ U i ∧ z.proj ∈ e.baseSet ∧
          (∀ w : E.Fiber z.proj, ‖e.continuousLinearMapAt ℂ z.proj w‖ ≤ C₀ * ‖w‖) ∧
          ‖z.snd‖ < Mz := by
        filter_upwards [hZ₁, hZ₂, hZ₃] with z h1 h2 h3
        exact ⟨h1, h2.1, h2.2, h3⟩
      filter_upwards [hN.prod_mk hZ] with nz hnz
      rcases hnz with ⟨hNnz, hUi, hBase, hTriv, hNormZ⟩
      change dist ((e (F nz.1 nz.2)).2 - (e (F₀ nz.2)).2) 0 < η
      rw [dist_zero_right]
      have hSub : (e (F nz.1 nz.2)).2 - (e (F₀ nz.2)).2 =
          e.continuousLinearMapAt ℂ nz.2.proj (φ nz.1 nz.2.proj nz.2.snd - φ₀ nz.2.proj nz.2.snd) := by
        rw [hF, hF₀, map_sub, e.continuousLinearMapAt_apply_of_mem ℂ hBase,
          e.continuousLinearMapAt_apply_of_mem ℂ hBase]
      rw [hSub]
      have hStep1 :
          ‖e.continuousLinearMapAt ℂ nz.2.proj (φ nz.1 nz.2.proj nz.2.snd - φ₀ nz.2.proj nz.2.snd)‖ ≤
          C₀ * ‖φ nz.1 nz.2.proj nz.2.snd - φ₀ nz.2.proj nz.2.snd‖ := hTriv _
      have hStep2 : ‖φ nz.1 nz.2.proj nz.2.snd - φ₀ nz.2.proj nz.2.snd‖ ≤
          Cop * ‖read (center i) (gn nz.1) nz.2.proj - read (center i) u nz.2.proj‖ * ‖nz.2.snd‖ :=
        hDiff i nz.1 nz.2.proj nz.2.snd hUi
      have hReadLt : ‖read (center i) (gn nz.1) nz.2.proj - read (center i) u nz.2.proj‖ < δu :=
        hNnz nz.2.proj hUi
      have hStep3 :
          Cop * ‖read (center i) (gn nz.1) nz.2.proj - read (center i) u nz.2.proj‖ * ‖nz.2.snd‖ ≤
          (Cop + 1) * ‖read (center i) (gn nz.1) nz.2.proj - read (center i) u nz.2.proj‖ * Mz := by
        have h1 : Cop * ‖read (center i) (gn nz.1) nz.2.proj - read (center i) u nz.2.proj‖ ≤
            (Cop + 1) * ‖read (center i) (gn nz.1) nz.2.proj - read (center i) u nz.2.proj‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        exact mul_le_mul h1 hNormZ.le (norm_nonneg _) (by positivity)
      have hStep4 :
          C₀ * ((Cop + 1) * ‖read (center i) (gn nz.1) nz.2.proj - read (center i) u nz.2.proj‖ * Mz) < η := by
        have hlt := mul_lt_mul_of_pos_left
          (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hReadLt hCop1) hMz) hC₀
        have hEqEta : C₀ * ((Cop + 1) * δu * Mz) = η := by
          dsimp [δu]
          field_simp [hC₀.ne', hCop1.ne', hMz.ne']
        rwa [hEqEta] at hlt
      exact (hStep1.trans (mul_le_mul_of_nonneg_left (hStep2.trans hStep3) hC₀.le)).trans_lt hStep4
    simpa only [sub_add_cancel, zero_add] using hDiffZero.add hF₀Coord
  have hGaugeLim : Tendsto gn atTop (𝓝 u) := by
    let evalPair := fun h : Gauge =>
      (ASDWeightedGauge.ContinuousGauge.forward E h, ASDWeightedGauge.ContinuousGauge.backward E h)
    have hInd : Topology.IsInducing evalPair := ⟨rfl⟩
    apply hInd.tendsto_nhds_iff.mpr
    refine (hCompactOpen
      (fun n q ξ => (gn n).map q ξ) (fun q ξ => u.map q ξ)
      (fun n => ASDWeightedGauge.ContinuousGauge.forward E (gn n))
      (ASDWeightedGauge.ContinuousGauge.forward E u)
      (fun _ _ => rfl) (fun _ => rfl)
      (fun i n q ξ hq => (originalGauge_fiber_diff_bounds S (center i) q ((hU i).2 hq) (gn n) u ξ).1)).prodMk_nhds ?_
    exact hCompactOpen
      (fun n q ξ => ((gn n).map q).symm ξ) (fun q ξ => (u.map q).symm ξ)
      (fun n => ASDWeightedGauge.ContinuousGauge.backward E (gn n))
      (ASDWeightedGauge.ContinuousGauge.backward E u)
      (fun _ _ => rfl) (fun _ => rfl)
      (fun i n q ξ hq => (originalGauge_fiber_diff_bounds S (center i) q ((hU i).2 hq) (gn n) u ξ).2)
  have hGlob : ∀ n (j : Fin m),
      eLpNorm (fun q : M => WithLp.ofLp (pos (v n)) j q - WithLp.ofLp jets j q) 2 μ ≤
        ENNReal.ofReal (ε n * ∑' i, δ i) :=
    fun n j => global_eLpNorm_le_of_cover μ U hCover
      (fun q : M => WithLp.ofLp (pos (v n)) j q - WithLp.ofLp jets j q)
      ((Lp.aestronglyMeasurable (WithLp.ofLp (pos (v n)) j)).sub
        (Lp.aestronglyMeasurable (WithLp.ofLp jets j)))
      (ε n) (hε0 n) δ hδ0 hδ (fun i => hLoc n i j)
  have hJetLim : Tendsto (fun n => pos (v n)) atTop (𝓝 jets) :=
    positiveJet_tendsto_of_eLpNorm_bound (fun n => pos (v n)) jets
      (fun n => ε n * ∑' i, δ i)
      (fun n => mul_nonneg (hε0 n) (tsum_nonneg hδ0))
      (by simpa only [zero_mul] using hε.mul_const (∑' i, δ i))
      hGlob
  have hGraphLim : Tendsto (fun n => graph (v n)) atTop (𝓝 (u, jets)) :=
    hGaugeLim.prodMk_nhds hJetLim
  have hMem : (u, jets) ∈ ASDWeightedGauge.GaugeJetSet E H S.atlas g μ A DE m :=
    mem_closure_of_tendsto hGraphLim (Eventually.of_forall fun n => mem_range_self (v n))
  exact ⟨hGlob, hGraphLim, hMem⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDLocalNormalizedGaugesConvergeInTheirGlobalJetGraph
