import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Module
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 500000
open Set Filter Topology
open private boundedLinearODE_eq_exponential from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

namespace KnotHolonomy.ProofExecution20261113.OriginalOneAffineResponseSupportsTheTwoNormIteration

universe u v

/-- No completeness assumption on the image of j. The affine loss B is fixed
    for one input, and may be arbitrarily large from one input to the next. -/
theorem one_affine_response_supports_the_two_norm_iteration :
    ∀ {Z : Type u} {X : Type v}
      [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [NormedAddCommGroup X] [NormedSpace ℝ X]
      [CompleteSpace Z] (j : Z →L[ℝ] X) (F : Z → Z),
    Continuous F → ∀ ρ B : ℝ, 0 < ρ → 0 ≤ B →
    ‖j (F 0)‖ ≤ ρ/2 →
    (∀ u v, ‖j u‖ ≤ ρ → ‖j v‖ ≤ ρ →
      ‖j (F u) - j (F v)‖ ≤ ‖j u - j v‖/4) →
    (∀ u v, ‖j u‖ ≤ ρ → ‖j v‖ ≤ ρ →
      ‖F u - F v‖ ≤ ‖u-v‖/4 + B * (1 + ‖v‖) * ‖j u - j v‖) →
    ∃ u, F u = u ∧ ‖j u‖ ≤ ρ := by
  intro Z X _ _ _ _ _ j F hF ρ B hρ hB h0 hsmall hlarge
  let y : ℕ → Z := Nat.rec (motive := fun _ => Z) 0 (fun _ v => F v)
  have hy (n : ℕ) : y (n+1) = F (y n) := rfl
  have hy0 : y 0 = 0 := rfl
  have hj : ‖j 0‖ ≤ ρ := by simpa only [map_zero, norm_zero] using hρ.le
  have hlo (n : ℕ) : ‖j (y n)‖ ≤ ρ := by
    induction n with
    | zero => exact hj
    | succ n ih =>
      rw [hy]
      have h := hsmall (y n) 0 ih hj
      rw [map_zero, sub_zero] at h
      linarith only [h, h0, ih, hρ, norm_sub_norm_le (j (F (y n))) (j (F 0))]
  let M := 2 * (‖F 0‖ + B * ρ)
  have hM : 0 ≤ M := by unfold M; positivity
  have hhi (n : ℕ) : ‖y n‖ ≤ M := by
    induction n with
    | zero => rw [hy0, norm_zero]; exact hM
    | succ n ih =>
      rw [hy]
      have h := hlarge (y n) 0 (hlo n) hj
      simp only [sub_zero, map_zero, norm_zero, add_zero, mul_one] at h
      have hg := mul_le_mul_of_nonneg_left (hlo n) hB
      have he : M = 2 * (‖F 0‖ + B * ρ) := rfl
      linarith only [h, ih, hg, he, hM, norm_sub_norm_le (F (y n)) (F 0)]
  let C := 4 * (B * (1+M))
  have hC : 0 ≤ C := by unfold C; positivity
  let D := fun n : ℕ => ‖y n - y (n+1)‖ + C * ‖j (y n) - j (y (n+1))‖
  have hstep (n : ℕ) : D (n+1) ≤ D n * (1/2:ℝ) := by
    have hl := mul_le_mul_of_nonneg_left (hsmall (y n) (y (n+1)) (hlo n) (hlo (n+1))) hC
    have hh := hlarge (y n) (y (n+1)) (hlo n) (hlo (n+1))
    have hc : B * (1 + ‖y (n+1)‖) ≤ B * (1 + M) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (hhi (n+1))) hB
    have hx := mul_le_mul_of_nonneg_right hc (norm_nonneg (j (y n) - j (y (n+1))))
    change ‖F (y n) - F (y (n+1))‖ + C * ‖j (F (y n)) - j (F (y (n+1)))‖ ≤
      (‖y n - y (n+1)‖ + C * ‖j (y n) - j (y (n+1))‖) * (1/2:ℝ)
    unfold C at hl ⊢
    linarith only [hl, hh, hx, norm_nonneg (y n - y (n+1))]
  have hg (n : ℕ) : D n ≤ D 0 * (1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact (hstep n).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have hcy : CauchySeq y := by
    apply cauchySeq_of_le_geometric (1/2:ℝ) (D 0) (by norm_num)
    intro n
    rw [dist_eq_norm]
    exact (le_add_of_nonneg_right (mul_nonneg hC (norm_nonneg _))).trans (hg n)
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hcy
  refine ⟨u,?_,le_of_tendsto ((j.continuous.tendsto u).comp hu).norm
    (Eventually.of_forall hlo)⟩
  have hf : Tendsto (fun n => F (y n)) atTop (𝓝 (F u)) := (hF.tendsto u).comp hu
  have hs : Tendsto (fun n => y (n+1)) atTop (𝓝 u) :=
    hu.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hf hs

section

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Intertwining does not require commutation of the two operator algebras. -/
private theorem exp_map (A : E →L[ℝ] E) (B : F →L[ℝ] F) (L : E →L[ℝ] F)
    (hL : ∀ x, L (A x) = B (L x)) (x : E) :
    L (NormedSpace.exp A x) = NormedSpace.exp B (L x) := by
  let r := fun t : ℝ => L (NormedSpace.exp (t • A) x)
  have hr (t : ℝ) : HasDerivAt r (B (r t)) t := by
    have hd := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)
    refine (L.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
    simp only [map_zero, add_zero]
    exact hL _
  simpa [r, NormedSpace.exp_zero]
    using boundedLinearODE_eq_exponential B r hr 1

private def block (K : E →L[ℝ] E) : E × E →L[ℝ] E × E :=
  (ContinuousLinearMap.inl ℝ E E).comp
    (K.comp (ContinuousLinearMap.fst ℝ E E) + ContinuousLinearMap.snd ℝ E E)

omit [CompleteSpace E] in
private theorem block_apply (K : E →L[ℝ] E) (p : E × E) :
    block K p = (K p.1 + p.2, 0) := rfl

private def response (K : E →L[ℝ] E) : E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E E).comp
    ((NormedSpace.exp (block K)).comp (ContinuousLinearMap.inr ℝ E E))

private def tail (K : E →L[ℝ] E) : E →L[ℝ] E := response K - 1

private theorem response_zero : response (0 : E →L[ℝ] E) = 1 := by
  ext x
  let r := fun t : ℝ => (t • x, x)
  have hr (t : ℝ) : HasDerivAt r (block 0 (r t)) t := by
    refine (((hasDerivAt_id' t).smul_const x).prodMk (hasDerivAt_const t x)).congr_deriv ?_
    simp [r, block_apply]
  have h := boundedLinearODE_eq_exponential (block 0) r hr 1
  change (NormedSpace.exp (block 0) (0,x)).1 = x
  rw [one_smul, show r 0 = (0,x) by simp [r]] at h
  rw [← h]
  simp [r]

private theorem tail_zero : tail (0 : E →L[ℝ] E) = 0 := by
  rw [tail, response_zero, sub_self]

/-- Defined and smooth on every bounded operator, with no smallness of dξ. -/
private theorem tail_smooth : ContDiff ℝ 1 (tail (E := E)) := by
  have hA : ContDiff ℝ 1 (block (E := E)) := by
    unfold block
    exact contDiff_const.clm_comp ((contDiff_id.clm_comp contDiff_const).add contDiff_const)
  have he : ContDiff ℝ 1 (NormedSpace.exp :
      (E × E →L[ℝ] E × E) → (E × E →L[ℝ] E × E)) :=
    (show AnalyticOnNhd ℝ (NormedSpace.exp :
      (E × E →L[ℝ] E × E) → (E × E →L[ℝ] E × E)) Set.univ from
      fun x _ => NormedSpace.exp_analytic x).contDiff
  unfold tail response
  exact (contDiff_const.clm_comp ((he.comp hA).clm_comp contDiff_const)).sub contDiff_const

private theorem tail_local :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ K J : E →L[ℝ] E, ‖K‖ ≤ r → ‖J‖ ≤ r →
        ‖tail K - tail J‖ ≤ C * ‖K - J‖ := by
  obtain ⟨K,s,hs,hK⟩ :=
    ((tail_smooth (E := E)).contDiffAt (x := 0)).exists_lipschitzOnWith
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r/2,(K:ℝ)+1,by positivity,by positivity,?_⟩
  intro A B hA hB
  have hA' : A ∈ s := hsub (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  have hB' : B ∈ s := hsub (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  have h := hK.dist_le_mul A hA' B hB'
  rw [dist_eq_norm, dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _))

/-- L is the original map multiplying by φ and dropping one derivative. -/
private theorem tail_map (K : E →L[ℝ] E) (J : F →L[ℝ] F) (L : E →L[ℝ] F)
    (h : ∀ u, L (K u) = J (L u)) (u : E) :
    L (tail K u) = tail J (L u) := by
  let D : E × E →L[ℝ] F × F :=
    (L.comp (ContinuousLinearMap.fst ℝ E E)).prod
      (L.comp (ContinuousLinearMap.snd ℝ E E))
  have hD (p : E × E) : D (block K p) = block J (D p) := by
    change (L (K p.1 + p.2), L 0) = (J (L p.1) + L p.2, 0)
    rw [map_add, map_zero, h]
  have he := exp_map (block K) (block J) D hD (0,u)
  rw [show D (0,u) = (0,L u) by change (L 0, L u) = _; rw [map_zero]] at he
  change L (response K u - u) = response J (L u) - L u
  rw [map_sub]
  exact congrArg (fun v : F × F => v.1 - L u) he

/-- The exact affine high exponential, including the negative derivative. -/
private theorem affine_response (K : E →L[ℝ] E) (d a : E)
    (H : E × ℝ →L[ℝ] E × ℝ)
    (h : ∀ p, H p = (K p.1 - p.2 • d, 0)) :
    (NormedSpace.exp H (a,1)).1 =
      a + (K a - d) + tail K (K a - d) := by
  let p := K a - d
  let c := ContinuousLinearMap.snd ℝ E ℝ
  let L : E × ℝ →L[ℝ] E × E :=
    (ContinuousLinearMap.fst ℝ E ℝ - c.smulRight a).prod (c.smulRight p)
  have hc (v : E × ℝ) : c (H v) = (0 : ℝ →L[ℝ] ℝ) (c v) := by
    rw [h]
    rfl
  have he := exp_map H 0 c hc (a,1)
  rw [NormedSpace.exp_zero] at he
  have hsecond : (NormedSpace.exp H (a,1)).2 = 1 := he
  have hL (v : E × ℝ) : L (H v) = block K (L v) := by
    rw [h]
    change ((K v.1 - v.2 • d) - (0:ℝ) • a, (0:ℝ) • p) =
      (K (v.1 - v.2 • a) + v.2 • p, 0)
    rw [zero_smul, zero_smul, map_sub, map_smul]
    apply Prod.ext
    · dsimp only [p]
      (module)
    · rfl
  have hl := exp_map H (block K) L hL (a,1)
  rw [show L (a,1) = (0,p) by
    change (a - (1:ℝ) • a, (1:ℝ) • p) = _
    rw [one_smul, one_smul, sub_self]] at hl
  have hfirst := congrArg Prod.fst hl
  change (NormedSpace.exp H (a,1)).1 - (NormedSpace.exp H (a,1)).2 • a =
    response K p at hfirst
  rw [hsecond, one_smul] at hfirst
  change _ = a + p + (response K p - p)
  rw [← hfirst]
  abel

end

section

variable {Z : Type u} {X : Type v}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniform lower Lipschitz control is enough to compare actual fixed points
    of two *different* high Picard maps. -/
private theorem compare_fixed_points (j : Z →L[ℝ] X) (F G : Z → Z) (u v : Z)
    (hu : F u = u) (hv : G v = v)
    (h : ‖j (F u) - j (F v)‖ ≤ ‖j u - j v‖/4)
    (ε : ℝ) (he : ‖j (F v) - j (G v)‖ ≤ ε) :
    ‖j u - j v‖ ≤ 2 * ε := by
  rw [hu] at h
  rw [hv] at he
  have ht := dist_triangle (j u) (j (F v)) (j v)
  simp only [dist_eq_norm] at ht
  linarith only [h, he, ht, norm_nonneg (j u - j v)]

end

section

  universe e₁ f₁

variable {E : Type e₁} {F : Type f₁} {Z : Type u} {X : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private def force (K J : E →L[ℝ] E) (a b d : E) : E :=
  b + K b + J (K a - d)

private theorem force_zero (a b : E) : force 0 0 a b 0 = b := by simp [force]

private theorem force_map (L : E →L[ℝ] F) (K J : E →L[ℝ] E) (K' J' : F →L[ℝ] F)
    (hK : ∀ v, L (K v) = K' (L v)) (hJ : ∀ v, L (J v) = J' (L v))
    (a b d : E) :
    L (force K J a b d) = force K' J' (L a) (L b) (L d) := by
  simp only [force, map_add, map_sub, hK, hJ]

private theorem diff_input (K J : E →L[ℝ] E) (a c anchor d : E)
    (m : ℝ) (hm : 0 ≤ m) (hK : ‖K‖ ≤ m) (hJ : ‖J‖ ≤ m) :
    ‖force K J a (a - anchor) d - force K J c (c - anchor) d‖ ≤
      (1 + m + m^2) * ‖a-c‖ := by
  have he : force K J a (a-anchor) d - force K J c (c-anchor) d =
      (a-c) + K (a-c) + J (K (a-c)) := by
    simp only [force, map_sub]
    abel
  have hk : ‖K (a-c)‖ ≤ m * ‖a-c‖ :=
    (K.le_opNorm _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  have hj : ‖J (K (a-c))‖ ≤ m * (m * ‖a-c‖) :=
    (J.le_opNorm _).trans (mul_le_mul hJ hk (norm_nonneg _) hm)
  rw [he]
  calc
    _ ≤ ‖a-c‖ + ‖K (a-c)‖ + ‖J (K (a-c))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖a-c‖ + m*‖a-c‖ + m*(m*‖a-c‖) :=
      add_le_add (add_le_add le_rfl hk) hj
    _ = _ := by ring

private theorem diff_unknown (K J K' J' : E →L[ℝ] E) (a b d e : E)
    (m t : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hK' : ‖K'‖ ≤ m) (hJ : ‖J‖ ≤ m)
    (hK : ‖K-K'‖ ≤ t) (hJ' : ‖J-J'‖ ≤ t) :
    ‖force K J a b d - force K' J' a b e‖ ≤
      t * (‖b‖ + 2*m*‖a‖ + ‖e‖) + m * ‖d-e‖ := by
  have he : force K J a b d - force K' J' a b e =
      (K-K') b + J ((K-K') a - (d-e)) + (J-J') (K' a-e) := by
    simp only [force, _root_.sub_apply, map_sub]
    abel
  have h₁ (v : E) : ‖(K-K') v‖ ≤ t * ‖v‖ :=
    ((K-K').le_opNorm _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  have h₂ : ‖J ((K-K') a - (d-e))‖ ≤ m * (t*‖a‖ + ‖d-e‖) :=
    (J.le_opNorm _).trans (mul_le_mul hJ
      ((norm_sub_le _ _).trans (add_le_add (h₁ _) le_rfl)) (norm_nonneg _) hm)
  have h₃ : ‖(J-J') (K' a-e)‖ ≤ t * (m*‖a‖ + ‖e‖) := by
    have hk : ‖K' a‖ ≤ m * ‖a‖ :=
      (K'.le_opNorm _).trans (mul_le_mul_of_nonneg_right hK' (norm_nonneg _))
    exact ((J-J').le_opNorm _).trans (mul_le_mul hJ'
      ((norm_sub_le _ _).trans (add_le_add hk le_rfl)) (norm_nonneg _) ht)
  rw [he]
  calc
    _ ≤ t * ‖b‖ + m * (t*‖a‖ + ‖d-e‖) + t * (m*‖a‖ + ‖e‖) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (h₁ b) h₂)) h₃)
    _ = _ := by ring

/-- This holds both on the high one-forms and on the unweighted physical
    one-forms. The small radius is *always* measured by j. -/
private def OpBounds (j : Z →L[ℝ] X) (K J : Z → E →L[ℝ] E) (r C : ℝ) : Prop :=
  ∀ u v, ‖j u‖ ≤ r → ‖j v‖ ≤ r →
    ‖K u‖ ≤ C * ‖j u‖ ∧ ‖J u‖ ≤ C * ‖j u‖ ∧
    ‖K u - K v‖ ≤ C * ‖j u - j v‖ ∧ ‖J u - J v‖ ≤ C * ‖j u - j v‖

private theorem opBounds_mono {j : Z →L[ℝ] X} {K J : Z → E →L[ℝ] E} {r C r' C' : ℝ}
    (h : OpBounds j K J r C) (hr : r' ≤ r) (hc : C ≤ C') : OpBounds j K J r' C' := by
  intro u v hu hv
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h u v (hu.trans hr) (hv.trans hr)
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)),
    h₂.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)),
    h₃.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)),
    h₄.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩

private theorem force_diff (j : Z →L[ℝ] X) (K J : Z → E →L[ℝ] E)
    {ρ C : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (h : OpBounds j K J ρ C)
    (a b d e : E) (u v : Z) (hu : ‖j u‖ ≤ ρ) (hv : ‖j v‖ ≤ ρ) :
    ‖force (K u) (J u) a b d - force (K v) (J v) a b e‖ ≤
      C*‖j u - j v‖ * (‖b‖ + 2*(C*ρ)*‖a‖ + ‖e‖) + C*ρ * ‖d-e‖ := by
  obtain ⟨_,hJ,hK,hJ'⟩ := h u v hu hv
  exact diff_unknown _ _ _ _ _ _ _ _ _ _ (mul_nonneg hC hρ) (mul_nonneg hC (norm_nonneg _))
    ((h v u hv hu).1.trans (mul_le_mul_of_nonneg_left hv hC))
    (hJ.trans (mul_le_mul_of_nonneg_left hu hC)) hK hJ'

private theorem force_diff_input (j : Z →L[ℝ] X) (K J : Z → E →L[ℝ] E)
    {ρ C : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (h : OpBounds j K J ρ C)
    (a c anchor d : E) (u : Z) (hu : ‖j u‖ ≤ ρ) :
    ‖force (K u) (J u) a (a-anchor) d - force (K u) (J u) c (c-anchor) d‖ ≤
      (1+C*ρ+(C*ρ)^2) * ‖a-c‖ := by
  obtain ⟨h₁,h₂,_⟩ := h u u hu hu
  exact diff_input _ _ _ _ _ _ _ (mul_nonneg hC hρ)
    (h₁.trans (mul_le_mul_of_nonneg_left hu hC))
    (h₂.trans (mul_le_mul_of_nonneg_left hu hC))

/-- The scalar row at the actual exponential endpoint is affine in K.
    Here G is the high W inverse *already precomposed with P*. -/
private theorem affine_row.{y₁} {Y : Type y₁} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : E →L[ℝ] E) (Γ : E →L[ℝ] Y) (d : Z →L[ℝ] E) (G : E →L[ℝ] Z)
    (hG : ∀ w, Γ (P (d (G w))) = Γ (P w))
    (K J : E →L[ℝ] E) (a anchor r : E) (u : Z)
    (he : r = a + (K a - d u) + J (K a - d u))
    (hu : G (force K J a (a - anchor) (d u)) = u) :
    Γ (P r) = Γ (P (anchor + K anchor)) := by
  let w := force K J a (a-anchor) (d u)
  have hg := hG w
  rw [show G w = u from hu] at hg
  have h : r = (anchor + K anchor) + w - d u := by
    rw [he]
    simp only [w, force, map_sub]
    abel
  rw [h, map_sub, map_add, map_sub, map_add, hg, add_sub_cancel_right]

end

private theorem checkedExpected :
  ∀ {Z : Type u} {X : Type v}
      [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [NormedAddCommGroup X] [NormedSpace ℝ X]
      [CompleteSpace Z] (j : Z →L[ℝ] X) (F : Z → Z),
    Continuous F → ∀ ρ B : ℝ, 0 < ρ → 0 ≤ B →
    ‖j (F 0)‖ ≤ ρ/2 →
    (∀ u v, ‖j u‖ ≤ ρ → ‖j v‖ ≤ ρ →
      ‖j (F u) - j (F v)‖ ≤ ‖j u - j v‖/4) →
    (∀ u v, ‖j u‖ ≤ ρ → ‖j v‖ ≤ ρ →
      ‖F u - F v‖ ≤ ‖u-v‖/4 + B * (1 + ‖v‖) * ‖j u - j v‖) →
    ∃ u, F u = u ∧ ‖j u‖ ≤ ρ := one_affine_response_supports_the_two_norm_iteration.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalOneAffineResponseSupportsTheTwoNormIteration
