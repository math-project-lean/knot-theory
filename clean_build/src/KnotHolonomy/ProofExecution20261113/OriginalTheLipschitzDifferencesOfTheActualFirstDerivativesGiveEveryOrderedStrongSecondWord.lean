import KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Rademacher

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal NNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets E4)
set_option maxHeartbeats 512000000
set_option maxRecDepth 101000
set_option synthInstance.maxHeartbeats 3700000
set_option synthInstance.maxSize 4600

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLipschitzDifferencesOfTheActualFirstDerivativesGiveEveryOrderedStrongSecondWord

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {U : Set E4} {K : ℝ≥0} {b : E4 → F}

private abbrev vol (U : Set E4) := (volume : Measure E4).restrict U
private def axis (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private def row (b : E4 → F) (i : Fin 4) (x : E4) := fderiv ℝ b x (axis i)

private theorem aeDiff (o : IsOpen U) (hb : LipschitzOnWith K b U) :
    ∀ᵐ x ∂vol U, DifferentiableAt ℝ b x := by
  filter_upwards [hb.ae_differentiableWithinAt (μ := volume) o.measurableSet,
    ae_restrict_mem (μ := volume) o.measurableSet] with x hd hx
  exact hd.differentiableAt (o.mem_nhds hx)

private theorem scalarTest (o : IsOpen U) (hb : LipschitzOnWith K b U)
    (v : E4 → F) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ U) (i : Fin 4) (u : F) :
    (∫ x, inner ℝ (row b i x) u * inner ℝ u (v x) ∂vol U) =
      -(∫ x, inner ℝ (b x) u * inner ℝ u (row v i x) ∂vol U) := by
  let A := innerSL ℝ u
  let g := A ∘ v
  have gC : ContDiff ℝ ∞ g := A.contDiff.comp hv
  have gK : HasCompactSupport g := hc.comp_left (map_zero A)
  obtain ⟨_, hg⟩ := ContDiff.lipschitzWith_of_hasCompactSupport gK gC (by simp)
  obtain ⟨a, ha, eq⟩ := (A.lipschitzWith.comp_lipschitzOnWith hb).extend_real
  have dg (x : E4) : lineDeriv ℝ g x (-axis i) = -inner ℝ u (row v i x) := by
    have h := (A.hasFDerivAt.comp x
      ((hv.differentiable (by simp) x).hasFDerivAt)).hasLineDerivAt (-axis i)
    rw [show lineDeriv ℝ g x (-axis i) = _ from h.lineDeriv,
      map_neg]
    rfl
  have main := ha.integral_lineDeriv_mul_eq (μ := volume) hg gK (axis i)
  have left : (∫ x, lineDeriv ℝ a x (axis i) * g x ∂vol U) =
      ∫ x, lineDeriv ℝ a x (axis i) * g x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h : v x = 0 := image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)
    simp [g, h]
  have right : (∫ x, lineDeriv ℝ g x (-axis i) * a x ∂vol U) =
      ∫ x, lineDeriv ℝ g x (-axis i) * a x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hn : x ∉ tsupport (row v i) := fun h =>
      hx (hs (tsupport_fderiv_apply_subset (f := v) ℝ (axis i) h))
    have h : row v i x = 0 := image_eq_zero_of_notMem_tsupport hn
    simp [dg, h]
  rw [← left, ← right] at main
  refine Eq.trans ?_ (main.trans ?_)
  · apply integral_congr_ae
    filter_upwards [aeDiff o hb, ae_restrict_mem (μ := volume) o.measurableSet] with x hd hx
    have e : a =ᶠ[𝓝 x] A ∘ b := by
      filter_upwards [o.mem_nhds hx] with z hz using (eq hz).symm
    have da : lineDeriv ℝ a x (axis i) = inner ℝ u (row b i x) :=
      e.lineDeriv_eq.trans ((A.hasFDerivAt.comp x hd.hasFDerivAt).hasLineDerivAt (axis i)).lineDeriv
    rw [da, real_inner_comm (row b i x) u]
    rfl
  · rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) o.measurableSet] with x hx
    have ea : a x = inner ℝ u (b x) := (eq hx).symm
    rw [dg, ea, neg_mul, mul_comm, real_inner_comm (b x) u]

private theorem weakTest (o : IsOpen U) (hb : LipschitzOnWith K b U)
    (v : E4 → F) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ U) (i : Fin 4)
    (h0 : MemLp b 2 (vol U)) (h1 : MemLp (row b i) 2 (vol U)) :
    (∫ x, inner ℝ (row b i x) (v x) ∂vol U) =
      -(∫ x, inner ℝ (b x) (row v i x) ∂vol U) := by
  let B := stdOrthonormalBasis ℝ F
  have v0 : MemLp v 2 (vol U) := hv.continuous.memLp_of_hasCompactSupport hc
  have v1 : MemLp (row v i) 2 (vol U) :=
    ((hv.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (axis i))
  have sum (p q : E4 → F) (hp : MemLp p 2 (vol U)) (hq : MemLp q 2 (vol U)) :
      (∫ x, inner ℝ (p x) (q x) ∂vol U) =
        ∑ j, ∫ x, inner ℝ (p x) (B j) * inner ℝ (B j) (q x) ∂vol U := by
    refine Eq.trans (b := ∫ x, ∑ j, inner ℝ (p x) (B j) * inner ℝ (B j) (q x) ∂vol U)
      (integral_congr_ae (.of_forall fun x => (B.sum_inner_mul_inner (p x) (q x)).symm)) ?_
    apply integral_finsetSum
    intro j _
    exact (hp.inner_const (𝕜 := ℝ) (B j)).integrable_mul (hq.const_inner (𝕜 := ℝ) (B j))
  rw [sum _ _ h1 v0, sum _ _ h0 v1, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => scalarTest o hb v hv hc hs i (B j)

omit [FiniteDimensional ℝ F] in
private theorem eval_le (A : E4 →L[ℝ] F) (i : Fin 4) :
    ‖A (axis i)‖ ≤ ‖A‖ := by
  simpa only [axis, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] using A.le_opNorm (axis i)

private theorem rowLp (o : IsOpen U) [IsFiniteMeasure (vol U)]
    (hb : LipschitzOnWith K b U) (i : Fin 4) : MemLp (row b i) 2 (vol U) := by
  let _ : MeasurableSpace F := borel F
  let _ : BorelSpace F := ⟨rfl⟩
  have hm : Measurable (row b i) := measurable_fderiv_apply_const ℝ b (axis i)
  apply MemLp.of_bound hm.aestronglyMeasurable (K : ℝ)
  filter_upwards [ae_restrict_mem (μ := volume) o.measurableSet] with x hx
  exact (eval_le (fderiv ℝ b x) i).trans (norm_fderiv_le_of_lipschitzOn ℝ (o.mem_nhds hx) hb)

omit [FiniteDimensional ℝ F] in
private theorem rowLip {d : E4 → E4 →L[ℝ] F}
    (h : ∀ x ∈ U, ∀ z ∈ U, ‖d x - d z‖ ≤ (K : ℝ) * dist x z) (i : Fin 4) :
    LipschitzOnWith K (fun x => d x (axis i)) U := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx z hz
  rw [dist_eq_norm]
  exact (eval_le (d x - d z) i).trans (h x hx z hz)

private theorem diffBound {c : E4 → F} {L : ℝ≥0} (o : IsOpen U)
    (hb : LipschitzOnWith K b U) (hc : LipschitzOnWith L c U)
    {δ : ℝ≥0} (h : LipschitzOnWith δ (fun x => b x - c x) U) (i : Fin 4) :
    ∀ᵐ x ∂vol U, ‖row b i x - row c i x‖ ≤ (δ : ℝ) := by
  filter_upwards [aeDiff o hb, aeDiff o hc, ae_restrict_mem (μ := volume) o.measurableSet]
    with x h1 h2 hx
  have d := norm_fderiv_le_of_lipschitzOn ℝ (o.mem_nhds hx) h
  rw [fderiv_fun_sub h1 h2] at d
  exact (eval_le (fderiv ℝ b x - fderiv ℝ c x) i).trans d

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem cauchyBound {μ : Measure E4} [IsFiniteMeasure μ]
    (a : ℕ → Lp F 2 μ) (p : ℕ → E4 → F)
    (ha : ∀ n, ⇑(a n) =ᵐ[μ] p n)
    (h : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      ∀ᵐ x ∂μ, ‖p n x - p m x‖ ≤ δ) :
    CauchySeq a := by
  rw [Metric.cauchySeq_iff]
  intro ε he
  let C : ℝ := (measureUnivNNReal μ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹
  have hc : 0 ≤ C := by unfold C; positivity
  let δ := ε / (C + 1)
  have hd : 0 < δ := div_pos he (by linarith)
  obtain ⟨N, hN⟩ := h δ hd
  refine ⟨N, fun n hn m hm => ?_⟩
  rw [dist_eq_norm]
  have hδ : (C + 1) * δ = ε := mul_div_cancel₀ ε (by linarith : C + 1 ≠ 0)
  refine lt_of_le_of_lt (Lp.norm_le_of_ae_bound hd.le ?_) ?_
  · filter_upwards [Lp.coeFn_sub (a n) (a m), ha n, ha m, hN n hn m hm] with x e en em hx
    rwa [e, Pi.sub_apply, en, em]
  · change C * δ < ε
    linarith

private def field (b : E4 → F) : List (Fin 4) → E4 → F
  | [] => b
  | [j] => row b j
  | [i,j] => row (row b j) i
  | _ => fun _ => 0

end

theorem cauchy_in_value_and_first_derivative_with_cauchy_lipschitz_differences_gives_both_actual_strong_weak_orders :
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (y : E4) (r : ℝ), 0 < r →
    let U := Metric.ball y r
    let μ := (volume : Measure E4).restrict U
    ∀ (raw f : ℕ → E4 → F),
    let D := fun n => fderiv ℝ (f n)
    let bounds := fun (b : E4 → F) (d : E4 → E4 →L[ℝ] F) (L : ℝ) =>
      (∀ x ∈ U, ‖b x‖ ≤ L ∧ ‖d x‖ ≤ L) ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖d x - d y‖ ≤ L * dist x y
    (∀ n, f n =ᵐ[μ] raw n) →
    (∀ n, ∀ x ∈ U, DifferentiableAt ℝ (f n) x) →
    (∀ n, ∃ L : ℝ, 0 < L ∧ bounds (f n) (D n) L) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      bounds (fun x => f n x - f m x) (fun x => D n x - D m x) ε) →
    ∃ v : ℕ → List (Fin 4) → Lp F 2 μ,
      (∀ n, OrderedWeakJets U 2 (v n) ∧ ((fun x => v n [] x) =ᵐ[μ] raw n) ∧
        ∀ j, (fun x => v n [j] x) =ᵐ[μ] fun x => D n x (EuclideanSpace.single j (1 : ℝ))) ∧
      ∀ l : List (Fin 4), l.length ≤ 2 → CauchySeq (fun n => v n l) := by
  intro F _ _ _ y r _ U μ raw f D bounds hraw hd hB hC
  have o : IsOpen U := Metric.isOpen_ball
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  choose L hL h using hB
  let K (n : ℕ) : ℝ≥0 := ⟨L n, (hL n).le⟩
  have lip (n : ℕ) : LipschitzOnWith (K n) (f n) U := by
    apply (convex_ball y r).lipschitzOnWith_of_nnnorm_fderiv_le (hd n)
    intro x hx
    exact NNReal.coe_le_coe.mp (((h n).1 x hx).2 : ‖D n x‖ ≤ (K n : ℝ))
  have lip1 (n : ℕ) (j : Fin 4) : LipschitzOnWith (K n) (row (f n) j) U :=
    rowLip (d := D n) (K := K n) (h n).2 j
  have mem (n : ℕ) (w : List (Fin 4)) : MemLp (field (f n) w) 2 μ := by
    match w with
    | [] =>
      apply MemLp.of_bound ((lip n).continuousOn.aestronglyMeasurable o.measurableSet) (L n)
      filter_upwards [ae_restrict_mem (μ := volume) o.measurableSet] with x hx
      exact ((h n).1 x hx).1
    | [j] => exact rowLp o (lip n) j
    | [i,j] => exact rowLp o (lip1 n j) i
    | _ :: _ :: _ :: _ => exact MemLp.zero'
  let a (n : ℕ) (w : List (Fin 4)) := (mem n w).toLp (field (f n) w)
  have ae (n : ℕ) (w : List (Fin 4)) : ⇑(a n w) =ᵐ[μ] field (f n) w :=
    (mem n w).coeFn_toLp
  refine ⟨a, ?_, ?_⟩
  · intro n
    refine ⟨?_, (ae n []).trans (hraw n), fun j => ae n [j]⟩
    intro w i hw v hv hc hs
    have t : (∫ x, inner ℝ (field (f n) (i :: w) x) (v x) ∂μ) =
        -(∫ x, inner ℝ (field (f n) w x) (row v i x) ∂μ) := by
      match w with
      | [] => exact weakTest o (lip n) v hv hc hs i (mem n []) (mem n [i])
      | [j] => exact weakTest o (lip1 n j) v hv hc hs i (mem n [j]) (mem n [i,j])
      | _ :: _ :: _ => simp at hw
    refine Eq.trans ?_ (t.trans ?_)
    · apply integral_congr_ae
      filter_upwards [ae n (i :: w)] with x hx
      rw [hx]
    · apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [ae n w] with x hx
      rw [hx]
      rfl
  · intro w _
    apply cauchyBound _ (fun n => field (f n) w) (fun n => ae n w)
    intro δ hδ
    obtain ⟨N, hn⟩ := hC δ hδ
    refine ⟨N, fun n hN m hM => ?_⟩
    have bound := hn n hN m hM
    match w with
    | [] =>
      filter_upwards [ae_restrict_mem (μ := volume) o.measurableSet] with x hx
      exact (bound.1 x hx).1
    | [j] =>
      filter_upwards [ae_restrict_mem (μ := volume) o.measurableSet] with x hx
      exact (eval_le (D n x - D m x) j).trans (bound.1 x hx).2
    | [i,j] =>
      have e : LipschitzOnWith (⟨δ, hδ.le⟩ : ℝ≥0)
          (fun x => row (f n) j x - row (f m) j x) U :=
        rowLip (d := fun x => D n x - D m x) (K := ⟨δ, hδ.le⟩) bound.2 j
      exact diffBound o (lip1 n j) (lip1 m j) e i
    | _ :: _ :: _ :: _ =>
      exact .of_forall fun x => by simpa [field] using hδ.le


end KnotHolonomy.ProofExecution20261113.OriginalTheLipschitzDifferencesOfTheActualFirstDerivativesGiveEveryOrderedStrongSecondWord
