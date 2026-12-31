import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothColorSequenceRealizesTheActualClassicalFirstValuesAndEveryLocalWeakWord
import KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise
open OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation (axisOrdered)
open OriginalOneSmoothColorSequenceRealizesTheActualClassicalFirstValuesAndEveryLocalWeakWord OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
set_option maxHeartbeats 1250000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothMatrixSequenceKeepsAllLocalWordsAndTheTrueFirstRowsOnTheSameClosedBall

private theorem matrixRead :
    ∃ (L : Matrix2 →L[ℝ] C) (P : C →L[ℝ] Matrix2), ∀ y, P (L y) = y := by
  have hd : Module.finrank ℝ (Matrix2 × V) = Module.finrank ℝ C := by
    change Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℝ (Fin 4)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3 × Fin 4))
    rw [Module.finrank_prod, Module.finrank_matrix, Complex.finrank_real_complex,
      finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_prod]
    norm_num
  let e : (Matrix2 × V) ≃L[ℝ] C := ContinuousLinearEquiv.ofFinrankEq hd
  refine ⟨e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Matrix2 V),
    (ContinuousLinearMap.fst ℝ Matrix2 V).comp e.symm.toContinuousLinearMap, ?_⟩
  intro y
  change (e.symm (e (y, 0))).1 = y
  rw [e.symm_apply_apply]

private theorem decode (μ : Measure V) (P : C →L[ℝ] Matrix2)
    (a : ℕ → V → C) (f : V → C) (b : ℕ → V → Matrix2) (g : V → Matrix2)
    (hf : MemLp f 2 μ) (ha : ∀ n, MemLp (a n) 2 μ)
    (ht : Tendsto (fun n => eLpNorm (a n - f) 2 μ) atTop (𝓝 0))
    (hb : ∀ n, b n = P ∘ a n) (hg : (P ∘ f) =ᵐ[μ] g) :
    MemLp g 2 μ ∧ (∀ n, MemLp (b n) 2 μ) ∧
      Tendsto (fun n => eLpNorm (b n - g) 2 μ) atTop (𝓝 0) := by
  let T := P.compLpL 2 μ
  let v := hf.toLp f
  let w := fun n => (ha n).toLp (a n)
  have hrep (q : V → C) (hq : MemLp q 2 μ) :
      (fun z => T (hq.toLp q) z) =ᵐ[μ] P ∘ q := by
    filter_upwards [P.coeFn_compLpL (hq.toLp q), hq.coeFn_toLp] with z hz he
    exact hz.trans (congrArg P he)
  have hv : (fun z => T v z) =ᵐ[μ] g := (hrep f hf).trans hg
  have hw (n : ℕ) : (fun z => T (w n) z) =ᵐ[μ] b n := by
    rw [hb n]
    exact hrep (a n) (ha n)
  refine ⟨(memLp_congr_ae hv).mp (Lp.memLp (T v)),
    fun n => (memLp_congr_ae (hw n)).mp (Lp.memLp (T (w n))), ?_⟩
  have hlim : Tendsto w atTop (𝓝 v) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' a ha f hf).mpr ht
  have hT : Tendsto (fun n => T (w n)) atTop (𝓝 (T v)) := (T.continuous.tendsto _).comp hlim
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => T (w n)) (T v)).mp hT).congr'
  exact Eventually.of_forall fun n => eLpNorm_congr_ae ((hw n).sub hv)

private theorem simultaneous (μ : Measure V)
    (a : Option (Fin 4) → ℕ → V → Matrix2) (f : Option (Fin 4) → V → Matrix2)
    (ht : ∀ i, TendstoInMeasure μ (a i) atTop (f i)) (s : Finset (Option (Fin 4))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ z ∂μ, ∀ i ∈ s,
      Tendsto (fun n => a i (σ n) z) atTop (𝓝 (f i z)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨id, strictMono_id, Eventually.of_forall ?_⟩
    intro z i hi
    exact False.elim (Finset.notMem_empty i hi)
  | @insert i s _ ih =>
    obtain ⟨σ, hσ, hs⟩ := ih
    obtain ⟨τ, hτ, hi⟩ := ((ht i).comp hσ.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
    filter_upwards [hs, hi] with z hz hzi
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact hzi
    · exact (hz j h).comp hτ.tendsto_atTop

theorem a_single_smooth_matrix_approximation_has_the_actual_pointwise_first_rows_and_all_ordered_metric_limits :
  ∀ (x : V) (k : ℕ) (Y : V → Matrix2) (D : Set V),
    IsOpen D → x ∈ D → StrongWithRowsAt k x (fun _ => Y) →
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ D ∧
      let K := Metric.closedBall x R
      let μ := (volume : Measure V).restrict K
      ∃ (A : ℕ → V → Matrix2) (u : List (Fin 4) → V → Matrix2),
        (∀ n, ContDiff ℝ ∞ (A n)) ∧
        u [] = Y ∧ (∀ i, u [i] = axisOrdered [i] Y) ∧
        (∀ l : List (Fin 4), l.length ≤ k+1 →
          MemLp (u l) 2 μ ∧ (∀ n, MemLp (axisOrdered l (A n)) 2 μ) ∧
          Tendsto (fun n => eLpNorm (fun z => axisOrdered l (A n) z - u l z) 2 μ)
            atTop (𝓝 0)) ∧
        ∀ᵐ z ∂μ, Tendsto (fun n => A n z) atTop (𝓝 (Y z)) ∧
          ∀ i : Fin 4, Tendsto (fun n => fderiv ℝ (A n) z (EuclideanSpace.single i (1 : ℝ)))
            atTop (𝓝 (fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)))) := by
  intro x k Y D hD hx hs
  obtain ⟨⟨U, hU, hxU, hY⟩, hread, _⟩ := hs
  obtain ⟨L, P, hPL⟩ := matrixRead
  have hc : ContDiffOn ℝ 1 Y U := hY 0
  have hf : ContDiffOn ℝ 1 (L ∘ Y) (D ∩ U) :=
    (L.contDiff.comp_contDiffOn hc).mono inter_subset_right
  obtain ⟨R, hR, hK, A, v, hA, hv, hv1, hlim⟩ :=
    the_actual_classical_read_and_all_its_ordered_local_weak_words_share_one_smooth_approximation
      x k (L ∘ Y) (D ∩ U) (hD.inter hU) ⟨hx, hxU⟩ hf (hread L)
  refine ⟨R, hR, hK.trans inter_subset_left, ?_⟩
  intro K μ
  let B : ℕ → V → Matrix2 := fun n => P ∘ A n
  let u : List (Fin 4) → V → Matrix2 := fun l => match l with
    | [] => Y
    | [i] => axisOrdered [i] Y
    | _ => P ∘ v l
  have he (l : List (Fin 4)) : (P ∘ v l) =ᵐ[μ] u l := by
    match l with
    | [] =>
      rw [hv]
      exact Eventually.of_forall fun z => hPL (Y z)
    | [i] =>
      rw [hv1]
      filter_upwards [ae_restrict_mem (Metric.isClosed_closedBall.measurableSet :
        MeasurableSet K)] with z hz
      have dz : DifferentiableAt ℝ Y z :=
        (hc.differentiableOn (by simp) z (hK hz).2).differentiableAt (hU.mem_nhds (hK hz).2)
      let e : V := EuclideanSpace.single i (1 : ℝ)
      change P (fderiv ℝ (L ∘ Y) z e) = fderiv ℝ Y z e
      rw [(L.hasFDerivAt.comp z dz.hasFDerivAt).fderiv]
      exact hPL _
    | _ :: _ :: _ => exact EventuallyEq.rfl
  have hB (l : List (Fin 4)) (hl : l.length ≤ k+1) :
      MemLp (u l) 2 μ ∧ (∀ n, MemLp (axisOrdered l (B n)) 2 μ) ∧
      Tendsto (fun n => eLpNorm (axisOrdered l (B n) - u l) 2 μ) atTop (𝓝 0) := by
    obtain ⟨hm, hn, ht⟩ := hlim l hl
    exact decode μ P (fun n => axisOrdered l (A n)) (v l)
      (fun n => axisOrdered l (B n)) (u l) hm hn ht
      (fun n => OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation.same_fixed_reconstruction_commutes_with_every_ordered_derivative
        P (A n) (hA n) l) (he l)
  let word : Option (Fin 4) → List (Fin 4) := fun i => match i with
    | none => []
    | some j => [j]
  have hm (i : Option (Fin 4)) : TendstoInMeasure μ
      (fun n => axisOrdered (word i) (B n)) atTop (u (word i)) := by
    have hl : (word i).length ≤ k+1 := by
      cases i with
      | none => exact Nat.zero_le _
      | some j => exact Nat.succ_pos k
    exact tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) (hB _ hl).2.2
  obtain ⟨σ, hσ, hae⟩ := simultaneous μ (fun i n => axisOrdered (word i) (B n))
    (fun i => u (word i)) hm Finset.univ
  refine ⟨fun n => B (σ n), u, fun n => P.contDiff.comp (hA (σ n)), rfl,
    fun i => rfl, ?_, ?_⟩
  · intro l hl
    obtain ⟨hf', hg, ht⟩ := hB l hl
    exact ⟨hf', fun n => hg (σ n), ht.comp hσ.tendsto_atTop⟩
  · filter_upwards [hae] with z hz
    exact ⟨hz none (Finset.mem_univ _), fun i => hz (some i) (Finset.mem_univ _)⟩

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothMatrixSequenceKeepsAllLocalWordsAndTheTrueFirstRowsOnTheSameClosedBall
