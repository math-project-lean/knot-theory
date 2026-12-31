import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 350000

namespace KnotHolonomy.ProofExecution20261113.S4StandardChartFirstJetEnergyComparison

open Set
open Function
open Filter
open MeasureTheory
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped ContDiff
open scoped Topology
open scoped MeasureTheory
open scoped ENNReal

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)

#eval IO.eprintln "NOT_PASS B388 BEGIN"

private theorem opNormSq_le_sum_basis (L : E4 →L[ℝ] Coordinates) :
    ‖L‖ ^ 2 ≤ ∑ i : Fin 4, ‖L (basis i)‖ ^ 2 := by
  let S : ℝ := ∑ i : Fin 4, ‖L (basis i)‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg ‖L (basis i)‖)
  have hL : ‖L‖ ≤ Real.sqrt S := by
    refine L.opNorm_le_bound (Real.sqrt_nonneg _) (fun y => ?_)
    have hy : ∑ i : Fin 4, y i • basis i = y := by
      simpa only [basis, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr y
    have hvalue : L y = ∑ i : Fin 4, y i • L (basis i) := by
      simpa only [map_sum, map_smul] using congrArg (fun z => L z) hy.symm
    have htriangle : ‖L y‖ ≤ ∑ i : Fin 4, ‖y i‖ * ‖L (basis i)‖ := by
      rw [hvalue]
      simpa only [norm_smul] using
        norm_sum_le Finset.univ (fun i : Fin 4 => y i • L (basis i))
    have hsquare : ‖L y‖ ^ 2 ≤ ‖y‖ ^ 2 * S := by
      calc
        ‖L y‖ ^ 2 ≤ (∑ i : Fin 4, ‖y i‖ * ‖L (basis i)‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htriangle
        _ ≤ ‖y‖ ^ 2 * S := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun i : Fin 4 => ‖y i‖) (fun i : Fin 4 => ‖L (basis i)‖)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hS, mul_comm S]
    exact hsquare
  change ‖L‖ ^ 2 ≤ S
  rw [← Real.sq_sqrt hS]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hL

#eval IO.eprintln "NOT_PASS B388 OPERATOR_BOUND"

private theorem direction_energy (v c w : Coordinates) (m a : ℝ)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hc : ‖c‖ ≤ m * a) (hw : w = v + c) :
    ‖v‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * m ^ 2 * a ^ 2 := by
  have hv : v = w - c := by rw [hw, add_sub_cancel_right]
  have hnorm : ‖v‖ ≤ ‖w‖ + m * a := by
    rw [hv]
    exact (norm_sub_le _ _).trans (add_le_add_right hc _)
  have hsquare : ‖v‖ ^ 2 ≤ (‖w‖ + m * a) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  nlinarith only [hsquare, sq_nonneg (‖w‖ - m * a)]

private theorem compact_integrable (f : E4 → ℝ) (K : Set E4)
    (hK : IsCompact K) (hf : Continuous f) (hout : ∀ x ∉ K, f x = 0) :
    Integrable f (volume : Measure E4) := by
  have hsupport : Function.support f ⊆ K := by
    intro x hx
    by_contra hxK
    exact (Function.mem_support.mp hx) (hout x hxK)
  have hcompact : HasCompactSupport f := by
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsupport hK.isClosed)
  exact hf.integrable_of_hasCompactSupport hcompact

private theorem conformal_lower_on_compact (K : Set E4) (hK : IsCompact K) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ K, b ≤ conformalFactor x := by
  have hcont : Continuous conformalFactor := by
    unfold conformalFactor denominator
    exact continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      (fun x => (denominator_positive x).ne')
  obtain ⟨p, _, hp⟩ :=
    (hK.insert (0 : E4)).exists_isMinOn (Set.insert_nonempty _ _) hcont.continuousOn
  exact ⟨conformalFactor p, conformalFactor_positive p,
    fun x hx => hp (Set.mem_insert_of_mem _ hx)⟩

#eval IO.eprintln "NOT_PASS B388 COMPACT_BOUND"

theorem actual_standard_chart_first_jet_energy_controls_flat_energy :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let μ : Measure E4 := volume;
      ∀ (K : Set E4) (M : ℝ), IsCompact K → 0 ≤ M →
        ∃ N : ℝ, 0 < N ∧
          ∀ (conn : Fin 4 → E4 → C →L[ℂ] C),
            (∀ i, Continuous (conn i)) → (∀ i x, x ∈ K → ‖conn i x‖ ≤ M) →
            ∀ (u : E4 → C), ContDiff ℝ ∞ u → Function.support u ⊆ K →
              let w := fun (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i) + conn i x (u x);
              let e₀ := fun x : E4 => conformalFactor x ^ 4 * ‖u x‖ ^ 2;
              let e₁ := fun x : E4 => conformalFactor x ^ 2 * (∑ i : Fin 4, ‖w i x‖ ^ 2);
              Integrable e₀ μ ∧ Integrable e₁ μ ∧
              Integrable (fun x : E4 => ‖u x‖ ^ 2) μ ∧
              Integrable (fun x : E4 => ‖fderiv ℝ u x‖ ^ 2) μ ∧
              (∫ x : E4, ‖u x‖ ^ 2 ∂μ) + (∫ x : E4, ‖fderiv ℝ u x‖ ^ 2 ∂μ)
                ≤ N * ((∫ x : E4, e₀ x ∂μ) + (∫ x : E4, e₁ x ∂μ)) := by
  dsimp only
  intro K M hK hM
  obtain ⟨b, hb, hbK⟩ := conformal_lower_on_compact K hK
  let a₀ : ℝ := (1 + 8 * M ^ 2) / b ^ 4
  let a₁ : ℝ := 2 / b ^ 2
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  have ha₁ : 0 < a₁ := by dsimp [a₁]; positivity
  refine ⟨a₀ + a₁, add_pos ha₀ ha₁, ?_⟩
  intro conn hω hωK u hu husupport
  let D := fderiv ℝ u
  let w := fun (i : Fin 4) (x : E4) => D x (basis i) + conn i x (u x)
  let e₀ := fun x : E4 => conformalFactor x ^ 4 * ‖u x‖ ^ 2
  let e₁ := fun x : E4 => conformalFactor x ^ 2 * (∑ i : Fin 4, ‖w i x‖ ^ 2)
  change Integrable e₀ volume ∧ Integrable e₁ volume ∧
    Integrable (fun x => ‖u x‖ ^ 2) volume ∧
    Integrable (fun x => ‖D x‖ ^ 2) volume ∧
    (∫ x, ‖u x‖ ^ 2) + (∫ x, ‖D x‖ ^ 2) ≤
      (a₀ + a₁) * ((∫ x, e₀ x) + (∫ x, e₁ x))
  have hu_zero : ∀ x ∉ K, u x = 0 := fun x hx =>
    Function.notMem_support.mp (fun hj => hx (husupport hj))
  have hD_zero : ∀ x ∉ K, D x = 0 := by
    intro x hx
    have hgerm : u =ᶠ[𝓝 x] (fun _ => (0 : Coordinates)) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hu_zero y hy
    change fderiv ℝ u x = 0
    rw [hgerm.fderiv_eq, fderiv_const_apply]
  have hw_zero : ∀ i x, x ∉ K → w i x = 0 := by
    intro i x hx
    simp [w, hu_zero x hx, hD_zero x hx]
  have hD : Continuous D := hu.continuous_fderiv (by simp)
  have hw : ∀ i, Continuous (w i) := fun i =>
    (hD.clm_apply continuous_const).add ((hω i).clm_apply hu.continuous)
  have hcf : Continuous conformalFactor := by
    unfold conformalFactor denominator
    exact continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      (fun x => (denominator_positive x).ne')
  have he₀ : Integrable e₀ volume := by
    refine compact_integrable e₀ K hK
      ((hcf.pow 4).mul (hu.continuous.norm.pow 2)) (fun x hx => ?_)
    simp [e₀, hu_zero x hx]
  have he₁ : Integrable e₁ volume := by
    have hs : Continuous (fun x : E4 => ∑ i : Fin 4, ‖w i x‖ ^ 2) :=
      continuous_finsetSum _ (fun i _ => (hw i).norm.pow 2)
    refine compact_integrable e₁ K hK ((hcf.pow 2).mul hs) (fun x hx => ?_)
    have hxw : ∀ i, w i x = 0 := fun i => hw_zero i x hx
    simp [e₁, hxw]
  have huint : Integrable (fun x => ‖u x‖ ^ 2) volume :=
    compact_integrable _ K hK (hu.continuous.norm.pow 2) (fun x hx => by simp [hu_zero x hx])
  have hDint : Integrable (fun x => ‖D x‖ ^ 2) volume :=
    compact_integrable _ K hK (hD.norm.pow 2) (fun x hx => by simp [hD_zero x hx])
  refine ⟨he₀, he₁, huint, hDint, ?_⟩
  have hpoint : ∀ x : E4,
      ‖u x‖ ^ 2 + ‖D x‖ ^ 2 ≤ (a₀ + a₁) * (e₀ x + e₁ x) := by
    intro x
    by_cases hx : x ∈ K
    · have hdir (i : Fin 4) :
          ‖D x (basis i)‖ ^ 2 ≤ 2 * ‖w i x‖ ^ 2 + 2 * M ^ 2 * ‖u x‖ ^ 2 := by
        refine direction_energy _ (conn i x (u x)) _ M ‖u x‖ hM (norm_nonneg _) ?_ rfl
        exact ((conn i x).le_opNorm (u x)).trans
          (mul_le_mul_of_nonneg_right (hωK i x hx) (norm_nonneg _))
      have hD_bound : ‖D x‖ ^ 2 ≤
          2 * (∑ i : Fin 4, ‖w i x‖ ^ 2) + 8 * M ^ 2 * ‖u x‖ ^ 2 := by
        calc
          _ ≤ ∑ i : Fin 4, ‖D x (basis i)‖ ^ 2 := opNormSq_le_sum_basis _
          _ ≤ ∑ i : Fin 4, (2 * ‖w i x‖ ^ 2 + 2 * M ^ 2 * ‖u x‖ ^ 2) :=
            Finset.sum_le_sum (fun i _ => hdir i)
          _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      have hscale₀ : 1 + 8 * M ^ 2 ≤ a₀ * conformalFactor x ^ 4 := by
        calc
          _ = a₀ * b ^ 4 := (div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le (hbK x hx) 4) ha₀.le
      have hscale₁ : 2 ≤ a₁ * conformalFactor x ^ 2 := by
        calc
          _ = a₁ * b ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le (hbK x hx) 2) ha₁.le
      let W : ℝ := ∑ i : Fin 4, ‖w i x‖ ^ 2
      have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => sq_nonneg ‖w i x‖)
      have h₀ : (1 + 8 * M ^ 2) * ‖u x‖ ^ 2 ≤ a₀ * e₀ x := by
        simpa only [e₀, mul_assoc] using
          mul_le_mul_of_nonneg_right hscale₀ (sq_nonneg ‖u x‖)
      have h₁ : 2 * W ≤ a₁ * e₁ x := by
        simpa only [e₁, W, mul_assoc] using mul_le_mul_of_nonneg_right hscale₁ hW
      have he₀_nonneg : 0 ≤ e₀ x := by dsimp [e₀]; positivity
      have he₁_nonneg : 0 ≤ e₁ x :=
        mul_nonneg (sq_nonneg (conformalFactor x)) hW
      have hlhs :
          ‖u x‖ ^ 2 + ‖D x‖ ^ 2 ≤ (1 + 8 * M ^ 2) * ‖u x‖ ^ 2 + 2 * W := by
        calc
          _ ≤ ‖u x‖ ^ 2 + (2 * W + 8 * M ^ 2 * ‖u x‖ ^ 2) :=
            add_le_add_right hD_bound _
          _ = _ := by ring
      calc
        _ ≤ _ := hlhs
        _ ≤ a₀ * e₀ x + a₁ * e₁ x := add_le_add h₀ h₁
        _ ≤ (a₀ + a₁) * (e₀ x + e₁ x) := by
          nlinarith only [mul_nonneg ha₀.le he₁_nonneg, mul_nonneg ha₁.le he₀_nonneg]
    · have hxw : ∀ i, w i x = 0 := fun i => hw_zero i x hx
      simp [e₀, e₁, hu_zero x hx, hD_zero x hx, hxw]
  have hright : Integrable (fun x => (a₀ + a₁) * (e₀ x + e₁ x)) (volume : Measure E4) :=
    (he₀.add he₁).const_mul _
  have hint := integral_mono (huint.add hDint) hright hpoint
  simpa only [Pi.add_apply, integral_add huint hDint, integral_const_mul,
    integral_add he₀ he₁] using hint

#eval IO.eprintln "NOT_PASS B388 SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4StandardChartFirstJetEnergyComparison
