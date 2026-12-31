import KnotHolonomy.ProofExecution20261113.OriginalTheFourActualCoupledForcingTermsHaveOneSquareFirstJetBound
import KnotHolonomy.ProofExecution20261113.OriginalOnlyThreeSquareNormsControlEverySecondWeakForcingJet

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators Pointwise InnerProductSpace ENNReal NNReal
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)

open OriginalTheFourActualCoupledForcingTermsHaveOneSquareFirstJetBound
open OriginalOnlyThreeSquareNormsControlEverySecondWeakForcingJet

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualFourCoupledForcingsKeepAllSecondOrderProducts

-- Move the input index out of both sums without exchanging the two
-- derivative directions. All four mixed product terms stay in each entry.
private theorem sum_second_costs
    (B p : ℝ) (P : Fin 4 → ℝ) (Q : Fin 4 → Fin 4 → ℝ)
    (a : Fin 4 → ℝ) (b : Fin 4 → Fin 4 → ℝ)
    (c : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (cost : Fin 4 → ℝ)
    (hp : p ≤ ∑ s, a s)
    (hP : ∀ j, P j ≤ ∑ s, b s j)
    (hQ : ∀ j k, Q j k ≤ ∑ s, c s j k)
    (hr : ∀ s, a s + (∑ j, b s j) + (∑ j, ∑ k, c s j k) ≤ B * cost s) :
    p + (∑ j, P j) + (∑ j, ∑ k, Q j k) ≤ B * ∑ s, cost s := by
  have h1 : (∑ j, P j) ≤ ∑ s, ∑ j, b s j := by
    calc
      (∑ j, P j) ≤ ∑ j, ∑ s, b s j :=
        Finset.sum_le_sum fun j _ => hP j
      _ = ∑ s, ∑ j, b s j := Finset.sum_comm
  have h2 : (∑ j, ∑ k, Q j k) ≤ ∑ s, ∑ j, ∑ k, c s j k := by
    calc
      (∑ j, ∑ k, Q j k) ≤ ∑ j, ∑ k, ∑ s, c s j k :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hQ j k
      _ = ∑ j, ∑ s, ∑ k, c s j k :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s, ∑ j, ∑ k, c s j k := Finset.sum_comm
  calc
    p + (∑ j, P j) + (∑ j, ∑ k, Q j k) ≤
        (∑ s, a s) + (∑ s, ∑ j, b s j) + (∑ s, ∑ j, ∑ k, c s j k) :=
      add_le_add (add_le_add hp h1) h2
    _ = ∑ s, (a s + (∑ j, b s j) + (∑ j, ∑ k, c s j k)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ ∑ s, B * cost s := Finset.sum_le_sum fun s _ => hr s
    _ = B * ∑ s, cost s := (Finset.mul_sum _ _ _).symm

theorem actual_four_coupled_forcings_keep_all_second_order_products :
∃ C : ℝ, 0 ≤ C ∧
∀ (x₀ : E4) (R : ℝ), 0 < R →
  Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
  ∀ (K : Set E4) (u : Fin 4 → E4 → C4) (U : Fin 4 → Fin 4 → E4 → C4)
    (D : Fin 4 → Fin 4 → Fin 4 → E4 → C4) (H : Fin 4 → E4 → C4 →L[ℂ] C4)
    (G : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (T : Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (F : Fin 4 → ℕ → E4 → C4 →L[ℂ] C4) (L : ℝ),
  IsCompact K → K ⊆ Metric.ball x₀ R →
  (∀ s, Function.support (u s) ⊆ K) → (∀ s j, Function.support (U s j) ⊆ K) →
  (∀ s j k, Function.support (D s j k) ⊆ K) →
  (∀ s, MemLp (u s) 2 volume) → (∀ s j, MemLp (U s j) 2 volume) →
  (∀ s j k, MemLp (D s j k) 2 volume) →
  (∀ s j, firstWeakJet (u s) (U s j) j) →
  (∀ s j k, firstWeakJet (U s j) (D s j k) k) →
  (∀ s, Continuous (H s)) → (∀ s n, ContDiff ℝ ∞ (F s n)) →
  (∀ s, TendstoUniformlyOn (F s) (H s) atTop K) →
  (∀ s j, MemLp (G s j) 4 volume) → (∀ s j k, MemLp (T s j k) 4 volume) →
  (∀ s j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F s n) x
    (S4StereographicMetric.basis j) - G s j x) 4 (volume.restrict K)) atTop (𝓝 0)) →
  (∀ s j k, Tendsto (fun n => eLpNorm (fun x =>
    fderiv ℝ (fun y => fderiv ℝ (F s n) y (S4StereographicMetric.basis j)) x
      (S4StereographicMetric.basis k) - T s j k x) 4 (volume.restrict K)) atTop (𝓝 0)) →
  0 ≤ L → (∀ s, ∀ x ∈ K, ‖H s x‖ ≤ L) →
  (∀ s j, (eLpNorm (G s j) 4 volume).toReal ≤ L) →
  (∀ s j k, (eLpNorm (T s j k) 4 volume).toReal ≤ L) →
  let p := fun x => ∑ s, H s x (u s x)
  let P := fun j x => ∑ s, (H s x (U s j x) + G s j x (u s x))
  let Q := fun j k x => ∑ s, ((H s x (D s j k x) + G s k x (U s j x)) +
    (G s j x (U s k x) + T s j k x (u s x)))
  Function.support p ⊆ K ∧ (∀ j, Function.support (P j) ⊆ K) ∧
  (∀ j k, Function.support (Q j k) ⊆ K) ∧
  MemLp p 2 volume ∧ (∀ j, MemLp (P j) 2 volume) ∧ (∀ j k, MemLp (Q j k) 2 volume) ∧
  (∀ j, firstWeakJet p (P j) j) ∧ (∀ j k, firstWeakJet (P j) (Q j k) k) ∧
  (eLpNorm p 2 volume).toReal + (∑ j, (eLpNorm (P j) 2 volume).toReal) +
    (∑ j, ∑ k, (eLpNorm (Q j k) 2 volume).toReal) ≤
  C * L * ∑ s, ((eLpNorm (u s) 2 volume).toReal + (∑ j, (eLpNorm (U s j) 2 volume).toReal) +
    (∑ j, ∑ k, (eLpNorm (D s j k) 2 volume).toReal)) := by
  obtain ⟨C, hC, row⟩ :=
    three_square_norms_control_every_second_weak_forcing_jet
  refine ⟨C, hC, ?_⟩
  intro x₀ R hR hbox K u U D H G T F L hK hKB su sU sD mu mU mD du dU
    hH hF limH mG mT limG limT hL bH bG bT p P Q
  obtain ⟨_, _, combine, _⟩ :=
    four_actual_coupled_forcing_terms_have_one_square_first_jet_bound L hL
  let f : Fin 4 → E4 → C4 :=
    fun s x => H s x (u s x)
  let g : Fin 4 → Fin 4 → E4 → C4 :=
    fun s j x => H s x (U s j x) + G s j x (u s x)
  let w : Fin 4 → Fin 4 → Fin 4 → E4 → C4 :=
    fun s j k x => (H s x (D s j k x) + G s k x (U s j x)) +
      (G s j x (U s k x) + T s j k x (u s x))
  let cost : Fin 4 → ℝ := fun s =>
    (eLpNorm (u s) 2 volume).toReal + (∑ j, (eLpNorm (U s j) 2 volume).toReal) +
      (∑ j, ∑ k, (eLpNorm (D s j k) 2 volume).toReal)
  have each (s : Fin 4) :
      Function.support (f s) ⊆ K ∧
      (∀ j, Function.support (g s j) ⊆ K) ∧
      (∀ j k, Function.support (w s j k) ⊆ K) ∧
      MemLp (f s) 2 volume ∧
      (∀ j, MemLp (g s j) 2 volume) ∧
      (∀ j k, MemLp (w s j k) 2 volume) ∧
      (∀ j, firstWeakJet (f s) (g s j) j) ∧
      (∀ j k, firstWeakJet (g s j) (w s j k) k) ∧
      (eLpNorm (f s) 2 volume).toReal + (∑ j, (eLpNorm (g s j) 2 volume).toReal) +
        (∑ j, ∑ k, (eLpNorm (w s j k) 2 volume).toReal) ≤ C * L * cost s :=
    row x₀ R hR hbox K (u s) (U s) (D s) (H s) (G s) (T s) (F s) L hK hKB
      (su s) (sU s) (sD s) (mu s) (mU s) (mD s) (du s) (dU s)
      (hH s) (hF s) (limH s) (mG s) (mT s) (limG s) (limT s)
      hL (bH s) (bG s) (bT s)
  have first (j : Fin 4) :=
    combine K j f (fun s => g s j)
      (fun s => (each s).1)
      (fun s => (each s).2.1 j)
      (fun s => (each s).2.2.2.1)
      (fun s => (each s).2.2.2.2.1 j)
      (fun s => (each s).2.2.2.2.2.2.1 j)
  have second (j k : Fin 4) :=
    combine K k (fun s => g s j) (fun s => w s j k)
      (fun s => (each s).2.1 j)
      (fun s => (each s).2.2.1 j k)
      (fun s => (each s).2.2.2.2.1 j)
      (fun s => (each s).2.2.2.2.2.1 j k)
      (fun s => (each s).2.2.2.2.2.2.2.1 j k)
  obtain ⟨sp, _, mp, _, _, ep, _⟩ := first 0
  refine ⟨sp, ?_, ?_, mp, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun j => (first j).2.1
  · exact fun j k => (second j k).2.1
  · exact fun j => (first j).2.2.2.1
  · exact fun j k => (second j k).2.2.2.1
  · exact fun j => (first j).2.2.2.2.1
  · exact fun j k => (second j k).2.2.2.2.1
  · apply sum_second_costs (C * L) (eLpNorm p 2 volume).toReal
      (fun j => (eLpNorm (P j) 2 volume).toReal)
      (fun j k => (eLpNorm (Q j k) 2 volume).toReal)
      (fun s => (eLpNorm (f s) 2 volume).toReal)
      (fun s j => (eLpNorm (g s j) 2 volume).toReal)
      (fun s j k => (eLpNorm (w s j k) 2 volume).toReal) cost ep
    · exact fun j => (first j).2.2.2.2.2.2
    · exact fun j k => (second j k).2.2.2.2.2.2
    · exact fun s => (each s).2.2.2.2.2.2.2.2

private theorem checkedExpected :
  ∃ C : ℝ, 0 ≤ C ∧
∀ (x₀ : E4) (R : ℝ), 0 < R →
  Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
  ∀ (K : Set E4) (u : Fin 4 → E4 → C4) (U : Fin 4 → Fin 4 → E4 → C4)
    (D : Fin 4 → Fin 4 → Fin 4 → E4 → C4) (H : Fin 4 → E4 → C4 →L[ℂ] C4)
    (G : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (T : Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (F : Fin 4 → ℕ → E4 → C4 →L[ℂ] C4) (L : ℝ),
  IsCompact K → K ⊆ Metric.ball x₀ R →
  (∀ s, Function.support (u s) ⊆ K) → (∀ s j, Function.support (U s j) ⊆ K) →
  (∀ s j k, Function.support (D s j k) ⊆ K) →
  (∀ s, MemLp (u s) 2 volume) → (∀ s j, MemLp (U s j) 2 volume) →
  (∀ s j k, MemLp (D s j k) 2 volume) →
  (∀ s j, firstWeakJet (u s) (U s j) j) →
  (∀ s j k, firstWeakJet (U s j) (D s j k) k) →
  (∀ s, Continuous (H s)) → (∀ s n, ContDiff ℝ ∞ (F s n)) →
  (∀ s, TendstoUniformlyOn (F s) (H s) atTop K) →
  (∀ s j, MemLp (G s j) 4 volume) → (∀ s j k, MemLp (T s j k) 4 volume) →
  (∀ s j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F s n) x
    (S4StereographicMetric.basis j) - G s j x) 4 (volume.restrict K)) atTop (𝓝 0)) →
  (∀ s j k, Tendsto (fun n => eLpNorm (fun x =>
    fderiv ℝ (fun y => fderiv ℝ (F s n) y (S4StereographicMetric.basis j)) x
      (S4StereographicMetric.basis k) - T s j k x) 4 (volume.restrict K)) atTop (𝓝 0)) →
  0 ≤ L → (∀ s, ∀ x ∈ K, ‖H s x‖ ≤ L) →
  (∀ s j, (eLpNorm (G s j) 4 volume).toReal ≤ L) →
  (∀ s j k, (eLpNorm (T s j k) 4 volume).toReal ≤ L) →
  let p := fun x => ∑ s, H s x (u s x)
  let P := fun j x => ∑ s, (H s x (U s j x) + G s j x (u s x))
  let Q := fun j k x => ∑ s, ((H s x (D s j k x) + G s k x (U s j x)) +
    (G s j x (U s k x) + T s j k x (u s x)))
  Function.support p ⊆ K ∧ (∀ j, Function.support (P j) ⊆ K) ∧
  (∀ j k, Function.support (Q j k) ⊆ K) ∧
  MemLp p 2 volume ∧ (∀ j, MemLp (P j) 2 volume) ∧ (∀ j k, MemLp (Q j k) 2 volume) ∧
  (∀ j, firstWeakJet p (P j) j) ∧ (∀ j k, firstWeakJet (P j) (Q j k) k) ∧
  (eLpNorm p 2 volume).toReal + (∑ j, (eLpNorm (P j) 2 volume).toReal) +
    (∑ j, ∑ k, (eLpNorm (Q j k) 2 volume).toReal) ≤
  C * L * ∑ s, ((eLpNorm (u s) 2 volume).toReal + (∑ j, (eLpNorm (U s j) 2 volume).toReal) +
    (∑ j, ∑ k, (eLpNorm (D s j k) 2 volume).toReal)) := actual_four_coupled_forcings_keep_all_second_order_products

end KnotHolonomy.ProofExecution20261113.OriginalTheActualFourCoupledForcingsKeepAllSecondOrderProducts
