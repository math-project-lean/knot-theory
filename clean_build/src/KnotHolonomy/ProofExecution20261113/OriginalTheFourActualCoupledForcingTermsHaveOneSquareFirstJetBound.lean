import KnotHolonomy.ProofExecution20261113.OriginalTheSameControlledFirstJetMultipliesEveryActualRoughCoefficient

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

open OriginalTheSameControlledFirstJetMultipliesEveryActualRoughCoefficient

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFourActualCoupledForcingTermsHaveOneSquareFirstJetBound

private theorem supported_sum
    {K : Set E4} {f : Fin 4 → E4 → C4}
    (hf : ∀ s, Function.support (f s) ⊆ K) :
    Function.support (fun x => ∑ s, f s x) ⊆ K := by
  intro x hx
  by_contra hn
  have hz (s : Fin 4) : f s x = 0 := by
    by_contra hs
    exact hn (hf s hs)
  exact hx (Finset.sum_eq_zero fun s _ => hz s)

private theorem square_sum
    {f : Fin 4 → E4 → C4}
    (hf : ∀ s, MemLp (f s) 2 volume) :
    MemLp (fun x => ∑ s, f s x) 2 volume ∧
    (eLpNorm (fun x => ∑ s, f s x) 2 volume).toReal ≤
      ∑ s, (eLpNorm (f s) 2 volume).toReal := by
  have hfin : ∀ s ∈ Finset.univ, eLpNorm (f s) 2 volume ≠ ⊤ :=
    fun s _ => (hf s).eLpNorm_ne_top
  have hsum : ∑ s, eLpNorm (f s) 2 volume ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr hfin
  refine ⟨memLp_finsetSum Finset.univ (f := f) (fun s _ => hf s), ?_⟩
  calc
    (eLpNorm (fun x => ∑ s, f s x) 2 volume).toReal =
        (eLpNorm (∑ s, f s) 2 volume).toReal := by
          have hfun : (fun x => ∑ s, f s x) = ∑ s, f s := by
            funext x
            rw [Finset.sum_apply]
          rw [hfun]
    _ ≤ (∑ s, eLpNorm (f s) 2 volume).toReal :=
      ENNReal.toReal_mono hsum (eLpNorm_sum_le (by norm_num))
    _ = ∑ s, (eLpNorm (f s) 2 volume).toReal :=
      ENNReal.toReal_sum hfin

private theorem integrable_test_pair
    {φ v : E4 → C4} (hφ : MemLp φ 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => inner ℂ (φ x) (v x)) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hφ.toLp φ) (hv.toLp v)).congr
  filter_upwards [hφ.coeFn_toLp, hv.coeFn_toLp] with x hφx hvx
  rw [hφx, hvx]

private theorem test_pair_sum
    {φ : E4 → C4} {f : Fin 4 → E4 → C4}
    (hφ : MemLp φ 2 volume)
    (hf : ∀ s, MemLp (f s) 2 volume) :
    (∫ x, inner ℂ (φ x) (∑ s, f s x)) =
      ∑ s, ∫ x, inner ℂ (φ x) (f s x) := by
  simp only [inner_sum]
  exact integral_finsetSum _ (fun s _ => integrable_test_pair hφ (hf s))

private theorem test_derivative_square
    {φ : E4 → C4} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (j : Fin 4) :
    MemLp (fun x => fderiv ℝ φ x (S4StereographicMetric.basis j)) 2 volume := by
  have hd : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (S4StereographicMetric.basis j)) :=
    (ContinuousLinearMap.apply ℝ C4 (S4StereographicMetric.basis j)).contDiff.comp
      (hφ.fderiv_right (by simp))
  exact hd.continuous.memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ (S4StereographicMetric.basis j))

private theorem weak_sum
    {j : Fin 4} {f g : Fin 4 → E4 → C4}
    (hf : ∀ s, MemLp (f s) 2 volume)
    (hg : ∀ s, MemLp (g s) 2 volume)
    (hd : ∀ s, firstWeakJet (f s) (g s) j) :
    firstWeakJet (fun x => ∑ s, f s x) (fun x => ∑ s, g s x) j := by
  intro φ hφ hc
  let ψ := fun x => fderiv ℝ φ x (S4StereographicMetric.basis j)
  have h0 : MemLp φ 2 volume :=
    hφ.continuous.memLp_of_hasCompactSupport hc
  have h1 : MemLp ψ 2 volume := test_derivative_square hφ hc j
  calc
    (∫ x, inner ℂ (φ x) (∑ s, g s x)) =
        ∑ s, ∫ x, inner ℂ (φ x) (g s x) :=
      test_pair_sum h0 hg
    _ = ∑ s, -(∫ x, inner ℂ (ψ x) (f s x)) :=
      Finset.sum_congr rfl fun s _ => hd s φ hφ hc
    _ = -(∑ s, ∫ x, inner ℂ (ψ x) (f s x)) :=
      by rw [Finset.sum_neg_distrib]
    _ = -(∫ x, inner ℂ (ψ x) (∑ s, f s x)) :=
      congrArg Neg.neg (test_pair_sum h1 hf).symm

private theorem sum_in_one_direction
    (K : Set E4) (j : Fin 4) (f g : Fin 4 → E4 → C4)
    (sf : ∀ s, Function.support (f s) ⊆ K)
    (sg : ∀ s, Function.support (g s) ⊆ K)
    (hf : ∀ s, MemLp (f s) 2 volume)
    (hg : ∀ s, MemLp (g s) 2 volume)
    (hd : ∀ s, firstWeakJet (f s) (g s) j) :
    let p := fun x => ∑ s, f s x
    let P := fun x => ∑ s, g s x
    Function.support p ⊆ K ∧ Function.support P ⊆ K ∧
    MemLp p 2 volume ∧ MemLp P 2 volume ∧ firstWeakJet p P j ∧
    (eLpNorm p 2 volume).toReal ≤ (∑ s, (eLpNorm (f s) 2 volume).toReal) ∧
    (eLpNorm P 2 volume).toReal ≤ ∑ s, (eLpNorm (g s) 2 volume).toReal := by
  obtain ⟨mp, ep⟩ := square_sum hf
  obtain ⟨mP, eP⟩ := square_sum hg
  exact ⟨supported_sum sf, supported_sum sg, mp, mP, weak_sum hf hg hd, ep, eP⟩

-- Exchange the summation over directions with the summation over the four
-- input rows before applying the individual multiplier estimates.
private theorem sum_first_costs
    (C p : ℝ) (P a : Fin 4 → ℝ) (b : Fin 4 → Fin 4 → ℝ)
    (cost : Fin 4 → ℝ)
    (hp : p ≤ ∑ s, a s)
    (hP : ∀ j, P j ≤ ∑ s, b s j)
    (hrow : ∀ s, a s + (∑ j, b s j) ≤ C * cost s) :
    p + (∑ j, P j) ≤ C * ∑ s, cost s := by
  have hd : (∑ j, P j) ≤ ∑ s, ∑ j, b s j := by
    calc
      (∑ j, P j) ≤ ∑ j, ∑ s, b s j :=
        Finset.sum_le_sum fun j _ => hP j
      _ = ∑ s, ∑ j, b s j := Finset.sum_comm
  calc
    p + (∑ j, P j) ≤ (∑ s, a s) + ∑ s, ∑ j, b s j :=
      add_le_add hp hd
    _ = ∑ s, (a s + ∑ j, b s j) := by rw [Finset.sum_add_distrib]
    _ ≤ ∑ s, C * cost s := Finset.sum_le_sum fun s _ => hrow s
    _ = C * ∑ s, cost s := (Finset.mul_sum _ _ _).symm

private theorem sum_first_rows
    (K : Set E4) (C : ℝ)
    (f : Fin 4 → E4 → C4)
    (g : Fin 4 → Fin 4 → E4 → C4)
    (cost : Fin 4 → ℝ)
    (hrow : ∀ s,
      Function.support (f s) ⊆ K ∧ MemLp (f s) 2 volume ∧
      (∀ j, Function.support (g s j) ⊆ K ∧ MemLp (g s j) 2 volume ∧
        firstWeakJet (f s) (g s j) j) ∧
      (eLpNorm (f s) 2 volume).toReal + (∑ j, (eLpNorm (g s j) 2 volume).toReal) ≤
        C * cost s) :
    let p := fun x => ∑ s, f s x
    let P := fun j x => ∑ s, g s j x
    Function.support p ⊆ K ∧ MemLp p 2 volume ∧
    (∀ j, Function.support (P j) ⊆ K ∧ MemLp (P j) 2 volume ∧ firstWeakJet p (P j) j) ∧
    (eLpNorm p 2 volume).toReal + (∑ j, (eLpNorm (P j) 2 volume).toReal) ≤
      C * ∑ s, cost s := by
  intro p P
  have sf (s : Fin 4) : Function.support (f s) ⊆ K :=
    (hrow s).1
  have mf (s : Fin 4) : MemLp (f s) 2 volume :=
    (hrow s).2.1
  have sg (s j : Fin 4) : Function.support (g s j) ⊆ K :=
    ((hrow s).2.2.1 j).1
  have mg (s j : Fin 4) : MemLp (g s j) 2 volume :=
    ((hrow s).2.2.1 j).2.1
  have df (s j : Fin 4) : firstWeakJet (f s) (g s j) j :=
    ((hrow s).2.2.1 j).2.2
  have along (j : Fin 4) :=
    sum_in_one_direction K j f (fun s => g s j) sf
      (fun s => sg s j) mf (fun s => mg s j) (fun s => df s j)
  obtain ⟨sp, _, mp, _, _, ep, _⟩ := along 0
  refine ⟨sp, mp, ?_, ?_⟩
  · intro j
    obtain ⟨_, sP, _, mP, dP, _, _⟩ := along j
    exact ⟨sP, mP, dP⟩
  · apply sum_first_costs C (eLpNorm p 2 volume).toReal
      (fun j => (eLpNorm (P j) 2 volume).toReal)
      (fun s => (eLpNorm (f s) 2 volume).toReal)
      (fun s j => (eLpNorm (g s j) 2 volume).toReal)
      cost ep
    · intro j
      obtain ⟨_, _, _, _, _, _, eP⟩ := along j
      exact eP
    · intro s
      exact (hrow s).2.2.2

theorem four_actual_coupled_forcing_terms_have_one_square_first_jet_bound :
∀ L : ℝ, 0 ≤ L → ∃ C : ℝ, 0 ≤ C ∧
  (∀ (K : Set E4) (j : Fin 4) (f g : Fin 4 → E4 → C4),
    (∀ s, Function.support (f s) ⊆ K) → (∀ s, Function.support (g s) ⊆ K) →
    (∀ s, MemLp (f s) 2 volume) → (∀ s, MemLp (g s) 2 volume) →
    (∀ s, firstWeakJet (f s) (g s) j) →
    let p := fun x => ∑ s, f s x
    let P := fun x => ∑ s, g s x
    Function.support p ⊆ K ∧ Function.support P ⊆ K ∧
    MemLp p 2 volume ∧ MemLp P 2 volume ∧ firstWeakJet p P j ∧
    (eLpNorm p 2 volume).toReal ≤ (∑ s, (eLpNorm (f s) 2 volume).toReal) ∧
    (eLpNorm P 2 volume).toReal ≤ ∑ s, (eLpNorm (g s) 2 volume).toReal) ∧
  ∀ (x₀ : E4) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
  ∀ K : Set E4, IsCompact K → K ⊆ Metric.ball x₀ R →
  ∀ (u : Fin 4 → E4 → C4) (U : Fin 4 → Fin 4 → E4 → C4),
    (∀ s, Function.support (u s) ⊆ K) → (∀ s, MemLp (u s) 2 volume) →
    (∀ s j, Function.support (U s j) ⊆ K) → (∀ s j, MemLp (U s j) 2 volume) →
    (∀ s j, firstWeakJet (u s) (U s j) j) →
  ∀ (H : Fin 4 → E4 → C4 →L[ℂ] C4) (G : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (F : Fin 4 → ℕ → E4 → C4 →L[ℂ] C4),
    (∀ s, Continuous (H s)) → (∀ s, ∀ x ∈ K, ‖H s x‖ ≤ L) →
    (∀ s n, ContDiff ℝ ∞ (F s n)) → (∀ s, TendstoUniformlyOn (F s) (H s) atTop K) →
    (∀ s j, MemLp (G s j) 4 volume) → (∀ s j, (eLpNorm (G s j) 4 volume).toReal ≤ L) →
    (∀ s j, Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (F s n) x (S4StereographicMetric.basis j) - G s j x)
      4 (volume.restrict K)) atTop (𝓝 0)) →
    let p := fun x => ∑ s, H s x (u s x)
    let P := fun j x => ∑ s, (H s x (U s j x) + G s j x (u s x))
    Function.support p ⊆ K ∧ MemLp p 2 volume ∧
    (∀ j, Function.support (P j) ⊆ K ∧ MemLp (P j) 2 volume ∧ firstWeakJet p (P j) j) ∧
    (eLpNorm p 2 volume).toReal + (∑ j, (eLpNorm (P j) 2 volume).toReal) ≤
      C * ∑ s, ((eLpNorm (u s) 2 volume).toReal + ∑ j, (eLpNorm (U s j) 2 volume).toReal) := by
  intro L hL
  obtain ⟨C, hC, prod⟩ :=
    the_controlled_first_jet_multiplies_every_actual_rough_coefficient L hL
  refine ⟨C, hC, sum_in_one_direction, ?_⟩
  intro x₀ R hR hbox K hK hKB u U su mu sU mU d H G F
    hH bH hF limH mG bG limG
  let f : Fin 4 → E4 → C4 :=
    fun s x => H s x (u s x)
  let g : Fin 4 → Fin 4 → E4 → C4 :=
    fun s j x => H s x (U s j x) + G s j x (u s x)
  let cost : Fin 4 → ℝ :=
    fun s => (eLpNorm (u s) 2 volume).toReal +
      ∑ j, (eLpNorm (U s j) 2 volume).toReal
  have each (s : Fin 4) :
      Function.support (f s) ⊆ K ∧ MemLp (f s) 2 volume ∧
      (∀ j, Function.support (g s j) ⊆ K ∧ MemLp (g s j) 2 volume ∧
        firstWeakJet (f s) (g s j) j) ∧
      (eLpNorm (f s) 2 volume).toReal + (∑ j, (eLpNorm (g s j) 2 volume).toReal) ≤
        C * cost s :=
    prod x₀ R hR hbox K hK hKB
      (u s) (U s) (su s) (mu s) (sU s) (mU s) (d s)
      (H s) (G s) (F s) (hH s) (bH s) (hF s) (limH s)
      (mG s) (bG s) (limG s)
  exact sum_first_rows K C f g cost each

private theorem checkedExpected :
  ∀ L : ℝ, 0 ≤ L → ∃ C : ℝ, 0 ≤ C ∧
  (∀ (K : Set E4) (j : Fin 4) (f g : Fin 4 → E4 → C4),
    (∀ s, Function.support (f s) ⊆ K) → (∀ s, Function.support (g s) ⊆ K) →
    (∀ s, MemLp (f s) 2 volume) → (∀ s, MemLp (g s) 2 volume) →
    (∀ s, firstWeakJet (f s) (g s) j) →
    let p := fun x => ∑ s, f s x
    let P := fun x => ∑ s, g s x
    Function.support p ⊆ K ∧ Function.support P ⊆ K ∧
    MemLp p 2 volume ∧ MemLp P 2 volume ∧ firstWeakJet p P j ∧
    (eLpNorm p 2 volume).toReal ≤ (∑ s, (eLpNorm (f s) 2 volume).toReal) ∧
    (eLpNorm P 2 volume).toReal ≤ ∑ s, (eLpNorm (g s) 2 volume).toReal) ∧
  ∀ (x₀ : E4) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
  ∀ K : Set E4, IsCompact K → K ⊆ Metric.ball x₀ R →
  ∀ (u : Fin 4 → E4 → C4) (U : Fin 4 → Fin 4 → E4 → C4),
    (∀ s, Function.support (u s) ⊆ K) → (∀ s, MemLp (u s) 2 volume) →
    (∀ s j, Function.support (U s j) ⊆ K) → (∀ s j, MemLp (U s j) 2 volume) →
    (∀ s j, firstWeakJet (u s) (U s j) j) →
  ∀ (H : Fin 4 → E4 → C4 →L[ℂ] C4) (G : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (F : Fin 4 → ℕ → E4 → C4 →L[ℂ] C4),
    (∀ s, Continuous (H s)) → (∀ s, ∀ x ∈ K, ‖H s x‖ ≤ L) →
    (∀ s n, ContDiff ℝ ∞ (F s n)) → (∀ s, TendstoUniformlyOn (F s) (H s) atTop K) →
    (∀ s j, MemLp (G s j) 4 volume) → (∀ s j, (eLpNorm (G s j) 4 volume).toReal ≤ L) →
    (∀ s j, Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (F s n) x (S4StereographicMetric.basis j) - G s j x)
      4 (volume.restrict K)) atTop (𝓝 0)) →
    let p := fun x => ∑ s, H s x (u s x)
    let P := fun j x => ∑ s, (H s x (U s j x) + G s j x (u s x))
    Function.support p ⊆ K ∧ MemLp p 2 volume ∧
    (∀ j, Function.support (P j) ⊆ K ∧ MemLp (P j) 2 volume ∧ firstWeakJet p (P j) j) ∧
    (eLpNorm p 2 volume).toReal + (∑ j, (eLpNorm (P j) 2 volume).toReal) ≤
      C * ∑ s, ((eLpNorm (u s) 2 volume).toReal + ∑ j, (eLpNorm (U s j) 2 volume).toReal) := four_actual_coupled_forcing_terms_have_one_square_first_jet_bound

end KnotHolonomy.ProofExecution20261113.OriginalTheFourActualCoupledForcingTermsHaveOneSquareFirstJetBound
