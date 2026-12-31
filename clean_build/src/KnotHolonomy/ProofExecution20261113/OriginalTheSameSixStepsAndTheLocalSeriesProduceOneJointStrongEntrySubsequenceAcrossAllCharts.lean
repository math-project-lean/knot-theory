import KnotHolonomy.ProofExecution20261113.OriginalTheSameSixGainsGiveTheActualSecondLimitsAndLipschitzDerivativesOnTheEntirePhysicalCover
import KnotHolonomy.ProofExecution20261113.OriginalCommonStrongLipschitzDifferencesForTheSixteenEntriesOfTheSameAlmostEverywhereForcing
import KnotHolonomy.ProofExecution20261113.OriginalAnInverseColorReadingPreservesTheActualInteriorLimitsAndUniformDerivativeBoundsOnAllCompactLifts
import KnotHolonomy.ProofExecution20261113.OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped ENNReal ContDiff BigOperators
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
open OriginalLocalUniformHolderBoundsAndActualUniformLimitsExtendOverEveryCompactPartOfAnOpenWindow
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C)
open scoped BoundedContinuousFunction
open scoped Classical
set_option maxHeartbeats 315000000
set_option maxRecDepth 76000
set_option synthInstance.maxHeartbeats 2800000
set_option synthInstance.maxSize 4096

open OriginalTheSameSixGainsGiveTheActualSecondLimitsAndLipschitzDerivativesOnTheEntirePhysicalCover OriginalCommonStrongLipschitzDifferencesForTheSixteenEntriesOfTheSameAlmostEverywhereForcing OriginalAnInverseColorReadingPreservesTheActualInteriorLimitsAndUniformDerivativeBoundsOnAllCompactLifts
open scoped _root_.Topology
set_option maxHeartbeats 750000000
set_option maxRecDepth 143000
set_option synthInstance.maxHeartbeats 5550000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameSixStepsAndTheLocalSeriesProduceOneJointStrongEntrySubsequenceAcrossAllCharts

universe u

open Filter

private theorem lowerPower {E : Type} [NormedAddCommGroup E] {D : Set E}
    (hD : D ⊆ Metric.ball (0 : E) (1/8))
    {L : ℝ} (hL : 0 < L) {F : Type} [NormedAddCommGroup F] {f : E → F}
    (h : ∀ x ∈ D, ∀ y ∈ D, ‖f x - f y‖ ≤ L * dist x y ^ (1 : ℝ)) :
    ∀ x ∈ D, ∀ y ∈ D, ‖f x - f y‖ ≤ L * dist x y ^ (1/4 : ℝ) := by
  intro x hx y hy
  have hd : dist x y ≤ 1 := by
    have hx' := Metric.mem_ball.mp (hD hx)
    have hy' := Metric.mem_ball.mp (hD hy)
    rw [dist_comm y] at hy'
    linarith [dist_triangle x (0 : E) y]
  exact (h x hx y hy).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd (by norm_num) (by norm_num)) hL.le)

private theorem decodeSecond {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : F →L[ℝ] G) (Ω K D : Set E) (ho : IsOpen Ω) (hk : K ⊆ Ω) (hd : D ⊆ K)
    (f : E → F) (hf : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ f) x)
    (M L : ℝ)
    (hM : (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
        M * dist x y ^ (1/4 : ℝ))
    (hL : ‖ContinuousLinearMap.compL ℝ E F G T‖ * M ≤ L) :
    let g := fderiv ℝ (T ∘ f)
    (∀ x ∈ D, HasFDerivAt g (fderiv ℝ g x) x ∧ ‖fderiv ℝ g x‖ ≤ L) ∧
    ∀ x ∈ D, ∀ y ∈ D, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * dist x y ^ (1/4 : ℝ) := by
  intro g
  let P := ContinuousLinearMap.compL ℝ E F G T
  let A := fderiv ℝ (fderiv ℝ f)
  have h (x : E) (hx : x ∈ D) : HasFDerivAt g (P.comp (A x)) x := by
    have hx' := hk (hd hx)
    have eq : g =ᶠ[𝓝 x] P ∘ fderiv ℝ f := by
      refine Filter.eventually_of_mem (ho.mem_nhds hx') ?_
      intro y hy
      exact (T.hasFDerivAt.comp y (hf y hy).hasFDerivAt).fderiv
    exact (P.hasFDerivAt.comp x (hf' x hx').hasFDerivAt).congr_of_eventuallyEq eq
  constructor
  · intro x hx
    rw [(h x hx).fderiv]
    exact ⟨h x hx, (P.opNorm_comp_le (A x)).trans
      ((mul_le_mul_of_nonneg_left (hM.1 x (hd hx)) (norm_nonneg P)).trans hL)⟩
  · intro x hx y hy
    rw [(h x hx).fderiv, (h y hy).fderiv, ← ContinuousLinearMap.comp_sub]
    calc
      _ ≤ ‖P‖ * ‖A x - A y‖ := P.opNorm_comp_le _
      _ ≤ ‖P‖ * (M * dist x y ^ (1/4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hM.2 x (hd hx) y (hd hy)) (norm_nonneg P)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg dist_nonneg _)


private theorem upgrade {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : F →L[ℝ] G) (Ω K : Set E) (ho : IsOpen Ω)
    (hb : Ω ⊆ Metric.ball (0 : E) (1/8)) (hk : K ⊆ Ω)
    (w : ℕ → E → F) (z : E → F)
    (h1 : (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (w n) x) ∧
      ∀ x ∈ Ω, DifferentiableAt ℝ z x)
    (h2 : (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ (w n)) x) ∧
      (∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ z) x) ∧
      (let good := fun (L : ℝ) (b : E → E →L[ℝ] E →L[ℝ] F) =>
        (∀ x ∈ K, ‖b x‖ ≤ L) ∧
        ∀ x ∈ K, ∀ y ∈ K, ‖b x - b y‖ ≤ L * dist x y ^ (1/4 : ℝ)
       ∀ᶠ L : ℝ in atTop, (∀ n, good L (fderiv ℝ (fderiv ℝ (w n)))) ∧ good L (fderiv ℝ (fderiv ℝ z)))) :
    let controlled := fun {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
        (L : ℝ) (W : Set E) (p : ℝ) (a : E → J) =>
      (∀ x ∈ W, ‖a x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
      (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
      ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p
    let triple := fun L D (a : E → G) =>
      controlled L D 1 a ∧ controlled L D (1/4) a ∧ controlled L D (1/4) (fderiv ℝ a)
    ∀ᶠ L : ℝ in atTop, 0 < L → ∀ D ⊆ K,
      ∀ f : E → F, ((∃ n, f = w n) ∨ f = z) →
      controlled L D 1 (T ∘ f) → triple L D (T ∘ f) := by
  intro controlled triple
  obtain ⟨M, hm⟩ := h2.2.2.exists
  let P := ContinuousLinearMap.compL ℝ E F G T
  filter_upwards [eventually_ge_atTop (‖P‖ * M)] with L hp
  intro hl D hd f hf h
  have hsmall := hd.trans (hk.trans hb)
  have hq := lowerPower hsmall hl (f := fderiv ℝ (T ∘ f)) h.2.2.2
  refine ⟨h, ⟨h.1, lowerPower hsmall hl (f := T ∘ f) h.2.1, h.2.2.1, hq⟩,
    ⟨fun x hx => (h.2.2.1 x hx).2, hq, ?_⟩⟩
  rcases hf with ⟨n, rfl⟩ | rfl
  · exact decodeSecond T Ω K D ho hk hd (w n) (h1.1 n) (h2.1 n) M L (hm.1 n) hp
  · exact decodeSecond T Ω K D ho hk hd f h1.2 h2.2.1 M L hm.2 hp


theorem the_same_physical_rows_give_the_final_second_order_bounds_and_a_single_refinement_of_all_sixteen_force_entries :
  ∀ {I : Type u} [Countable I] (Ω : I → Set E4) (read : I → (Fin 4 → V) ≃L[ℝ] C)
      (w : I → ℕ → E4 → C) (z : I → E4 → C)
      (Y : I → Fin 4 → Fin 4 → ℕ → E4 → V),
    let B := Metric.closedBall (0 : E4) (1/8)
    ∀ (W : I → ℕ → Fin 4 → (↥B →ᵇ V)) (Z : I → Fin 4 → (↥B →ᵇ V)),
    (∀ i, IsOpen (Ω i) ∧ Ω i ⊆ Metric.ball (0 : E4) (1/8)) →
    (∀ i n (x : ↥B), w i n x.val = read i (fun j => W i n j x)) →
    (∀ i (x : ↥B), z i x.val = read i (fun j => Z i j x)) →
    let a := fun i n x => (read i).symm (w i n x)
    let b := fun i x => (read i).symm (z i x)
    let Dw := fun i n => fderiv ℝ (w i n)
    let Dz := fun i => fderiv ℝ (z i)
    let stage := fun p : ℝ => p = 1/4 ∨ p = 7/12 ∨ p = 11/12
    let H := fun p => ∀ i, SameInteriorHolderLimit (Ω i) p (w i) (z i)
    let J₁ := fun p => ∀ i, SameInteriorHolderLimit (Ω i) p (Dw i) (Dz i)
    let first := ∀ i, (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (w i n) x) ∧
      ∀ x ∈ Ω i, DifferentiableAt ℝ (z i) x
    let entries := fun (p : ℝ) (nextStep : Prop) =>
      ∀ i k l, ∃ f : ℕ → E4 → V,
        (∀ n, f n =ᵐ[(volume : Measure E4).restrict (Ω i)] Y i k l n) ∧
        SameInteriorHolderBounds (Ω i) p f ∧
        (nextStep → (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (f n) x) ∧
          SameInteriorHolderBounds (Ω i) p (fun n => fderiv ℝ (f n)))
    let second := ∀ i, (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (Dw i n) x) ∧
      (∀ x ∈ Ω i, DifferentiableAt ℝ (Dz i) x) ∧
      SameInteriorHolderLimit (Ω i) (1/4) (fun n => fderiv ℝ (Dw i n)) (fderiv ℝ (Dz i))
    (H (1/4) ∧
     ((∀ p, stage p → H p → entries p False) →
       (∀ p, stage p → H p) ∧ first ∧ J₁ (1/4) ∧
       ((∀ p, stage p → H p → first → J₁ p → entries p True) →
         (∀ p, stage p → J₁ p) ∧ second))) →
    let finiteRows := fun (p : ℝ) (nextStep : Prop) =>
      let rowControl := fun (K : Set E4) (L : ℝ) (f : E4 → Fin 4 → V) =>
        (∀ x ∈ K, ‖f x‖ ≤ L) ∧
        (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ K, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
          ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
      (∀ i (K : Set E4), IsCompact K → K ⊆ Ω i →
        TendstoUniformlyOn (a i) (b i) Filter.atTop K ∧
        (nextStep → TendstoUniformlyOn (fun n => fderiv ℝ (a i n)) (fderiv ℝ (b i)) Filter.atTop K)) ∧
      ∀ {J : Type u} (s : Finset J) (i : J → I) (K : J → Set E4),
        (∀ j ∈ s, IsCompact (K j) ∧ K j ⊆ Ω (i j)) →
        ∀ᶠ L : ℝ in Filter.atTop, 0 < L ∧ ∀ j ∈ s, ∀ D ⊆ K j,
          (∀ n, rowControl D L (a (i j) n)) ∧ rowControl D L (b (i j))
    let control := fun (W : Set E4) (p : ℝ) (nextStep : Prop) (L : ℝ) (f : E4 → V) =>
      (∀ x ∈ W, ‖f x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    (∀ (p : ℝ), stage p ∨ p = 1 → ∀ nextStep : Prop,
      finiteRows p nextStep → ∀ i k l,
    (∀ x ∈ Ω i, ∃ (U : Set E4) (L L' : ℝ) (a b : ℕ → E4 → V),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω i ∧ 0 < L ∧ 0 < L' ∧
      (∀ n, control U p nextStep L (a n)) ∧ (∀ n, control U p nextStep L' (b n)) ∧
      (∀ n, Y i k l n =ᵐ[(volume : Measure E4).restrict U] fun z => -(a n z + b n z)))) →
    let triple := fun {T₀ H₀ : Type} [NormedAddCommGroup T₀] [NormedSpace ℝ T₀]
        [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
        (L : ℝ) (W : Set T₀) (a : T₀ → H₀) =>
      let controlled := fun {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
          (W : Set T₀) (p : ℝ) (a : T₀ → J) =>
        (∀ x ∈ W, ‖a x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
        (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p
      controlled W 1 a ∧ controlled W (1/4) a ∧ controlled W (1/4) (fderiv ℝ a)
    let finalRows := ∀ i, ∀ K : Set E4, IsCompact K → K ⊆ Ω i →
      ∀ᶠ L : ℝ in Filter.atTop, 0 < L ∧ ∀ D ⊆ K,
        (∀ n, triple L D (a i n)) ∧ triple L D (b i)
    let ctl := fun (U : Set E4) (L : ℝ) (g : E4 → V) =>
      (∀ x ∈ U, ‖g x‖ ≤ L) ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ L * dist x y ^ (1 : ℝ)) ∧
      (∀ x ∈ U, HasFDerivAt g (fderiv ℝ g x) x ∧ ‖fderiv ℝ g x‖ ≤ L) ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * dist x y ^ (1 : ℝ)
    let diff := fun (u : E4 → V) (x y h : E4) =>
      (u (x + h) - u x) - (u (y + h) - u y)
    let packet := fun (U : Set E4) (f : ℕ → E4 → V) =>
      (∃ L : ℝ, 0 < L ∧ ∀ n, ctl U L (f n)) ∧
      ∃ (u : ℕ → ℕ → E4 → V) (D₀ c : ℕ → ℝ),
        (∀ i, 0 ≤ D₀ i) ∧ Summable (fun i => ‖c i‖ * D₀ i) ∧
        (∀ n i, ctl U (D₀ i) (u n i)) ∧
        (∀ n, ∀ x ∈ U, f n x = ∑' i, c i • u n i x) ∧
    (∀ i, ∀ z ∈ U, ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧
        ∀ n, ∀ x ∈ Metric.ball z η, ∀ y ∈ Metric.ball z η, ∀ v : E4, ‖v‖ < η →
          ∀ᶠ h : E4 in 𝓝 0,
            ‖diff (u n i) (x + v) (y + v) h - diff (u n i) x y h‖ ≤
              ε * dist x y * ‖h‖)
    (finiteRows 1 True → finalRows →
      ∀ i k l, ∀ x ∈ Ω i, ∃ (U : Set E4) (a b : ℕ → E4 → V),
        IsOpen U ∧ x ∈ U ∧ U ⊆ Ω i ∧ packet U a ∧ packet U b ∧
        ∀ n, Y i k l n =ᵐ[(volume : Measure E4).restrict U] fun z => -(a n z + b n z)) →
    first ∧ second ∧ finiteRows 1 True ∧ finalRows ∧
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, ∀ x ∈ Ω i, ∃ δ : ℝ, 0 < δ ∧
      Metric.closedBall x δ ⊆ Ω i ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      let O := Metric.ball x r
      let bounds := fun (b : E4 → V) (d : E4 → E4 →L[ℝ] V) (L : ℝ) =>
        (∀ z ∈ O, ‖b z‖ ≤ L ∧ ‖d z‖ ≤ L) ∧
        ∀ z ∈ O, ∀ y ∈ O, ‖d z - d y‖ ≤ L * dist z y
      ∀ k l : Fin 4, ∃ f : ℕ → E4 → V,
        let DD := fun n => fderiv ℝ (f n)
        (∀ n, f n =ᵐ[(volume : Measure E4).restrict O] Y i k l (s n)) ∧
        (∀ n, ∀ z ∈ O, DifferentiableAt ℝ (f n) z) ∧
        (∀ n, ∃ L : ℝ, 0 < L ∧ bounds (f n) (DD n) L) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
          bounds (fun z => f n z - f m z) (fun z => DD n z - DD m z) ε := by
  intro I _ Ω read w z Y B W Z hΩ hw hz a b Dw Dz stage H J₁ first entries second
    gains finiteRows control supply triple finalRows ctl diff packet series
  obtain ⟨hfirst, hsecond, _, _, rows, _⟩ :=
    the_same_finite_row_estimates_close_the_six_actual_steps_and_supply_the_lipschitz_derivative_stage_on_all_inner_windows
      Ω read w z Y W Z hΩ hw hz gains supply
  have final : finalRows := by
    intro i K hK hsub
    have hrows := rows.2 ({i} : Finset I) (fun j => j) (fun _ => K) (by
      intro j hj
      have eq : j = i := Finset.mem_singleton.mp hj
      subst j
      exact ⟨hK, hsub⟩)
    have hup := upgrade (E := E4) (F := C) (G := Fin 4 → V) (read i).symm.toContinuousLinearMap (Ω i) K
      (hΩ i).1 (hΩ i).2 hsub (w i) (z i) (hfirst i)
      ⟨(hsecond i).1, (hsecond i).2.1, ((hsecond i).2.2 K hK hsub).2⟩
    filter_upwards [hrows, hup] with L hl hu
    refine ⟨hl.1, ?_⟩
    intro D hd
    obtain ⟨hn, hb⟩ := hl.2 i (Finset.mem_singleton_self i) D hd
    constructor
    · intro n
      have h := hn n
      exact hu hl.1 D hd (w i n) (.inl ⟨n, rfl⟩) ⟨h.1, h.2.1, h.2.2 trivial⟩
    · exact hu hl.1 D hd (z i) (.inr rfl) ⟨hb.1, hb.2.1, hb.2.2 trivial⟩

  let : ProperSpace V := FiniteDimensional.proper ℝ V
  exact ⟨hfirst, hsecond, rows, final,
    one_subsequence_turns_the_two_actual_local_series_into_the_joint_strong_lipschitz_differences_for_all_sixteen_entries
      Ω volume Y (series rows final)⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheSameSixStepsAndTheLocalSeriesProduceOneJointStrongEntrySubsequenceAcrossAllCharts
