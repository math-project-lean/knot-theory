import KnotHolonomy.ProofExecution20261113.OriginalFixedPerturbationEscapeSeparatesFromEverySignedPeriod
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
open Set KnotHolonomy
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
open Filter Topology
open KnotHolonomy.ProofExecution20261113.OriginalFixedPerturbationEscapeSeparatesFromEverySignedPeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalEscapeGapSurvivesSmoothApproximationAndBothFlatErrors

theorem the_same_spectral_tolerance_separates_arbitrarily_remote_approximations_after_both_flat_errors :
  ∀ (m : ℕ) (hm : 2 ≤ m) (a : ParameterInterval m) (ha : a ∈ spectralParameters m),
    let x : SourceSpectralPoint := ⟨m, hm, a, ha⟩
    let ω : ℝ := a
    ω = 2 / (21 * (m : ℝ)) →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ (P : ℕ) (γ b : ℝ), (P : ℝ) ≤ (m : ℝ) / 87 → |γ| ≤ ρ → |b| ≤ ρ →
    ∀ (Y : ℕ → ℝ) (T Q : ℕ → ℝ → ℝ) (B : ℕ → Bool → ℝ → ℝ) (G : ℕ → ℝ → Prop),
    (∀ j, (1 - γ^2) * Y j ≤ 4 * Real.pi^2 * (4 * (P : ℝ) * ω^2) + 2 * (1/2 : ℝ)^2 * b^2) →
    (∀ j, Antitone (T j)) →
    (∀ j t, 2 ≤ t → 0 ≤ T j t ∧ (1 - γ^2) * T j t ≤ Q j t ∧ Q j t ≤ T j t ∧ T j t ≤ Y j) →
    (∀ j a θ, 2 ≤ a → 0 < θ → T j a - T j (a+1) ≤ θ →
      ∃ t ∈ Ioo a (a+1), G j t ∧ (∀ e, 0 ≤ B j e t ∧ B j e t ≤ 2 * θ)) →
    ∀ (ε C : Bool → ℝ), (∀ e, 0 < ε e ∧ 0 ≤ C e) →
    (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) ∨
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧
      ∀ R ζ : ℝ, 0 < ζ →
      ∃ (j : ℕ) (t τ : ℝ), R < t ∧ 2 < t ∧ G j t ∧ η ≤ T j t ∧ 0 < τ ∧
        ∀ (Φ : ℝ) (E : Bool → ℝ), |Q j t - Φ| < τ →
          (∀ e, 0 ≤ E e ∧ E e < B j e t + τ) →
          (∀ e, E e < ζ ∧ E e < (ε e)^2) ∧
          ∀ (D : Bool → ℝ), (∀ e, |D e| ≤ (8/3 : ℝ) * C e * E e) →
          ∀ σ k l : ℤ, |σ| ≤ 1 →
            δ ≤ |(Φ - (D true - D false)) - 2 * Real.pi^2 * ((σ : ℝ) * x.phaseAction + 2 * (k : ℝ) + 4 * ω * (l : ℝ))| := by
  intro m hm a ha x ω hω
  obtain ⟨ρ,hρ,hρ1,hmain⟩ :=
    the_same_fixed_perturbation_is_tight_or_every_signed_period_is_separated_along_good_cuts
      m hm a ha hω
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro P γ b hP hγ hb Y T Q B G hY hanti hT hcut ε C hε
  rcases hmain P γ b hP hγ hb Y T Q B G hY hanti hT hcut with
    htight | ⟨η,Δ,j,t,hη,hΔ,_,htop,hgood,hlim⟩
  · exact Or.inl htight
  right
  let δ := Δ / 2
  have hδ : 0 < δ := half_pos hΔ
  refine ⟨η,δ,hη,hδ,?_⟩
  intro R ζ hζ
  let K := fun e => (8/3 : ℝ) * C e
  have hK (e : Bool) : 0 ≤ K e := mul_nonneg (by norm_num) (hε e).2
  have hden (e : Bool) : 0 < 2 * K e + 1 := by
    linarith only [hK e]
  let s := fun e => min ((ε e)^2 / 2) ((δ/4) / (2 * K e + 1))
  have hs (e : Bool) : 0 < s e :=
    lt_min (half_pos (pow_pos (hε e).1 _)) (div_pos (by positivity) (hden e))
  obtain ⟨τ,hτ,hsmall⟩ := exists_between
    (lt_min (show (0 : ℝ) < δ/4 by positivity)
      (lt_min (half_pos hζ) (lt_min (hs false) (hs true))))
  obtain ⟨hτδ,hτζ,hf,ht⟩ := show τ < δ/4 ∧ τ < ζ/2 ∧ τ < s false ∧ τ < s true by
    simpa only [lt_min_iff] using hsmall
  have hτe (e : Bool) : 2 * τ < (ε e)^2 ∧ K e * (2 * τ) < δ/4 := by
    have h : τ < s e := by cases e <;> assumption
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
    have hm := (lt_div_iff₀ (hden e)).mp h₂
    constructor
    · linarith only [h₁]
    · linarith only [hm,hτ]
  have hbsmall : ∀ᶠ n in atTop, ∀ e, B (j n) e (t n) < τ := by
    filter_upwards [(hlim false).eventually (gt_mem_nhds hτ),
      (hlim true).eventually (gt_mem_nhds hτ)] with n h₀ h₁
    intro e
    cases e
    · exact h₀
    · exact h₁
  obtain ⟨n,hnR,hnB⟩ := ((htop.eventually (eventually_gt_atTop R)).and hbsmall).exists
  obtain ⟨hn,hG,htail,hgap,_⟩ := hgood n
  have hn₂ : 2 < t n := (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans_lt hn
  refine ⟨j n,t n,τ,hnR,hn₂,hG,htail,hτ,?_⟩
  intro Φ E hΦ hE
  have hEτ (e : Bool) : E e < 2 * τ := by
    linarith only [(hE e).2,hnB e]
  refine ⟨fun e => ⟨by linarith only [hEτ e,hτζ],(hEτ e).trans (hτe e).1⟩,?_⟩
  intro D hD σ k l hσ
  have hDδ (e : Bool) : |D e| < δ/4 :=
    (hD e).trans_lt ((mul_le_mul_of_nonneg_left (hEτ e).le (hK e)).trans_lt (hτe e).2)
  let Z := 2 * Real.pi^2 * ((σ : ℝ) * x.phaseAction + 2 * (k : ℝ) + 4 * ω * (l : ℝ))
  let Ψ := Φ - (D true - D false)
  have hdiff : |Φ - Ψ| < δ / 2 := by
    change |Φ - (Φ - (D true - D false))| < δ / 2
    rw [sub_sub_cancel]
    have h := abs_sub_le (D true) 0 (D false)
    rw [sub_zero,zero_sub,abs_neg] at h
    linarith only [h,hDδ true,hDδ false]
  have hdist : Δ ≤ |Q (j n) (t n) - Z| := hgap σ k l hσ
  have h₁ := abs_sub_le (Q (j n) (t n)) Φ Z
  have h₂ := abs_sub_le Φ Ψ Z
  change δ ≤ |Ψ - Z|
  have hΔδ : Δ = 2 * δ := by unfold δ; ring
  linarith only [hdist,h₁,h₂,hΦ,hτδ,hdiff,hΔδ,hδ]

end KnotHolonomy.ProofExecution20261113.OriginalEscapeGapSurvivesSmoothApproximationAndBothFlatErrors
