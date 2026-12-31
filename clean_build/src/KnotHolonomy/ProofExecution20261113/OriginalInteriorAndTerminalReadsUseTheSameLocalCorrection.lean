import KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledFirstRowsSeeOnlyTheWindowMass

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open Filter MeasureTheory Set
open scoped _root_.Topology InnerProductSpace Classical ENNReal ContDiff
open KnotHolonomy.ProofExecution20261113
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "ℍᵣ" => Quaternion ℝ
open OriginalTheSamePulledFirstRowsSeeOnlyTheWindowMass

namespace KnotHolonomy.ProofExecution20261113.OriginalInteriorAndTerminalReadsUseTheSameLocalCorrection

universe u

private theorem weighted_terminal_bound
    {a b x m v : ℝ} {c : ℝ≥0∞} (hab : a < b)
    (hx : x ≤ c.toReal * m) (hm : (1 + b - a) * m ≤ v) :
    (1 + b - a) * x ≤ c.toReal * v := by
  have hweight : 0 ≤ 1 + b - a := by linarith
  calc
    (1 + b - a) * x ≤ (1 + b - a) * (c.toReal * m) :=
      mul_le_mul_of_nonneg_left hx hweight
    _ = c.toReal * ((1 + b - a) * m) := mul_left_comm _ _ _
    _ ≤ c.toReal * v := mul_le_mul_of_nonneg_left hm ENNReal.toReal_nonneg

/-- Both estimates use the original pair of operators. In the terminal
case keep the weight on the left, so no division by a time length occurs. -/
theorem interior_and_terminal_reads_use_the_same_local_correction :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    a < b →
    ∀ (U : Set E₄) (π : E₄ → ℝ × X) (c : ℝ≥0∞),
    let τ := volume.restrict U
    let Z := Lp ℍᵣ 2 τ
    c ≠ (⊤ : ℝ≥0∞) → Measurable π → τ.map π ≤ c • ν → IsOpen U →
    ∀ (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ) (K : ℝ),
    0 ≤ K →
    ∀ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
    (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => A u (z (π u))) →
    (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => ∑ k : Fin 4, M k i u • A u (d (π u) k)) →
    (∀ z, ‖P z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖) →
    (∀ i d, ‖T i d‖ ≤ 4 * K * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) →
    ∀ (w g : H) (r : Y) (C : W → Prop),
    (∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
      (∀ q, C q → L q.fst = K q.snd) → L w = K r) →
    ∀ E : ℝ,
    (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
      125 * E) →
    (1 + b - a) * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
      216 * Real.exp 6 * E →
    (∀ s : ℝ, (∀ᵐ z ∂τ, |(π z).1 - s| ≤ 2) →
      ‖P w - P g‖ ^ 2 ≤ c.toReal * (125 * E) ∧
      (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
        Real.sqrt (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖r p‖ ^ 2 ∂ν)) ∧
    ((∀ᵐ z ∂τ, b - 6 ≤ (π z).1) →
      (1 + b - a) * ‖P w - P g‖ ^ 2 ≤ c.toReal * (216 * Real.exp 6 * E) ∧
      (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
        Real.sqrt (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖r p‖ ^ 2 ∂ν)) := by
  intro X _ μ _ a b ν H F Y W hab U π c τ Z hc hπ hle hU A M K hK
    P T hP hT hnP hnT w g r C hdual E hmid hend
  obtain ⟨hwindow, _hrow⟩ :=
    the_same_pulled_first_rows_see_only_the_window_mass
      X μ a b U π c hc hπ hle hU A M K hK P T hP hT hnP hnT w g r C hdual
  constructor
  · intro s hin
    have hD : MeasurableSet {p : ℝ × X | |p.1 - s| ≤ 2} := by
      have hm : Continuous (fun t : ℝ => |t - s|) :=
        (continuous_id.sub continuous_const).abs
      exact measurableSet_le (hm.measurable.comp measurable_fst) measurable_const
    obtain ⟨hw, hr⟩ := hwindow _ hD hin
    exact ⟨hw.trans (mul_le_mul_of_nonneg_left (hmid s) ENNReal.toReal_nonneg), hr⟩
  · intro hin
    have hD : MeasurableSet {p : ℝ × X | b - 6 ≤ p.1} :=
      measurableSet_le measurable_const measurable_fst
    obtain ⟨hw, hr⟩ := hwindow _ hD hin
    exact ⟨weighted_terminal_bound (c := c) hab hw hend, hr⟩

private theorem checkedExpected :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    a < b →
    ∀ (U : Set E₄) (π : E₄ → ℝ × X) (c : ℝ≥0∞),
    let τ := volume.restrict U
    let Z := Lp ℍᵣ 2 τ
    c ≠ (⊤ : ℝ≥0∞) → Measurable π → τ.map π ≤ c • ν → IsOpen U →
    ∀ (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ) (K : ℝ),
    0 ≤ K →
    ∀ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
    (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => A u (z (π u))) →
    (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => ∑ k : Fin 4, M k i u • A u (d (π u) k)) →
    (∀ z, ‖P z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖) →
    (∀ i d, ‖T i d‖ ≤ 4 * K * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) →
    ∀ (w g : H) (r : Y) (C : W → Prop),
    (∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
      (∀ q, C q → L q.fst = K q.snd) → L w = K r) →
    ∀ E : ℝ,
    (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
      125 * E) →
    (1 + b - a) * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
      216 * Real.exp 6 * E →
    (∀ s : ℝ, (∀ᵐ z ∂τ, |(π z).1 - s| ≤ 2) →
      ‖P w - P g‖ ^ 2 ≤ c.toReal * (125 * E) ∧
      (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
        Real.sqrt (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖r p‖ ^ 2 ∂ν)) ∧
    ((∀ᵐ z ∂τ, b - 6 ≤ (π z).1) →
      (1 + b - a) * ‖P w - P g‖ ^ 2 ≤ c.toReal * (216 * Real.exp 6 * E) ∧
      (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
        Real.sqrt (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖r p‖ ^ 2 ∂ν)) := interior_and_terminal_reads_use_the_same_local_correction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalInteriorAndTerminalReadsUseTheSameLocalCorrection
