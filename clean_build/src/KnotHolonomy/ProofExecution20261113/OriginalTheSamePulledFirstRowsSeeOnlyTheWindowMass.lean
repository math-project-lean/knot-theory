import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalPullbackTransfersTheWholeCorrectedSlabRow
import KnotHolonomy.ProofExecution20261113.OriginalEveryCompactCovariantProbeUsesTheSamePulledFirstRow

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledFirstRowsSeeOnlyTheWindowMass

universe u

open private split_row from
  KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalPullbackTransfersTheWholeCorrectedSlabRow
open private covariant_memLp from
  KnotHolonomy.ProofExecution20261113.OriginalEveryCompactCovariantProbeUsesTheSamePulledFirstRow

section Window

variable {Ω : Type u} [MeasurableSpace Ω] {ν : Measure Ω}
  {τ : Measure E₄} {π : E₄ → Ω} {D : Set Ω}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The norm identity uses only the equivalence class of the restricted
input. In particular no differentiability of a truncated section is needed. -/
private theorem indicator_mass (hD : MeasurableSet D)
    (x y : Lp E 2 ν) (hy : ⇑y =ᵐ[ν] D.indicator ⇑x) :
    ‖y‖ ^ 2 = ∫ p in D, ‖x p‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [hy] with p hp
  rw [real_inner_self_eq_norm_sq, hp]
  by_cases h : p ∈ D
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero]
    norm_num

/-- Pull back the representative equality through the specified projection,
then use that the projection lands inside this window almost everywhere. -/
private theorem restrict_input
    (hπ : Measure.QuasiMeasurePreserving π τ ν)
    (hD : MeasurableSet D) (hin : ∀ᵐ z ∂τ, π z ∈ D)
    (x : Lp E 2 ν) :
    ∃ y : Lp E 2 ν,
      (∀ᵐ z ∂τ, y (π z) = x (π z)) ∧
      ‖y‖ ^ 2 = ∫ p in D, ‖x p‖ ^ 2 ∂ν := by
  have hm : MemLp (D.indicator ⇑x) 2 ν :=
    MemLp.indicator hD (Lp.memLp x)
  let y := hm.toLp (D.indicator ⇑x)
  have hy : ⇑y =ᵐ[ν] D.indicator ⇑x := hm.coeFn_toLp
  refine ⟨y, ?_, indicator_mass hD x y hy⟩
  filter_upwards [hπ.ae_eq_comp hy, hin] with z hz hzin
  change y (π z) = D.indicator ⇑x (π z) at hz
  exact hz.trans (indicator_of_mem hzin _)

/-- A pointwise reading of a pulled back class cannot distinguish two
inputs agreeing on the projection. This applies to all four coefficient
rows without changing the fixed operator or its norm estimate. -/
private theorem same_read
    (R : Lp E 2 ν →L[ℝ] Lp ℍᵣ 2 τ)
    (read : E₄ → E → ℍᵣ)
    (hR : ∀ d, ⇑(R d) =ᵐ[τ] fun u => read u (d (π u)))
    (x y : Lp E 2 ν) (heq : ∀ᵐ z ∂τ, y (π z) = x (π z)) :
    R x = R y := by
  apply Lp.ext
  filter_upwards [hR x, hR y, heq] with z hx hy hz
  exact hx.trans ((congrArg (read z) hz.symm).trans hy.symm)

private theorem difference_mass (D : Set Ω) (w g : Lp ℍᵣ 2 ν) :
    (∫ p in D, ‖(w - g) p‖ ^ 2 ∂ν) =
      ∫ p in D, ‖w p - g p‖ ^ 2 ∂ν := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub w g)] with p hp
  exact congrArg (fun x : ℍᵣ => ‖x‖ ^ 2) hp

private theorem square_bound {c : ℝ≥0∞} {x y : ℝ}
    (hx : 0 ≤ x) (h : x ≤ c.toReal ^ (1 / 2 : ℝ) * y) :
    x ^ 2 ≤ c.toReal * y ^ 2 := by
  calc
    x ^ 2 ≤ (c.toReal ^ (1 / 2 : ℝ) * y) ^ 2 :=
      pow_le_pow_left₀ hx h 2
    _ = c.toReal * y ^ 2 := by
      rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt ENNReal.toReal_nonneg]

private theorem value_on_window
    (hπ : Measure.QuasiMeasurePreserving π τ ν)
    (hD : MeasurableSet D) (hin : ∀ᵐ z ∂τ, π z ∈ D)
    (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (c : ℝ≥0∞)
    (P : Lp ℍᵣ 2 ν →L[ℝ] Lp ℍᵣ 2 τ)
    (hP : ∀ z, ⇑(P z) =ᵐ[τ] fun u => A u (z (π u)))
    (hnP : ∀ z, ‖P z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖)
    (w g : Lp ℍᵣ 2 ν) :
    ‖P w - P g‖ ^ 2 ≤ c.toReal * (∫ p in D, ‖w p - g p‖ ^ 2 ∂ν) := by
  obtain ⟨y, heq, hmass⟩ := restrict_input hπ hD hin (w - g)
  have hread : P (w - g) = P y :=
    same_read (π := π) P (fun u x => A u x) hP (w - g) y heq
  have hy : ‖y‖ ^ 2 = ∫ p in D, ‖w p - g p‖ ^ 2 ∂ν :=
    hmass.trans (difference_mass D w g)
  rw [← map_sub, hread, ← hy]
  exact square_bound (c := c) (norm_nonneg _) (hnP y)

private theorem four_rows_bound
    (T : Fin 4 → Lp E 2 ν →L[ℝ] Lp ℍᵣ 2 τ)
    (K t : ℝ) (y : Lp E 2 ν)
    (h : ∀ i, ‖T i y‖ ≤ 4 * K * t * ‖y‖) :
    (∑ i, ‖T i y‖) ≤ 16 * K * t * ‖y‖ := by
  calc
    (∑ i, ‖T i y‖) ≤ ∑ _i : Fin 4, 4 * K * t * ‖y‖ :=
      Finset.sum_le_sum fun i _ => h i
    _ = 16 * K * t * ‖y‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring

private theorem residual_on_window
    (hπ : Measure.QuasiMeasurePreserving π τ ν)
    (hD : MeasurableSet D) (hin : ∀ᵐ z ∂τ, π z ∈ D)
    (T : Fin 4 → Lp E 2 ν →L[ℝ] Lp ℍᵣ 2 τ)
    (read : Fin 4 → E₄ → E → ℍᵣ)
    (hT : ∀ i d, ⇑(T i d) =ᵐ[τ] fun u => read i u (d (π u)))
    (K t : ℝ)
    (hnT : ∀ i d, ‖T i d‖ ≤ 4 * K * t * ‖d‖)
    (r : Lp E 2 ν) :
    (∑ i, ‖T i r‖) ≤ 16 * K * t * Real.sqrt (∫ p in D, ‖r p‖ ^ 2 ∂ν) := by
  obtain ⟨y, heq, hmass⟩ := restrict_input hπ hD hin r
  have hread (i : Fin 4) : T i r = T i y :=
    same_read (π := π) (T i) (read i) (hT i) r y heq
  have hsum : (∑ i, ‖T i r‖) = ∑ i, ‖T i y‖ :=
    Finset.sum_congr rfl fun i _ => congrArg norm (hread i)
  rw [hsum, ← hmass, Real.sqrt_sq (norm_nonneg y)]
  exact four_rows_bound T K t y fun i => hnT i y

end Window

section Tests

variable {τ : Measure E₄}
  {H Y : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem pair_probe (v : E₄ → ℍᵣ) (hv : MemLp v 2 τ)
    (x : Lp ℍᵣ 2 τ) :
    ⟪x, hv.toLp v⟫_ℝ = ∫ z, ⟪x z, v z⟫_ℝ ∂τ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with z hz
  exact congrArg (fun t => ⟪x z, t⟫_ℝ) hz

/-- Use the negative derivative functional from the original row split.
The integral statement keeps a plus between the two physical terms. -/
private theorem integral_row_dual
    (P : H →L[ℝ] Lp ℍᵣ 2 τ) (T : Y →L[ℝ] Lp ℍᵣ 2 τ)
    (φ u : E₄ → ℍᵣ) (hφ : MemLp φ 2 τ) (hu : MemLp u 2 τ) :
    ∃ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
      ∀ z d, (∫ x, ⟪T d x, φ x⟫_ℝ ∂τ) +
        (∫ x, ⟪P z x, u x⟫_ℝ ∂τ) = 0 ↔ L z = K d := by
  obtain ⟨L, K, heq⟩ := split_row P T (hφ.toLp φ) (hu.toLp u)
  refine ⟨L, K, ?_⟩
  intro z d
  rw [← pair_probe φ hφ (T d), ← pair_probe u hu (P z)]
  exact heq z d

private theorem transfer_integral_row
    (P : H →L[ℝ] Lp ℍᵣ 2 τ) (T : Y →L[ℝ] Lp ℍᵣ 2 τ)
    (w : H) (r : Y) (C : WithLp 2 (H × Y) → Prop)
    (hdual : ∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
      (∀ q, C q → L q.fst = K q.snd) → L w = K r)
    (φ u : E₄ → ℍᵣ) (hφ : MemLp φ 2 τ) (hu : MemLp u 2 τ) :
    let row := fun (z : H) (d : Y) =>
      (∫ x, ⟪T d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
    (∀ q, C q → row q.fst q.snd = 0) → row w r = 0 := by
  intro row hC
  obtain ⟨L, K, heq⟩ := integral_row_dual P T φ u hφ hu
  have htest (q : WithLp 2 (H × Y)) (hq : C q) :
      L q.fst = K q.snd :=
    (heq q.fst q.snd).mp (hC q hq)
  exact (heq w r).mpr (hdual L K htest)

end Tests

/-- Localize the two norm estimates for the fixed pullback without
truncating either member of the distributional first equation. -/
theorem the_same_pulled_first_rows_see_only_the_window_mass :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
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
    (∀ D : Set (ℝ × X), MeasurableSet D → (∀ᵐ z ∂τ, π z ∈ D) →
      ‖P w - P g‖ ^ 2 ≤ c.toReal * (∫ p in D, ‖w p - g p‖ ^ 2 ∂ν) ∧
      (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
        Real.sqrt (∫ p in D, ‖r p‖ ^ 2 ∂ν)) ∧
    ∀ (C' B' : Fin 4 → E₄ → ℍᵣ),
      (∀ i, ContinuousOn (C' i) U) → (∀ i, ContinuousOn (B' i) U) →
      ∀ (i : Fin 4) (φ : E₄ → ℍᵣ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      let u := fun z => fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) +
        B' i z * φ z - φ z * C' i z
      let row := fun (z : H) (d : Y) =>
        (∫ x, ⟪T i d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
      (∀ q : W, C q → row q.fst q.snd = 0) → row w r = 0 := by
  intro X _ μ _ a b ν H F Y W U π c τ Z _hc hπ hle hU A M K _hK
    P T hP hT hnP hnT w g r C hdual
  have hmap : Measure.QuasiMeasurePreserving π τ ν :=
    ⟨hπ, Measure.absolutelyContinuous_of_le_smul hle⟩
  constructor
  · intro D hD hin
    have hw := value_on_window hmap hD hin A c P hP hnP w g
    let read : Fin 4 → E₄ → F → ℍᵣ := fun i z d =>
      ∑ k : Fin 4, M k i z • A z (d k)
    have hr := residual_on_window hmap hD hin T read hT K
      (c.toReal ^ (1 / 2 : ℝ)) hnT r
    exact ⟨hw, hr⟩
  · intro C' B' hC hB i φ hφ hk hs u row hgraph
    have hφ₂ : MemLp φ 2 τ :=
      (hφ.continuous.memLp_of_hasCompactSupport hk).mono_measure Measure.restrict_le_self
    have hu₂ : MemLp u 2 τ :=
      covariant_memLp hU (C' i) (B' i) (hC i) (hB i)
        (EuclideanSpace.single i (1 : ℝ)) φ hφ hk hs
    exact transfer_integral_row P (T i) w r C hdual φ u hφ₂ hu₂ hgraph

private theorem checkedExpected :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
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
    (∀ D : Set (ℝ × X), MeasurableSet D → (∀ᵐ z ∂τ, π z ∈ D) →
      ‖P w - P g‖ ^ 2 ≤ c.toReal * (∫ p in D, ‖w p - g p‖ ^ 2 ∂ν) ∧
      (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
        Real.sqrt (∫ p in D, ‖r p‖ ^ 2 ∂ν)) ∧
    ∀ (C' B' : Fin 4 → E₄ → ℍᵣ),
      (∀ i, ContinuousOn (C' i) U) → (∀ i, ContinuousOn (B' i) U) →
      ∀ (i : Fin 4) (φ : E₄ → ℍᵣ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      let u := fun z => fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) +
        B' i z * φ z - φ z * C' i z
      let row := fun (z : H) (d : Y) =>
        (∫ x, ⟪T i d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
      (∀ q : W, C q → row q.fst q.snd = 0) → row w r = 0 := the_same_pulled_first_rows_see_only_the_window_mass.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledFirstRowsSeeOnlyTheWindowMass
