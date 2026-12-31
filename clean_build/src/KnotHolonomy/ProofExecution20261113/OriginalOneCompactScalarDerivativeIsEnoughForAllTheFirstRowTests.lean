import KnotHolonomy.ProofExecution20261113.OriginalEveryPulledChartUsesTheOneSelectedResidualWithoutAnyProjectionComparison
import KnotHolonomy.ProofExecution20261113.OriginalEveryCompactCovariantProbeUsesTheSamePulledFirstRow
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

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
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace Classical ENNReal ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open OriginalEveryPulledChartUsesTheOneSelectedResidualWithoutAnyProjectionComparison
open OriginalEveryCompactCovariantProbeUsesTheSamePulledFirstRow

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "ℍᵣ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCompactScalarDerivativeIsEnoughForAllTheFirstRowTests

universe u

private theorem covariant_memLp {U : Set E₄} (hU : IsOpen U)
    (C B' : E₄ → ℍᵣ) (hC : ContinuousOn C U) (hB : ContinuousOn B' U)
    (v : E₄) (φ : E₄ → ℍᵣ) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    MemLp (fun z => fderiv ℝ φ z v + B' z * φ z - φ z * C z)
      2 (volume.restrict U) := by
  let u := fun z => fderiv ℝ φ z v + B' z * φ z - φ z * C z
  have hout {x : E₄} (hx : x ∉ tsupport φ) : u x = 0 := by
    simp [u, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
  have huK : HasCompactSupport u := by
    apply HasCompactSupport.of_support_subset_isCompact hk
    intro x hx
    by_contra hn
    exact hx (hout hn)
  have hd : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have huU : ContinuousOn u U :=
    (hd.continuousOn.add (hB.mul hφ.continuous.continuousOn)).sub
      (hφ.continuous.continuousOn.mul hC)
  have hu : Continuous u := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport φ
    · exact huU.continuousAt (hU.mem_nhds (hs hx))
    have heq : u =ᶠ[𝓝 x] fun _ => (0 : ℍᵣ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      exact hout hy
    exact continuousAt_const.congr heq.symm
  exact (hu.memLp_of_hasCompactSupport huK).mono_measure Measure.restrict_le_self

private theorem compact_derivative_zero {U : Set E₄}
    {f : E₄ → ℝ} (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f)
    (hs : tsupport f ⊆ U) (v : E₄) :
    (∫ z in U, fderiv ℝ f z v) = 0 := by
  have hd : Continuous (fun z => fderiv ℝ f z v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (fun z => fderiv ℝ f z v) volume :=
    hd.integrable_of_hasCompactSupport (hk.fderiv_apply ℝ v)
  have hi' : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hk
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : E₄ => (1 : ℝ)) (g := f) (v := v)
    (by simp) (by simpa using hi) (by simpa using hi')
    (fun _ _ => differentiableAt_const _) (fun z _ => hf.differentiable (by simp) z)
  have hout : ∀ z, z ∉ U → fderiv ℝ f z v = 0 := by
    intro z hz
    have hn : z ∉ tsupport f := fun h => hz (hs h)
    simp [fderiv_of_notMem_tsupport ℝ hn]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  simpa using hparts

private theorem integrable_probe {τ : Measure E₄} (z : Lp ℍᵣ 2 τ)
    {v : E₄ → ℍᵣ} (hv : MemLp v 2 τ) :
    Integrable (fun x => ⟪z x, v x⟫_ℝ) τ := by
  refine (L2.integrable_inner (𝕜 := ℝ) z (hv.toLp v)).congr ?_
  filter_upwards [hv.coeFn_toLp] with x hx
  exact congrArg (fun y => ⟪z x, y⟫_ℝ) hx

theorem one_compact_scalar_derivative_is_enough_for_all_the_first_row_tests :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ) (B A : ℝ × X → Matrix2),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    let ψ := fun C : Matrix2 =>
      (⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩ : Quaternion ℝ)
    let Test := fun q : W =>
      ∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          U t = q.fst (t, y) ∧
          q.snd (t, y) 0 =
            deriv U t + ψ (B (t, y)) * U t - U t * ψ (A (t, y))
    a < b → (∀ᵐ p ∂ν, B p ∈ su2 ∧ A p ∈ su2) →
    ∀ raw : Submodule ℝ W, (∀ q ∈ raw, Test q) →
      ∀ (U : Set E₄) (π : E₄ → ℝ × X) (c : ℝ≥0∞),
        let τ := volume.restrict U
        let Z := Lp ℍᵣ 2 τ
        c ≠ (⊤ : ℝ≥0∞) → Measurable π → τ.map π ≤ c • ν →
        IsOpen U →
        ∀ (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ) (K : ℝ),
        0 ≤ K →
        ContinuousOn (fun z => (A z).toContinuousLinearEquiv.toContinuousLinearMap) U →
        (∀ k i, ContinuousOn (M k i) U) →
        (∀ z ∈ U, ∀ i, ∑ k, (M k i z) ^ 2 ≤ K ^ 2) →
        ∃ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
          (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => A u (z (π u))) ∧
          (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => ∑ k : Fin 4, M k i u • A u (d (π u) k)) ∧
          (∀ z, ‖P z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖) ∧
          (∀ i d, ‖T i d‖ ≤ 4 * K * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) ∧
          ∀ (w g : H) (r : Y) (C : W → Prop),
          (∀ᵐ p ∂ν, ‖g p‖ = 1) →
          (∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
            (∀ q, C q → L q.fst = K q.snd) → L w = K r) →
          ∀ E : ℝ,
          (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
            125 * E) →
          (1 + b - a) * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
            216 * Real.exp 6 * E →
          (∀ᵐ z ∂τ, ‖P g z‖ = 1) ∧
          (∀ s : ℝ, (∀ᵐ z ∂τ, |(π z).1 - s| ≤ 2) →
            ‖P w - P g‖ ^ 2 ≤ c.toReal * (125 * E) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
              Real.sqrt (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖r p‖ ^ 2 ∂ν)) ∧
          ((∀ᵐ z ∂τ, b - 6 ≤ (π z).1) →
            (1 + b - a) * ‖P w - P g‖ ^ 2 ≤ c.toReal * (216 * Real.exp 6 * E) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
              Real.sqrt (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖r p‖ ^ 2 ∂ν)) ∧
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
            (∀ q : W, C q →
              ∃ f : E₄ → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
                ∀ᵐ z ∂τ, fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ)) =
                  ⟪T i q.snd z, φ z⟫_ℝ + ⟪P q.fst z, u z⟫_ℝ) → row w r = 0 := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw
    U π c τ Z hc hπ hle hU frame M K hK hframe hM hsq
  obtain ⟨P, T, hP, hT, hnP, hnT, hpairs⟩ :=
    every_pulled_chart_uses_the_one_selected_residual_without_any_projection_comparison
      X μ a b B A hab hBA raw hraw U π c hc hπ hle hU frame M K hK hframe hM hsq
  refine ⟨P, T, hP, hT, hnP, hnT, ?_⟩
  intro w g r C hg hdual E hw htail
  obtain ⟨hunit, hmid, hend, hD, hrow⟩ := hpairs w g r C hg hdual E hw htail
  refine ⟨hunit, hmid, hend, hD, ?_⟩
  intro C' B' hC hB i φ hφ hk hs u row htest
  have hφ₂ : MemLp φ 2 τ :=
    (hφ.continuous.memLp_of_hasCompactSupport hk).mono_measure Measure.restrict_le_self
  have hu₂ : MemLp u 2 τ :=
    covariant_memLp hU (C' i) (B' i) (hC i) (hB i)
      (EuclideanSpace.single i (1 : ℝ)) φ hφ hk hs
  refine hrow C' B' hC hB i φ hφ hk hs ?_
  intro q hq
  obtain ⟨f, hf, hfK, hfU, hdf⟩ := htest q hq
  change (∫ x, ⟪T i q.snd x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P q.fst x, u x⟫_ℝ ∂τ) = 0
  rw [← integral_add (integrable_probe (T i q.snd) hφ₂) (integrable_probe (P q.fst) hu₂)]
  refine Eq.trans ?_ (compact_derivative_zero hf hfK hfU (EuclideanSpace.single i (1 : ℝ)))
  apply integral_congr_ae
  filter_upwards [hdf] with z hz
  exact hz.symm

private theorem checkedExpected :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ) (B A : ℝ × X → Matrix2),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    let ψ := fun C : Matrix2 =>
      (⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩ : Quaternion ℝ)
    let Test := fun q : W =>
      ∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          U t = q.fst (t, y) ∧
          q.snd (t, y) 0 =
            deriv U t + ψ (B (t, y)) * U t - U t * ψ (A (t, y))
    a < b → (∀ᵐ p ∂ν, B p ∈ su2 ∧ A p ∈ su2) →
    ∀ raw : Submodule ℝ W, (∀ q ∈ raw, Test q) →
      ∀ (U : Set E₄) (π : E₄ → ℝ × X) (c : ℝ≥0∞),
        let τ := volume.restrict U
        let Z := Lp ℍᵣ 2 τ
        c ≠ (⊤ : ℝ≥0∞) → Measurable π → τ.map π ≤ c • ν →
        IsOpen U →
        ∀ (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ) (K : ℝ),
        0 ≤ K →
        ContinuousOn (fun z => (A z).toContinuousLinearEquiv.toContinuousLinearMap) U →
        (∀ k i, ContinuousOn (M k i) U) →
        (∀ z ∈ U, ∀ i, ∑ k, (M k i z) ^ 2 ≤ K ^ 2) →
        ∃ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
          (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => A u (z (π u))) ∧
          (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => ∑ k : Fin 4, M k i u • A u (d (π u) k)) ∧
          (∀ z, ‖P z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖) ∧
          (∀ i d, ‖T i d‖ ≤ 4 * K * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) ∧
          ∀ (w g : H) (r : Y) (C : W → Prop),
          (∀ᵐ p ∂ν, ‖g p‖ = 1) →
          (∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
            (∀ q, C q → L q.fst = K q.snd) → L w = K r) →
          ∀ E : ℝ,
          (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
            125 * E) →
          (1 + b - a) * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
            216 * Real.exp 6 * E →
          (∀ᵐ z ∂τ, ‖P g z‖ = 1) ∧
          (∀ s : ℝ, (∀ᵐ z ∂τ, |(π z).1 - s| ≤ 2) →
            ‖P w - P g‖ ^ 2 ≤ c.toReal * (125 * E) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
              Real.sqrt (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖r p‖ ^ 2 ∂ν)) ∧
          ((∀ᵐ z ∂τ, b - 6 ≤ (π z).1) →
            (1 + b - a) * ‖P w - P g‖ ^ 2 ≤ c.toReal * (216 * Real.exp 6 * E) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
              Real.sqrt (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖r p‖ ^ 2 ∂ν)) ∧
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
            (∀ q : W, C q →
              ∃ f : E₄ → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
                ∀ᵐ z ∂τ, fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ)) =
                  ⟪T i q.snd z, φ z⟫_ℝ + ⟪P q.fst z, u z⟫_ℝ) → row w r = 0 := one_compact_scalar_derivative_is_enough_for_all_the_first_row_tests.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCompactScalarDerivativeIsEnoughForAllTheFirstRowTests
