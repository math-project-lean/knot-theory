import KnotHolonomy.ProofExecution20261113.OriginalTheActualFrameAndJacobianControlAllFivePulledSlabRows

import Mathlib.MeasureTheory.Function.LpSpace.Indicator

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
open OriginalTheActualFrameAndJacobianControlAllFivePulledSlabRows

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "ℍᵣ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryCompactCovariantProbeUsesTheSamePulledFirstRow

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

theorem every_compact_covariant_probe_uses_the_same_pulled_first_row :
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
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      (∀ R : Y →L[ℝ] V, (∀ f, ∀ q ∈ raw, ⟪f - D (R f), q.snd⟫_ℝ = 0) → R = S) ∧
      (∀ (g : H) (f : Y),
        let w := g - J (S f)
        let r := f - D (S f)
        (∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0) ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖w - g‖ ≤ (b - a) * ‖f‖) ∧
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
          ∀ (g : H) (f : Y),
            let w := g - J (S f)
            let r := f - D (S f)
            ‖P w - P g‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ((b - a) * ‖f‖) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) * ‖f‖ ∧
            ((∀ᵐ p ∂ν, ‖g p‖ = 1) → ∀ᵐ z ∂τ, ‖P g z‖ = 1) ∧
            ∀ (C B' : Fin 4 → E₄ → ℍᵣ),
              (∀ i, ContinuousOn (C i) U) → (∀ i, ContinuousOn (B' i) U) →
              ∀ (i : Fin 4) (φ : E₄ → ℍᵣ),
              ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
              let u := fun z => fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) +
                B' i z * φ z - φ z * C i z
              let row := fun (z : H) (d : Y) =>
                (∫ x, ⟪T i d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
              (∀ q ∈ raw, row q.fst q.snd = 0) → row g f = 0 → row w r = 0 := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw V J D
  obtain ⟨S, hleft, hunique, hcost, hpull⟩ :=
    the_actual_frame_and_jacobian_control_all_five_pulled_slab_rows
      X μ a b B A hab hBA raw hraw
  refine ⟨S, hleft, hunique, hcost, ?_⟩
  intro U π c τ Z hc hπ hle hU frame M K hK hframe hM hsq
  obtain ⟨P, T, hP, hT, hnP, hnT, hpair⟩ :=
    hpull U π c hc hπ hle hU frame M K hK hframe hM hsq
  refine ⟨P, T, hP, hT, hnP, hnT, ?_⟩
  intro g f w r
  obtain ⟨hw, hr, hunit, hrow⟩ := hpair g f
  refine ⟨hw, hr, hunit, ?_⟩
  intro C B' hC hB i φ hφ hk hs u row hgraph hstart
  have hφ₂ : MemLp φ 2 τ :=
    (hφ.continuous.memLp_of_hasCompactSupport hk).mono_measure Measure.restrict_le_self
  have hu₂ : MemLp u 2 τ :=
    covariant_memLp hU (C i) (B' i) (hC i) (hB i)
      (EuclideanSpace.single i (1 : ℝ)) φ hφ hk hs
  exact hrow i φ u hφ₂ hu₂ hgraph hstart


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
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      (∀ R : Y →L[ℝ] V, (∀ f, ∀ q ∈ raw, ⟪f - D (R f), q.snd⟫_ℝ = 0) → R = S) ∧
      (∀ (g : H) (f : Y),
        let w := g - J (S f)
        let r := f - D (S f)
        (∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0) ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖w - g‖ ≤ (b - a) * ‖f‖) ∧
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
          ∀ (g : H) (f : Y),
            let w := g - J (S f)
            let r := f - D (S f)
            ‖P w - P g‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ((b - a) * ‖f‖) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) * ‖f‖ ∧
            ((∀ᵐ p ∂ν, ‖g p‖ = 1) → ∀ᵐ z ∂τ, ‖P g z‖ = 1) ∧
            ∀ (C B' : Fin 4 → E₄ → ℍᵣ),
              (∀ i, ContinuousOn (C i) U) → (∀ i, ContinuousOn (B' i) U) →
              ∀ (i : Fin 4) (φ : E₄ → ℍᵣ),
              ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
              let u := fun z => fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) +
                B' i z * φ z - φ z * C i z
              let row := fun (z : H) (d : Y) =>
                (∫ x, ⟪T i d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
              (∀ q ∈ raw, row q.fst q.snd = 0) → row g f = 0 → row w r = 0 := every_compact_covariant_probe_uses_the_same_pulled_first_row.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryCompactCovariantProbeUsesTheSamePulledFirstRow
