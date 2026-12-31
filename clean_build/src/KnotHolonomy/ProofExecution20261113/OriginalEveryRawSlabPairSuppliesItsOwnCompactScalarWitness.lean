import KnotHolonomy.ProofExecution20261113.OriginalTheSinglePhysicalProductTestsEveryPulledColumnBeforeCompletion
import KnotHolonomy.ProofExecution20261113.OriginalOneCompactScalarDerivativeIsEnoughForAllTheFirstRowTests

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
open OriginalTheSinglePhysicalProductTestsEveryPulledColumnBeforeCompletion
open OriginalOneCompactScalarDerivativeIsEnoughForAllTheFirstRowTests

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "F₃" => (ℝ × EuclideanSpace ℝ (Fin 3))
local notation "ℍᵣ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryRawSlabPairSuppliesItsOwnCompactScalarWitness

universe u

private theorem pull_event
    {X : Type u} [MeasurableSpace X] {ν : Measure (ℝ × X)}
    {τ : Measure E₄} {π : E₄ → ℝ × X} {c : ℝ≥0∞}
    (hπ : Measurable π) (hle : τ.map π ≤ c • ν)
    {P : ℝ × X → Prop} (h : ∀ᵐ p ∂ν, P p) :
    ∀ᵐ z ∂τ, P (π z) :=
  ae_of_ae_map hπ.aemeasurable ((Measure.ae_smul_measure h c).filter_mono (ae_mono hle))

theorem every_raw_slab_pair_supplies_its_own_compact_scalar_witness :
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
        ∀ (frame : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ) (K : ℝ),
        0 ≤ K →
        ContinuousOn (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) U →
        (∀ k i, ContinuousOn (M k i) U) →
        (∀ z ∈ U, ∀ i, ∑ k, (M k i z) ^ 2 ≤ K ^ 2) →
        ∃ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
          (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => frame u (z (π u))) ∧
          (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => ∑ k : Fin 4, M k i u • frame u (d (π u) k)) ∧
          (∀ z, ‖P z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖) ∧
          (∀ i d, ‖T i d‖ ≤ 4 * K * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) ∧
          ∀ (σ : X → EuclideanSpace ℝ (Fin 3)) (D₀ : Fin 4 → X → F₃)
            (B' A' : Fin 4 → ℝ × X → ℍᵣ),
          let ξ := fun p : ℝ × X => (p.1, σ p.2)
          (∀ᵐ p ∂ν, ∀ k, (B' k p).re = 0 ∧ (A' k p).re = 0) →
          let χ := ξ ∘ π
          let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
          (∀ z ∈ U, (π z).1 ∈ Icc a b ∧ ContDiffAt ℝ 1 χ z ∧
            ∀ i, fderiv ℝ χ z (e i) = ∑ k, M k i z • D₀ k (π z).2) →
          let C := fun q : W =>
            ∃ U₀ : F₃ → ℍᵣ,
              (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 U₀ (t, σ y)) ∧
              ∀ᵐ p ∂ν, q.fst p = U₀ (ξ p) ∧ ∀ i, q.snd p i =
                fderiv ℝ U₀ (ξ p) (D₀ i p.2) + B' i p * U₀ (ξ p) - U₀ (ξ p) * A' i p
          ∀ (w g : H) (r : Y),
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
          ∀ (Ac Bc : Fin 4 → E₄ → ℍᵣ),
            (∀ i, ContinuousOn (Ac i) U) → (∀ i, ContinuousOn (Bc i) U) →
            ∀ (i : Fin 4) (φ : E₄ → ℍᵣ),
            ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
            let u := fun z => fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) +
              Bc i z * φ z - φ z * Ac i z
            let row := fun (z : H) (d : Y) =>
              (∫ x, ⟪T i d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
            ∀ (v : E₄ → ℍᵣ) (L : E₄ → F₃ →L[ℝ] ℍᵣ),
            ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ U →
            (∀ z ∈ U, HasFDerivAt v ((L z).comp (fderiv ℝ χ z)) z) →
            (∀ z ∈ U, frame z (v z) = φ z) →
            (∀ᵐ z ∂τ, (∑ k, M k i z • frame z
              (L z (D₀ k (π z).2) + B' k (π z) * v z - v z * A' k (π z))) = u z) →
            row w r = 0 := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw
    U π c τ Z hc hπ hle hU frame M K hK hframe hM hsq
  obtain ⟨P, T, hP, hT, hnP, hnT, hpairs⟩ :=
    one_compact_scalar_derivative_is_enough_for_all_the_first_row_tests
      X μ a b B A hab hBA raw hraw U π c hc hπ hle hU frame M K hK hframe hM hsq
  refine ⟨P, T, hP, hT, hnP, hnT, ?_⟩
  intro σ D₀ B' A' ξ him χ e hχ C w g r hg hdual E hw htail
  obtain ⟨hunit, hmid, hend, hD, hrow⟩ := hpairs w g r C hg hdual E hw htail
  refine ⟨hunit, hmid, hend, hD, ?_⟩
  intro Ac Bc hAc hBc i φ hφ hk hs u row v L hv hvk hvs hd htest hu
  refine hrow Ac Bc hAc hBc i φ hφ hk hs ?_
  intro q hq
  obtain ⟨U₀, hU₀, hq₀⟩ := hq
  obtain ⟨hf, hfk, hfs, hdf⟩ :=
    the_single_physical_product_tests_every_pulled_column_before_completion
      U χ U₀ v L (fun k z => D₀ k (π z).2) M
      (fun k z => B' k (π z)) (fun k z => A' k (π z)) frame
      hU (fun z hz => (hχ z hz).2.1)
      (fun z hz => hU₀ (π z).2 (π z).1 (hχ z hz).1)
      hv hvk hvs hd (fun z hz => (hχ z hz).2.2)
  refine ⟨fun z => ⟪U₀ (χ z), v z⟫_ℝ, hf, hfk, hfs.trans hvs, ?_⟩
  have hpair := pull_event hπ hle (hq₀.and him)
  have hmem : ∀ᵐ z ∂τ, z ∈ U := ae_restrict_mem hU.measurableSet
  filter_upwards [hmem, hpair, hP q.fst, hT i q.snd, hu] with z hz hp hpz htz huz
  have hval : P q.fst z = frame z (U₀ (χ z)) :=
    hpz.trans (congrArg (frame z) hp.1.1)
  have hcol : T i q.snd z = ∑ k, M k i z • frame z
      (fderiv ℝ U₀ (χ z) (D₀ k (π z).2) +
        B' k (π z) * U₀ (χ z) - U₀ (χ z) * A' k (π z)) := by
    refine htz.trans (Finset.sum_congr rfl ?_)
    intro k _
    exact congrArg (fun x => M k i z • frame z x) (hp.1.2 k)
  change fderiv ℝ (fun x => ⟪U₀ (χ x), v x⟫_ℝ) z (e i) =
    ⟪T i q.snd z, φ z⟫_ℝ + ⟪P q.fst z, u z⟫_ℝ
  rw [hval, hcol, ← huz, ← htest z hz]
  exact hdf z hz hp.2 i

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
        ∀ (frame : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ) (K : ℝ),
        0 ≤ K →
        ContinuousOn (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) U →
        (∀ k i, ContinuousOn (M k i) U) →
        (∀ z ∈ U, ∀ i, ∑ k, (M k i z) ^ 2 ≤ K ^ 2) →
        ∃ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
          (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => frame u (z (π u))) ∧
          (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => ∑ k : Fin 4, M k i u • frame u (d (π u) k)) ∧
          (∀ z, ‖P z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖) ∧
          (∀ i d, ‖T i d‖ ≤ 4 * K * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) ∧
          ∀ (σ : X → EuclideanSpace ℝ (Fin 3)) (D₀ : Fin 4 → X → F₃)
            (B' A' : Fin 4 → ℝ × X → ℍᵣ),
          let ξ := fun p : ℝ × X => (p.1, σ p.2)
          (∀ᵐ p ∂ν, ∀ k, (B' k p).re = 0 ∧ (A' k p).re = 0) →
          let χ := ξ ∘ π
          let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
          (∀ z ∈ U, (π z).1 ∈ Icc a b ∧ ContDiffAt ℝ 1 χ z ∧
            ∀ i, fderiv ℝ χ z (e i) = ∑ k, M k i z • D₀ k (π z).2) →
          let C := fun q : W =>
            ∃ U₀ : F₃ → ℍᵣ,
              (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 U₀ (t, σ y)) ∧
              ∀ᵐ p ∂ν, q.fst p = U₀ (ξ p) ∧ ∀ i, q.snd p i =
                fderiv ℝ U₀ (ξ p) (D₀ i p.2) + B' i p * U₀ (ξ p) - U₀ (ξ p) * A' i p
          ∀ (w g : H) (r : Y),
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
          ∀ (Ac Bc : Fin 4 → E₄ → ℍᵣ),
            (∀ i, ContinuousOn (Ac i) U) → (∀ i, ContinuousOn (Bc i) U) →
            ∀ (i : Fin 4) (φ : E₄ → ℍᵣ),
            ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
            let u := fun z => fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) +
              Bc i z * φ z - φ z * Ac i z
            let row := fun (z : H) (d : Y) =>
              (∫ x, ⟪T i d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
            ∀ (v : E₄ → ℍᵣ) (L : E₄ → F₃ →L[ℝ] ℍᵣ),
            ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ U →
            (∀ z ∈ U, HasFDerivAt v ((L z).comp (fderiv ℝ χ z)) z) →
            (∀ z ∈ U, frame z (v z) = φ z) →
            (∀ᵐ z ∂τ, (∑ k, M k i z • frame z
              (L z (D₀ k (π z).2) + B' k (π z) * v z - v z * A' k (π z))) = u z) →
            row w r = 0 := every_raw_slab_pair_supplies_its_own_compact_scalar_witness.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryRawSlabPairSuppliesItsOwnCompactScalarWitness
