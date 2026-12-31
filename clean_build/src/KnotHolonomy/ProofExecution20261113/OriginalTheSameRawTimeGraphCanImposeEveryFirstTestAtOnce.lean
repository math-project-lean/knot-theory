import KnotHolonomy.ProofExecution20261113.OriginalTheActualTimeRowHasAllItsMultipliersOnOneDomain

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
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace Classical
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open OriginalTheActualTimeRowHasAllItsMultipliersOnOneDomain

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameRawTimeGraphCanImposeEveryFirstTestAtOnce

universe u

private theorem good_product {η h ξ k : ℝ → ℝ}
    (g : (∀ t, HasDerivAt η (h t) t) ∧ Continuous h)
    (f : (∀ t, HasDerivAt ξ (k t) t) ∧ Continuous k) :
    (∀ t, HasDerivAt (fun s => η s * ξ s) (h t * ξ t + η t * k t) t) ∧
      Continuous (fun t => h t * ξ t + η t * k t) := by
  have hη : Continuous η := continuous_iff_continuousAt.mpr fun t => (g.1 t).continuousAt
  have hξ : Continuous ξ := continuous_iff_continuousAt.mpr fun t => (f.1 t).continuousAt
  exact ⟨fun t => (g.1 t).mul (f.1 t), (g.2.mul hξ).add (hη.mul f.2)⟩

theorem the_same_raw_time_graph_can_impose_every_first_test_at_once :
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
    let Good := fun η h : ℝ → ℝ => (∀ t, HasDerivAt η (h t) t) ∧ Continuous h
    ∀ tests : Set (W →ₗ[ℝ] ℝ),
    ∃ raw : Submodule ℝ W,
      (∀ q ∈ raw, Test q) ∧
      (∀ q ∈ raw, ∀ ℓ ∈ tests, ℓ q = 0) ∧
      (∀ η h, Good η h → ∀ q ∈ raw, ∃ q' ∈ raw,
        ∀ᵐ p ∂ν, q'.fst p = η p.1 • q.fst p ∧
          ∀ i : Fin 4, q'.snd p i = η p.1 • q.snd p i +
            if i = 0 then h p.1 • q.fst p else 0) ∧
      ∀ q : W, Test q →
        (∀ η h, Good η h → ∀ q' : W,
          (∀ᵐ p ∂ν, q'.fst p = η p.1 • q.fst p ∧
            ∀ i : Fin 4, q'.snd p i = η p.1 • q.snd p i +
              if i = 0 then h p.1 • q.fst p else 0) →
          ∀ ℓ ∈ tests, ℓ q' = 0) → q ∈ raw := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA Good tests
  obtain ⟨dom, M, hdom, hM, hunit, hcomp⟩ :=
    the_actual_time_row_has_all_its_multipliers_on_one_domain X μ a b B A hab hBA
  let raw : Submodule ℝ W :=
    { carrier := {q | q ∈ dom ∧ ∀ η h, Good η h → ∀ ℓ ∈ tests, ℓ (M η h q) = 0}
      zero_mem' := by
        refine ⟨dom.zero_mem, ?_⟩
        intro η h _g ℓ _hℓ
        rw [map_zero, map_zero]
      add_mem' := by
        intro q r hq hr
        refine ⟨dom.add_mem hq.1 hr.1, ?_⟩
        intro η h g ℓ hℓ
        rw [map_add, map_add, hq.2 η h g ℓ hℓ, hr.2 η h g ℓ hℓ, add_zero]
      smul_mem' := by
        intro c q hq
        refine ⟨dom.smul_mem c hq.1, ?_⟩
        intro η h g ℓ hℓ
        rw [map_smul, map_smul, hq.2 η h g ℓ hℓ, smul_zero] }
  refine ⟨raw, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact (hdom q).mp hq.1
  · intro q hq ℓ hℓ
    have g : Good (fun _ => 1) (fun _ => 0) :=
      ⟨fun t => hasDerivAt_const t (1 : ℝ), continuous_const⟩
    have h := hq.2 _ _ g ℓ hℓ
    rw [hunit] at h
    exact h
  · intro η h g q hq
    refine ⟨M η h q, ⟨(hM η h g q).2 hq.1, ?_⟩, (hM η h g q).1⟩
    intro ξ k f ℓ hℓ
    rw [hcomp ξ k η h f g q]
    exact hq.2 _ _ (good_product f g) ℓ hℓ
  · intro q hq hall
    refine ⟨(hdom q).mpr hq, ?_⟩
    intro η h g
    exact hall η h g (M η h q) (hM η h g q).1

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
    let Good := fun η h : ℝ → ℝ => (∀ t, HasDerivAt η (h t) t) ∧ Continuous h
    ∀ tests : Set (W →ₗ[ℝ] ℝ),
    ∃ raw : Submodule ℝ W,
      (∀ q ∈ raw, Test q) ∧
      (∀ q ∈ raw, ∀ ℓ ∈ tests, ℓ q = 0) ∧
      (∀ η h, Good η h → ∀ q ∈ raw, ∃ q' ∈ raw,
        ∀ᵐ p ∂ν, q'.fst p = η p.1 • q.fst p ∧
          ∀ i : Fin 4, q'.snd p i = η p.1 • q.snd p i +
            if i = 0 then h p.1 • q.fst p else 0) ∧
      ∀ q : W, Test q →
        (∀ η h, Good η h → ∀ q' : W,
          (∀ᵐ p ∂ν, q'.fst p = η p.1 • q.fst p ∧
            ∀ i : Fin 4, q'.snd p i = η p.1 • q.snd p i +
              if i = 0 then h p.1 • q.fst p else 0) →
          ∀ ℓ ∈ tests, ℓ q' = 0) → q ∈ raw := the_same_raw_time_graph_can_impose_every_first_test_at_once.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameRawTimeGraphCanImposeEveryFirstTestAtOnce
