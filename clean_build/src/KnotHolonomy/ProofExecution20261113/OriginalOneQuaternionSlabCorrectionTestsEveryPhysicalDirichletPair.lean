import KnotHolonomy.ProofExecution20261113.OriginalTheQuaternionTimeRowControlsTheFullDirichletGraph
import KnotHolonomy.ProofExecution20261113.OriginalTheWholeTimeSlabAdmitsOneLinearWeakGaugeCorrection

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
open OriginalTheQuaternionTimeRowControlsTheFullDirichletGraph
open OriginalTheWholeTimeSlabAdmitsOneLinearWeakGaugeCorrection

namespace KnotHolonomy.ProofExecution20261113.OriginalOneQuaternionSlabCorrectionTestsEveryPhysicalDirichletPair

universe u

theorem one_quaternion_slab_correction_tests_every_physical_dirichlet_pair :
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
        let x := S f
        let w := g - J x
        let r := f - D x
        (∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0) ∧
        (∀ q ∈ raw, (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0) ∧
        (∀ z : V, ‖r‖ ≤ ‖f - D z‖) ∧
        (∀ z : V, ‖f - D z‖ = ‖r‖ ↔ z = x) ∧
        ‖f‖ ^ 2 = ‖r‖ ^ 2 + ‖D x‖ ^ 2 ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖D x‖ ≤ ‖f‖ ∧
        ‖J x‖ ≤ (b - a) * ‖f‖ ∧
        ‖x‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖f‖ ^ 2 ∧
        ‖w - g‖ ≤ (b - a) * ‖f‖ ∧
        ‖w‖ ≤ ‖g‖ + (b - a) * ‖f‖ ∧
        (∀ (L : H →L[ℝ] ℝ) (T : Y →L[ℝ] ℝ),
          (∀ q ∈ raw, L q.fst = T q.snd) → L g = T f → L w = T r) ∧
        ∃ q : ℕ → W, (∀ n, q n ∈ raw) ∧
          Tendsto (fun n => (q n).fst) atTop (𝓝 (J x)) ∧
          Tendsto (fun n => (q n).snd) atTop (𝓝 (D x)) ∧
          Tendsto (fun n => g - (q n).fst) atTop (𝓝 w) ∧
          Tendsto (fun n => f - (q n).snd) atTop (𝓝 r)) ∧
      ∀ (g g' : H) (f f' : Y),
        let w := g - J (S f)
        let w' := g' - J (S f')
        let r := f - D (S f)
        let r' := f' - D (S f')
        S f - S f' = S (f - f') ∧
        w - w' = (g - g') - J (S (f - f')) ∧
        r - r' = (f - f') - D (S (f - f')) ∧
        ‖S f - S f'‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖f - f'‖ ^ 2 ∧
        ‖(w - w') - (g - g')‖ ≤ (b - a) * ‖f - f'‖ ∧
        ‖w - w'‖ ≤ ‖g - g'‖ + (b - a) * ‖f - f'‖ ∧
        ‖r - r'‖ ≤ ‖f - f'‖ ∧
        ‖f - f'‖ ^ 2 = ‖r - r'‖ ^ 2 + ‖D (S f) - D (S f')‖ ^ 2 := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw V J D
  obtain ⟨domain, htest, henergy⟩ :=
    the_quaternion_time_row_controls_the_full_dirichlet_graph X μ a b B A hab hBA
  have hincl : raw ≤ domain := fun q hq => (htest q).2 (hraw q hq)
  have hinput :
    (∀ q ∈ raw, ∃ d : H, ‖d‖ ≤ ‖q.snd‖ ∧
      (∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => q.fst (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧
        AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t)) := by
    intro q hq
    obtain ⟨d, _, hnorm, hlines⟩ := henergy q (hincl hq)
    exact ⟨d, hnorm, hlines⟩
  obtain ⟨S, hleft, hunique, hcost, hdiff⟩ :=
    the_whole_time_slab_admits_one_linear_weak_gauge_correction.{0,u,u}
      (Quaternion ℝ) X μ Y a b raw hab hinput
  refine ⟨S, hleft, hunique, ?_, hdiff⟩
  intro g f x w r
  obtain ⟨horth, hrest⟩ := hcost g f
  refine ⟨horth, ?_, hrest⟩
  intro q hq
  have h : ⟪r, q.snd⟫_ℝ = 0 := horth q hq
  rw [MeasureTheory.L2.inner_def] at h
  exact h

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
        let x := S f
        let w := g - J x
        let r := f - D x
        (∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0) ∧
        (∀ q ∈ raw, (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0) ∧
        (∀ z : V, ‖r‖ ≤ ‖f - D z‖) ∧
        (∀ z : V, ‖f - D z‖ = ‖r‖ ↔ z = x) ∧
        ‖f‖ ^ 2 = ‖r‖ ^ 2 + ‖D x‖ ^ 2 ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖D x‖ ≤ ‖f‖ ∧
        ‖J x‖ ≤ (b - a) * ‖f‖ ∧
        ‖x‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖f‖ ^ 2 ∧
        ‖w - g‖ ≤ (b - a) * ‖f‖ ∧
        ‖w‖ ≤ ‖g‖ + (b - a) * ‖f‖ ∧
        (∀ (L : H →L[ℝ] ℝ) (T : Y →L[ℝ] ℝ),
          (∀ q ∈ raw, L q.fst = T q.snd) → L g = T f → L w = T r) ∧
        ∃ q : ℕ → W, (∀ n, q n ∈ raw) ∧
          Tendsto (fun n => (q n).fst) atTop (𝓝 (J x)) ∧
          Tendsto (fun n => (q n).snd) atTop (𝓝 (D x)) ∧
          Tendsto (fun n => g - (q n).fst) atTop (𝓝 w) ∧
          Tendsto (fun n => f - (q n).snd) atTop (𝓝 r)) ∧
      ∀ (g g' : H) (f f' : Y),
        let w := g - J (S f)
        let w' := g' - J (S f')
        let r := f - D (S f)
        let r' := f' - D (S f')
        S f - S f' = S (f - f') ∧
        w - w' = (g - g') - J (S (f - f')) ∧
        r - r' = (f - f') - D (S (f - f')) ∧
        ‖S f - S f'‖ ^ 2 ≤ (1 + (b - a) ^ 2) * ‖f - f'‖ ^ 2 ∧
        ‖(w - w') - (g - g')‖ ≤ (b - a) * ‖f - f'‖ ∧
        ‖w - w'‖ ≤ ‖g - g'‖ + (b - a) * ‖f - f'‖ ∧
        ‖r - r'‖ ≤ ‖f - f'‖ ∧
        ‖f - f'‖ ^ 2 = ‖r - r'‖ ^ 2 + ‖D (S f) - D (S f')‖ ^ 2 := one_quaternion_slab_correction_tests_every_physical_dirichlet_pair.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneQuaternionSlabCorrectionTestsEveryPhysicalDirichletPair
