import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakEllipticEquationAndHessianUseTheSameAffineScale

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  let t ← IO.monoMsNow
  let err ← IO.getStderr
  err.putStrLn s!"B969_BOUNDARY {label} {t}"
  err.flush

run_cmd recordBoundary "SOURCE_BEGIN"

private abbrev E := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev m : Measure E := volume
private abbrev d (f : E → ℝ) (i : Fin 4) (x : E) := fderiv ℝ f x (b i)

private abbrev Affine (y : E) (r : ℝ) (x : E) := y + r • x
private abbrev Inverse (y : E) (r : ℝ) (z : E) := r⁻¹ • (z - y)
private abbrev rvol (S : Set E) := m.restrict S
private abbrev volumeFactor (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((r ^ 4)⁻¹)

private def chart (y : E) (r : ℝ) (hr : r ≠ 0) : E ≃ₜ E :=
  (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft y)

private theorem chart_inverse (y : E) (r : ℝ) (hr : r ≠ 0) (z : E) :
    (chart y r hr).symm z = Inverse y r z := by
  apply (chart y r hr).injective
  rw [Homeomorph.apply_symm_apply]
  change z = y + r • (r⁻¹ • (z - y))
  rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
  abel

private theorem inverse_apply (y : E) (r : ℝ) (hr : r ≠ 0) (x : E) :
    Inverse y r (Affine y r x) = x := by
  rw [← chart_inverse y r hr]
  exact (chart y r hr).symm_apply_apply x

private theorem affine_apply_inverse (y : E) (r : ℝ) (hr : r ≠ 0) (z : E) :
    Affine y r (Inverse y r z) = z := by
  rw [← chart_inverse y r hr]
  exact (chart y r hr).apply_symm_apply z

private theorem inverse_as_affine (y : E) (r : ℝ) :
    Inverse y r = Affine (-(r⁻¹ • y)) r⁻¹ := by
  funext z
  change r⁻¹ • (z - y) = -(r⁻¹ • y) + r⁻¹ • z
  rw [smul_sub]
  abel

private theorem affine_norm_difference (y : E) (r : ℝ) (hr : 0 < r) (x z : E) :
    ‖Affine y r x - Affine y r z‖ = r * ‖x - z‖ := by
  have h : Affine y r x - Affine y r z = r • (x - z) := by
    change (y + r • x) - (y + r • z) = r • (x - z)
    rw [smul_sub]
    abel
  rw [h, norm_smul, Real.norm_of_nonneg hr.le]

private theorem affine_geometry (y : E) (r : ℝ) (hr : 0 < r) :
    (∀ (x : E) (s : ℝ), Affine y r '' Metric.ball x s =
      Metric.ball (Affine y r x) (r * s)) ∧
    (∀ S : Set E, MeasurableSet S →
      Measure.map (Affine y r) (rvol S) = volumeFactor r • rvol (Affine y r '' S)) := by
  obtain ⟨-, -, -, -, hBall, hMap, -⟩ :=
    OriginalWeakAffineRescalingPreservesItsActualCurvatureMass.the_original_weak_derivatives_and_physical_energy_follow_the_same_rescaling
      (∅ : Set E) ∅ isCompact_empty isOpen_empty (Subset.refl _) 0
      (fun _ _ _ => 0) 0 (fun _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ => 0)
      (fun c => Fin.elim0 c) y r hr
  exact ⟨fun x s => (hBall x s).1, hMap⟩

private theorem affine_map (y : E) (r : ℝ) (hr : 0 < r) {S T : Set E}
    (hS : MeasurableSet S) (hImage : Affine y r '' S = T) :
    Measure.map (Affine y r) (rvol S) = volumeFactor r • rvol T := by
  rw [← hImage]
  exact (affine_geometry y r hr).2 S hS

private theorem affine_integral (y : E) (r : ℝ) (hr : 0 < r) {S T : Set E}
    (hMap : Measure.map (Affine y r) (rvol S) = volumeFactor r • rvol T) (f : E → ℝ) :
    (∫ x, f (Affine y r x) ∂(rvol S)) = (r ^ 4)⁻¹ * (∫ x, f x ∂(rvol T)) := by
  have hEmb : MeasurableEmbedding (Affine y r) := (chart y r hr.ne').measurableEmbedding
  calc
    _ = ∫ x, f x ∂(Measure.map (Affine y r) (rvol S)) := (hEmb.integral_map f).symm
    _ = _ := by
      rw [hMap, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le 4))]

private theorem affine_memLp (y : E) (r : ℝ) (hr : 0 < r) {S T : Set E}
    (hMap : Measure.map (Affine y r) (rvol S) = volumeFactor r • rvol T)
    {f : E → ℝ} (hf : MemLp f 2 (rvol T)) :
    MemLp (f ∘ Affine y r) 2 (rvol S) := by
  have hWeighted : MemLp f 2 (Measure.map (Affine y r) (rvol S)) := by
    rw [hMap]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hWeighted.comp_of_map (chart y r hr.ne').measurable.aemeasurable

private theorem inverse_image (y : E) (r : ℝ) (hr : 0 < r) {S T : Set E}
    (hImage : Affine y r '' S = T) : Inverse y r '' T = S := by
  rw [← hImage, Set.image_image]
  have h : (fun x => Inverse y r (Affine y r x)) = id := funext (inverse_apply y r hr.ne')
  rw [h, Set.image_id]

run_cmd recordBoundary "ACTUAL_B936_AFFINE_GEOMETRY_AND_HAAR_END"


private def WeakOn (S : Set E) (u : E → ℝ) (g : Fin 4 → E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
    ∀ j : Fin 4, (∫ x, g j x * φ x ∂(rvol S)) = -(∫ x, u x * d φ j x ∂(rvol S))

private def pullTest (y : E) (r : ℝ) (φ : E → ℝ) : E → ℝ :=
  φ ∘ Inverse y r

private theorem pull_test_data (y : E) (r : ℝ) (hr : 0 < r) {S T : Set E}
    (hImage : Affine y r '' S = T) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hComp : HasCompactSupport φ) (hs : tsupport φ ⊆ S) :
    let θ := pullTest y r φ;
    ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ T ∧
    (∀ x, θ (Affine y r x) = φ x) ∧
    (∀ (j : Fin 4) x, d θ j (Affine y r x) = r⁻¹ * d φ j x) := by
  intro θ
  let e := chart y r hr.ne'
  have he : (e.symm : E → E) = Inverse y r := funext (chart_inverse y r hr.ne')
  have hθ : θ = φ ∘ e.symm := by rw [he]; rfl
  have hInvSmooth : ContDiff ℝ ∞ (Inverse y r) :=
    (contDiff_id.sub contDiff_const).const_smul r⁻¹
  have hdInv (z : E) : HasFDerivAt (Inverse y r) (r⁻¹ • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y).const_smul r⁻¹
  have hSupport : tsupport θ = e.symm ⁻¹' tsupport φ := by
    rw [hθ]
    exact tsupport_comp_eq_preimage φ e.symm
  refine ⟨hφ.comp hInvSmooth, ?_, ?_, ?_, ?_⟩
  · change IsCompact (tsupport θ)
    rw [hSupport]
    exact e.symm.isCompact_preimage.mpr hComp
  · rw [hSupport, ← hImage]
    intro z hz
    have hw : e.symm z ∈ S := hs hz
    exact ⟨e.symm z, hw, e.apply_symm_apply z⟩
  · intro x
    exact congrArg φ (inverse_apply y r hr.ne' x)
  · intro j x
    have hDiff :
        HasFDerivAt φ (fderiv ℝ φ (Inverse y r (Affine y r x))) (Inverse y r (Affine y r x)) :=
      (hφ.differentiable (by simp) _).hasFDerivAt
    have hRead : fderiv ℝ θ (Affine y r x) =
        (fderiv ℝ φ (Inverse y r (Affine y r x))).comp
          (r⁻¹ • ContinuousLinearMap.id ℝ E) :=
      (hDiff.comp (Affine y r x) (hdInv (Affine y r x))).fderiv
    change fderiv ℝ θ (Affine y r x) (b j) = _
    rw [hRead]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul, inverse_apply y r hr.ne', d]

private theorem pull_weak (y : E) (r : ℝ) (hr : 0 < r) {S T : Set E}
    (hImage : Affine y r '' S = T)
    (hMap : Measure.map (Affine y r) (rvol S) = volumeFactor r • rvol T)
    {u : E → ℝ} {g : Fin 4 → E → ℝ} (hWeak : WeakOn T u g) :
    WeakOn S (u ∘ Affine y r) (fun j x => r * g j (Affine y r x)) := by
  intro φ hφ hComp hs j
  let θ := pullTest y r φ
  obtain ⟨hθ, hθC, hθS, hValue, hDeriv⟩ := pull_test_data y r hr hImage hφ hComp hs
  have hOriginal := hWeak θ hθ hθC hθS j
  let left : E → ℝ := fun z => g j z * θ z
  let right : E → ℝ := fun z => u z * d θ j z
  have hL : (fun x => (r * g j (Affine y r x)) * φ x) =
      fun x => r * left (Affine y r x) := by
    funext x
    dsimp only [left]
    rw [show θ (Affine y r x) = φ x from hValue x]
    ring
  have hR : (fun x => u (Affine y r x) * d φ j x) =
      fun x => r * right (Affine y r x) := by
    funext x
    dsimp only [right]
    rw [show d θ j (Affine y r x) = r⁻¹ * d φ j x from hDeriv j x]
    calc
      _ = (r * r⁻¹) * (u (Affine y r x) * d φ j x) := by rw [mul_inv_cancel₀ hr.ne', one_mul]
      _ = _ := by ring
  change (∫ x, (r * g j (Affine y r x)) * φ x ∂(rvol S)) =
    -(∫ x, u (Affine y r x) * d φ j x ∂(rvol S))
  rw [hL, hR, integral_const_mul, integral_const_mul,
    affine_integral y r hr hMap left, affine_integral y r hr hMap right]
  change (∫ x, left x ∂(rvol T)) = -(∫ x, right x ∂(rvol T)) at hOriginal
  rw [hOriginal, mul_neg, mul_neg]

private theorem weak_scale (c : ℝ) {S : Set E} {u : E → ℝ} {g : Fin 4 → E → ℝ}
    (hWeak : WeakOn S u g) :
    WeakOn S (fun x => c * u x) (fun j x => c * g j x) := by
  intro φ hφ hc hs j
  have h := hWeak φ hφ hc hs j
  change (∫ x, (c * g j x) * φ x ∂(rvol S)) = -(∫ x, (c * u x) * d φ j x ∂(rvol S))
  simp only [mul_assoc, integral_const_mul, h, mul_neg]

run_cmd recordBoundary "EXACT_INVERSE_TEST_AND_SAME_WEAK_DERIVATIVE_END"

private def EquationOn (S : Set E) (D : E → Matrix (Fin 4) (Fin 4) ℝ)
    (g : Fin 4 → E → ℝ) (f : E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
    (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, D x i j * g j x * d φ i x ∂(rvol S)) =
      -(∫ x, f x * φ x ∂(rvol S))

private theorem pull_equation (y : E) (r : ℝ) (hr : 0 < r) {S T : Set E}
    (hImage : Affine y r '' S = T)
    (hMap : Measure.map (Affine y r) (rvol S) = volumeFactor r • rvol T)
    {D : E → Matrix (Fin 4) (Fin 4) ℝ} {g : Fin 4 → E → ℝ} {f : E → ℝ}
    (hEquation : EquationOn T D g f) :
    EquationOn S (D ∘ Affine y r) (fun j x => r * g j (Affine y r x))
      (fun x => r ^ 2 * f (Affine y r x)) := by
  intro φ hφ hc hs
  let θ := pullTest y r φ
  obtain ⟨hθ, hθC, hθS, hValue, hDeriv⟩ := pull_test_data y r hr hImage hφ hc hs
  let left (i j : Fin 4) (z : E) := D z i j * g j z * d θ i z
  let right (z : E) := f z * θ z
  let scale := r ^ 2 * (r ^ 4)⁻¹
  have hOld : (∑ i : Fin 4, ∑ j : Fin 4, ∫ z, left i j z ∂(rvol T)) =
      -(∫ z, right z ∂(rvol T)) :=
    hEquation θ hθ hθC hθS
  have hOne (i j : Fin 4) :
      (∫ x, D (Affine y r x) i j * (r * g j (Affine y r x)) * d φ i x ∂(rvol S)) =
        scale * (∫ z, left i j z ∂(rvol T)) := by
    have hFun : (fun x => D (Affine y r x) i j * (r * g j (Affine y r x)) * d φ i x) =
        fun x => r ^ 2 * left i j (Affine y r x) := by
      funext x
      dsimp only [left]
      rw [show d θ i (Affine y r x) = r⁻¹ * d φ i x from hDeriv i x]
      have hFactor : r ^ 2 * r⁻¹ = r := by
        rw [pow_two, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
      calc
        _ = r * (D (Affine y r x) i j * g j (Affine y r x) * d φ i x) := by ring
        _ = (r ^ 2 * r⁻¹) * (D (Affine y r x) i j * g j (Affine y r x) * d φ i x) :=
          congrArg (fun c => c * (D (Affine y r x) i j * g j (Affine y r x) * d φ i x))
            hFactor.symm
        _ = r ^ 2 * (D (Affine y r x) i j * g j (Affine y r x) * (r⁻¹ * d φ i x)) := by ring
    rw [hFun, integral_const_mul, affine_integral y r hr hMap (left i j)]
    exact (mul_assoc _ _ _).symm
  have hR : (∫ x, (r ^ 2 * f (Affine y r x)) * φ x ∂(rvol S)) =
      scale * (∫ z, right z ∂(rvol T)) := by
    have hFun : (fun x => (r ^ 2 * f (Affine y r x)) * φ x) =
        fun x => r ^ 2 * right (Affine y r x) := by
      funext x
      dsimp only [right]
      rw [show θ (Affine y r x) = φ x from hValue x, mul_assoc]
    rw [hFun, integral_const_mul, affine_integral y r hr hMap right]
    exact (mul_assoc _ _ _).symm
  change (∑ i : Fin 4, ∑ j : Fin 4,
    ∫ x, D (Affine y r x) i j * (r * g j (Affine y r x)) * d φ i x ∂(rvol S)) =
      -(∫ x, (r ^ 2 * f (Affine y r x)) * φ x ∂(rvol S))
  simp_rw [hOne]
  rw [hR]
  calc
    (∑ i : Fin 4, ∑ j : Fin 4, scale * (∫ z, left i j z ∂(rvol T))) =
        scale * (∑ i : Fin 4, ∑ j : Fin 4, ∫ z, left i j z ∂(rvol T)) := by
      simp only [Finset.mul_sum]
    _ = _ := by rw [hOld, mul_neg]

private theorem return_hessian (y : E) (r : ℝ) (hr : 0 < r) {S T : Set E}
    (hT : MeasurableSet T) (hImage : Affine y r '' S = T)
    (g : Fin 4 → E → ℝ) (H : Fin 4 → Fin 4 → E → ℝ)
    (hH : ∀ j k, MemLp (H k j) 2 (rvol S))
    (hWeak : ∀ j, WeakOn S (fun x => r * g j (Affine y r x)) (fun k => H k j)) :
    let H₀ := fun (k j : Fin 4) (z : E) => (r ^ 2)⁻¹ * H k j (Inverse y r z);
    (∀ j k, MemLp (H₀ k j) 2 (rvol T)) ∧
    ∀ j, WeakOn T (g j) (fun k => H₀ k j) := by
  intro H₀
  let a := -(r⁻¹ • y)
  let t := r⁻¹
  have ht : 0 < t := inv_pos.mpr hr
  have hInv : Inverse y r = Affine a t := inverse_as_affine y r
  have hReverse : Affine a t '' T = S := by
    rw [← hInv]
    exact inverse_image y r hr hImage
  have hMap := affine_map a t ht hT hReverse
  constructor
  · intro j k
    have hPull := affine_memLp a t ht hMap (hH j k)
    have h := hPull.const_mul (r ^ 2)⁻¹
    change MemLp (fun z => (r ^ 2)⁻¹ * H k j (Inverse y r z)) 2 (rvol T)
    rw [hInv]
    exact h
  · intro j
    have hRaw := pull_weak a t ht hReverse hMap (hWeak j)
    have hScaled := weak_scale t hRaw
    have hu : (fun z => t * ((fun x => r * g j (Affine y r x)) ∘ Affine a t) z) = g j := by
      funext z
      change r⁻¹ * (r * g j (Affine y r (Affine a t z))) = g j z
      rw [← hInv, affine_apply_inverse y r hr.ne', ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    have hD : (fun k z => t * (t * H k j (Affine a t z))) = fun k => H₀ k j := by
      funext k z
      change r⁻¹ * (r⁻¹ * H k j (Affine a t z)) = (r ^ 2)⁻¹ * H k j (Inverse y r z)
      rw [← hInv, ← mul_assoc, ← inv_pow, pow_two]
    rw [hu, hD] at hScaled
    exact hScaled

run_cmd recordBoundary "AFFINE_MATRIX_EQUATION_AND_SAME_RETURNED_HESSIAN_END"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_same_affine_chart_transports_the_original_weak_equation_and_returns_its_Hessian :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let m : Measure E4 := volume;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let W := fun (B : Set E4) (u : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict B)) =
        -(∫ x : E4, u x * d φ j x ∂(m.restrict B));
  let Equation := fun (B : Set E4) (D : E4 → Matrix (Fin 4) (Fin 4) ℝ)
      (g : Fin 4 → E4 → ℝ) (f : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, D x i j * g j x * d φ i x ∂(m.restrict B)) =
        -(∫ x : E4, f x * φ x ∂(m.restrict B));
  ∀ (y : E4) (ρ : ℝ), 0 < ρ →
    let B := Metric.ball y ρ;
    let U := Metric.ball (0 : E4) 1;
    let B₀ := Metric.ball y (ρ/4);
    let U₀ := Metric.ball (0 : E4) (1/4);
    let Ψ := fun x : E4 => y + ρ • x;
    let J := fun z : E4 => ρ⁻¹ • (z-y);
    Ψ '' U = B ∧ Ψ '' U₀ = B₀ ∧
    Measure.map Ψ (m.restrict U) = ENNReal.ofReal ((ρ^4)⁻¹) • m.restrict B ∧
    Measure.map Ψ (m.restrict U₀) = ENNReal.ofReal ((ρ^4)⁻¹) • m.restrict B₀ ∧
    ∀ (D : E4 → Matrix (Fin 4) (Fin 4) ℝ) (M L c : ℝ), 0 ≤ M → 0 ≤ L → 0 < c →
      (∀ i j : Fin 4, ContinuousOn (fun x => D x i j) B) →
      (∀ x ∈ B, ∀ i j : Fin 4, |D x i j| ≤ M) →
      (∀ x ∈ B, ∀ z ∈ B, ∀ i j : Fin 4, |D x i j - D z i j| ≤ L * ‖x-z‖) →
      (∀ x ∈ B, ∀ ξ : Fin 4 → ℝ,
        c * (∑ i, (ξ i)^2) ≤ ∑ i, ∑ j, ξ i * D x i j * ξ j) →
      ∀ (u f : E4 → ℝ) (g : Fin 4 → E4 → ℝ),
        MemLp u 2 (m.restrict B) → MemLp f 2 (m.restrict B) →
        (∀ j : Fin 4, MemLp (g j) 2 (m.restrict B)) → W B u g → Equation B D g f →
        let D₁ := fun x : E4 => D (Ψ x);
        let u₁ := fun x : E4 => u (Ψ x);
        let f₁ := fun x : E4 => ρ^2 * f (Ψ x);
        let g₁ := fun (j : Fin 4) (x : E4) => ρ * g j (Ψ x);
        (∀ i j : Fin 4, ContinuousOn (fun x => D₁ x i j) U) ∧
        (∀ x ∈ U, ∀ i j : Fin 4, |D₁ x i j| ≤ M) ∧
        (∀ x ∈ U, ∀ z ∈ U, ∀ i j : Fin 4, |D₁ x i j - D₁ z i j| ≤ (ρ*L) * ‖x-z‖) ∧
        (∀ x ∈ U, ∀ ξ : Fin 4 → ℝ,
          c * (∑ i, (ξ i)^2) ≤ ∑ i, ∑ j, ξ i * D₁ x i j * ξ j) ∧
        MemLp u₁ 2 (m.restrict U) ∧ MemLp f₁ 2 (m.restrict U) ∧
        (∀ j : Fin 4, MemLp (g₁ j) 2 (m.restrict U)) ∧
        W U u₁ g₁ ∧ Equation U D₁ g₁ f₁ ∧
        ∀ H : Fin 4 → Fin 4 → E4 → ℝ,
          (∀ j k : Fin 4, MemLp (H k j) 2 (m.restrict U₀)) →
          (∀ j : Fin 4, W U₀ (g₁ j) (fun k => H k j)) →
          let H₀ := fun (k j : Fin 4) (z : E4) => (ρ^2)⁻¹ * H k j (J z);
          (∀ j k : Fin 4, MemLp (H₀ k j) 2 (m.restrict B₀)) ∧
          ∀ j : Fin 4, W B₀ (g j) (fun k => H₀ k j)
:= by
  intro E4 b₀ m₀ d₀ W₀ Eq₀ y ρ hρ B U B₀ U₀ Ψ J
  have hGeo := affine_geometry y ρ hρ
  have hCenter : Affine y ρ (0 : E4) = y := by
    change y + ρ • (0 : E4) = y
    rw [smul_zero, add_zero]
  have hB : Affine y ρ '' U = B := by
    have h := hGeo.1 (0 : E4) 1
    rw [hCenter, mul_one] at h
    exact h
  have hB₀ : Affine y ρ '' U₀ = B₀ := by
    have h := hGeo.1 (0 : E4) (1 / 4)
    rw [hCenter, mul_one_div] at h
    exact h
  have hMainMap := affine_map y ρ hρ Metric.isOpen_ball.measurableSet hB
  have hInnerMap := affine_map y ρ hρ Metric.isOpen_ball.measurableSet hB₀
  refine ⟨hB, hB₀, hMainMap, hInnerMap, ?_⟩
  intro D M L c _hM _hL _hc hDC hDB hLip hCoerce u f g hu hf hg hW hEq D₁ u₁ f₁ g₁
  have hMaps : MapsTo (Affine y ρ) U B := by
    intro x hx
    rw [← hB]
    exact ⟨x, hx, rfl⟩
  have hDC₁ (i j : Fin 4) : ContinuousOn (fun x => D₁ x i j) U :=
    (hDC i j).comp (chart y ρ hρ.ne').continuous.continuousOn hMaps
  have hDB₁ (x : E4) (hx : x ∈ U) (i j : Fin 4) : |D₁ x i j| ≤ M := hDB _ (hMaps hx) i j
  have hLip₁ (x : E4) (hx : x ∈ U) (z : E4) (hz : z ∈ U) (i j : Fin 4) :
      |D₁ x i j - D₁ z i j| ≤ (ρ * L) * ‖x - z‖ := by
    calc
      _ ≤ L * ‖Affine y ρ x - Affine y ρ z‖ := hLip _ (hMaps hx) _ (hMaps hz) i j
      _ = _ := by rw [affine_norm_difference y ρ hρ]; ring
  have hCoerce₁ (x : E4) (hx : x ∈ U) (ξ : Fin 4 → ℝ) :
      c * (∑ i, (ξ i)^2) ≤ ∑ i, ∑ j, ξ i * D₁ x i j * ξ j :=
    hCoerce _ (hMaps hx) ξ
  have hu₁ : MemLp u₁ 2 (rvol U) := affine_memLp y ρ hρ hMainMap hu
  have hf₁ : MemLp f₁ 2 (rvol U) := (affine_memLp y ρ hρ hMainMap hf).const_mul (ρ ^ 2)
  have hg₁ (j : Fin 4) : MemLp (g₁ j) 2 (rvol U) :=
    (affine_memLp y ρ hρ hMainMap (hg j)).const_mul ρ
  have hW₁ : WeakOn U u₁ g₁ := pull_weak y ρ hρ hB hMainMap hW
  have hEq₁ : EquationOn U D₁ g₁ f₁ := pull_equation y ρ hρ hB hMainMap hEq
  refine ⟨hDC₁, hDB₁, hLip₁, hCoerce₁, hu₁, hf₁, hg₁, hW₁, hEq₁, ?_⟩
  intro H hH hWeakH
  exact return_hessian y ρ hρ Metric.isOpen_ball.measurableSet hB₀ g H hH hWeakH

run_cmd recordBoundary "EXACT_ORIGINAL_AFFINE_HESSIAN_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalWeakEllipticEquationAndHessianUseTheSameAffineScale
