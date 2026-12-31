import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import KnotHolonomy.ProofExecution20261113.OriginalWeakBallEquationAcceptsTheSameSupportedWeakTests
import KnotHolonomy.ProofExecution20261113.OriginalWeakEllipticEquationHasItsActualLocalHessian
import KnotHolonomy.ProofExecution20261113.OriginalWeakEllipticEquationAndHessianUseTheSameAffineScale

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakEllipticEquationHasItsHessianOnTheSameQuarterBall

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  let t ← IO.monoMsNow
  let err ← IO.getStderr
  err.putStrLn s!"B971_BOUNDARY {label} {t}"
  err.flush

run_cmd recordBoundary "SOURCE_BEGIN"

private abbrev E := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev m : Measure E := volume
private abbrev rvol (S : Set E) := m.restrict S
private abbrev U : Set E := Metric.ball (0 : E) 1
private abbrev U₀ : Set E := Metric.ball (0 : E) (1 / 4)
private abbrev K : Set E := Metric.ball (0 : E) (3 / 4)
private abbrev μ₁ := rvol U
private abbrev ν₁ := rvol U₀
private abbrev F := Lp ℝ 2 μ₁
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev L₁ := Lp ℝ 2 ν₁
private abbrev d (φ : E → ℝ) (j : Fin 4) (x : E) := fderiv ℝ φ x (b j)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev Affine (y : E) (r : ℝ) (x : E) := y + r • x
private abbrev Inverse (y : E) (r : ℝ) (z : E) := r⁻¹ • (z - y)
private abbrev volFactor (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((r ^ 4)⁻¹)

private theorem affine_embedding (y : E) (r : ℝ) (hr : r ≠ 0) :
    MeasurableEmbedding (Affine y r) :=
  ((Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft y)).measurableEmbedding

private theorem inverse_apply (y : E) (r : ℝ) (hr : r ≠ 0) (x : E) :
    Inverse y r (Affine y r x) = x := by
  have h : y + r • x - y = r • x := by abel
  change r⁻¹ • (y + r • x - y) = x
  rw [h, smul_smul, inv_mul_cancel₀ hr, one_smul]

private theorem square_norm_toLp {η : Measure E} {f : E → ℝ} (hf : MemLp f 2 η) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂η := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [Real.inner_apply, hx, pow_two]

private theorem affine_scaled_norm {η ν : Measure E} {ψ : E → E}
    (hψ : MeasurableEmbedding ψ) {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hMap : Measure.map ψ η = volFactor r • ν)
    {f : E → ℝ} (hf : MemLp f 2 ν)
    (hScaled : MemLp (fun x => c * f (ψ x)) 2 η) :
    ‖hScaled.toLp (fun x => c * f (ψ x))‖ =
      c * (r ^ 2)⁻¹ * (eLpNorm f 2 ν).toReal := by
  rw [← Lp.norm_toLp f hf]
  have hMapSq :
      (∫ x, f (ψ x) ^ 2 ∂η) = (r ^ 4)⁻¹ * (∫ x, f x ^ 2 ∂ν) := by
    calc
      _ = ∫ x, f x ^ 2 ∂(Measure.map ψ η) := (hψ.integral_map (fun x => f x ^ 2)).symm
      _ = _ := by
        rw [hMap, integral_smul_measure, smul_eq_mul,
          ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le 4))]
  have hScaleSq : (fun x => (c * f (ψ x)) ^ 2) = fun x => c ^ 2 * f (ψ x) ^ 2 := by
    funext x
    ring
  have hInvPow : (r ^ 4)⁻¹ = ((r ^ 2)⁻¹) ^ 2 := by
    calc
      _ = ((r ^ 2) ^ 2)⁻¹ := by rw [← pow_mul]
      _ = _ := (inv_pow _ _).symm
  have hSq : ‖hScaled.toLp (fun x => c * f (ψ x))‖ ^ 2 =
      (c * (r ^ 2)⁻¹ * ‖hf.toLp f‖) ^ 2 := by
    rw [square_norm_toLp hScaled, hScaleSq, integral_const_mul, hMapSq, ← square_norm_toLp hf, hInvPow]
    ring
  have hs : 0 ≤ c * (r ^ 2)⁻¹ * ‖hf.toLp f‖ :=
    mul_nonneg (mul_nonneg hc (inv_nonneg.mpr (sq_nonneg r))) (norm_nonneg _)
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) hs).1 hSq.le)
    ((sq_le_sq₀ hs (norm_nonneg _)).1 hSq.ge)

run_cmd recordBoundary "DIMENSION_FOUR_EXACT_L2_SCALING_END"


private def WeakOn (S : Set E) (u : E → ℝ) (g : Fin 4 → E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
    ∀ j : Fin 4, (∫ x, g j x * φ x ∂(rvol S)) = -(∫ x, u x * d φ j x ∂(rvol S))

private def EquationOn (S : Set E) (D : E → Matrix (Fin 4) (Fin 4) ℝ)
    (g : Fin 4 → E → ℝ) (f : E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
    (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, D x i j * g j x * d φ i x ∂(rvol S)) =
      -(∫ x, f x * φ x ∂(rvol S))

private abbrev value (a : A) : E → ℝ := (a 0 : F)
private abbrev gradient (a : A) (j : Fin 4) : E → ℝ := (a j.succ : F)

private theorem weak_congr {S : Set E} {u u' : E → ℝ} {g g' : Fin 4 → E → ℝ}
    (hu : u' =ᵐ[rvol S] u) (hg : ∀ j, g' j =ᵐ[rvol S] g j)
    (hWeak : WeakOn S u g) : WeakOn S u' g' := by
  intro φ hφ hc hs j
  have hL : (∫ x, g' j x * φ x ∂(rvol S)) = ∫ x, g j x * φ x ∂(rvol S) :=
    integral_congr_ae ((hg j).mul (Filter.EventuallyEq.rfl : φ =ᵐ[rvol S] φ))
  have hR : (∫ x, u' x * d φ j x ∂(rvol S)) = ∫ x, u x * d φ j x ∂(rvol S) :=
    integral_congr_ae (hu.mul (Filter.EventuallyEq.rfl : d φ j =ᵐ[rvol S] d φ j))
  rw [hL, hR]
  exact hWeak φ hφ hc hs j

private theorem equation_congr {S : Set E} {D : E → Matrix (Fin 4) (Fin 4) ℝ}
    {g g' : Fin 4 → E → ℝ} {f f' : E → ℝ}
    (hg : ∀ j, g' j =ᵐ[rvol S] g j) (hf : f' =ᵐ[rvol S] f)
    (hEq : EquationOn S D g f) : EquationOn S D g' f' := by
  intro φ hφ hc hs
  have hL :
      (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, D x i j * g' j x * d φ i x ∂(rvol S)) =
        ∑ i : Fin 4, ∑ j : Fin 4, ∫ x, D x i j * g j x * d φ i x ∂(rvol S) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [hg j] with x hx
    rw [hx]
  have hR : (∫ x, f' x * φ x ∂(rvol S)) = ∫ x, f x * φ x ∂(rvol S) :=
    integral_congr_ae (hf.mul (Filter.EventuallyEq.rfl : φ =ᵐ[rvol S] φ))
  rw [hL, hR]
  exact hEq φ hφ hc hs

private def unitJet {u : E → ℝ} {g : Fin 4 → E → ℝ}
    (hu : MemLp u 2 μ₁) (hg : ∀ j, MemLp (g j) 2 μ₁) : A :=
  WithLp.toLp 2 (Fin.cases (hu.toLp u) (fun j => (hg j).toLp (g j)))

private theorem unit_value {u : E → ℝ} {g : Fin 4 → E → ℝ}
    (hu : MemLp u 2 μ₁) (hg : ∀ j, MemLp (g j) 2 μ₁) :
    value (unitJet hu hg) =ᵐ[μ₁] u :=
  hu.coeFn_toLp

private theorem unit_gradient {u : E → ℝ} {g : Fin 4 → E → ℝ}
    (hu : MemLp u 2 μ₁) (hg : ∀ j, MemLp (g j) 2 μ₁) (j : Fin 4) :
    gradient (unitJet hu hg) j =ᵐ[μ₁] g j :=
  (hg j).coeFn_toLp

private theorem actual_supported_equation
    (D : E → Matrix (Fin 4) (Fin 4) ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hC : ∀ i j : Fin 4, ContinuousOn (fun x => D x i j) U)
    (hB : ∀ x ∈ U, ∀ i j : Fin 4, |D x i j| ≤ M)
    (a : A) (f : F) (hEq : EquationOn U D (gradient a) (f : E → ℝ)) :
    ∀ v : A, WeakOn U (value v) (gradient v) →
      (∀ᵐ x ∂μ₁, x ∉ K → value v x = 0) →
      (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, D x i j * gradient a j x * gradient v i x ∂μ₁) =
        -(∫ x, f x * value v x ∂μ₁) := by
  have hMeas (i j : Fin 4) : AEStronglyMeasurable (fun x => D x i j) μ₁ :=
    (hC i j).aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have hBound : ∀ᵐ x ∂μ₁, ∀ i j : Fin 4, |D x i j| ≤ M :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet (μ := m)).mono hB
  intro v hWeak hvSupport
  exact (OriginalWeakBallEquationAcceptsTheSameSupportedWeakTests.the_same_weak_equation_accepts_all_actual_supported_weak_tests
    D M hM hMeas hBound a f hEq v hWeak hvSupport).2

run_cmd recordBoundary "SAME_UNIT_JET_AND_B965_SUPPORTED_EQUATION_END"

private abbrev returnedCell (y : E) (r : ℝ) (h : L₁) (z : E) :=
  (r ^ 2)⁻¹ * h (Inverse y r z)

private theorem returned_norm {ν : Measure E} (y : E) (r : ℝ) (hr : 0 < r)
    (hMap : Measure.map (Affine y r) ν₁ = volFactor r • ν)
    (h : L₁) (hh : MemLp (returnedCell y r h) 2 ν) :
    ‖hh.toLp (returnedCell y r h)‖ = ‖h‖ := by
  let q := returnedCell y r h
  have hPow : r ^ 2 ≠ 0 := pow_ne_zero _ hr.ne'
  have hRepr (x : E) : r ^ 2 * q (Affine y r x) = h x := by
    change r ^ 2 * ((r ^ 2)⁻¹ * h (Inverse y r (Affine y r x))) = h x
    rw [inverse_apply y r hr.ne', ← mul_assoc, mul_inv_cancel₀ hPow, one_mul]
  have hP : MemLp (fun x => r ^ 2 * q (Affine y r x)) 2 ν₁ :=
    (Lp.memLp h).ae_eq (Eventually.of_forall fun x => (hRepr x).symm)
  have hLp : hP.toLp (fun x => r ^ 2 * q (Affine y r x)) = h := by
    apply Lp.ext
    exact hP.coeFn_toLp.trans (Eventually.of_forall hRepr)
  have hNorm := affine_scaled_norm (affine_embedding y r hr.ne') hr (sq_nonneg r) hMap hh hP
  rw [hLp, mul_inv_cancel₀ hPow, one_mul, ← Lp.norm_toLp _ hh] at hNorm
  exact hNorm.symm

private theorem inverse_gradient_factor {r : ℝ} (hr : 0 < r) : r * (r ^ 2)⁻¹ = r⁻¹ := by
  calc
    _ = r⁻¹ * (r * r⁻¹) := by rw [← inv_pow, pow_two]; ring
    _ = _ := by rw [mul_inv_cancel₀ hr.ne', mul_one]

run_cmd recordBoundary "SAME_RETURNED_HESSIAN_NORM_END"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_original_local_weak_solution_has_its_actual_symmetric_Hessian_on_the_quarter_ball :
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
  ∀ (y : E4) (ρ M L c : ℝ), 0 < ρ → 0 ≤ M → 0 ≤ L → 0 < c →
    let B := Metric.ball y ρ;
    let B₀ := Metric.ball y (ρ/4);
    let μ := m.restrict B;
    let ν := m.restrict B₀;
    let Lp₀ := Lp ℝ 2 ν;
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : E4 → Matrix (Fin 4) (Fin 4) ℝ),
        (∀ i j : Fin 4, ContinuousOn (fun x => D x i j) B) →
        (∀ x ∈ B, ∀ i j : Fin 4, |D x i j| ≤ M) →
        (∀ x ∈ B, ∀ z ∈ B, ∀ i j : Fin 4, |D x i j - D z i j| ≤ L * ‖x-z‖) →
        (∀ x ∈ B, ∀ ξ : Fin 4 → ℝ,
          c * (∑ i, (ξ i)^2) ≤ ∑ i, ∑ j, ξ i * D x i j * ξ j) →
        ∀ (u f : E4 → ℝ) (g : Fin 4 → E4 → ℝ),
          MemLp u 2 μ → MemLp f 2 μ → (∀ j : Fin 4, MemLp (g j) 2 μ) →
          W B u g → Equation B D g f →
          ∃ H : Fin 4 → Fin 4 → Lp₀,
            (∀ j : Fin 4, W B₀ (g j) (fun k => ((H k j : Lp₀) : E4 → ℝ))) ∧
            (∀ k j : Fin 4, H k j = H j k) ∧
            (∀ k j : Fin 4, ‖H k j‖ ≤ C * ((eLpNorm f 2 μ).toReal +
              ρ⁻¹ * ∑ i : Fin 4, (eLpNorm (g i) 2 μ).toReal))
:= by
  intro E4 b₀ m₀ d₀ W₀ Eq₀ y ρ M L c hρ hM hL hc B B₀ μ ν Lp₀
  obtain ⟨C, hC, hUnit⟩ :=
    OriginalWeakEllipticEquationHasItsActualLocalHessian.the_same_original_weak_solution_has_its_unique_symmetric_local_Hessian
      c (ρ * L) M hc (mul_nonneg hρ.le hL) hM
  obtain ⟨-, -, hMap, hMap₀, hTransport⟩ :=
    OriginalWeakEllipticEquationAndHessianUseTheSameAffineScale.the_same_affine_chart_transports_the_original_weak_equation_and_returns_its_Hessian
      y ρ hρ
  refine ⟨C, hC, ?_⟩
  intro D hDC hB hLip hCoerce u f g hu hf hg hWeak hEq
  let Ψ := Affine y ρ
  let u₁ := fun x => u (Ψ x)
  let f₁ := fun x => ρ ^ 2 * f (Ψ x)
  let g₁ := fun (j : Fin 4) x => ρ * g j (Ψ x)
  let D₁ := fun x => D (Ψ x)
  obtain ⟨hDC₁, hB₁, hLip₁, hCoerce₁, hu₁, hf₁, hg₁, hW₁, hEq₁, hReturn⟩ :=
    hTransport D M L c hM hL hc hDC hB hLip hCoerce u f g hu hf hg hWeak hEq
  let a := unitJet hu₁ hg₁
  let F₁ : F := hf₁.toLp f₁
  have hV : value a =ᵐ[μ₁] u₁ := unit_value hu₁ hg₁
  have hG (j : Fin 4) : gradient a j =ᵐ[μ₁] g₁ j := unit_gradient hu₁ hg₁ j
  have hF : (F₁ : E → ℝ) =ᵐ[μ₁] f₁ := hf₁.coeFn_toLp
  have hW : WeakOn U (value a) (gradient a) := weak_congr hV hG hW₁
  have hUnitEq : EquationOn U D₁ (gradient a) (F₁ : E → ℝ) := equation_congr hG hF hEq₁
  have hTests := actual_supported_equation D₁ M hM hDC₁ hB₁ a F₁ hUnitEq
  obtain ⟨H₁, hSecond, hBound, hSymm, -⟩ := hUnit D₁ hB₁ hLip₁ hCoerce₁ a F₁ hW hTests
  have hRestriction : ν₁ ≤ μ₁ := Measure.restrict_mono (Metric.ball_subset_ball (by norm_num)) le_rfl
  have hSecondRaw (j : Fin 4) : WeakOn U₀ (g₁ j) (fun k => (H₁ k j : E → ℝ)) := by
    have hw : WeakOn U₀ (gradient a j) (fun k => (H₁ k j : E → ℝ)) := by
      intro φ hφ hComp hSupp k
      exact hSecond k j φ hφ hComp hSupp
    exact weak_congr ((hG j).symm.filter_mono hRestriction.absolutelyContinuous.ae_le)
      (fun _ => Filter.EventuallyEq.rfl) hw
  obtain ⟨hPhysicalLp, hPhysicalWeak⟩ := hReturn
    (fun k j => (H₁ k j : E → ℝ)) (fun j k => Lp.memLp (H₁ k j)) hSecondRaw
  let H (k j : Fin 4) : Lp₀ :=
    (hPhysicalLp j k).toLp (returnedCell y ρ (H₁ k j))
  have hRep (k j : Fin 4) : (H k j : E → ℝ) =ᵐ[ν] returnedCell y ρ (H₁ k j) :=
    (hPhysicalLp j k).coeFn_toLp
  have hNormf : ‖F₁‖ = (eLpNorm f 2 μ).toReal := by
    have hn := affine_scaled_norm (affine_embedding y ρ hρ.ne') hρ (sq_nonneg ρ) hMap hf hf₁
    rw [mul_inv_cancel₀ (pow_ne_zero 2 hρ.ne'), one_mul] at hn
    exact hn
  have hNormg (j : Fin 4) : ‖a j.succ‖ = ρ⁻¹ * (eLpNorm (g j) 2 μ).toReal := by
    have hn := affine_scaled_norm (affine_embedding y ρ hρ.ne') hρ hρ.le hMap (hg j) (hg₁ j)
    rw [inverse_gradient_factor hρ] at hn
    exact hn
  have hSum : (∑ i : Fin 4, ‖a i.succ‖) = ρ⁻¹ * ∑ i : Fin 4, (eLpNorm (g i) 2 μ).toReal := by
    simp only [hNormg, Finset.mul_sum]
  refine ⟨H, ?_, ?_, ?_⟩
  · intro j
    exact weak_congr Filter.EventuallyEq.rfl (fun k => hRep k j) (hPhysicalWeak j)
  · intro k j
    apply Lp.ext
    have hSymmRep : returnedCell y ρ (H₁ k j) =ᵐ[ν] returnedCell y ρ (H₁ j k) :=
      Eventually.of_forall fun z => congrArg (fun cell : L₁ => returnedCell y ρ cell z) (hSymm k j)
    exact (hRep k j).trans (hSymmRep.trans (hRep j k).symm)
  · intro k j
    have hN : ‖H k j‖ = ‖H₁ k j‖ := returned_norm y ρ hρ hMap₀ (H₁ k j) (hPhysicalLp j k)
    rw [hN, ← hNormf, ← hSum]
    exact hBound k j

run_cmd recordBoundary "EXACT_ORIGINAL_QUARTER_HESSIAN_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalWeakEllipticEquationHasItsHessianOnTheSameQuarterBall
