import KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges
import KnotHolonomy.ProofExecution20261113.OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues

set_option linter.unusedVariables false in
def ExpectedWholeB2674 : Prop :=
  let E4 := EuclideanSpace ℝ (Fin 4);
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  let OneForm := Fin 4 → E4 → K;
  let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
  let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
  let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
  let da := fun (A : OneForm) (i j : Fin 4) (x : E4) => d i (A j) x - d j (A i) x;
  let F := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
    da A i j x + A i x * A j x - A j x * A i x;
  let cyc := fun (C : OneForm) (Q : Fin 4 → Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
    C i x * Q j k x + C j x * Q k i x + C k x * Q i j x;
  let sq := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
    A i x * A j x - A j x * A i x;
  let CS := fun (A : OneForm) (i j k : Fin 4) (x : E4) =>
    Matrix.trace (cyc A (da A) i j k x + (2 / 3 : ℂ) • cyc A (sq A) i j k x);
  let a := fun (A B : OneForm) (i : Fin 4) (x : E4) => A i x - B i x;
  let Da := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
    da (a A B) i j x + B i x * a A B j x - a A B j x * B i x
      - B j x * a A B i x + a A B i x * B j x;
  let T := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
    Matrix.trace (2 • cyc (a A B) (F B) i j k x +
      cyc (a A B) (Da A B) i j k x + (2 / 3 : ℂ) • cyc (a A B) (sq (a A B)) i j k x);
  let Q := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
    Matrix.trace (B i x * a A B j x - B j x * a A B i x);
  let dQ := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
    dc i (Q A B j k) x - dc j (Q A B i k) x + dc k (Q A B i j) x;
  let dT := fun (A B : OneForm) (x : E4) =>
    dc 0 (T A B 1 2 3) x - dc 1 (T A B 0 2 3) x + dc 2 (T A B 0 1 3) x - dc 3 (T A B 0 1 2) x;
  let wedge := fun (A : OneForm) (x : E4) => (2 : ℂ) * Matrix.trace
    (F A 0 1 x * F A 2 3 x - F A 0 2 x * F A 1 3 x + F A 0 3 x * F A 1 2 x);
  let E3 := EuclideanSpace ℝ (Fin 3);
  let e := fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : E3);
  let normChar := fun z : ℂ => z.re / (8 * Real.pi ^ 2);
  let density := fun (A B : OneForm) (x : E4) => normChar (wedge A x - wedge B x);
  ∃ form : OneForm → OneForm → E4 → E4 [⋀^Fin 3]→L[ℝ] ℂ,
    (∀ (A B : OneForm) (x : E4) (i j k : Fin 4), form A B x ![b i, b j, b k] = T A B i j k x) ∧
    ∀ (O V : Set E4) (q : E4 → E4) (A B : OneForm) (g h : E4 → K) (χ : E4 → ℝ),
      IsOpen O → IsOpen V → MapsTo q O V → ContDiffOn ℝ ∞ q O →
      (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
      ContDiffOn ℝ ∞ g O → ContDiffOn ℝ ∞ h O →
      (∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) → ContDiffOn ℝ ∞ χ V →
      let pull := fun (C : OneForm) (i : Fin 4) (x : E4) =>
        ∑ j : Fin 4, (fderiv ℝ q x (b i)) j • C j (q x);
      let transform := fun (C : OneForm) (i : Fin 4) (x : E4) =>
        g x * pull C i x * h x - d i g x * h x;
      let A' := transform A;
      let B' := transform B;
      (∀ x ∈ O, density A' B' x = (LinearMap.det (fderiv ℝ q x).toLinearMap) * density A B (q x)) ∧
      (∀ x ∈ O, ∀ v : Fin 3 → E4,
        χ (q x) * normChar (form A' B' x v) =
          χ (q x) * normChar (form A B (q x) (fun i => fderiv ℝ q x (v i)))) ∧
      (∀ (D : Set E4) (sign : ℝ), MeasurableSet D → D ⊆ O → InjOn q D →
        (sign = 1 ∨ sign = -1) →
        (∀ x ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ q x).toLinearMap) →
        (∫ x in D, χ (q x) * density A' B' x) =
          sign * (∫ y in q '' D, χ y * density A B y)) ∧
      ∀ (U W : Set E3) (src dst : E3 → E4) (ψ : E3 → E3),
        IsOpen U → IsOpen W → MapsTo src U O → MapsTo dst W V → MapsTo ψ U W →
        ContDiffOn ℝ ∞ src U → ContDiffOn ℝ ∞ dst W → ContDiffOn ℝ ∞ ψ U →
        EqOn (q ∘ src) (dst ∘ ψ) U →
        let left := fun z : E3 => χ (q (src z)) *
          normChar (form A' B' (src z) (fun i => fderiv ℝ src z (e i)));
        let right := fun z : E3 => χ (dst z) *
          normChar (form A B (dst z) (fun i => fderiv ℝ dst z (e i)));
        (∀ z ∈ U, left z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z)) ∧
        ∀ (D : Set E3) (sign : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
          (sign = 1 ∨ sign = -1) →
          (∀ z ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
          (∫ z in D, left z) = sign * (∫ y in ψ '' D, right y)


open Filter

private theorem three_form_on_basis_det
    (alt : (EuclideanSpace ℝ (Fin 3)) [⋀^Fin 3]→ₗ[ℝ] ℂ)
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    alt (fun i => L (EuclideanSpace.single i (1 : ℝ))) =
      LinearMap.det L • alt (fun i => EuclideanSpace.single i (1 : ℝ)) := by
  let basis := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hBasisApply (i : Fin 3) : basis i = EuclideanSpace.single i (1 : ℝ) :=
    EuclideanSpace.basisFun_apply (Fin 3) ℝ i
  let G := basis.det.smulRight (alt basis)
  have hBasis : alt basis = G basis := by
    change alt basis = basis.det basis • alt basis
    rw [Module.Basis.det_self, one_smul]
  have hEq : alt = G := by
    apply basis.ext_alternating
    intro p hp
    let π := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp)
    change alt (basis ∘ π) = G (basis ∘ π)
    rw [alt.map_perm, G.map_perm, hBasis]
  simp only [← hBasisApply]
  calc
    alt (fun i => L (basis i)) = G (fun i => L (basis i)) :=
      congrArg (fun f => f (fun i => L (basis i))) hEq
    _ = _ := by
      change basis.det (L ∘ basis) • alt basis = _
      rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]

private theorem normalize_real_smul (r : ℝ) (z : ℂ) :
    (r • z).re / (8 * Real.pi ^ 2) = r * (z.re / (8 * Real.pi ^ 2)) := by
  rw [Complex.smul_re, smul_eq_mul, mul_div_assoc]

private theorem differentiable_at_on_open {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : ContDiffOn ℝ ∞ f U)
    {z : X} (hz : z ∈ U) : DifferentiableAt ℝ f z :=
  ((hf z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)

private theorem integral_signed_jacobian {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    (q : X → X) (read : X → ℝ) (D : Set X) (sign : ℝ)
    (hD : MeasurableSet D) (hq : ∀ x ∈ D, HasFDerivWithinAt q (fderiv ℝ q x) D x)
    (hinj : InjOn q D) (hsign : sign = 1 ∨ sign = -1)
    (horient : ∀ x ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ q x).toLinearMap) :
    (∫ x in D, LinearMap.det (fderiv ℝ q x).toLinearMap * read (q x) ∂μ) =
      sign * (∫ y in q '' D, read y ∂μ) := by
  have hSigned (x : X) (hx : x ∈ D) :
      LinearMap.det (fderiv ℝ q x).toLinearMap =
        sign * |LinearMap.det (fderiv ℝ q x).toLinearMap| := by
    rcases hsign with rfl | rfl
    · have hnonneg : 0 ≤ LinearMap.det (fderiv ℝ q x).toLinearMap := by
        simpa only [one_mul] using horient x hx
      rw [one_mul, abs_of_nonneg hnonneg]
    · have hnonpos : LinearMap.det (fderiv ℝ q x).toLinearMap ≤ 0 := by
        have hneg : 0 ≤ -LinearMap.det (fderiv ℝ q x).toLinearMap := by
          simpa only [neg_one_mul] using horient x hx
        exact neg_nonneg.mp hneg
      rw [abs_of_nonpos hnonpos, neg_one_mul, neg_neg]
  have hChange : (∫ y in q '' D, read y ∂μ) =
      ∫ x in D, |LinearMap.det (fderiv ℝ q x).toLinearMap| • read (q x) ∂μ :=
    integral_image_eq_integral_abs_det_fderiv_smul μ hD hq hinj read
  calc
    _ = ∫ x in D, sign * (|LinearMap.det (fderiv ℝ q x).toLinearMap| • read (q x)) ∂μ := by
      apply setIntegral_congr_fun hD
      intro x hx
      simpa only [smul_eq_mul, mul_assoc] using congrArg (fun k : ℝ => k * read (q x)) (hSigned x hx)
    _ = _ := by rw [integral_const_mul, ← hChange]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem the_same_weighted_relative_integrals_keep_their_actual_oriented_chart_values :
    ExpectedWholeB2674 := by
  classical
  delta ExpectedWholeB2674
  intro E4 K OneForm basis d dc da F cyc sq CS rel Da T Q dQ dT wedge E3 e normChar density
  obtain ⟨form, _, hBasis, _, _, hNatural⟩ :=
    OriginalRelativeThreeFormIsNaturalForActualChartChanges.the_original_relative_three_form_is_natural_for_actual_chart_changes
  refine ⟨form, hBasis, ?_⟩
  intro O V q A B g h χ hO hV hMap hq hAB hg hh hInv _hχ pull transform A' B'
  have hNormalize (r : ℝ) (w : ℂ) : normChar (r • w) = r * normChar w :=
    normalize_real_smul r w
  have hSquareA :=
    OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant.the_original_curvature_square_pulls_back_by_its_actual_oriented_determinant
      O V q A g h hO hV hMap hq (fun i => (hAB i).1) hg hh hInv
  have hSquareB :=
    OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant.the_original_curvature_square_pulls_back_by_its_actual_oriented_determinant
      O V q B g h hO hV hMap hq (fun i => (hAB i).2) hg hh hInv
  have hWedgeA (x : E4) (hx : x ∈ O) : wedge A' x =
      ((LinearMap.det (fderiv ℝ q x).toLinearMap : ℝ) : ℂ) * wedge A (q x) :=
    hSquareA.2.2.2 x hx
  have hWedgeB (x : E4) (hx : x ∈ O) : wedge B' x =
      ((LinearMap.det (fderiv ℝ q x).toLinearMap : ℝ) : ℂ) * wedge B (q x) :=
    hSquareB.2.2.2 x hx
  have hDensity (x : E4) (hx : x ∈ O) :
      density A' B' x = LinearMap.det (fderiv ℝ q x).toLinearMap * density A B (q x) := by
    change normChar (wedge A' x - wedge B' x) =
      LinearMap.det (fderiv ℝ q x).toLinearMap * normChar (wedge A (q x) - wedge B (q x))
    rw [hWedgeA x hx, hWedgeB x hx, ← mul_sub, ← Complex.real_smul, hNormalize]
  have hWeighted (x : E4) (hx : x ∈ O) (v : Fin 3 → E4) :
      χ (q x) * normChar (form A' B' x v) =
        χ (q x) * normChar (form A B (q x) (fun i => fderiv ℝ q x (v i))) := by
    have hSame : form A' B' x v = form A B (q x) (fun i => fderiv ℝ q x (v i)) :=
      hNatural O V q A B g h hO hV hMap hq hAB hg hh hInv x hx v
    rw [hSame]
  refine ⟨hDensity, hWeighted, ?_, ?_⟩
  · intro D sign hD hSub hinj hsign horient
    calc
      (∫ x in D, χ (q x) * density A' B' x) =
          ∫ x in D, LinearMap.det (fderiv ℝ q x).toLinearMap * (χ (q x) * density A B (q x)) := by
        apply setIntegral_congr_fun hD
        intro x hx
        change χ (q x) * density A' B' x =
          LinearMap.det (fderiv ℝ q x).toLinearMap * (χ (q x) * density A B (q x))
        rw [hDensity x (hSub hx)]
        exact mul_left_comm _ _ _
      _ = _ := integral_signed_jacobian volume q (fun y => χ y * density A B y) D sign hD
        (fun x hx => (differentiable_at_on_open hO hq (hSub hx)).hasFDerivAt.hasFDerivWithinAt)
        hinj hsign horient
  · intro U W src dst ψ hU hW hSrc _hDst hψ hSrcSmooth hDstSmooth hψSmooth hRelation left right
    have hBoundary (z : E3) (hz : z ∈ U) :
        left z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z) := by
      have hAtSrc := differentiable_at_on_open hU hSrcSmooth hz
      have hAtq := differentiable_at_on_open hO hq (hSrc hz)
      have hAtψ := differentiable_at_on_open hU hψSmooth hz
      have hAtDst := differentiable_at_on_open hW hDstSmooth (hψ hz)
      have hSamePoint : q (src z) = dst (ψ z) := hRelation hz
      have hLocal : (q ∘ src) =ᶠ[_root_.nhds z] (dst ∘ ψ) := by
        filter_upwards [hU.mem_nhds hz] with w hw
        exact hRelation hw
      have hEqDerivative := hLocal.fderiv_eq (𝕜 := ℝ)
      have hFirst := (hAtq.hasFDerivAt.comp z hAtSrc.hasFDerivAt).fderiv
      have hSecond := (hAtDst.hasFDerivAt.comp z hAtψ.hasFDerivAt).fderiv
      have hChain := hFirst.symm.trans (hEqDerivative.trans hSecond)
      have hVector (i : Fin 3) :
          fderiv ℝ q (src z) (fderiv ℝ src z (e i)) =
            fderiv ℝ dst (ψ z) (fderiv ℝ ψ z (e i)) :=
        congrArg (fun L : E3 →L[ℝ] E4 => L (e i)) hChain
      let alt : E3 [⋀^Fin 3]→ₗ[ℝ] ℂ :=
        (form A B (dst (ψ z))).toAlternatingMap.compLinearMap (fderiv ℝ dst (ψ z)).toLinearMap
      have hDetRead :
          form A B (dst (ψ z)) (fun i => fderiv ℝ dst (ψ z) (fderiv ℝ ψ z (e i))) =
            LinearMap.det (fderiv ℝ ψ z).toLinearMap •
              form A B (dst (ψ z)) (fun i => fderiv ℝ dst (ψ z) (e i)) :=
        three_form_on_basis_det alt (fderiv ℝ ψ z).toLinearMap
      calc
        left z = χ (q (src z)) *
            normChar (form A B (q (src z))
              (fun i => fderiv ℝ q (src z) (fderiv ℝ src z (e i)))) :=
          hWeighted (src z) (hSrc hz) (fun i => fderiv ℝ src z (e i))
        _ = χ (dst (ψ z)) *
            normChar (form A B (dst (ψ z))
              (fun i => fderiv ℝ dst (ψ z) (fderiv ℝ ψ z (e i)))) := by
          rw [hSamePoint]
          simp only [hVector]
        _ = _ := by
          rw [hDetRead, hNormalize]
          exact mul_left_comm _ _ _
    refine ⟨hBoundary, ?_⟩
    intro D sign hD hSub hinj hsign horient
    calc
      _ = ∫ z in D, LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z) :=
        setIntegral_congr_fun hD (fun z hz => hBoundary z (hSub hz))
      _ = _ := integral_signed_jacobian volume ψ right D sign hD
        (fun z hz => (differentiable_at_on_open hU hψSmooth (hSub hz)).hasFDerivAt.hasFDerivWithinAt)
        hinj hsign horient


end KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues
