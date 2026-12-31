import KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues
import KnotHolonomy.ProofExecution20261113.OriginalWeightedAxisIntegralsKeepTheirActualOrientedChartValues

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCharacteristicPatchesKeepTheirActualOrientedChartValues

set_option linter.unusedVariables false in
def RankTwoPatchTransport : Prop :=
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
    ∀ (O V : Set E4) (q : E4 → E4) (A B Acommon Bcommon : OneForm) (g h : E4 → K) (χ η : E4 → ℝ),
      IsOpen O → IsOpen V → MapsTo q O V → ContDiffOn ℝ ∞ q O →
      (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
      (∀ i : Fin 4, ContDiffOn ℝ ∞ (Acommon i) V ∧ ContDiffOn ℝ ∞ (Bcommon i) V) →
      ContDiffOn ℝ ∞ g O → ContDiffOn ℝ ∞ h O →
      (∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) → ContDiffOn ℝ ∞ χ V → ContDiffOn ℝ ∞ η V →
      let pull := fun (C : OneForm) (i : Fin 4) (x : E4) =>
        ∑ j : Fin 4, (fderiv ℝ q x (b i)) j • C j (q x);
      let transform := fun (C : OneForm) (i : Fin 4) (x : E4) =>
        g x * pull C i x * h x - d i g x * h x;
      let patch := fun (C D : OneForm) i x => (1 - χ x) • C i x + χ x • D i x;
      let patchSrc := fun (C D : OneForm) i x =>
        (1 - χ (q x)) • transform C i x + χ (q x) • transform D i x;
      let A₀ := patch A Acommon;
      let B₀ := patch B Bcommon;
      let A' := patchSrc A Acommon;
      let B' := patchSrc B Bcommon;
      (∀ (C D : OneForm), patchSrc C D = transform (patch C D)) ∧
      (∀ x, χ (q x) = 1 → ∀ i, A' i x = transform Acommon i x ∧ B' i x = transform Bcommon i x) ∧
      (∀ x, χ (q x) = 0 → ∀ i, A' i x = transform A i x ∧ B' i x = transform B i x) ∧
      (∀ x ∈ O, density A' B' x = (LinearMap.det (fderiv ℝ q x).toLinearMap) * density A₀ B₀ (q x)) ∧
      (∀ x ∈ O, ∀ v : Fin 3 → E4,
        η (q x) * normChar (form A' B' x v) =
          η (q x) * normChar (form A₀ B₀ (q x) (fun i => fderiv ℝ q x (v i)))) ∧
      (∀ (D : Set E4) (sign : ℝ), MeasurableSet D → D ⊆ O → InjOn q D →
        (sign = 1 ∨ sign = -1) →
        (∀ x ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ q x).toLinearMap) →
        (∫ x in D, η (q x) * density A' B' x) =
          sign * (∫ y in q '' D, η y * density A₀ B₀ y)) ∧
      ∀ (U W : Set E3) (src dst : E3 → E4) (ψ : E3 → E3),
        IsOpen U → IsOpen W → MapsTo src U O → MapsTo dst W V → MapsTo ψ U W →
        ContDiffOn ℝ ∞ src U → ContDiffOn ℝ ∞ dst W → ContDiffOn ℝ ∞ ψ U →
        EqOn (q ∘ src) (dst ∘ ψ) U →
        let left := fun z : E3 => η (q (src z)) *
          normChar (form A' B' (src z) (fun i => fderiv ℝ src z (e i)));
        let right := fun z : E3 => η (dst z) *
          normChar (form A₀ B₀ (dst z) (fun i => fderiv ℝ dst z (e i)));
        (∀ z ∈ U, left z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z)) ∧
        ∀ (D : Set E3) (sign : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
          (sign = 1 ∨ sign = -1) →
          (∀ z ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
          (∫ z in D, left z) = sign * (∫ y in ψ '' D, right y)

def AxisPatchTransport : Prop :=
  let E2 := EuclideanSpace ℝ (Fin 2)
  let OneForm := Fin 2 → E2 → ℂ
  let e := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : E2)
  let d := fun (i : Fin 2) (f : E2 → ℂ) (x : E2) => fderiv ℝ f x (e i)
  let curv := fun (A : OneForm) (x : E2) => d 0 (A 1) x - d 1 (A 0) x
  let firstChern := fun z : ℂ => (Complex.I * z).re / (2 * Real.pi)
  let E1 := EuclideanSpace ℝ (Fin 1)
  let b := fun i : Fin 1 => (EuclideanSpace.single i (1 : ℝ) : E1)
  let density := fun (A B : OneForm) (x : E2) => firstChern (curv A x - curv B x)
  let rel := fun (A B : OneForm) (x : E2) (v : E2) =>
    firstChern (∑ i : Fin 2, (v i) • (A i x - B i x))
  ∀ (O V : Set E2) (q : E2 → E2) (A B Acommon Bcommon : OneForm) (g : E2 → Circle) (χ η : E2 → ℝ),
    IsOpen O → IsOpen V → MapsTo q O V → ContDiffOn ℝ ∞ q O →
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (Acommon i) V ∧ ContDiffOn ℝ ∞ (Bcommon i) V) →
    ContDiffOn ℝ ∞ (fun x => (g x : ℂ)) O → ContDiffOn ℝ ∞ χ V → ContDiffOn ℝ ∞ η V →
    let pull := fun (C : OneForm) (i : Fin 2) (x : E2) =>
      ∑ j : Fin 2, (fderiv ℝ q x (e i)) j • C j (q x)
    let transform := fun (C : OneForm) (i : Fin 2) (x : E2) =>
      (g x : ℂ) * pull C i x * (g x : ℂ)⁻¹ -
        d i (fun y => (g y : ℂ)) x * (g x : ℂ)⁻¹
    let patch := fun (C D : OneForm) i x => (1 - χ x) • C i x + χ x • D i x
    let patchSrc := fun (C D : OneForm) i x =>
      (1 - χ (q x)) • transform C i x + χ (q x) • transform D i x
    let A₀ := patch A Acommon
    let B₀ := patch B Bcommon
    let A' := patchSrc A Acommon
    let B' := patchSrc B Bcommon
    (∀ (C D : OneForm), patchSrc C D = transform (patch C D)) ∧
    (∀ x, χ (q x) = 1 → ∀ i, A' i x = transform Acommon i x ∧ B' i x = transform Bcommon i x) ∧
    (∀ x, χ (q x) = 0 → ∀ i, A' i x = transform A i x ∧ B' i x = transform B i x) ∧
    (∀ x ∈ O, density A' B' x = LinearMap.det (fderiv ℝ q x).toLinearMap * density A₀ B₀ (q x)) ∧
    (∀ x ∈ O, ∀ v : E2,
      η (q x) * rel A' B' x v = η (q x) * rel A₀ B₀ (q x) (fderiv ℝ q x v)) ∧
    (∀ (D : Set E2) (sign : ℝ), MeasurableSet D → D ⊆ O → InjOn q D →
      (sign = 1 ∨ sign = -1) →
      (∀ x ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ q x).toLinearMap) →
      (∫ x in D, η (q x) * density A' B' x) =
        sign * (∫ y in q '' D, η y * density A₀ B₀ y)) ∧
    ∀ (U W : Set E1) (src dst : E1 → E2) (ψ : E1 → E1),
      IsOpen U → IsOpen W → MapsTo src U O → MapsTo dst W V → MapsTo ψ U W →
      ContDiffOn ℝ ∞ src U → ContDiffOn ℝ ∞ dst W → ContDiffOn ℝ ∞ ψ U →
      EqOn (q ∘ src) (dst ∘ ψ) U →
      let left := fun z : E1 => η (q (src z)) * rel A' B' (src z) (fderiv ℝ src z (b 0))
      let right := fun z : E1 => η (dst z) * rel A₀ B₀ (dst z) (fderiv ℝ dst z (b 0))
      (∀ z ∈ U, left z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z)) ∧
      ∀ (D : Set E1) (sign : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
        (sign = 1 ∨ sign = -1) →
        (∀ z ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
        (∫ z in D, left z) = sign * (∫ y in ψ '' D, right y)

def ExpectedWholeB2684 : Prop := RankTwoPatchTransport ∧ AxisPatchTransport


private theorem affine_patch_under_transport
    {ι K : Type} [Fintype ι] [Ring K] [Algebra ℝ K]
    (coeff : ι → ℝ) (a : ℝ) (C D : ι → K) (g h correction : K) :
    (1 - a) • (g * (∑ j, coeff j • C j) * h - correction) +
        a • (g * (∑ j, coeff j • D j) * h - correction) =
      g * (∑ j, coeff j • ((1 - a) • C j + a • D j)) * h - correction := by
  have hPull :
      (∑ j, coeff j • ((1 - a) • C j + a • D j)) =
        (1 - a) • (∑ j, coeff j • C j) + a • (∑ j, coeff j • D j) := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (coeff j)]
    · exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (coeff j)]
  have hCorrection : (1 - a) • correction + a • correction = correction := by
    rw [← add_smul, sub_add_cancel, one_smul]
  rw [hPull, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, smul_sub, smul_sub]
  conv_rhs => rw [← hCorrection]
  abel

private theorem affine_patch_is_smooth
    {E K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {V : Set E} {χ : E → ℝ} {C D : E → K}
    (hχ : ContDiffOn ℝ ∞ χ V) (hC : ContDiffOn ℝ ∞ C V) (hD : ContDiffOn ℝ ∞ D V) :
    ContDiffOn ℝ ∞ (fun x => (1 - χ x) • C x + χ x • D x) V :=
  ((contDiffOn_const.sub hχ).smul hC).add (hχ.smul hD)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem rank_two_patch_transport : RankTwoPatchTransport := by
  classical
  delta RankTwoPatchTransport
  intro E4 K OneForm b d dc da F cyc sq CS a Da T Q dQ dT wedge E3 e normChar density
  obtain ⟨form, hForm, hTransport⟩ :=
    OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues.the_same_weighted_relative_integrals_keep_their_actual_oriented_chart_values
  refine ⟨form, hForm, ?_⟩
  intro O V q A B Acommon Bcommon g h χ η hO hV hMap hq hAB hCommon hg hh hInv hχ hη
    pull transform patch patchSrc A₀ B₀ A' B'
  have hPatched : ∀ i : Fin 4, ContDiffOn ℝ ∞ (A₀ i) V ∧ ContDiffOn ℝ ∞ (B₀ i) V := fun i =>
    ⟨affine_patch_is_smooth hχ (hAB i).1 (hCommon i).1,
      affine_patch_is_smooth hχ (hAB i).2 (hCommon i).2⟩
  have hPatch (C D : OneForm) : patchSrc C D = transform (patch C D) := by
    funext i x
    exact affine_patch_under_transport (fun j : Fin 4 => (fderiv ℝ q x (b i)) j)
      (χ (q x)) (fun j => C j (q x)) (fun j => D j (q x)) (g x) (h x) (d i g x * h x)
  refine ⟨hPatch, ?_, ?_, ?_⟩
  · intro x hNear i
    constructor <;> simp only [A', B', patchSrc, hNear, sub_self, zero_smul, one_smul, zero_add]
  · intro x hFar i
    constructor <;> simp only [A', B', patchSrc, hFar, sub_zero, one_smul, zero_smul, add_zero]
  · have hA : A' = transform A₀ := hPatch A Acommon
    have hB : B' = transform B₀ := hPatch B Bcommon
    rw [hA, hB]
    exact hTransport O V q A₀ B₀ g h η hO hV hMap hq hPatched hg hh hInv hη

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem axis_patch_transport : AxisPatchTransport := by
  classical
  delta AxisPatchTransport
  intro E2 OneForm e d curv firstChern E1 b density rel O V q A B Acommon Bcommon g χ η
    hO hV hMap hq hAB hCommon hg hχ hη pull transform patch patchSrc A₀ B₀ A' B'
  have hPatched : ∀ i : Fin 2, ContDiffOn ℝ ∞ (A₀ i) V ∧ ContDiffOn ℝ ∞ (B₀ i) V := fun i =>
    ⟨affine_patch_is_smooth hχ (hAB i).1 (hCommon i).1,
      affine_patch_is_smooth hχ (hAB i).2 (hCommon i).2⟩
  have hPatch (C D : OneForm) : patchSrc C D = transform (patch C D) := by
    funext i x
    exact affine_patch_under_transport (fun j : Fin 2 => (fderiv ℝ q x (e i)) j)
      (χ (q x)) (fun j => C j (q x)) (fun j => D j (q x)) (g x : ℂ) (g x : ℂ)⁻¹
      (d i (fun y => (g y : ℂ)) x * (g x : ℂ)⁻¹)
  refine ⟨hPatch, ?_, ?_, ?_⟩
  · intro x hNear i
    constructor <;> simp only [A', B', patchSrc, hNear, sub_self, zero_smul, one_smul, zero_add]
  · intro x hFar i
    constructor <;> simp only [A', B', patchSrc, hFar, sub_zero, one_smul, zero_smul, add_zero]
  · have hA : A' = transform A₀ := hPatch A Acommon
    have hB : B' = transform B₀ := hPatch B Bcommon
    rw [hA, hB]
    exact
      OriginalWeightedAxisIntegralsKeepTheirActualOrientedChartValues.the_same_weighted_axis_integrals_keep_their_actual_oriented_chart_values
        O V q A₀ B₀ g η hO hV hMap hq hPatched hg hη

theorem the_same_characteristic_patches_keep_their_actual_oriented_chart_values : ExpectedWholeB2684 :=
  ⟨rank_two_patch_transport, axis_patch_transport⟩

end KnotHolonomy.ProofExecution20261113.OriginalCharacteristicPatchesKeepTheirActualOrientedChartValues
