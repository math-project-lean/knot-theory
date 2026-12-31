import KnotHolonomy.ProofExecution20261113.OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression
import KnotHolonomy.ProofExecution20261113.OriginalSphereRelativeStokesAcrossTheActualThinAxis
import KnotHolonomy.ProofExecution20261113.OriginalAngularQuotientHasItsUniformTangentDistortion
import KnotHolonomy.ProofExecution20261113.OriginalKillingReferenceDifferenceHasVanishingRelativeCoefficients

noncomputable section
open Set Filter Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalRelativeFormSuppliesTheActualThinAxisStokesCoefficients

private abbrev X := S4StereographicMetric.E4
private abbrev KMat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev OneForm := Fin 4 → X → KMat
private abbrev Coefficients := Fin 4 → Fin 4 → Fin 4 → X → ℂ
private abbrev ThreeForm := X [⋀^Fin 3]→L[ℝ] ℂ
private abbrev b (i : Fin 4) : X := EuclideanSpace.single i (1 : ℝ)
private abbrev coord (i : Fin 4) : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B858:{label}:NOT_PASS {← IO.monoMsNow}"
  let e ← IO.getStderr
  e.putStrLn message
  e.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b294d5bed6b6_B858_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev normal (x : X) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private abbrev radius (x : X) : ℝ := ‖normal x‖
private abbrev regular : Set X := {x | normal x ≠ 0}
private abbrev angular (x v : X) : ℝ := ((star (normal x)) * normal v).im / (radius x)^2
private abbrev H : KMat := Matrix.diagonal ![Complex.I, -Complex.I]

private abbrev dir {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin 4) (f : X → Y) (x : X) : Y := fderiv ℝ f x (b i)

private abbrev comm (P Q : KMat) : KMat := P * Q - Q * P

private abbrev curvature (A : OneForm) (i j : Fin 4) (x : X) : KMat :=
  dir i (A j) x - dir j (A i) x + comm (A i x) (A j x)

private abbrev covariant (a M : OneForm) (i j : Fin 4) (x : X) : KMat :=
  dir i (a j) x - dir j (a i) x + comm (M i x) (a j x) - comm (M j x) (a i x)

private abbrev model (wgt : ℝ) (B : OneForm) (i : Fin 4) (x : X) : KMat :=
  B i x - (wgt * angular x (b i)) • H

private abbrev difference (A M : OneForm) (i : Fin 4) (x : X) : KMat := A i x - M i x

private abbrev cyclic (a : OneForm) (F : Fin 4 → Fin 4 → X → KMat)
    (i j k : Fin 4) (x : X) : KMat :=
  a i x * F j k x + a j x * F k i x + a k x * F i j x

private abbrev commForm (a : OneForm) (i j : Fin 4) (x : X) : KMat := comm (a i x) (a j x)

private abbrev relative (a M : OneForm) (i j k : Fin 4) (x : X) : ℂ :=
  Matrix.trace (2 • cyclic a (curvature M) i j k x + cyclic a (covariant a M) i j k x +
    (2 / 3 : ℂ) • cyclic a (commForm a) i j k x)

private abbrev wedgeDensity (A : OneForm) (x : X) : ℂ := 2 * Matrix.trace
  (curvature A 0 1 x * curvature A 2 3 x - curvature A 0 2 x * curvature A 1 3 x +
    curvature A 0 3 x * curvature A 1 2 x)
private abbrev squareRadius (x : X) : ℝ := x 2 ^ 2 + x 3 ^ 2
private abbrev AngularCoordinates : Prop :=
  ∀ x v : X, angular x v = ((-x 3) * v 2 + x 2 * v 3) / squareRadius x

private theorem radius_square (x : X) : (radius x)^2 = squareRadius x := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [normal, squareRadius, Complex.mul_re, Complex.mul_im, pow_two]

private abbrev numerator (v : X) : X →L[ℝ] ℝ := (-v 2) • coord 3 + v 3 • coord 2

private theorem numerator_apply (v x : X) : numerator v x = (-x 3) * v 2 + x 2 * v 3 := by
  change -v 2 * x 3 + v 3 * x 2 = _
  ring

private theorem angular_smooth {V : Set X} (hc : AngularCoordinates) (hV : V ⊆ regular) (v : X) :
    ContDiffOn ℝ ∞ (fun x => angular x v) V := by
  have hEq : (fun x => angular x v) = fun x => numerator v x / squareRadius x := by
    funext x
    rw [hc, numerator_apply]
  rw [hEq]
  have hs : ContDiff ℝ ∞ squareRadius := by
    have h (i : Fin 4) : ContDiff ℝ ∞ (fun x : X => x i) := (coord i).contDiff
    unfold squareRadius
    fun_prop
  exact (numerator v).contDiff.contDiffOn.div hs.contDiffOn fun x hx => by
    rw [← radius_square]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hV hx))

private theorem smooth_model {V : Set X} (hc : AngularCoordinates) (hV : V ⊆ regular)
    (wgt : ℝ) (B : OneForm) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) V) (i : Fin 4) :
    ContDiffOn ℝ ∞ (model wgt B i) V :=
  (hB i).sub ((contDiffOn_const.mul (angular_smooth hc hV (b i))).smul contDiffOn_const)

private theorem curvature_skew (A : OneForm) (i j : Fin 4) (x : X) :
    curvature A i j x = -curvature A j i x := by
  unfold curvature comm
  abel

private theorem covariant_skew (a M : OneForm) (i j : Fin 4) (x : X) :
    covariant a M i j x = -covariant a M j i x := by
  unfold covariant
  abel

private theorem comm_skew (a : OneForm) (i j : Fin 4) (x : X) :
    commForm a i j x = -commForm a j i x := by
  unfold commForm comm
  abel

private theorem cyclic_swap01 (a : OneForm) (F : Fin 4 → Fin 4 → X → KMat) (x : X)
    (hf : ∀ i j, F i j x = -F j i x) (i j k : Fin 4) :
    cyclic a F i j k x = -cyclic a F j i k x := by
  unfold cyclic
  rw [hf i k, hf k j, hf j i]
  simp only [mul_neg]
  abel

private theorem cyclic_swap12 (a : OneForm) (F : Fin 4 → Fin 4 → X → KMat) (x : X)
    (hf : ∀ i j, F i j x = -F j i x) (i j k : Fin 4) :
    cyclic a F i j k x = -cyclic a F i k j x := by
  unfold cyclic
  rw [hf i k, hf k j, hf j i]
  simp only [mul_neg]
  abel

private theorem relative_swap01 (a M : OneForm) (x : X) (i j k : Fin 4) :
    relative a M i j k x = -relative a M j i k x := by
  unfold relative
  rw [cyclic_swap01 a _ x (fun i j => curvature_skew M i j x) i j k,
    cyclic_swap01 a _ x (fun i j => covariant_skew a M i j x) i j k,
    cyclic_swap01 a _ x (fun i j => comm_skew a i j x) i j k, ← Matrix.trace_neg]
  congr 1
  simp only [smul_neg]
  abel

private theorem relative_swap12 (a M : OneForm) (x : X) (i j k : Fin 4) :
    relative a M i j k x = -relative a M i k j x := by
  unfold relative
  rw [cyclic_swap12 a _ x (fun i j => curvature_skew M i j x) i j k,
    cyclic_swap12 a _ x (fun i j => covariant_skew a M i j x) i j k,
    cyclic_swap12 a _ x (fun i j => comm_skew a i j x) i j k, ← Matrix.trace_neg]
  congr 1
  simp only [smul_neg]
  abel

run_cmd recordBoundary "LITERAL_RELATIVE_COEFFICIENTS_ARE_ANTISYMMETRIC"

private abbrev Triple := Fin 4 → Fin 4 → Fin 4 → ℂ

private abbrev tripleSum (P : Triple) (u v w : X) : ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, (u i * v j * w k) • P i j k

private theorem triple_sum_swap01 (P : Triple) (hp : ∀ i j k, P i j k = -P j i k) (u v w : X) :
    tripleSum P u v w = -tripleSum P v u w := by
  unfold tripleSum
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hp j i k, smul_neg, mul_comm (u j) (v i)]

private theorem triple_sum_swap12 (P : Triple) (hp : ∀ i j k, P i j k = -P i k j) (u v w : X) :
    tripleSum P u v w = -tripleSum P u w v := by
  unfold tripleSum
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hp i k j, smul_neg]
  congr 2
  ring

private theorem triple_sum_repeated (P : Triple) (h01 : ∀ i j k, P i j k = -P j i k)
    (h12 : ∀ i j k, P i j k = -P i k j) (v : Fin 3 → X) (i j : Fin 3)
    (he : v i = v j) (hne : i ≠ j) : tripleSum P (v 0) (v 1) (v 2) = 0 := by
  have hSelf : tripleSum P (v 0) (v 1) (v 2) = -tripleSum P (v 0) (v 1) (v 2) := by
    wlog hil : i < j generalizing i j
    · exact this j i he.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hil) hne.symm)
    have hcases : ∀ i j : Fin 3, i < j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by decide
    rcases hcases i j hil with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [he] using triple_sum_swap01 P h01 (v 0) (v 1) (v 2)
    · have h : tripleSum P (v 0) (v 1) (v 2) = -tripleSum P (v 2) (v 1) (v 0) := by
        calc
          _ = -tripleSum P (v 1) (v 0) (v 2) := triple_sum_swap01 P h01 _ _ _
          _ = tripleSum P (v 1) (v 2) (v 0) := by rw [triple_sum_swap12 P h12 (v 1) (v 0) (v 2), neg_neg]
          _ = _ := triple_sum_swap01 P h01 _ _ _
      simpa only [he] using h
    · simpa only [he] using triple_sum_swap12 P h12 (v 0) (v 1) (v 2)
  linear_combination (1 / 2 : ℂ) * hSelf

private def coordinateTerm (i j k : Fin 4) (c : ℂ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => X) ℂ :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin 3) c).compContinuousLinearMap
    (fun t => coord (![i,j,k] t))

private theorem coordinate_term (i j k : Fin 4) (c : ℂ) (v : Fin 3 → X) :
    coordinateTerm i j k c v = (v 0 i * v 1 j * v 2 k) • c := by
  simp only [coordinateTerm, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_univ_three]
  rfl

private def trilinearSum (P : Triple) : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => X) ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, coordinateTerm i j k (P i j k)

private theorem trilinear_sum (P : Triple) (v : Fin 3 → X) :
    trilinearSum P v = tripleSum P (v 0) (v 1) (v 2) := by
  simp only [trilinearSum, sum_apply, coordinate_term, tripleSum]

private def bundle (P : Triple) (h01 : ∀ i j k, P i j k = -P j i k)
    (h12 : ∀ i j k, P i j k = -P i k j) : ThreeForm where
  toContinuousMultilinearMap := trilinearSum P
  map_eq_zero_of_eq' := by
    intro v i j he hne
    change trilinearSum P v = 0
    rw [trilinear_sum]
    exact triple_sum_repeated P h01 h12 v i j he hne

private theorem bundle_value (P : Triple) (h01 : ∀ i j k, P i j k = -P j i k)
    (h12 : ∀ i j k, P i j k = -P i k j) (v : Fin 3 → X) :
    bundle P h01 h12 v = tripleSum P (v 0) (v 1) (v 2) := trilinear_sum P v

private theorem basis_sum (u : Fin 4 → ℂ) (i : Fin 4) : (∑ k : Fin 4, (b i) k • u k) = u i := by
  have h (k : Fin 4) : (b i) k • u k = if k = i then u k else 0 := by
    have hb : (b i) k = if k = i then 1 else 0 := by simp [b, PiLp.single_apply]
    rw [hb]
    by_cases hk : k = i <;> simp [hk]
  simp_rw [h]
  simp

private theorem bundle_basis (P : Triple) (h01 : ∀ i j k, P i j k = -P j i k)
    (h12 : ∀ i j k, P i j k = -P i k j) (i j k : Fin 4) :
    bundle P h01 h12 ![b i,b j,b k] = P i j k := by
  rw [bundle_value]
  change tripleSum P (b i) (b j) (b k) = _
  calc
    _ = ∑ l : Fin 4, (b i) l • (∑ m : Fin 4, (b j) m •
      (∑ n : Fin 4, (b k) n • P l m n)) := by
        simp only [tripleSum, Finset.smul_sum, smul_smul, mul_assoc]
    _ = _ := by simp only [basis_sum]

run_cmd recordBoundary "ACTUAL_CONTINUOUS_ALTERNATING_TRILINEAR_FORM_AND_ORDERED_BASIS"

private abbrev flatCurvature (A : OneForm) (i j : Fin 4) (x : X) : KMat :=
  dir i (A j) x - dir j (A i) x + A i x * A j x - A j x * A i x

private abbrev flatCovariant (a M : OneForm) (i j : Fin 4) (x : X) : KMat :=
  dir i (a j) x - dir j (a i) x + M i x * a j x - a j x * M i x -
    M j x * a i x + a i x * M j x

private abbrev flatRelative (a M : OneForm) (i j k : Fin 4) (x : X) : ℂ :=
  Matrix.trace (2 • cyclic a (flatCurvature M) i j k x + cyclic a (flatCovariant a M) i j k x +
    (2 / 3 : ℂ) • cyclic a (commForm a) i j k x)

private abbrev flatWedge (A : OneForm) (x : X) : ℂ := 2 * Matrix.trace
  (flatCurvature A 0 1 x * flatCurvature A 2 3 x - flatCurvature A 0 2 x * flatCurvature A 1 3 x +
    flatCurvature A 0 3 x * flatCurvature A 1 2 x)

private theorem flat_curvature (A : OneForm) (i j : Fin 4) (x : X) :
    flatCurvature A i j x = curvature A i j x := by
  unfold flatCurvature curvature comm
  abel

private theorem flat_covariant (a M : OneForm) (i j : Fin 4) (x : X) :
    flatCovariant a M i j x = covariant a M i j x := by
  unfold flatCovariant covariant comm
  abel

private theorem flat_relative (a M : OneForm) (i j k : Fin 4) :
    flatRelative a M i j k = relative a M i j k := by
  funext x
  simp only [flatRelative, relative, cyclic, flat_curvature, flat_covariant]

private theorem flat_wedge (A : OneForm) (x : X) : flatWedge A x = wedgeDensity A x := by
  simp only [flatWedge, wedgeDensity, flat_curvature]

private abbrev signedForm (t : ThreeForm) : Fin 4 → ℂ :=
  ![t ![b 1,b 2,b 3],-t ![b 0,b 2,b 3],t ![b 0,b 1,b 3],-t ![b 0,b 1,b 2]]

private abbrev signedTrace (T : Coefficients) (i : Fin 4) (y : X) : ℂ :=
  (![T 1 2 3 y, -T 0 2 3 y, T 0 1 3 y, -T 0 1 2 y] : Fin 4 → ℂ) i

private theorem signed_bundle {T : Coefficients}
    {t : X → ThreeForm} (ht : ∀ y i j k, t y ![b i,b j,b k] = T i j k y)
    (i : Fin 4) : (fun y => signedForm (t y) i) = signedTrace T i := by
  funext y
  fin_cases i <;> simp [signedForm, signedTrace, ht]

private theorem signed_smooth {V : Set X} (T : Coefficients)
    (hT : ∀ i j k, ContDiffOn ℝ ∞ (T i j k) V) (i : Fin 4) :
    ContDiffOn ℝ ∞ (signedTrace T i) V := by
  fin_cases i
  · exact hT 1 2 3
  · exact (hT 0 2 3).neg
  · exact hT 0 1 3
  · exact (hT 0 1 2).neg

private theorem signed_bound (T : Coefficients) (x : X) (R : ℝ)
    (hT : ∀ i j k, ‖T i j k x‖ ≤ R) (i : Fin 4) : ‖signedTrace T i x‖ ≤ R := by
  fin_cases i
  · exact hT 1 2 3
  · change ‖-T 0 2 3 x‖ ≤ R
    rw [norm_neg]
    exact hT 0 2 3
  · exact hT 0 1 3
  · change ‖-T 0 1 2 x‖ ≤ R
    rw [norm_neg]
    exact hT 0 1 2

private theorem signed_divergence (T : Coefficients) (x : X) :
    (∑ i : Fin 4, dir i (signedTrace T i) x) =
      dir 0 (T 1 2 3) x - dir 1 (T 0 2 3) x + dir 2 (T 0 1 3) x - dir 3 (T 0 1 2) x := by
  rw [Fin.sum_univ_four]
  have h0 : signedTrace T 0 = T 1 2 3 := rfl
  have h1 : signedTrace T 1 = fun y => -T 0 2 3 y := rfl
  have h2 : signedTrace T 2 = T 0 1 3 := rfl
  have h3 : signedTrace T 3 = fun y => -T 0 1 2 y := rfl
  rw [h0, h1, h2, h3]
  simp only [dir, fderiv_fun_neg, neg_apply]
  abel

private theorem original_divergence {V : Set X} (hV : IsOpen V) (A M : OneForm)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) V) (hM : ∀ i, ContDiffOn ℝ ∞ (M i) V)
    (x : X) (hx : x ∈ V) :
    (∑ i : Fin 4, dir i (signedTrace (relative (difference A M) M) i) x) =
      wedgeDensity A x - wedgeDensity M x := by
  have h :=
    OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression.the_original_relative_transgression_differentiates_to_the_curvature_square_difference
      V A M hV (fun i => ⟨hA i, hM i⟩)
  have hd := h.2.2.2.1 x hx
  let a := difference A M
  change dir 0 (flatRelative a M 1 2 3) x - dir 1 (flatRelative a M 0 2 3) x +
    dir 2 (flatRelative a M 0 1 3) x - dir 3 (flatRelative a M 0 1 2) x =
    flatWedge A x - flatWedge M x at hd
  rw [signed_divergence]
  simpa only [flat_relative, flat_wedge] using hd

run_cmd recordBoundary "B831_DIVERGENCE_HAS_THE_ACTUAL_B846_SIGNS"


run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_original_relative_form_supplies_the_actual_thin_axis_stokes_coefficients :
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let r := fun x : E4 => ‖z4 x‖;
let unit := fun z : ℂ => z / (‖z‖ : ℂ);
let eta := fun (z v : ℂ) => ((star z) * v).im / ‖z‖^2;
let Q := fun (ν : ℕ) (x : E4) =>
  let z := (‖z4 x‖ : ℂ) * unit (z4 x) ^ ν;
  (!₂[x 0,x 1,z.re,z.im] : E4);
let H : K := Matrix.diagonal ![Complex.I,-Complex.I];
let pull := fun (q : E4 → E4) (A : OneForm) (i : Fin 4) (x : E4) =>
  ∑ j : Fin 4, (fderiv ℝ q x (b i)) j • A j (q x);
let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
let comm := fun (X Y : K) => X * Y - Y * X;
let F := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
  d i (A j) x - d j (A i) x + comm (A i x) (A j x);
let Da := fun (a M : OneForm) (i j : Fin 4) (x : E4) =>
  d i (a j) x - d j (a i) x + comm (M i x) (a j x) - comm (M j x) (a i x);
let cyc := fun (a : OneForm) (G : Fin 4 → Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
  a i x * G j k x + a j x * G k i x + a k x * G i j x;
let wedge := fun (A : OneForm) (x : E4) => (2 : ℂ) * Matrix.trace
  (F A 0 1 x * F A 2 3 x - F A 0 2 x * F A 1 3 x + F A 0 3 x * F A 1 2 x);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let omega := (ell : ℝ) / (ν : ℝ);
  let q := Q ν;
  let G : E4 → K := fun x =>
    if z4 x = 0 then 1 else Matrix.diagonal ![unit (z4 x) ^ (-(ell : ℤ)),unit (z4 x)^ell];
  let Gi : E4 → K := fun x => (G x).conjTranspose;
  ∀ (U : Set E4), IsOpen U →
    (∀ x ∈ U, z4 x ≠ 0 ∧ r x ≤ 1) →
    let V := q '' U;
    IsOpen V →
    ∀ (Aup A B : OneForm),
      (∀ i : Fin 4, ContDiffOn ℝ ∞ (Aup i) U ∧
        ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
      (∀ y ∈ V, ∀ i : Fin 4, ∃ v : Fin 2 → ℂ, B i y = Matrix.diagonal v) →
      (∀ x ∈ U, ∀ i : Fin 4,
        Aup i x = G x * pull q A i x * Gi x - d i G x * Gi x) →
      ∀ C : ℝ, 0 ≤ C →
        (∀ x ∈ U,
          (∀ i : Fin 4, ‖Aup i x - pull q B i x‖ ≤ C * r x) ∧
          (∀ i j : Fin 4, ‖F Aup i j x‖ ≤ C ∧ ‖F B i j (q x)‖ ≤ C)) →
        let M : OneForm := fun i y => B i y - (omega * eta (z4 y) (z4 (b i))) • H;
        let a : OneForm := fun i y => A i y - M i y;
        let T := fun i j k y => Matrix.trace
          (2 • cyc a (F M) i j k y + cyc a (Da a M) i j k y +
            (2 / 3 : ℂ) • cyc a (fun i j y => comm (a i y) (a j y)) i j k y);
        let signCoefficients := fun (Tform : E4 [⋀^Fin 3]→L[ℝ] ℂ) =>
          (![Tform ![b 1,b 2,b 3],-Tform ![b 0,b 2,b 3],Tform ![b 0,b 1,b 3],
             -Tform ![b 0,b 1,b 2]] : Fin 4 → ℂ);
        ∃ Tform : E4 → E4 [⋀^Fin 3]→L[ℝ] ℂ,
          (∀ (y : E4) (v : Fin 3 → E4), Tform y v =
            ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
              ((v 0 i) * (v 1 j) * (v 2 k)) • T i j k y) ∧
          (∀ (y : E4) (i j k : Fin 4), Tform y ![b i,b j,b k] = T i j k y) ∧
          (∀ i : Fin 4, ContDiffOn ℝ ∞ (fun y => signCoefficients (Tform y) i) V) ∧
          (∃ C' ≥ (0 : ℝ), ∀ i : Fin 4, ∀ y ∈ V,
            ‖signCoefficients (Tform y) i‖ ≤ C' * r y) ∧
          (∀ y ∈ V,
            (∑ i : Fin 4, fderiv ℝ (fun z => signCoefficients (Tform z) i) y (b i)) =
              wedge A y - wedge M y) ∧
          (∀ y ∈ V, ∀ i j : Fin 4, F M i j y = F B i j y)
:= by
  intro E4 K Form basis z4 r unit eta Q H₀ pull d comm₀ F Da cyc wedge ν ell hEll hLt wgt q G Gi
    U hU hNear V hV Aup A B hSmooth hDiag hGauge C hC hBounds M a T signCoefficients
  have hν : 0 < ν := lt_trans hEll hLt
  have hInverse (x : X) (hx : x ∈ U) : ∃ L : X →L[ℝ] X,
      (fderiv ℝ q x).comp L = ContinuousLinearMap.id ℝ X ∧ ‖L‖ ≤ 1 := by
    have h := OriginalAngularQuotientHasItsUniformTangentDistortion.the_original_angular_quotient_has_its_uniform_tangent_distortion
      ν hν x (hNear x hx).1
    obtain ⟨L, _, hRight, hNorm, _⟩ := h.2.2.2.2
    exact ⟨L, hRight, hNorm⟩
  have h853 :=
    OriginalKillingReferenceDifferenceHasVanishingRelativeCoefficients.the_original_Killing_reference_difference_has_vanishing_relative_coefficients
      ν ell hEll hLt U hU hNear hV hInverse Aup A B hSmooth hDiag hGauge C hC hBounds
  obtain ⟨C', hC', hBound⟩ := h853.2.2
  have hTSmooth (i j k : Fin 4) : ContDiffOn ℝ ∞ (T i j k) V :=
    fun y hy => ((hBound y hy).2.2 i j k).1 y hy
  have hSwap01 (y : X) (i j k : Fin 4) : T i j k y = -T j i k y :=
    relative_swap01 a M y i j k
  have hSwap12 (y : X) (i j k : Fin 4) : T i j k y = -T i k j y :=
    relative_swap12 a M y i j k
  let t : X → ThreeForm := fun y => bundle (fun i j k => T i j k y) (hSwap01 y) (hSwap12 y)
  have ht (y : X) (i j k : Fin 4) : t y ![b i,b j,b k] = T i j k y :=
    bundle_basis _ _ _ i j k
  have hSign (i : Fin 4) : (fun y => signCoefficients (t y) i) = signedTrace T i :=
    signed_bundle ht i
  obtain ⟨_, _, hCoordinates, hLogs⟩ :=
    OriginalKillingLogDerivativeIsThePrescribedAngularResidue.the_original_Killing_log_derivative_is_the_prescribed_angular_residue
      ν ell hEll hLt
  have hReg : V ⊆ regular := by
    rintro y ⟨x, hx, rfl⟩
    exact (hLogs x (hNear x hx).1 0).1
  have hM (i : Fin 4) : ContDiffOn ℝ ∞ (M i) V :=
    smooth_model hCoordinates hReg wgt B (fun j => (hSmooth j).2.2) i
  refine ⟨t, ?_, ht, ?_, ⟨C', hC', ?_⟩, ?_, fun y hy i j => (h853.1 y hy i j).1⟩
  · intro y v
    exact bundle_value _ _ _ v
  · intro i
    rw [hSign i]
    exact signed_smooth T hTSmooth i
  · intro i y hy
    have he := congrFun (hSign i) y
    rw [he]
    exact signed_bound T y (C' * radius y) (fun i j k => ((hBound y hy).2.2 i j k).2) i
  · intro y hy
    calc
      _ = ∑ i : Fin 4, dir i (signedTrace T i) y :=
        Finset.sum_congr rfl fun i _ => congrArg (fun f : X → ℂ => dir i f y) (hSign i)
      _ = _ := original_divergence hV A M (fun i => (hSmooth i).2.1) hM y hy

run_cmd recordBoundary "ORIGINAL_ALTERNATING_FORM_AND_SIGNED_DIVERGENCE_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalRelativeFormSuppliesTheActualThinAxisStokesCoefficients
