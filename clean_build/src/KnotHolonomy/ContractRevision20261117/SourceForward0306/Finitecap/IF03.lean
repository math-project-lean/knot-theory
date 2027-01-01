import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.IF02
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fin.Tuple.Sort

/-! C0306-313: actual simplex/product Stokes foundation.
Partial source only: no full IF03Data is asserted before every fixed field is proved.
All coefficient integration uses the literal IF01 Bochner measure. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03

/-- Barycentric carrier of the actual affine simplex, not a new cohomology model. -/
def barycentricSimplex (n : ℕ) : Set (Fin (n+1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Actual ith affine face inserts the missing barycentric coordinate zero. -/
def affineFace (n : ℕ) (i : Fin (n+2))
    (x : Fin (n+1) → ℝ) : Fin (n+2) → ℝ :=
  i.insertNth (α := fun _ => ℝ) 0 x

@[simp] theorem affineFace_missing (n : ℕ) (i : Fin (n+2))
    (x : Fin (n+1) → ℝ) : affineFace n i x i = 0 := by
  simp [affineFace]

@[simp] theorem affineFace_other (n : ℕ) (i : Fin (n+2))
    (x : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    affineFace n i x (i.succAbove j) = x j := by
  simp [affineFace]

theorem affineFace_sum (n : ℕ) (i : Fin (n+2))
    (x : Fin (n+1) → ℝ) : ∑ j, affineFace n i x j = ∑ j, x j := by
  rw [Fin.sum_univ_succAbove (affineFace n i x) i]
  simp

/-- Each literal face maps the lower simplex into the upper simplex. -/
theorem affineFace_mem (n : ℕ) (i : Fin (n+2))
    {x : Fin (n+1) → ℝ} (hx : x ∈ barycentricSimplex n) :
    affineFace n i x ∈ barycentricSimplex (n+1) := by
  refine ⟨?_, ?_⟩
  · intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simp
    · simpa using hx.1 k
  · rw [affineFace_sum]
    exact hx.2

/-- The canonical affine chart on a simplex: omitted vertex0 coordinate
is one minus the sum, with the remaining coordinates unchanged. -/
def toBarycentric (n : ℕ) (x : IF01.Coordinates n) : Fin (n+1) → ℝ :=
  Fin.cons (1 - ∑ j, x j) x

theorem toBarycentric_mem_iff (n : ℕ) (x : IF01.Coordinates n) :
    toBarycentric n x ∈ barycentricSimplex n ↔
      x ∈ IF01.coordinateSimplex n := by
  constructor
  · intro hx
    refine ⟨fun j => ?_, ?_⟩
    · simpa [toBarycentric] using hx.1 j.succ
    · have h := hx.1 0
      simp only [toBarycentric, Fin.cons_zero] at h
      linarith
  · intro hx
    refine ⟨?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [toBarycentric, Fin.cons_zero]
        linarith [hx.2]
      · simpa [toBarycentric] using hx.1 k
    · change (∑ j, Fin.cons (1 - ∑ k, x k) x j) = 1
      rw [Fin.sum_univ_succ]
      simp

/-- Actual face in the coefficient coordinates used by IF01/IF02. -/
def coordinateFace (n : ℕ) (i : Fin (n+2)) (x : IF01.Coordinates n) :
    IF01.Coordinates (n+1) :=
  Fin.tail (affineFace n i (toBarycentric n x))

theorem coordinateFace_mem (n : ℕ) (i : Fin (n+2))
    {x : IF01.Coordinates n} (hx : x ∈ IF01.coordinateSimplex n) :
    coordinateFace n i x ∈ IF01.coordinateSimplex (n+1) := by
  have h := affineFace_mem n i ((toBarycentric_mem_iff n x).2 hx)
  refine ⟨fun j => h.1 j.succ, ?_⟩
  have hs := h.2
  rw [Fin.sum_univ_succ] at hs
  have h0 := h.1 0
  change (∑ j : Fin (n+1), affineFace n i (toBarycentric n x) j.succ) ≤ 1
  linarith

/-- Linear part of the actual affine simplex chart. -/
def barycentricLinear (n : ℕ) : IF01.Coordinates n →ₗ[ℝ] (Fin (n+1) → ℝ) where
  toFun x := Fin.cons (- ∑ j, x j) x
  map_add' x y := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Finset.sum_add_distrib, add_comm]
    · simp
  map_smul' c x := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Finset.mul_sum]
    · simp

/-- Linear part of the ith actual coefficient-coordinate face. -/
def coordinateFaceLinear (n : ℕ) (i : Fin (n+2)) :
    IF01.Coordinates n →ₗ[ℝ] IF01.Coordinates (n+1) where
  toFun x := Fin.tail (i.insertNth (α := fun _ => ℝ) 0 (barycentricLinear n x))
  map_add' x y := by
    ext j
    change i.insertNth (α := fun _ => ℝ) 0 (barycentricLinear n (x+y)) j.succ =
      i.insertNth (α := fun _ => ℝ) 0 (barycentricLinear n x) j.succ +
      i.insertNth (α := fun _ => ℝ) 0 (barycentricLinear n y) j.succ
    rcases Fin.eq_self_or_eq_succAbove i j.succ with h | ⟨k,h⟩
    · rw [h]; simp
    · rw [h]; simp
  map_smul' c x := by
    ext j
    change i.insertNth (α := fun _ => ℝ) 0 (barycentricLinear n (c • x)) j.succ =
      c * i.insertNth (α := fun _ => ℝ) 0 (barycentricLinear n x) j.succ
    rcases Fin.eq_self_or_eq_succAbove i j.succ with h | ⟨k,h⟩
    · rw [h]; simp
    · rw [h]; simp

theorem coordinateFace_affine (n : ℕ) (i : Fin (n+2))
    (x : IF01.Coordinates n) :
    coordinateFace n i x = coordinateFace n i 0 + coordinateFaceLinear n i x := by
  ext j
  change i.insertNth (α := fun _ => ℝ) 0 (toBarycentric n x) j.succ =
    i.insertNth (α := fun _ => ℝ) 0 (toBarycentric n 0) j.succ +
    i.insertNth (α := fun _ => ℝ) 0 (barycentricLinear n x) j.succ
  rcases Fin.eq_self_or_eq_succAbove i j.succ with h | ⟨k,h⟩
  · rw [h]; simp
  · rw [h]; simp only [Fin.insertNth_apply_succAbove]
    refine Fin.cases ?_ (fun l => ?_) k
    · simp [toBarycentric, barycentricLinear, sub_eq_add_neg]
    · simp [toBarycentric, barycentricLinear]

/-- Constant true differential, on the entire ambient coefficient space. -/
def coordinateFaceDerivative (n : ℕ) (i : Fin (n+2)) :
    IF01.Coordinates n →L[ℝ] IF01.Coordinates (n+1) :=
  (coordinateFaceLinear n i).toContinuousLinearMap

theorem coordinateFace_hasFDerivAt (n : ℕ) (i : Fin (n+2))
    (x : IF01.Coordinates n) :
    HasFDerivAt (coordinateFace n i) (coordinateFaceDerivative n i) x := by
  have he : coordinateFace n i = fun y =>
      coordinateFace n i 0 + coordinateFaceDerivative n i y := by
    funext y
    exact coordinateFace_affine n i y
  rw [he]
  exact (coordinateFaceDerivative n i).hasFDerivAt.const_add _

/-- Boundary signs are the ordered-vertex signs, unrelated to physical
outgoing orientation or the root character. -/
def faceSign (i : ℕ) : ℤ := (-1 : ℤ)^i

@[simp] theorem faceSign_zero : faceSign 0 = 1 := by simp [faceSign]
@[simp] theorem faceSign_succ (i : ℕ) : faceSign (i+1) = -faceSign i := by
  simp [faceSign, pow_succ]

/-- Actual relative trace means the pullback itself vanishes on each face.
It is not a vanishing-integral assumption. -/
def RelativeFaceZero (n : ℕ) (f : (Fin (n+2) → ℝ) → ℂ) : Prop :=
  ∀ i x, x ∈ barycentricSimplex n → f (affineFace n i x) = 0

theorem relative_face_integral_zero (n : ℕ)
    (f : (Fin (n+2) → ℝ) → ℂ) (hf : RelativeFaceZero n f)
    (i : Fin (n+2)) (μ : Measure (Fin (n+1) → ℝ)) :
    (∫ x in barycentricSimplex n, f (affineFace n i x) ∂μ) = 0 := by
  apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  exact hf i x hx

/-- Degree-zero Stokes on the actual ordered one-simplex. Face0 is the
terminal vertex, face1 the initial vertex, so the sign is b minus a. -/
theorem one_simplex_stokes (f : IF01.C1Coefficient) (a b : ℝ) :
    (∫ t in a..b, f.derivative t) =
      faceSign 0 • f.value b + faceSign 1 • f.value a := by
  rw [(IF01.coefficient_ftc f a b).2]
  simp [faceSign, sub_eq_add_neg]

/-- Relative one-simplex Stokes derived from actual endpoint restrictions. -/
theorem relative_one_simplex_stokes (f : IF01.C1Coefficient) (a b : ℝ)
    (ha : f.value a = 0) (hb : f.value b = 0) :
    (∫ t in a..b, f.derivative t) = 0 :=
  IF01.interior_coefficient_ftc f a b ha hb

/-- Exact coefficient formula for the actual exterior derivative. The
normalization has no factorial and uses the SAME original continuous
alternating form, not an independently chosen coefficient array. -/
theorem alternating_D_coefficient {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ}
    (form : E → ContinuousAlternatingMap ℝ E ℂ (Fin k))
    (x : E) (hf : DifferentiableAt ℝ form x) (v : Fin (k+1) → E) :
    extDeriv form x v = ∑ i : Fin (k+1), faceSign i.val •
      (fderiv ℝ (fun y => form y (i.removeNth v)) x) (v i) := by
  exact extDeriv_apply hf v

/-- The same formula on a literal native uniformizer. No coarse-smooth
identification or quotient division is involved. -/
theorem native_alternating_D_coefficient {M : Type*} [TopologicalSpace M] (A : NativeAtlasData M)
    {k : ℕ} (form : A.Model → ContinuousAlternatingMap ℝ A.Model ℂ (Fin k))
    (x : A.Model) (hf : DifferentiableAt ℝ form x)
    (v : Fin (k+1) → A.Model) :
    extDeriv form x v = ∑ i : Fin (k+1), faceSign i.val •
      (fderiv ℝ (fun y => form y (i.removeNth v)) x) (v i) :=
  alternating_D_coefficient form x hf v

/-- Literal pullback coefficient of the original form on the ith face.
The tangent vectors are the differential proved above, not free data. -/
def faceCoefficient (n : ℕ)
    (form : IF01.Coordinates (n+1) →
      ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
    (i : Fin (n+2)) (x : IF01.Coordinates n) : ℂ :=
  form (coordinateFace n i x)
    (fun j => coordinateFaceDerivative n i (Pi.single j 1))

theorem faceCoefficient_continuous (n : ℕ)
    (form : IF01.Coordinates (n+1) →
      ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
    (hf : Continuous form) (i : Fin (n+2)) :
    Continuous (faceCoefficient n form i) := by
  have hc : Continuous (coordinateFace n i) :=
    continuous_iff_continuousAt.mpr (fun x =>
      (coordinateFace_hasFDerivAt n i x).continuousAt)
  unfold faceCoefficient
  fun_prop

theorem faceCoefficient_integrable (n : ℕ)
    (form : IF01.Coordinates (n+1) →
      ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
    (hf : Continuous form) (i : Fin (n+2)) :
    IntegrableOn (faceCoefficient n form i) (IF01.coordinateSimplex n) volume :=
  ContinuousOn.integrableOn_compact (IF01.coordinateSimplex_isCompact n)
    (faceCoefficient_continuous n form hf i).continuousOn

/-- Ordered boundary integration of the SAME genuine differential form. -/
def boundaryIntegral (n : ℕ)
    (form : IF01.Coordinates (n+1) →
      ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n)) : ℂ :=
  ∑ i : Fin (n+2), faceSign i.val •
    ∫ x in IF01.coordinateSimplex n, faceCoefficient n form i x

/-- Actual relative form condition is pointwise vanishing on all tangent
vectors at each face, stronger than (and independent of) integral zero. -/
def RelativeForm (n : ℕ)
    (form : IF01.Coordinates (n+1) →
      ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n)) : Prop :=
  ∀ (i : Fin (n+2)) (x : IF01.Coordinates n), x ∈ IF01.coordinateSimplex n →
    ∀ v : Fin n → IF01.Coordinates n,
      form (coordinateFace n i x) (fun j => coordinateFaceDerivative n i (v j)) = 0

theorem relative_form_boundary_zero (n : ℕ)
    (form : IF01.Coordinates (n+1) →
      ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
    (hrel : RelativeForm n form) : boundaryIntegral n form = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hzero : (∫ x in IF01.coordinateSimplex n, faceCoefficient n form i x) = 0 := by
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact hrel i x hx (fun j => Pi.single j 1)
  rw [hzero, smul_zero]

/-- Exact coordinate fiber of the SAME closed simplex. -/
theorem simplex_insert_mem_iff (n : ℕ) (i : Fin (n+1))
    (t : ℝ) (x : IF01.Coordinates n) :
    i.insertNth (α := fun _ => ℝ) t x ∈ IF01.coordinateSimplex (n+1) ↔
      x ∈ IF01.coordinateSimplex n ∧ t ∈ Icc 0 (1 - ∑ j, x j) := by
  have hs : (∑ j, i.insertNth (α := fun _ => ℝ) t x j) = t + ∑ j, x j := by
    rw [Fin.sum_univ_succAbove _ i]
    simp
  constructor
  · intro h
    have ht : 0 ≤ t := by simpa using h.1 i
    have hsum := h.2
    rw [hs] at hsum
    refine ⟨⟨fun j => ?_, by linarith⟩, ht, by linarith⟩
    simpa using h.1 (i.succAbove j)
  · rintro ⟨hx, ht⟩
    refine ⟨?_, ?_⟩
    · intro j
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
      · simpa using ht.1
      · simpa using hx.1 k
    · rw [hs]
      linarith [ht.2]

/-- Endpoint graph coefficient from the actual slice, not an unrelated
parametrization of a slanted hyperplane. -/
def upperSlice (n : ℕ) (i : Fin (n+1)) (x : IF01.Coordinates n) :
    IF01.Coordinates (n+1) := i.insertNth (α := fun _ => ℝ) (1 - ∑ j, x j) x

def lowerSlice (n : ℕ) (i : Fin (n+1)) (x : IF01.Coordinates n) :
    IF01.Coordinates (n+1) := i.insertNth (α := fun _ => ℝ) 0 x

theorem upperSlice_mem (n : ℕ) (i : Fin (n+1))
    {x : IF01.Coordinates n} (hx : x ∈ IF01.coordinateSimplex n) :
    upperSlice n i x ∈ IF01.coordinateSimplex (n+1) := by
  apply (simplex_insert_mem_iff n i _ x).2
  exact ⟨hx, sub_nonneg.mpr hx.2, le_rfl⟩

theorem lowerSlice_mem (n : ℕ) (i : Fin (n+1))
    {x : IF01.Coordinates n} (hx : x ∈ IF01.coordinateSimplex n) :
    lowerSlice n i x ∈ IF01.coordinateSimplex (n+1) := by
  apply (simplex_insert_mem_iff n i _ x).2
  exact ⟨hx, le_rfl, sub_nonneg.mpr hx.2⟩

/-- Fubini slicing of the literal simplex along ANY selected coordinate.
The equality is for the same Lebesgue measure, using a measure-preserving
coordinate equivalence, not a newly postulated simplex integration API. -/
theorem simplex_slice_integral (n : ℕ) (i : Fin (n+1))
    (f : IF01.Coordinates (n+1) → ℂ)
    (hf : IntegrableOn f (IF01.coordinateSimplex (n+1)) volume) :
    (∫ y in IF01.coordinateSimplex (n+1), f y) =
      ∫ x in IF01.coordinateSimplex n,
        ∫ t in Icc (0 : ℝ) (1 - ∑ j, x j),
          f (i.insertNth (α := fun _ => ℝ) t x) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  let g := (IF01.coordinateSimplex (n+1)).indicator f
  let F : ℝ × IF01.Coordinates n → ℂ := fun p => g (e.symm p)
  have hL := (IF01.coordinateSimplex_isCompact (n+1)).measurableSet
  have hK := (IF01.coordinateSimplex_isCompact n).measurableSet
  have hg : Integrable g volume := hf.integrable_indicator hL
  have hp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have hps := MeasurePreserving.symm e hp
  have hF : Integrable F (volume.prod volume) :=
    (hps.integrable_comp hg.aestronglyMeasurable).2 hg
  have he (t : ℝ) (x : IF01.Coordinates n) :
      e.symm (t,x) = i.insertNth (α := fun _ => ℝ) t x := rfl
  have hslice (x : IF01.Coordinates n) :
      (∫ t : ℝ, F (t,x)) = (IF01.coordinateSimplex n).indicator
        (fun x => ∫ t in Icc (0 : ℝ) (1 - ∑ j, x j),
          f (i.insertNth (α := fun _ => ℝ) t x)) x := by
    by_cases hx : x ∈ IF01.coordinateSimplex n
    · rw [Set.indicator_of_mem hx]
      rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards [] with t
      change (IF01.coordinateSimplex (n+1)).indicator f (e.symm (t,x)) = _
      rw [he]
      by_cases ht : t ∈ Icc (0 : ℝ) (1 - ∑ j, x j)
      · rw [Set.indicator_of_mem ((simplex_insert_mem_iff n i t x).2 ⟨hx,ht⟩),
          Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem (by
          intro h; exact ht ((simplex_insert_mem_iff n i t x).1 h).2),
          Set.indicator_of_notMem ht]
    · rw [Set.indicator_of_notMem hx]
      apply integral_eq_zero_of_ae
      filter_upwards [] with t
      change (IF01.coordinateSimplex (n+1)).indicator f (e.symm (t,x)) = 0
      rw [he, Set.indicator_of_notMem (by
        intro h; exact hx ((simplex_insert_mem_iff n i t x).1 h).1)]
  calc
    (∫ y in IF01.coordinateSimplex (n+1), f y) = ∫ y, g y :=
      (MeasureTheory.integral_indicator hL).symm
    _ = ∫ p, F p := (hps.integral_comp e.symm.measurableEmbedding g).symm
    _ = ∫ t : ℝ, ∫ x : IF01.Coordinates n, F (t,x) := integral_prod F hF
    _ = ∫ x : IF01.Coordinates n, ∫ t : ℝ, F (t,x) := integral_integral_swap hF
    _ = ∫ x, (IF01.coordinateSimplex n).indicator
        (fun x => ∫ t in Icc (0 : ℝ) (1 - ∑ j, x j),
          f (i.insertNth (α := fun _ => ℝ) t x)) x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hslice
    _ = _ := MeasureTheory.integral_indicator hK

/-- The actual coordinate line has exactly the ith coordinate tangent. -/
theorem insertion_hasDerivAt (n : ℕ) (i : Fin (n+1))
    (x : IF01.Coordinates n) (t : ℝ) :
    HasDerivAt (fun u : ℝ => i.insertNth (α := fun _ => ℝ) u x)
      (Pi.single i 1) t := by
  have he : (fun u : ℝ => i.insertNth (α := fun _ => ℝ) u x) =
      fun u => lowerSlice n i x + u • (Pi.single i 1 : IF01.Coordinates (n+1)) := by
    funext u j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
    · simp [lowerSlice]
    · simp [lowerSlice, Fin.succAbove_ne]
  rw [he]
  simpa using ((hasDerivAt_id t).smul_const
    (Pi.single i 1 : IF01.Coordinates (n+1))).const_add (lowerSlice n i x)

/-- Real C1 regularity data, not any Stokes or integral equality. -/
structure C1Scalar (d : ℕ) where
  value : IF01.Coordinates d → ℂ
  derivative : IF01.Coordinates d → IF01.Coordinates d →L[ℝ] ℂ
  continuous_value : Continuous value
  continuous_derivative : Continuous derivative
  hasFDerivAt : ∀ x, HasFDerivAt value (derivative x) x

/-- Actual one-variable coefficient supplied to the previously completed
IF01 FTC constructor; its derivative is derived by the chain rule. -/
def C1Scalar.slice {n : ℕ} (f : C1Scalar (n+1)) (i : Fin (n+1))
    (x : IF01.Coordinates n) : IF01.C1Coefficient where
  value t := f.value (i.insertNth (α := fun _ => ℝ) t x)
  derivative t := f.derivative (i.insertNth (α := fun _ => ℝ) t x) (Pi.single i 1)
  continuous_value := by
    have hc : Continuous (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t x) :=
      continuous_iff_continuousAt.mpr (fun t => (insertion_hasDerivAt n i x t).continuousAt)
    exact f.continuous_value.comp hc
  continuous_derivative := by
    have hc : Continuous (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t x) :=
      continuous_iff_continuousAt.mpr (fun t => (insertion_hasDerivAt n i x t).continuousAt)
    exact (f.continuous_derivative.comp hc).clm_apply continuous_const
  hasDerivAt t := (f.hasFDerivAt _).comp_hasDerivAt t (insertion_hasDerivAt n i x t)

/-- Coordinate derivative integrated on the actual closed simplex equals
the two actual endpoint graph integrals. This is the multivariable FTC
step needed for Stokes, with no desired integral identity as an input. -/
theorem simplex_directional_ftc {n : ℕ} (f : C1Scalar (n+1)) (i : Fin (n+1)) :
    (∫ y in IF01.coordinateSimplex (n+1), f.derivative y (Pi.single i 1)) =
      ∫ x in IF01.coordinateSimplex n,
        f.value (upperSlice n i x) - f.value (lowerSlice n i x) := by
  have hc : Continuous (fun y => f.derivative y (Pi.single i 1)) :=
    f.continuous_derivative.clm_apply continuous_const
  have hi : IntegrableOn (fun y => f.derivative y (Pi.single i 1))
      (IF01.coordinateSimplex (n+1)) volume :=
    hc.continuousOn.integrableOn_compact (IF01.coordinateSimplex_isCompact (n+1))
  rw [simplex_slice_integral n i _ hi]
  apply MeasureTheory.setIntegral_congr_fun (IF01.coordinateSimplex_isCompact n).measurableSet
  intro x hx
  have ht : 0 ≤ 1 - ∑ j, x j := sub_nonneg.mpr hx.2
  change (∫ t in Icc (0 : ℝ) (1 - ∑ j, x j),
      f.derivative (i.insertNth (α := fun _ => ℝ) t x) (Pi.single i 1)) =
    f.value (upperSlice n i x) - f.value (lowerSlice n i x)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht]
  exact (IF01.coefficient_ftc (f.slice i x) 0 (1 - ∑ j, x j)).2

/-- Exchange vertex0 with vertex(i+1) in the actual simplex chart. -/
def vertexSwap (n : ℕ) (i : Fin n) (x : IF01.Coordinates n) : IF01.Coordinates n :=
  Function.update x i (1 - ∑ j, x j)

theorem vertexSwap_sum {n : ℕ} (i : Fin (n+1)) (x : IF01.Coordinates (n+1)) :
    ∑ j, vertexSwap (n+1) i x j = 1 - x i := by
  rw [Fin.sum_univ_succAbove _ i]
  have hs := Fin.sum_univ_succAbove x i
  simp only [vertexSwap, Function.update_self,
    Function.update_of_ne (Fin.succAbove_ne i _)]
  linarith

theorem vertexSwap_involutive {n : ℕ} (i : Fin (n+1)) :
    Function.Involutive (vertexSwap (n+1) i) := by
  intro x
  ext j
  by_cases h : j = i
  · subst j
    simp only [vertexSwap, Function.update_self]
    have hs := vertexSwap_sum i x
    change (∑ j, Function.update x i (1 - ∑ k, x k) j) = 1 - x i at hs
    linarith
  · simp [vertexSwap, Function.update_of_ne h]

theorem vertexSwap_mem_iff {n : ℕ} (i : Fin (n+1)) (x : IF01.Coordinates (n+1)) :
    vertexSwap (n+1) i x ∈ IF01.coordinateSimplex (n+1) ↔
      x ∈ IF01.coordinateSimplex (n+1) := by
  have hmap : ∀ y ∈ IF01.coordinateSimplex (n+1),
      vertexSwap (n+1) i y ∈ IF01.coordinateSimplex (n+1) := by
    intro y hy
    refine ⟨?_, ?_⟩
    · intro j
      by_cases h : j = i
      · subst j
        simpa [vertexSwap] using sub_nonneg.mpr hy.2
      · simpa [vertexSwap, Function.update_of_ne h] using hy.1 j
    · rw [vertexSwap_sum]
      linarith [hy.1 i]
  constructor
  · intro h
    simpa only [vertexSwap_involutive i x] using hmap _ h
  · exact hmap x

/-- The actual linear differential of a simplex vertex exchange. -/
def vertexSwapLinear (n : ℕ) (i : Fin n) : IF01.Coordinates n →ₗ[ℝ] IF01.Coordinates n where
  toFun x := Function.update x i (- ∑ j, x j)
  map_add' x y := by
    ext j
    by_cases h : j = i
    · subst j; simp [Finset.sum_add_distrib, add_comm]
    · simp [Function.update_of_ne h]
  map_smul' c x := by
    ext j
    by_cases h : j = i
    · subst j; simp [Finset.mul_sum]
    · simp [Function.update_of_ne h]

theorem vertexSwapLinear_sum {n : ℕ} (i : Fin (n+1)) (x : IF01.Coordinates (n+1)) :
    ∑ j, vertexSwapLinear (n+1) i x j = -x i := by
  rw [Fin.sum_univ_succAbove _ i]
  have hs := Fin.sum_univ_succAbove x i
  simp only [vertexSwapLinear, LinearMap.coe_mk, AddHom.coe_mk,
    Function.update_self, Function.update_of_ne (Fin.succAbove_ne i _)]
  linarith

theorem vertexSwapLinear_involutive {n : ℕ} (i : Fin (n+1)) :
    Function.Involutive (vertexSwapLinear (n+1) i) := by
  intro x
  ext j
  by_cases h : j = i
  · subst j
    change Function.update (vertexSwapLinear (n+1) i x) i
      (-(∑ j, vertexSwapLinear (n+1) i x j)) i = x i
    rw [Function.update_self, vertexSwapLinear_sum, neg_neg]
  · change Function.update (vertexSwapLinear (n+1) i x) i _ j = x j
    rw [Function.update_of_ne h]
    exact Function.update_of_ne h _ _

def vertexSwapDerivative (n : ℕ) (i : Fin n) :
    IF01.Coordinates n →L[ℝ] IF01.Coordinates n :=
  (vertexSwapLinear n i).toContinuousLinearMap

theorem vertexSwap_affine (n : ℕ) (i : Fin n) (x : IF01.Coordinates n) :
    vertexSwap n i x = (Pi.single i 1 : IF01.Coordinates n) + vertexSwapDerivative n i x := by
  ext j
  by_cases h : j = i
  · subst j
    simp [vertexSwap, vertexSwapDerivative, vertexSwapLinear, sub_eq_add_neg]
  · simp [vertexSwap, vertexSwapDerivative, vertexSwapLinear, Function.update_of_ne h, h]

theorem vertexSwap_hasFDerivAt (n : ℕ) (i : Fin n) (x : IF01.Coordinates n) :
    HasFDerivAt (vertexSwap n i) (vertexSwapDerivative n i) x := by
  have he : vertexSwap n i = fun y =>
      (Pi.single i 1 : IF01.Coordinates n) + vertexSwapDerivative n i y := by
    funext y; exact vertexSwap_affine n i y
  rw [he]
  exact (vertexSwapDerivative n i).hasFDerivAt.const_add _

/-- Absolute determinant follows from the proved involution. It does not
choose or replace the ordered-face orientation sign. -/
theorem vertexSwap_abs_det {n : ℕ} (i : Fin (n+1)) :
    |(vertexSwapDerivative (n+1) i).det| = 1 := by
  have hcomp : (vertexSwapLinear (n+1) i).comp (vertexSwapLinear (n+1) i) =
      LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact vertexSwapLinear_involutive i x
  have hd := congrArg LinearMap.det hcomp
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  change LinearMap.det (vertexSwapLinear (n+1) i) *
    LinearMap.det (vertexSwapLinear (n+1) i) = 1 at hd
  change |LinearMap.det (vertexSwapLinear (n+1) i)| = 1
  have habs : |LinearMap.det (vertexSwapLinear (n+1) i)| *
      |LinearMap.det (vertexSwapLinear (n+1) i)| = 1 := by
    rw [← abs_mul, hd, abs_one]
  nlinarith [abs_nonneg (LinearMap.det (vertexSwapLinear (n+1) i))]

/-- Actual simplex reparametrization preserves its original coefficient
integral. This supplies the comparison between endpoint graph charts. -/
theorem vertexSwap_integral {n : ℕ} (i : Fin (n+1))
    (f : IF01.Coordinates (n+1) → ℂ) :
    (∫ x in IF01.coordinateSimplex (n+1), f (vertexSwap (n+1) i x)) =
      ∫ x in IF01.coordinateSimplex (n+1), f x := by
  have himage : vertexSwap (n+1) i '' IF01.coordinateSimplex (n+1) =
      IF01.coordinateSimplex (n+1) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (vertexSwap_mem_iff i y).2 hy
    · intro hx
      exact ⟨vertexSwap (n+1) i x, (vertexSwap_mem_iff i x).2 hx,
        vertexSwap_involutive i x⟩
  have hc := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    volume (IF01.coordinateSimplex_isCompact (n+1)).measurableSet
    (fun x _ => (vertexSwap_hasFDerivAt (n+1) i x).hasFDerivWithinAt)
    (vertexSwap_involutive i).injective.injOn f
  rw [himage] at hc
  simpa only [vertexSwap_abs_det, one_smul] using hc.symm

theorem simplex_permute_mem_iff (n : ℕ) (e : Equiv.Perm (Fin n))
    (x : IF01.Coordinates n) :
    (fun j => x (e j)) ∈ IF01.coordinateSimplex n ↔ x ∈ IF01.coordinateSimplex n := by
  have hs : (∑ j, x (e j)) = ∑ j, x j := Equiv.sum_comp e x
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j
      simpa using h.1 (e.symm j)
    · simpa only [hs] using h.2
  · intro h
    exact ⟨fun j => h.1 (e j), by simpa only [hs] using h.2⟩

/-- Literal coordinate permutations preserve the same simplex integral. -/
theorem simplex_permute_integral (n : ℕ) (e : Equiv.Perm (Fin n))
    (f : IF01.Coordinates n → ℂ) :
    (∫ x in IF01.coordinateSimplex n, f (fun j => x (e j))) =
      ∫ x in IF01.coordinateSimplex n, f x := by
  let P := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm
  have hP : MeasurePreserving P volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e.symm
  have hPe (x : IF01.Coordinates n) : P x = fun j => x (e j) := by
    simp [P, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  have hS := (IF01.coordinateSimplex_isCompact n).measurableSet
  have hi := hP.integral_comp P.measurableEmbedding ((IF01.coordinateSimplex n).indicator f)
  rw [MeasureTheory.integral_indicator hS] at hi
  rw [← hi, ← MeasureTheory.integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hPe]
  by_cases hx : x ∈ IF01.coordinateSimplex n
  · rw [Set.indicator_of_mem hx,
      Set.indicator_of_mem ((simplex_permute_mem_iff n e x).2 hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (by
      intro h; exact hx ((simplex_permute_mem_iff n e x).1 h))]

/-- The actual chart change taking the ith upper graph to vertex0 uses
one coordinate permutation and one already proved vertex reflection. -/
def upperReparam {n : ℕ} (i : Fin (n+1)) (x : IF01.Coordinates (n+1)) :
    IF01.Coordinates (n+1) := vertexSwap (n+1) i (fun j => x (i.cycleRange j))

theorem upperReparam_integral {n : ℕ} (i : Fin (n+1))
    (f : IF01.Coordinates (n+1) → ℂ) :
    (∫ x in IF01.coordinateSimplex (n+1), f (upperReparam i x)) =
      ∫ x in IF01.coordinateSimplex (n+1), f x := by
  exact (simplex_permute_integral (n+1) i.cycleRange
    (fun y => f (vertexSwap (n+1) i y))).trans (vertexSwap_integral i f)

/-- Exact pointwise readback between the ith endpoint graph and the
vertex0 graph; the original ambient point, not just its class, is fixed. -/
theorem upperSlice_reparam {n : ℕ} (i : Fin (n+1)) (x : IF01.Coordinates (n+1)) :
    upperSlice (n+1) i.succ x = upperSlice (n+1) 0 (upperReparam i x) := by
  have hs : (∑ j, x (i.cycleRange j)) = ∑ j, x j := Equiv.sum_comp i.cycleRange x
  have hy : (∑ j, upperReparam i x j) = 1 - x 0 := by
    unfold upperReparam
    rw [vertexSwap_sum]
    simp
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · have hz := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i.succ (1 - ∑ j, x j) x 0
    have hzero : i.succ.insertNth (α := fun _ => ℝ) (1 - ∑ j, x j) x 0 = x 0 := by
      simpa using hz
    change i.succ.insertNth (α := fun _ => ℝ) (1 - ∑ j, x j) x 0 = _
    rw [hzero]
    simp [upperSlice, hy]
  · change i.succ.insertNth (α := fun _ => ℝ) (1 - ∑ j, x j) x k.succ =
        upperReparam i x k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l,rfl⟩
    · simp [upperReparam, vertexSwap, hs]
    · rw [← Fin.succ_succAbove_succ, Fin.insertNth_apply_succAbove]
      simp [upperReparam, vertexSwap, Function.update_of_ne (Fin.succAbove_ne i l)]

theorem upperSlice_integral_eq_zero_chart {n : ℕ} (i : Fin (n+1))
    (f : IF01.Coordinates (n+2) → ℂ) :
    (∫ x in IF01.coordinateSimplex (n+1), f (upperSlice (n+1) i.succ x)) =
      ∫ x in IF01.coordinateSimplex (n+1), f (upperSlice (n+1) 0 x) := by
  have he : (fun x => f (upperSlice (n+1) i.succ x)) =
      fun x => f (upperSlice (n+1) 0 (upperReparam i x)) := by
    funext x; rw [upperSlice_reparam]
  rw [he]
  exact upperReparam_integral i (fun x => f (upperSlice (n+1) 0 x))

/-- Outward face0 tangent frame completed by e0. This is a unimodular
shear, not a change of the ambient physical orientation. -/
def slantedFrame (n : ℕ) : Fin (n+1) → IF01.Coordinates (n+1) :=
  Fin.cons (Pi.single 0 1) (fun j => Pi.single j.succ 1 - Pi.single 0 1)

theorem slantedFrame_det (n : ℕ) :
    (Pi.basisFun ℝ (Fin (n+1))).det (slantedFrame n) = 1 := by
  rw [Module.Basis.det_apply]
  change Matrix.det (fun i j => slantedFrame n j i) = 1
  have htri : Matrix.IsUpperTriangular (fun i j => slantedFrame n j i) := by
    intro i j hji
    have hi0 : i ≠ 0 := by
      intro h; subst i
      exact (not_lt_of_ge (Fin.zero_le j)) hji
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp [slantedFrame, Pi.single_apply, hi0]
    · have hij : i ≠ k.succ := ne_of_gt hji
      simp [slantedFrame, Pi.single_apply, hi0, hij]
  rw [Matrix.det_of_upperTriangular htri]
  apply Finset.prod_eq_one
  intro i _
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [slantedFrame]
  · simp [slantedFrame]

/-- Alternatization of a genuine form against the actual sum-coordinate
functional. Used only to derive the signed face0 coefficient expansion. -/
def slantedExtension (n : ℕ)
    (form : ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n)) :
    ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin (n+1)) :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((IF01.sumLinear (n+1)).toContinuousLinearMap.smulRight form)

theorem slantedExtension_frame (n : ℕ)
    (form : ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n)) :
    slantedExtension n form (slantedFrame n) =
      form (fun j => Pi.single j.succ 1 - Pi.single (0 : Fin (n+1)) 1) := by
  unfold slantedExtension
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  simp [slantedFrame, IF01.sumLinear, Finset.sum_sub_distrib, Fin.removeNth]

/-- Exact signed expansion of the slanted-face tangent coefficient of
an arbitrary genuine alternating form. Derived from a determinant-one
frame and alternatization; no boundary normalization is an input. -/
theorem slanted_coefficient_expansion (n : ℕ)
    (form : ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n)) :
    form (fun j => Pi.single j.succ 1 - Pi.single (0 : Fin (n+1)) 1) =
      ∑ i : Fin (n+1), faceSign i.val •
        form (fun j => Pi.single (i.succAbove j) 1) := by
  have htop := IF02.complex_top_form_evaluation (n+1)
    (Pi.basisFun ℝ (Fin (n+1))) (slantedExtension n form).toAlternatingMap (slantedFrame n)
  rw [slantedFrame_det, one_smul] at htop
  calc
    _ = slantedExtension n form (slantedFrame n) := (slantedExtension_frame n form).symm
    _ = slantedExtension n form (Pi.basisFun ℝ (Fin (n+1))) := htop
    _ = _ := by
      unfold slantedExtension
      rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      simp [IF01.sumLinear, faceSign, Pi.basisFun_apply]
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg (fun z : ℂ => (-1 : ℂ)^i.val * z)
      apply congrArg form
      funext j
      simp [Fin.removeNth, Pi.basisFun_apply]

theorem coordinateFace_zero (n : ℕ) (x : IF01.Coordinates n) :
    coordinateFace n 0 x = upperSlice n 0 x := by
  ext j
  simp [coordinateFace, affineFace, toBarycentric, upperSlice, Fin.tail]

theorem coordinateFace_succ (n : ℕ) (i : Fin (n+1)) (x : IF01.Coordinates n) :
    coordinateFace n i.succ x = lowerSlice n i x := by
  ext j
  change i.succ.insertNth (α := fun _ => ℝ) 0 (toBarycentric n x) j.succ =
    i.insertNth (α := fun _ => ℝ) 0 x j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
  · simp
  · rw [← Fin.succ_succAbove_succ]
    simp [toBarycentric]

theorem coordinateFaceDerivative_zero (n : ℕ) (j : Fin n) :
    coordinateFaceDerivative n 0 (Pi.single j 1) =
      Pi.single j.succ 1 - Pi.single (0 : Fin (n+1)) 1 := by
  ext k
  refine Fin.cases ?_ (fun l => ?_) k
  · simp [coordinateFaceDerivative, coordinateFaceLinear, barycentricLinear, Fin.tail]
  · simp [coordinateFaceDerivative, coordinateFaceLinear, barycentricLinear, Fin.tail,
      Pi.single_apply]

theorem coordinateFaceDerivative_succ (n : ℕ) (i : Fin (n+1)) (j : Fin n) :
    coordinateFaceDerivative n i.succ (Pi.single j 1) = Pi.single (i.succAbove j) 1 := by
  ext k
  change i.succ.insertNth (α := fun _ => ℝ) 0
    (barycentricLinear n (Pi.single j 1)) k.succ = (Pi.single (i.succAbove j) 1 : IF01.Coordinates (n+1)) k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l,rfl⟩
  · simp [Pi.single_apply, eq_comm]
  · rw [← Fin.succ_succAbove_succ]
    simp [barycentricLinear, Pi.single_apply, Fin.succAbove_right_inj]

theorem faceCoefficient_zero (n : ℕ)
    (form : IF01.Coordinates (n+1) →
      ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
    (x : IF01.Coordinates n) :
    faceCoefficient n form 0 x = ∑ i : Fin (n+1), faceSign i.val •
      form (upperSlice n 0 x) (fun j => Pi.single (i.succAbove j) 1) := by
  unfold faceCoefficient
  simp only [coordinateFace_zero, coordinateFaceDerivative_zero]
  exact slanted_coefficient_expansion n _

theorem faceCoefficient_succ (n : ℕ)
    (form : IF01.Coordinates (n+1) →
      ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
    (i : Fin (n+1)) (x : IF01.Coordinates n) :
    faceCoefficient n form i.succ x =
      form (lowerSlice n i x) (fun j => Pi.single (i.succAbove j) 1) := by
  simp only [faceCoefficient, coordinateFace_succ, coordinateFaceDerivative_succ]

def C1Scalar.ofSmooth {d : ℕ} (f : IF01.Coordinates d → ℂ)
    (hf : ContDiff ℝ ∞ f) : C1Scalar d where
  value := f
  derivative := fderiv ℝ f
  continuous_value := hf.continuous
  continuous_derivative := hf.continuous_fderiv (by simp)
  hasFDerivAt x := (hf.differentiable (by simp) x).hasFDerivAt

/-- Every derivative coefficient below comes from evaluating the SAME
original smooth form. It is not an independent input coefficient family. -/
def originalFormCoefficient (n : ℕ)
    (form : IF01.Coordinates (n+1) →
      ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
    (hf : ContDiff ℝ ∞ form) (i : Fin (n+1)) : C1Scalar (n+1) :=
  C1Scalar.ofSmooth (fun x => form x (fun j => Pi.single (i.succAbove j) 1))
    ((ContinuousAlternatingMap.apply ℝ (IF01.Coordinates (n+1)) ℂ
      (fun j => Pi.single (i.succAbove j) 1)).contDiff.comp hf)

theorem upperSlice_continuous (n : ℕ) (i : Fin (n+1)) : Continuous (upperSlice n i) := by
  apply continuous_pi
  intro j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
  · simp only [upperSlice, Fin.insertNth_apply_same]
    exact continuous_const.sub (continuous_finset_sum Finset.univ (fun j _ => continuous_apply j))
  · simpa only [upperSlice, Fin.insertNth_apply_succAbove] using
      (continuous_apply k : Continuous (fun x : IF01.Coordinates n => x k))

theorem lowerSlice_continuous (n : ℕ) (i : Fin (n+1)) : Continuous (lowerSlice n i) := by
  have hc : Continuous (coordinateFace n i.succ) :=
    continuous_iff_continuousAt.mpr (fun x => (coordinateFace_hasFDerivAt n i.succ x).continuousAt)
  have he : coordinateFace n i.succ = lowerSlice n i := funext (coordinateFace_succ n i)
  rwa [he] at hc

theorem upperSlice_integral_eq_zero (n : ℕ) (i : Fin (n+1))
    (f : IF01.Coordinates (n+1) → ℂ) :
    (∫ x in IF01.coordinateSimplex n, f (upperSlice n i x)) =
      ∫ x in IF01.coordinateSimplex n, f (upperSlice n 0 x) := by
  cases n with
  | zero =>
      have hi : i = 0 := by apply Fin.ext; omega
      subst i; rfl
  | succ n =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact upperSlice_integral_eq_zero_chart j f

/-- Integer signs pass through the literal complex Bochner integral. -/
theorem integral_int_smul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (a : ℤ) (f : X → ℂ) :
    (∫ x, a • f x ∂μ) = a • ∫ x, f x ∂μ := by
  simpa only [zsmul_eq_mul, smul_eq_mul] using (MeasureTheory.integral_smul (μ := μ) (a : ℂ) f)

/-- Finite signed integration with actual compact integrability derived. -/
theorem integral_signed_sum {d : ℕ} {ι : Type*} [Fintype ι]
    (K : Set (IF01.Coordinates d)) (hK : IsCompact K)
    (a : ι → ℤ) (f : ι → IF01.Coordinates d → ℂ) (hf : ∀ i, Continuous (f i)) :
    (∫ x in K, ∑ i, a i • f i x) = ∑ i, a i • ∫ x in K, f i x := by
  have hi : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable (fun x => a i • f i x) (volume.restrict K) := by
    intro i _
    exact ((hf i).const_smul (a i)).continuousOn.integrableOn_compact hK
  rw [MeasureTheory.integral_finset_sum Finset.univ hi]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_int_smul (volume.restrict K) (a i) (f i)

/-- Assembly of all coordinate FTC identities on the SAME simplex. -/
theorem simplex_signed_derivative_sum (n : ℕ) (f : Fin (n+1) → C1Scalar (n+1)) :
    (∫ y in IF01.coordinateSimplex (n+1),
      ∑ i : Fin (n+1), faceSign i.val • (f i).derivative y (Pi.single i 1)) =
    ∑ i : Fin (n+1), faceSign i.val •
      ((∫ x in IF01.coordinateSimplex n, (f i).value (upperSlice n 0 x)) -
       (∫ x in IF01.coordinateSimplex n, (f i).value (lowerSlice n i x))) := by
  rw [integral_signed_sum _ (IF01.coordinateSimplex_isCompact (n+1))
    (fun i : Fin (n+1) => faceSign i.val)
    (fun i y => (f i).derivative y (Pi.single i 1))
    (fun i => (f i).continuous_derivative.clm_apply continuous_const)]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun z : ℂ => faceSign i.val • z)
  rw [simplex_directional_ftc]
  have hu : IntegrableOn (fun x => (f i).value (upperSlice n i x))
      (IF01.coordinateSimplex n) volume :=
    ((f i).continuous_value.comp (upperSlice_continuous n i)).continuousOn.integrableOn_compact
      (IF01.coordinateSimplex_isCompact n)
  have hl : IntegrableOn (fun x => (f i).value (lowerSlice n i x))
      (IF01.coordinateSimplex n) volume :=
    ((f i).continuous_value.comp (lowerSlice_continuous n i)).continuousOn.integrableOn_compact
      (IF01.coordinateSimplex_isCompact n)
  rw [MeasureTheory.integral_sub hu hl, upperSlice_integral_eq_zero]

/-- Original ordered-face signs agree with the divergence-coefficient
assembly. In particular face0 has plus and face(i+1) has minus sign_i. -/
theorem boundaryIntegral_as_coefficients (n : ℕ)
    (form : IF01.Coordinates (n+1) →
      ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
    (hf : ContDiff ℝ ∞ form) :
    boundaryIntegral n form = ∑ i : Fin (n+1), faceSign i.val •
      ((∫ x in IF01.coordinateSimplex n,
        (originalFormCoefficient n form hf i).value (upperSlice n 0 x)) -
       (∫ x in IF01.coordinateSimplex n,
        (originalFormCoefficient n form hf i).value (lowerSlice n i x))) := by
  let f := originalFormCoefficient n form hf
  have hz (x : IF01.Coordinates n) : faceCoefficient n form 0 x =
      ∑ i : Fin (n+1), faceSign i.val • (f i).value (upperSlice n 0 x) :=
    faceCoefficient_zero n form x
  have hs (i : Fin (n+1)) (x : IF01.Coordinates n) :
      faceCoefficient n form i.succ x = (f i).value (lowerSlice n i x) :=
    faceCoefficient_succ n form i x
  unfold boundaryIntegral
  rw [Fin.sum_univ_succ]
  simp_rw [hz, hs]
  rw [integral_signed_sum _ (IF01.coordinateSimplex_isCompact n)
    (fun i : Fin (n+1) => faceSign i.val)
    (fun i x => (f i).value (upperSlice n 0 x))
    (fun i => (f i).continuous_value.comp (upperSlice_continuous n 0))]
  simp only [Fin.val_zero, faceSign_zero, one_smul, Fin.val_succ,
    faceSign_succ, neg_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rfl

/-- Stokes for every dimension on the literal coefficient simplex, for
the SAME original smooth alternating form and its actual extDeriv.
No named Stokes conclusion is assumed as an input. -/
theorem simplex_stokes (n : ℕ)
    (form : IF01.Coordinates (n+1) →
      ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
    (hf : ContDiff ℝ ∞ form) :
    (∫ y in IF01.coordinateSimplex (n+1),
      extDeriv form y (Pi.basisFun ℝ (Fin (n+1)))) = boundaryIntegral n form := by
  let f := originalFormCoefficient n form hf
  have hb (i : Fin (n+1)) : i.removeNth (Pi.basisFun ℝ (Fin (n+1))) =
      (fun j => Pi.single (i.succAbove j) 1) := by
    funext j
    simp [Fin.removeNth, Pi.basisFun_apply]
  have hD (y : IF01.Coordinates (n+1)) :
      extDeriv form y (Pi.basisFun ℝ (Fin (n+1))) =
        ∑ i : Fin (n+1), faceSign i.val • (f i).derivative y (Pi.single i 1) := by
    have he := extDeriv_apply (hf.differentiable (by simp) y)
      (Pi.basisFun ℝ (Fin (n+1)))
    simpa only [hb, Pi.basisFun_apply, faceSign, f, originalFormCoefficient, C1Scalar.ofSmooth] using he
  calc
    _ = ∫ y in IF01.coordinateSimplex (n+1),
        ∑ i : Fin (n+1), faceSign i.val • (f i).derivative y (Pi.single i 1) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hD
    _ = _ := (simplex_signed_derivative_sum n f).trans
      (boundaryIntegral_as_coefficients n form hf).symm

theorem relative_simplex_stokes (n : ℕ)
    (form : IF01.Coordinates (n+1) →
      ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
    (hf : ContDiff ℝ ∞ form) (hr : RelativeForm n form) :
    (∫ y in IF01.coordinateSimplex (n+1),
      extDeriv form y (Pi.basisFun ℝ (Fin (n+1)))) = 0 := by
  rw [simplex_stokes n form hf, relative_form_boundary_zero n form hr]

/-- Product integration on the SAME two actual compact coefficient sets. -/
theorem compact_product_integral (p q : ℕ)
    (K : Set (IF01.Coordinates p)) (L : Set (IF01.Coordinates q))
    (hK : IsCompact K) (hL : IsCompact L)
    (a : IF01.Coordinates p → ℂ) (b : IF01.Coordinates q → ℂ)
    (ha : Continuous a) (hb : Continuous b) :
    (∫ z in K ×ˢ L, a z.1 * b z.2
      ∂((volume : Measure (IF01.Coordinates p)).prod (volume : Measure (IF01.Coordinates q)))) =
      (∫ x in K, a x) * ∫ y in L, b y := by
  rw [IF01.compact_coordinate_set_fubini p q K L hK hL
    (fun z : IF01.Coordinates p × IF01.Coordinates q => a z.1 * b z.2)
    ((ha.comp continuous_fst).mul (hb.comp continuous_snd))]
  simp_rw [MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mul_const _ _

def topCoefficient (d : ℕ)
    (form : IF01.Coordinates d → ContinuousAlternatingMap ℝ (IF01.Coordinates d) ℂ (Fin d))
    (x : IF01.Coordinates d) : ℂ := form x (Pi.basisFun ℝ (Fin d))

theorem topCoefficient_continuous (d : ℕ)
    (form : IF01.Coordinates d → ContinuousAlternatingMap ℝ (IF01.Coordinates d) ℂ (Fin d))
    (hf : Continuous form) : Continuous (topCoefficient d form) :=
  (ContinuousAlternatingMap.apply ℝ (IF01.Coordinates d) ℂ
    (Pi.basisFun ℝ (Fin d))).continuous.comp hf

theorem exteriorTopCoefficient_continuous (n : ℕ)
    (form : IF01.Coordinates (n+1) →
      ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
    (hf : ContDiff ℝ ∞ form) :
    Continuous (fun y => extDeriv form y (Pi.basisFun ℝ (Fin (n+1)))) := by
  let f := originalFormCoefficient n form hf
  have hb (i : Fin (n+1)) : i.removeNth (Pi.basisFun ℝ (Fin (n+1))) =
      (fun j => Pi.single (i.succAbove j) 1) := by
    funext j; simp [Fin.removeNth, Pi.basisFun_apply]
  have he : (fun y => extDeriv form y (Pi.basisFun ℝ (Fin (n+1)))) =
      fun y => ∑ i : Fin (n+1), faceSign i.val • (f i).derivative y (Pi.single i 1) := by
    funext y
    simpa only [hb, Pi.basisFun_apply, faceSign, f, originalFormCoefficient, C1Scalar.ofSmooth]
      using extDeriv_apply (hf.differentiable (by simp) y) (Pi.basisFun ℝ (Fin (n+1)))
  rw [he]
  exact continuous_finset_sum Finset.univ (fun i _ =>
    ((f i).continuous_derivative.clm_apply continuous_const).const_smul (faceSign i.val))

/-- Actual pure-product left Stokes, with both original alternating forms
and the literal product measure retained. -/
theorem product_stokes_left (n q : ℕ)
    (a : IF01.Coordinates (n+1) →
      ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
    (b : IF01.Coordinates q → ContinuousAlternatingMap ℝ (IF01.Coordinates q) ℂ (Fin q))
    (ha : ContDiff ℝ ∞ a) (hb : Continuous b) :
    (∫ z in IF01.coordinateSimplex (n+1) ×ˢ IF01.coordinateSimplex q,
      extDeriv a z.1 (Pi.basisFun ℝ (Fin (n+1))) * topCoefficient q b z.2
      ∂((volume : Measure (IF01.Coordinates (n+1))).prod (volume : Measure (IF01.Coordinates q)))) =
      boundaryIntegral n a * ∫ y in IF01.coordinateSimplex q, topCoefficient q b y := by
  rw [compact_product_integral (n+1) q _ _ (IF01.coordinateSimplex_isCompact (n+1))
    (IF01.coordinateSimplex_isCompact q) _ _
    (exteriorTopCoefficient_continuous n a ha) (topCoefficient_continuous q b hb),
    simplex_stokes n a ha]

/-- Actual right product term with the Koszul integer sign displayed.
This is an analytic product identity, not a claim that an unconstructed
singular shuffle chain map already commutes with boundary. -/
theorem product_stokes_right (p n : ℕ)
    (a : IF01.Coordinates p → ContinuousAlternatingMap ℝ (IF01.Coordinates p) ℂ (Fin p))
    (b : IF01.Coordinates (n+1) →
      ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
    (ha : Continuous a) (hb : ContDiff ℝ ∞ b) :
    (∫ z in IF01.coordinateSimplex p ×ˢ IF01.coordinateSimplex (n+1),
      faceSign p • (topCoefficient p a z.1 * extDeriv b z.2 (Pi.basisFun ℝ (Fin (n+1))))
      ∂((volume : Measure (IF01.Coordinates p)).prod (volume : Measure (IF01.Coordinates (n+1))))) =
      faceSign p • ((∫ x in IF01.coordinateSimplex p, topCoefficient p a x) * boundaryIntegral n b) := by
  rw [integral_int_smul]
  rw [compact_product_integral p (n+1) _ _ (IF01.coordinateSimplex_isCompact p)
    (IF01.coordinateSimplex_isCompact (n+1)) _ _
    (topCoefficient_continuous p a ha) (exteriorTopCoefficient_continuous n b hb),
    simplex_stokes n b hb]

def productBasis (p q : ℕ) : Module.Basis (Fin p ⊕ Fin q) ℝ
    (IF01.Coordinates p × IF01.Coordinates q) :=
  (Pi.basisFun ℝ (Fin p)).prod (Pi.basisFun ℝ (Fin q))

/-- Genuine alternating product top form calibrated by the two original
top forms on the actual positive product basis. Block-vector compatibility
and signed shuffle readback are proved separately, not input fields. -/
def productTopForm (p q : ℕ)
    (a : (IF01.Coordinates p) [⋀^Fin p]→ₗ[ℝ] ℂ)
    (b : (IF01.Coordinates q) [⋀^Fin q]→ₗ[ℝ] ℂ) :
    (IF01.Coordinates p × IF01.Coordinates q) [⋀^Fin p ⊕ Fin q]→ₗ[ℝ] ℂ :=
  (IF02.scalarLinear (a (Pi.basisFun ℝ (Fin p)) * b (Pi.basisFun ℝ (Fin q)))).compAlternatingMap
    (productBasis p q).det

theorem productTopForm_basis (p q : ℕ)
    (a : (IF01.Coordinates p) [⋀^Fin p]→ₗ[ℝ] ℂ)
    (b : (IF01.Coordinates q) [⋀^Fin q]→ₗ[ℝ] ℂ) :
    productTopForm p q a b (productBasis p q) =
      a (Pi.basisFun ℝ (Fin p)) * b (Pi.basisFun ℝ (Fin q)) := by
  change (productBasis p q).det (productBasis p q) •
    (a (Pi.basisFun ℝ (Fin p)) * b (Pi.basisFun ℝ (Fin q))) = _
  rw [Module.Basis.det_self, one_smul]

/-- Each actual shuffle is in particular a permutation of the positive
product frame. This equation retains its sign, with no factorial factor. -/
theorem productTopForm_permuted_frame (p q : ℕ)
    (a : (IF01.Coordinates p) [⋀^Fin p]→ₗ[ℝ] ℂ)
    (b : (IF01.Coordinates q) [⋀^Fin q]→ₗ[ℝ] ℂ)
    (σ : Equiv.Perm (Fin p ⊕ Fin q)) :
    productTopForm p q a b (fun j => productBasis p q (σ j)) =
      (σ.sign : ℤ) • (a (Pi.basisFun ℝ (Fin p)) * b (Pi.basisFun ℝ (Fin q))) := by
  have h := (productTopForm p q a b).map_perm (productBasis p q) σ
  rw [productTopForm_basis] at h
  simpa only [Function.comp_def, Units.smul_def] using h

/-- Literal product-region integral of every shuffle-permuted frame of
the original forms. This is not a claim about a rational shuffle chain
map or about a simplex triangulation not yet constructed. -/
theorem product_shuffle_frame_integral (p q : ℕ)
    (a : IF01.Coordinates p → ContinuousAlternatingMap ℝ (IF01.Coordinates p) ℂ (Fin p))
    (b : IF01.Coordinates q → ContinuousAlternatingMap ℝ (IF01.Coordinates q) ℂ (Fin q))
    (ha : Continuous a) (hb : Continuous b) (σ : Equiv.Perm (Fin p ⊕ Fin q)) :
    (∫ z in IF01.coordinateSimplex p ×ˢ IF01.coordinateSimplex q,
      productTopForm p q (a z.1).toAlternatingMap (b z.2).toAlternatingMap
        (fun j => productBasis p q (σ j))
      ∂((volume : Measure (IF01.Coordinates p)).prod (volume : Measure (IF01.Coordinates q)))) =
      (σ.sign : ℤ) • ((∫ x in IF01.coordinateSimplex p, topCoefficient p a x) *
        ∫ y in IF01.coordinateSimplex q, topCoefficient q b y) := by
  simp_rw [productTopForm_permuted_frame]
  rw [integral_int_smul]
  apply congrArg (fun z : ℂ => (σ.sign : ℤ) • z)
  exact compact_product_integral p q _ _ (IF01.coordinateSimplex_isCompact p)
    (IF01.coordinateSimplex_isCompact q) _ _
    (topCoefficient_continuous p a ha) (topCoefficient_continuous q b hb)

/-- Evaluation on arbitrary block vectors proves this is the product of
the ORIGINAL top forms, not merely a convenient arbitrary volume form. -/
theorem productTopForm_block_vectors (p q : ℕ)
    (a : (IF01.Coordinates p) [⋀^Fin p]→ₗ[ℝ] ℂ)
    (b : (IF01.Coordinates q) [⋀^Fin q]→ₗ[ℝ] ℂ)
    (v : Fin p → IF01.Coordinates p) (w : Fin q → IF01.Coordinates q) :
    productTopForm p q a b (Sum.elim (fun i => (v i, 0)) (fun j => (0, w j))) = a v * b w := by
  let bp := Pi.basisFun ℝ (Fin p)
  let bq := Pi.basisFun ℝ (Fin q)
  let L := bp.constr ℝ v
  let R := bq.constr ℝ w
  have hl : L ∘ bp = v := by
    funext i; exact bp.constr_basis ℝ v i
  have hr : R ∘ bq = w := by
    funext i; exact bq.constr_basis ℝ w i
  have hdl : LinearMap.det L = bp.det v := by
    have h := Module.Basis.det_comp bp L bp
    rw [hl, Module.Basis.det_self, mul_one] at h
    exact h.symm
  have hdr : LinearMap.det R = bq.det w := by
    have h := Module.Basis.det_comp bq R bq
    rw [hr, Module.Basis.det_self, mul_one] at h
    exact h.symm
  have hblock : (LinearMap.prodMap L R) ∘ productBasis p q =
      Sum.elim (fun i => (v i, 0)) (fun j => (0, w j)) := by
    funext j
    cases j with
    | inl i => simp [productBasis, Module.Basis.prod_apply, L, bp, Function.comp_def]
    | inr i => simp [productBasis, Module.Basis.prod_apply, R, bq, Function.comp_def]
  change (productBasis p q).det (Sum.elim (fun i => (v i, 0)) (fun j => (0, w j))) •
    (a bp * b bq) = a v * b w
  rw [← hblock, Module.Basis.det_comp, Module.Basis.det_self, mul_one,
    LinearMap.det_prodMap, hdl, hdr]
  rw [IF02.complex_top_form_evaluation p bp a v,
    IF02.complex_top_form_evaluation q bq b w]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm]

/-- Actual closed ordering chamber of the unit coefficient cube. -/
def cubeChamber (d : ℕ) (σ : Equiv.Perm (Fin d)) : Set (IF01.Coordinates d) :=
  Icc 0 1 ∩ {x | Monotone (x ∘ σ)}

theorem cubeChamber_compact (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    IsCompact (cubeChamber d σ) := by
  have hm : IsClosed {x : IF01.Coordinates d | Monotone (x ∘ σ)} := by
    change IsClosed {x : IF01.Coordinates d | ∀ i j, i ≤ j → x (σ i) ≤ x (σ j)}
    simpa only [Set.setOf_forall] using isClosed_iInter (fun i : Fin d =>
      isClosed_iInter (fun j : Fin d => isClosed_iInter (fun _ : i ≤ j =>
        isClosed_le (continuous_apply (σ i)) (continuous_apply (σ j)))))
  exact isCompact_Icc.inter_right hm

/-- Different closed chambers meet only in a specific proper affine
coordinate hyperplane, generated from the actual two permutations. -/
theorem cubeChamber_overlap (d : ℕ) (σ τ : Equiv.Perm (Fin d)) (hne : σ ≠ τ) :
    ∃ (l : IF01.Coordinates d →ₗ[ℝ] ℝ) (b : ℝ), l ≠ 0 ∧
      cubeChamber d σ ∩ cubeChamber d τ ⊆ {x | l x = b} := by
  classical
  have hex : ∃ i, σ i ≠ τ i := by
    by_contra! h
    exact hne (Equiv.ext h)
  obtain ⟨i, hi⟩ := hex
  let l := IF01.coordinateLinear d (σ i) - IF01.coordinateLinear d (τ i)
  refine ⟨l, 0, ?_, ?_⟩
  · intro hz
    have he := LinearMap.congr_fun hz (Pi.single (σ i) 1)
    norm_num [l, IF01.coordinateLinear, Pi.single_apply, hi, hi.symm] at he
  · intro x hx
    have he := congrFun (Tuple.unique_monotone hx.1.2 hx.2.2) i
    change l x = 0
    change x (σ i) - x (τ i) = 0
    exact sub_eq_zero.mpr he

/-- Material finite subdivision constructor. Sorting supplies actual
coverage; uniqueness of sorted values supplies proper null overlaps.
There is no cover/additivity/shuffle-integration hypothesis in its input. -/
def actualCubeChamberSubdivision (d : ℕ) :
    IF01.FiniteAffineSubdivision d (Fintype.card (Equiv.Perm (Fin d))) (Icc 0 1) := by
  classical
  let e := Fintype.equivFin (Equiv.Perm (Fin d))
  refine { piece := fun j => cubeChamber d (e.symm j)
           compact := fun j => cubeChamber_compact d (e.symm j)
           cover := ?_
           overlap := ?_ }
  · ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
      exact hj.1
    · intro hx
      apply Set.mem_iUnion.mpr
      refine ⟨e (Tuple.sort x), ?_⟩
      change x ∈ cubeChamber d (e.symm (e (Tuple.sort x)))
      rw [e.symm_apply_apply]
      exact ⟨hx, Tuple.monotone_sort x⟩
  · intro i j hij
    exact cubeChamber_overlap d (e.symm i) (e.symm j)
      (fun h => hij (e.symm.injective h))

/-- Actual finite ordering-chamber integral decomposition, the geometric
foundation of the later shuffle-simplex product subdivision. -/
theorem cube_chamber_integral (d : ℕ) (f : IF01.Coordinates d → ℂ) (hf : Continuous f) :
    (∫ x in Icc (0 : IF01.Coordinates d) 1, f x) =
      ∑ j : Fin (Fintype.card (Equiv.Perm (Fin d))),
        ∫ x in (actualCubeChamberSubdivision d).piece j, f x :=
  IF01.finite_affine_subdivision_integral d _ _ isCompact_Icc
    (actualCubeChamberSubdivision d) f hf

/-- Actual cumulative-coordinate linear map from the standard simplex
to the increasing chamber of the unit cube. -/
def cumulativeLinear (d : ℕ) : IF01.Coordinates d →ₗ[ℝ] IF01.Coordinates d where
  toFun x i := ∑ j ∈ Finset.Iic i, x j
  map_add' x y := by ext i; exact Finset.sum_add_distrib
  map_smul' c x := by ext i; simp [Finset.mul_sum]

theorem cumulativeLinear_single (d : ℕ) (i j : Fin d) :
    cumulativeLinear d (Pi.single j 1) i = if j ≤ i then 1 else 0 := by
  change (∑ k ∈ Finset.Iic i, (Pi.single j 1 : IF01.Coordinates d) k) = _
  simp [Pi.single_apply, eq_comm]

theorem cumulativeLinear_det (d : ℕ) : LinearMap.det (cumulativeLinear d) = 1 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin d))]
  change Matrix.det (fun i j => cumulativeLinear d (Pi.single j 1) i) = 1
  simp_rw [cumulativeLinear_single]
  have htri : Matrix.IsLowerTriangular (fun i j : Fin d => if j ≤ i then (1 : ℝ) else 0) := by
    intro i j hij
    change i < j at hij
    simp [not_le_of_gt hij]
  rw [Matrix.det_of_lowerTriangular _ htri]
  simp

theorem cumulativeLinear_zero (n : ℕ) (x : IF01.Coordinates (n+1)) :
    cumulativeLinear (n+1) x 0 = x 0 := by
  change (∑ j ∈ Finset.Iic (0 : Fin (n+1)), x j) = x 0
  have hs : Finset.Iic (0 : Fin (n+1)) = {0} := by
    ext j; simp
  rw [hs]
  simp

theorem cumulativeLinear_last (n : ℕ) (x : IF01.Coordinates (n+1)) :
    cumulativeLinear (n+1) x (Fin.last n) = ∑ j, x j := by
  change (∑ j ∈ Finset.Iic (Fin.last n), x j) = ∑ j, x j
  have hs : Finset.Iic (Fin.last n) = Finset.univ := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
    exact Fin.le_last j
  rw [hs]

theorem cumulativeLinear_step (n : ℕ) (x : IF01.Coordinates (n+1)) (i : Fin n) :
    cumulativeLinear (n+1) x i.succ = cumulativeLinear (n+1) x i.castSucc + x i.succ := by
  have hs : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    omega
  have hn : i.succ ∉ Finset.Iic i.castSucc := by simp
  change (∑ j ∈ Finset.Iic i.succ, x j) = (∑ j ∈ Finset.Iic i.castSucc, x j) + x i.succ
  rw [hs, Finset.sum_insert hn, add_comm]

/-- Exact carrier readback, including the zero-dimensional case. -/
theorem cumulativeLinear_mem_chamber_iff (d : ℕ) (x : IF01.Coordinates d) :
    cumulativeLinear d x ∈ cubeChamber d (Equiv.refl (Fin d)) ↔
      x ∈ IF01.coordinateSimplex d := by
  constructor
  · intro hy
    cases d with
    | zero =>
      refine ⟨fun i => Fin.elim0 i, ?_⟩
      simp
    | succ n =>
      refine ⟨?_, ?_⟩
      · intro i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
        · have h := hy.1.1 0
          change 0 ≤ cumulativeLinear (n+1) x 0 at h
          rwa [cumulativeLinear_zero] at h
        · have hj : j.castSucc ≤ j.succ := by
            change j.val ≤ j.val + 1
            omega
          have h := hy.2 hj
          change cumulativeLinear (n+1) x j.castSucc ≤ cumulativeLinear (n+1) x j.succ at h
          linarith [cumulativeLinear_step n x j]
      · have h := hy.1.2 (Fin.last n)
        change cumulativeLinear (n+1) x (Fin.last n) ≤ 1 at h
        rwa [cumulativeLinear_last] at h
  · intro hx
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      exact Finset.sum_nonneg (fun j _ => hx.1 j)
    · intro i
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => hx.1 j)) hx.2
    · intro i j hij
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        exact Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hk) hij)
      · intro k _ _
        exact hx.1 k


/-- The actual cumulative map, with inverse certified by its computed determinant. -/
def cumulativeEquiv (d : ℕ) : IF01.Coordinates d ≃ₗ[ℝ] IF01.Coordinates d :=
  (cumulativeLinear d).equivOfDetNeZero (by rw [cumulativeLinear_det]; exact one_ne_zero)

def cumulativeDerivative (d : ℕ) : IF01.Coordinates d →L[ℝ] IF01.Coordinates d :=
  (cumulativeLinear d).toContinuousLinearMap

theorem cumulative_image_simplex (d : ℕ) :
    cumulativeLinear d '' IF01.coordinateSimplex d = cubeChamber d (Equiv.refl _) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (cumulativeLinear_mem_chamber_iff d x).2 hx
  · intro hy
    obtain ⟨x,hx⟩ := (cumulativeEquiv d).surjective y
    change cumulativeLinear d x = y at hx
    refine ⟨x, ?_, hx⟩
    apply (cumulativeLinear_mem_chamber_iff d x).1
    rwa [hx]

/-- Genuine positive-affine simplex-to-chamber integral comparison. -/
theorem cumulative_chamber_integral (d : ℕ) (f : IF01.Coordinates d → ℂ) :
    (∫ y in cubeChamber d (Equiv.refl _), f y) =
      ∫ x in IF01.coordinateSimplex d, f (cumulativeLinear d x) := by
  have hd : (cumulativeDerivative d).det = 1 := cumulativeLinear_det d
  have hc := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    volume (IF01.coordinateSimplex_isCompact d).measurableSet
    (fun x _ => (cumulativeDerivative d).hasFDerivAt.hasFDerivWithinAt (x := x))
    (cumulativeEquiv d).injective.injOn f
  change (∫ y in cumulativeLinear d '' IF01.coordinateSimplex d, f y) =
    ∫ x in IF01.coordinateSimplex d, |(cumulativeDerivative d).det| • f (cumulativeLinear d x) at hc
  simpa only [cumulative_image_simplex, hd, abs_one, one_smul] using hc

/-- Permuting cumulative coordinates gives the literal affine simplex
of each ordering chamber; the inverse permutation is essential. -/
def chamberSimplexMap (d : ℕ) (σ : Equiv.Perm (Fin d)) (x : IF01.Coordinates d) :
    IF01.Coordinates d := fun i => cumulativeLinear d x (σ.symm i)

theorem chamber_permute_mem_iff (d : ℕ) (σ : Equiv.Perm (Fin d)) (x : IF01.Coordinates d) :
    (fun i => x (σ.symm i)) ∈ cubeChamber d σ ↔ x ∈ cubeChamber d (Equiv.refl _) := by
  constructor
  · intro h
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · simpa using h.1.1 (σ i)
    · simpa using h.1.2 (σ i)
    · intro i j hij
      have hh := h.2 hij
      change x (σ.symm (σ i)) ≤ x (σ.symm (σ j)) at hh
      change x i ≤ x j
      simpa only [Equiv.symm_apply_apply] using hh
  · intro h
    refine ⟨⟨fun i => h.1.1 (σ.symm i), fun i => h.1.2 (σ.symm i)⟩, ?_⟩
    intro i j hij
    change x (σ.symm (σ i)) ≤ x (σ.symm (σ j))
    have hh := h.2 hij
    change x i ≤ x j at hh
    simpa only [Equiv.symm_apply_apply] using hh

theorem chamber_simplex_integral (d : ℕ) (σ : Equiv.Perm (Fin d))
    (f : IF01.Coordinates d → ℂ) :
    (∫ y in cubeChamber d σ, f y) =
      ∫ x in IF01.coordinateSimplex d, f (chamberSimplexMap d σ x) := by
  let P := MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) σ
  have hP : MeasurePreserving P volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) σ
  have hPe (x : IF01.Coordinates d) : P x = fun i => x (σ.symm i) := by
    simp [P, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  have hi := hP.integral_comp P.measurableEmbedding ((cubeChamber d σ).indicator f)
  rw [MeasureTheory.integral_indicator (cubeChamber_compact d σ).measurableSet] at hi
  have he : (fun x => (cubeChamber d σ).indicator f (P x)) =
      (cubeChamber d (Equiv.refl _)).indicator (fun x => f (fun i => x (σ.symm i))) := by
    funext x
    rw [hPe]
    by_cases hx : x ∈ cubeChamber d (Equiv.refl _)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((chamber_permute_mem_iff d σ x).2 hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (by
        intro h; exact hx ((chamber_permute_mem_iff d σ x).1 h))]
  rw [he, MeasureTheory.integral_indicator (cubeChamber_compact d (Equiv.refl _)).measurableSet] at hi
  rw [← hi, cumulative_chamber_integral]
  rfl

/-- Actual cube triangulation integral, with every summand pulled back
along its actual affine simplex map, not an abstract chain assignment. -/
theorem cube_affine_simplex_integral (d : ℕ) (f : IF01.Coordinates d → ℂ) (hf : Continuous f) :
    (∫ x in Icc (0 : IF01.Coordinates d) 1, f x) =
      ∑ j : Fin (Fintype.card (Equiv.Perm (Fin d))),
        ∫ x in IF01.coordinateSimplex d,
          f (chamberSimplexMap d ((Fintype.equivFin (Equiv.Perm (Fin d))).symm j) x) := by
  rw [cube_chamber_integral d f hf]
  apply Finset.sum_congr rfl
  intro j _
  exact chamber_simplex_integral d _ f

/-- Closed coordinate-order domain. Block orders specialize this to the
product of increasing simplices, without assuming a shuffle triangulation. -/
def orderDomain (d : ℕ) (R : Fin d → Fin d → Prop) : Set (IF01.Coordinates d) :=
  Icc 0 1 ∩ {x | ∀ i j, R i j → x i ≤ x j}

def IsOrderShuffle (d : ℕ) (R : Fin d → Fin d → Prop) (σ : Equiv.Perm (Fin d)) : Prop :=
  ∀ i j, R i j → σ.symm i ≤ σ.symm j

theorem orderDomain_compact (d : ℕ) (R : Fin d → Fin d → Prop) :
    IsCompact (orderDomain d R) := by
  have hc : IsClosed {x : IF01.Coordinates d | ∀ i j, R i j → x i ≤ x j} := by
    simpa only [Set.setOf_forall] using isClosed_iInter (fun i : Fin d =>
      isClosed_iInter (fun j : Fin d => isClosed_iInter (fun _ : R i j =>
        isClosed_le (continuous_apply i) (continuous_apply j))))
  exact isCompact_Icc.inter_right hc

theorem shuffle_chamber_subset (d : ℕ) (R : Fin d → Fin d → Prop)
    (σ : Equiv.Perm (Fin d)) (hσ : IsOrderShuffle d R σ) :
    cubeChamber d σ ⊆ orderDomain d R := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro i j hij
  have hh := hx.2 (hσ i j hij)
  change x (σ (σ.symm i)) ≤ x (σ (σ.symm j)) at hh
  simpa only [Equiv.apply_symm_apply] using hh

/-- A non-shuffle ordering chamber meets the block-order domain only
on a concrete proper coordinate hyperplane. -/
theorem nonshuffle_chamber_null (d : ℕ) (R : Fin d → Fin d → Prop)
    (σ : Equiv.Perm (Fin d)) (hσ : ¬ IsOrderShuffle d R σ) :
    volume (cubeChamber d σ ∩ orderDomain d R) = 0 := by
  classical
  obtain ⟨i,j,hij,hrev⟩ : ∃ i j, R i j ∧ ¬ σ.symm i ≤ σ.symm j := by
    simpa only [IsOrderShuffle, not_forall, not_imp, exists_prop] using hσ
  have hne : i ≠ j := by intro h; subst j; exact hrev le_rfl
  let l := IF01.coordinateLinear d i - IF01.coordinateLinear d j
  have hl : l ≠ 0 := by
    intro hz
    have he := LinearMap.congr_fun hz (Pi.single i 1)
    norm_num [l, IF01.coordinateLinear, Pi.single_apply, hne, hne.symm] at he
  have hs : cubeChamber d σ ∩ orderDomain d R ⊆ {x | l x = 0} := by
    intro x hx
    have hforward := hx.2.2 i j hij
    have hback := hx.1.2 (le_of_lt (lt_of_not_ge hrev))
    change x (σ (σ.symm j)) ≤ x (σ (σ.symm i)) at hback
    simp only [Equiv.apply_symm_apply] at hback
    change x i - x j = 0
    exact sub_eq_zero.mpr (le_antisymm hforward hback)
  apply le_antisymm
  · exact le_trans (measure_mono hs) (le_of_eq (IF01.volume_linear_level_zero d l hl 0))
  · exact bot_le

/-- Concrete finite subdivision of the order domain by actual chambers. -/
def actualOrderChamberSubdivision (d : ℕ) (R : Fin d → Fin d → Prop) :
    IF01.FiniteAffineSubdivision d (Fintype.card (Equiv.Perm (Fin d))) (orderDomain d R) := by
  classical
  let e := Fintype.equivFin (Equiv.Perm (Fin d))
  refine { piece := fun j => cubeChamber d (e.symm j) ∩ orderDomain d R
           compact := fun j => (cubeChamber_compact d (e.symm j)).inter_right (orderDomain_compact d R).isClosed
           cover := ?_
           overlap := ?_ }
  · ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
      exact hj.2
    · intro hx
      apply Set.mem_iUnion.mpr
      refine ⟨e (Tuple.sort x), ?_, hx⟩
      change x ∈ cubeChamber d (e.symm (e (Tuple.sort x)))
      rw [e.symm_apply_apply]
      exact ⟨hx.1, Tuple.monotone_sort x⟩
  · intro i j hij
    obtain ⟨l,b,hl,hs⟩ := cubeChamber_overlap d (e.symm i) (e.symm j)
      (fun h => hij (e.symm.injective h))
    exact ⟨l,b,hl,fun x hx => hs ⟨hx.1.1,hx.2.1⟩⟩

attribute [local instance] Classical.propDecidable

/-- Genuine shuffle simplex integral decomposition for any coordinate
partial-order domain. The non-shuffle terms vanish by proved nullity. -/
theorem order_domain_shuffle_integral (d : ℕ) (R : Fin d → Fin d → Prop)
    (f : IF01.Coordinates d → ℂ) (hf : Continuous f) :
    (∫ x in orderDomain d R, f x) =
      ∑ j : Fin (Fintype.card (Equiv.Perm (Fin d))),
        if IsOrderShuffle d R ((Fintype.equivFin (Equiv.Perm (Fin d))).symm j) then
          ∫ x in IF01.coordinateSimplex d,
            f (chamberSimplexMap d ((Fintype.equivFin (Equiv.Perm (Fin d))).symm j) x)
        else 0 := by
  classical
  rw [IF01.finite_affine_subdivision_integral d _ _ (orderDomain_compact d R)
    (actualOrderChamberSubdivision d R) f hf]
  apply Finset.sum_congr rfl
  intro j _
  let σ := (Fintype.equivFin (Equiv.Perm (Fin d))).symm j
  change (∫ x in cubeChamber d σ ∩ orderDomain d R, f x) =
    if IsOrderShuffle d R σ then ∫ x in IF01.coordinateSimplex d, f (chamberSimplexMap d σ x) else 0
  by_cases hσ : IsOrderShuffle d R σ
  · rw [if_pos hσ, Set.inter_eq_left.mpr (shuffle_chamber_subset d R σ hσ)]
    exact chamber_simplex_integral d σ f
  · rw [if_neg hσ]
    exact MeasureTheory.setIntegral_measure_zero f (nonshuffle_chamber_null d R σ hσ)

/-- The two original ordered coordinate blocks, not an arbitrary order
chosen to make the integral formula hold. -/
def blockOrder (p q : ℕ) (i j : Fin (p+q)) : Prop :=
  (∃ a b : Fin p, a ≤ b ∧ i = a.castAdd q ∧ j = b.castAdd q) ∨
  (∃ a b : Fin q, a ≤ b ∧ i = a.natAdd p ∧ j = b.natAdd p)

def splitCoordinates (p q : ℕ) : IF01.Coordinates (p+q) ≃ᵐ
    (IF01.Coordinates p × IF01.Coordinates q) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin p ⊕ Fin q => ℝ) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => ℝ))

theorem splitCoordinates_apply (p q : ℕ) (x : IF01.Coordinates (p+q)) :
    splitCoordinates p q x = (fun i => x (i.castAdd q), fun j => x (j.natAdd p)) := by
  simp [splitCoordinates, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft', MeasurableEquiv.sumPiEquivProdPi]

theorem splitCoordinates_volume (p q : ℕ) :
    MeasurePreserving (splitCoordinates p q) volume (volume.prod volume) := by
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin p ⊕ Fin q => ℝ)
    finSumFinEquiv.symm).trans
      (measurePreserving_sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => (volume : Measure ℝ)))

theorem blockOrder_domain_iff (p q : ℕ) (x : IF01.Coordinates (p+q)) :
    x ∈ orderDomain (p+q) (blockOrder p q) ↔
      splitCoordinates p q x ∈ cubeChamber p (Equiv.refl _) ×ˢ cubeChamber q (Equiv.refl _) := by
  rw [splitCoordinates_apply]
  constructor
  · intro hx
    constructor
    · refine ⟨⟨fun i => hx.1.1 (i.castAdd q), fun i => hx.1.2 (i.castAdd q)⟩, ?_⟩
      intro i j hij
      exact hx.2 _ _ (Or.inl ⟨i,j,hij,rfl,rfl⟩)
    · refine ⟨⟨fun i => hx.1.1 (i.natAdd p), fun i => hx.1.2 (i.natAdd p)⟩, ?_⟩
      intro i j hij
      exact hx.2 _ _ (Or.inr ⟨i,j,hij,rfl,rfl⟩)
  · intro hx
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      obtain ⟨a,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).surjective i
      cases a with
      | inl a => simpa only [finSumFinEquiv_apply_left, Pi.zero_apply, Pi.one_apply] using hx.1.1.1 a
      | inr a => simpa only [finSumFinEquiv_apply_right, Pi.zero_apply, Pi.one_apply] using hx.2.1.1 a
    · intro i
      obtain ⟨a,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).surjective i
      cases a with
      | inl a => simpa only [finSumFinEquiv_apply_left, Pi.zero_apply, Pi.one_apply] using hx.1.1.2 a
      | inr a => simpa only [finSumFinEquiv_apply_right, Pi.zero_apply, Pi.one_apply] using hx.2.1.2 a
    · intro i j hij
      rcases hij with ⟨a,b,hab,rfl,rfl⟩ | ⟨a,b,hab,rfl,rfl⟩
      · exact hx.1.2 hab
      · exact hx.2.2 hab

/-- Same-volume comparison, using the actual finite-coordinate split. -/
theorem blockOrder_product_integral (p q : ℕ)
    (f : IF01.Coordinates p × IF01.Coordinates q → ℂ) :
    (∫ x in orderDomain (p+q) (blockOrder p q), f (splitCoordinates p q x)) =
      ∫ y in cubeChamber p (Equiv.refl _) ×ˢ cubeChamber q (Equiv.refl _), f y ∂(volume.prod volume) := by
  let K := cubeChamber p (Equiv.refl _) ×ˢ cubeChamber q (Equiv.refl _)
  have hK : MeasurableSet K := (cubeChamber_compact p (Equiv.refl _)).measurableSet.prod
    (cubeChamber_compact q (Equiv.refl _)).measurableSet
  have hi := (splitCoordinates_volume p q).integral_comp
    (splitCoordinates p q).measurableEmbedding (K.indicator f)
  rw [MeasureTheory.integral_indicator hK] at hi
  have he : (fun x => K.indicator f (splitCoordinates p q x)) =
      (orderDomain (p+q) (blockOrder p q)).indicator (fun x => f (splitCoordinates p q x)) := by
    funext x
    by_cases hx : x ∈ orderDomain (p+q) (blockOrder p q)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((blockOrder_domain_iff p q x).1 hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (by
        intro h; exact hx ((blockOrder_domain_iff p q x).2 h))]
  rw [he, MeasureTheory.integral_indicator (orderDomain_compact (p+q) (blockOrder p q)).measurableSet] at hi
  exact hi

def inverseCumulative (d : ℕ) : IF01.Coordinates d →L[ℝ] IF01.Coordinates d :=
  (cumulativeEquiv d).symm.toLinearMap.toContinuousLinearMap

theorem inverseCumulative_cumulative (d : ℕ) (x : IF01.Coordinates d) :
    inverseCumulative d (cumulativeLinear d x) = x := by
  change (cumulativeEquiv d).symm (cumulativeEquiv d x) = x
  exact (cumulativeEquiv d).symm_apply_apply x

theorem inverseCumulative_chamber_integral (d : ℕ) (f : IF01.Coordinates d → ℂ) :
    (∫ x in cubeChamber d (Equiv.refl _), f (inverseCumulative d x)) =
      ∫ x in IF01.coordinateSimplex d, f x := by
  rw [cumulative_chamber_integral]
  simp only [inverseCumulative_cumulative]

theorem splitCoordinates_continuous (p q : ℕ) : Continuous (splitCoordinates p q) := by
  have he : (splitCoordinates p q : IF01.Coordinates (p+q) → _) =
      fun x => (fun i => x (i.castAdd q), fun j => x (j.natAdd p)) := by
    funext x; exact splitCoordinates_apply p q x
  rw [he]
  exact (continuous_pi (fun i => continuous_apply (i.castAdd q))).prodMk
    (continuous_pi (fun j => continuous_apply (j.natAdd p)))

/-- Literal shuffle simplex in the original product of standard simplices,
obtained by inverse cumulative coordinates on each original block. -/
def productShuffleMap (p q : ℕ) (σ : Equiv.Perm (Fin (p+q)))
    (x : IF01.Coordinates (p+q)) : IF01.Coordinates p × IF01.Coordinates q :=
  (inverseCumulative p (splitCoordinates p q (chamberSimplexMap (p+q) σ x)).1,
   inverseCumulative q (splitCoordinates p q (chamberSimplexMap (p+q) σ x)).2)

theorem inverseCumulative_mem_simplex (d : ℕ) (x : IF01.Coordinates d)
    (hx : x ∈ cubeChamber d (Equiv.refl _)) :
    inverseCumulative d x ∈ IF01.coordinateSimplex d := by
  apply (cumulativeLinear_mem_chamber_iff d _).1
  have he : cumulativeLinear d (inverseCumulative d x) = x :=
    (cumulativeEquiv d).apply_symm_apply x
  rwa [he]

theorem productShuffleMap_mem (p q : ℕ) (σ : Equiv.Perm (Fin (p+q)))
    (hσ : IsOrderShuffle (p+q) (blockOrder p q) σ)
    (x : IF01.Coordinates (p+q)) (hx : x ∈ IF01.coordinateSimplex (p+q)) :
    productShuffleMap p q σ x ∈ IF01.coordinateSimplex p ×ˢ IF01.coordinateSimplex q := by
  have hc : chamberSimplexMap (p+q) σ x ∈ cubeChamber (p+q) σ :=
    (chamber_permute_mem_iff (p+q) σ _).2 ((cumulativeLinear_mem_chamber_iff (p+q) x).2 hx)
  have hb := (blockOrder_domain_iff p q _).1 (shuffle_chamber_subset (p+q) (blockOrder p q) σ hσ hc)
  exact ⟨inverseCumulative_mem_simplex p _ hb.1, inverseCumulative_mem_simplex q _ hb.2⟩

/-- Actual product-simplex integration via geometric shuffle simplices.
The summands use the original coefficients at the actual product points.
The separately tracked alternating orientation sign is not discarded. -/
theorem product_simplex_shuffle_integral (p q : ℕ)
    (a : IF01.Coordinates p → ℂ) (b : IF01.Coordinates q → ℂ)
    (ha : Continuous a) (hb : Continuous b) :
    (∫ x in IF01.coordinateSimplex p, a x) * (∫ y in IF01.coordinateSimplex q, b y) =
      ∑ j : Fin (Fintype.card (Equiv.Perm (Fin (p+q)))),
        if IsOrderShuffle (p+q) (blockOrder p q) ((Fintype.equivFin (Equiv.Perm (Fin (p+q)))).symm j) then
          ∫ x in IF01.coordinateSimplex (p+q),
            a (productShuffleMap p q ((Fintype.equivFin (Equiv.Perm (Fin (p+q)))).symm j) x).1 *
            b (productShuffleMap p q ((Fintype.equivFin (Equiv.Perm (Fin (p+q)))).symm j) x).2
        else 0 := by
  let f : IF01.Coordinates p × IF01.Coordinates q → ℂ :=
    fun y => a (inverseCumulative p y.1) * b (inverseCumulative q y.2)
  have hf : Continuous f :=
    (ha.comp ((inverseCumulative p).continuous.comp continuous_fst)).mul
      (hb.comp ((inverseCumulative q).continuous.comp continuous_snd))
  have hi := order_domain_shuffle_integral (p+q) (blockOrder p q)
    (fun x => f (splitCoordinates p q x)) (hf.comp (splitCoordinates_continuous p q))
  rw [blockOrder_product_integral] at hi
  have hp := compact_product_integral p q
    (cubeChamber p (Equiv.refl _)) (cubeChamber q (Equiv.refl _))
    (cubeChamber_compact p (Equiv.refl _)) (cubeChamber_compact q (Equiv.refl _))
    (fun x => a (inverseCumulative p x)) (fun y => b (inverseCumulative q y))
    (ha.comp (inverseCumulative p).continuous) (hb.comp (inverseCumulative q).continuous)
  rw [inverseCumulative_chamber_integral, inverseCumulative_chamber_integral] at hp
  rw [← hp]
  exact hi

def permutationLinear (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    IF01.Coordinates d →ₗ[ℝ] IF01.Coordinates d where
  toFun x i := x (σ.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem permutationLinear_basis (d : ℕ) (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    permutationLinear d σ ((Pi.basisFun ℝ (Fin d)) i) = (Pi.basisFun ℝ (Fin d)) (σ i) := by
  ext j
  simp only [Pi.basisFun_apply]
  change (Pi.single i 1 : IF01.Coordinates d) (σ.symm j) = (Pi.single (σ i) 1 : IF01.Coordinates d) j
  by_cases h : j = σ i
  · subst j
    simp
  · have hh : σ.symm j ≠ i := by intro he; exact h (by rw [← he, σ.apply_symm_apply])
    simp [Pi.single_apply, h, Ne.symm h, hh, Ne.symm hh]

theorem permutationLinear_det (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    LinearMap.det (permutationLinear d σ) = (σ.sign : ℤ) := by
  let b := Pi.basisFun ℝ (Fin d)
  have he : (fun i => permutationLinear d σ (b i)) = b ∘ σ := by
    funext i; exact permutationLinear_basis d σ i
  have hd := Module.Basis.det_comp b (permutationLinear d σ) b
  simp only [Function.comp_def] at hd
  rw [he, AlternatingMap.map_perm, Module.Basis.det_self] at hd
  simpa only [mul_one, Units.smul_def, zsmul_eq_mul, mul_one] using hd.symm

def splitLinearEquiv (p q : ℕ) : IF01.Coordinates (p+q) ≃ₗ[ℝ]
    (IF01.Coordinates p × IF01.Coordinates q) where
  toEquiv := (splitCoordinates p q).toEquiv
  map_add' x y := by
    change splitCoordinates p q (x+y) = splitCoordinates p q x + splitCoordinates p q y
    simp only [splitCoordinates_apply]
    rfl
  map_smul' c x := by
    change splitCoordinates p q (c • x) = c • splitCoordinates p q x
    simp only [splitCoordinates_apply]
    rfl

theorem inverseCumulative_det (d : ℕ) : LinearMap.det (inverseCumulative d).toLinearMap = 1 := by
  have he : (inverseCumulative d).toLinearMap.comp (cumulativeLinear d) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact inverseCumulative_cumulative d x
  have hd := congrArg LinearMap.det he
  rw [LinearMap.det_comp, cumulativeLinear_det, LinearMap.det_id, mul_one] at hd
  exact hd

def productShuffleLinear (p q : ℕ) (σ : Equiv.Perm (Fin (p+q))) :
    IF01.Coordinates (p+q) →ₗ[ℝ] (IF01.Coordinates p × IF01.Coordinates q) :=
  ((inverseCumulative p).toLinearMap.prodMap (inverseCumulative q).toLinearMap).comp
    ((splitLinearEquiv p q).toLinearMap.comp
      ((permutationLinear (p+q) σ).comp (cumulativeLinear (p+q))))

theorem productShuffleLinear_apply (p q : ℕ) (σ : Equiv.Perm (Fin (p+q)))
    (x : IF01.Coordinates (p+q)) : productShuffleLinear p q σ x = productShuffleMap p q σ x := by
  rfl

def productShuffleDerivative (p q : ℕ) (σ : Equiv.Perm (Fin (p+q))) :
    IF01.Coordinates (p+q) →L[ℝ] (IF01.Coordinates p × IF01.Coordinates q) :=
  (productShuffleLinear p q σ).toContinuousLinearMap

theorem productShuffleMap_hasFDerivAt (p q : ℕ) (σ : Equiv.Perm (Fin (p+q)))
    (x : IF01.Coordinates (p+q)) :
    HasFDerivAt (productShuffleMap p q σ) (productShuffleDerivative p q σ) x := by
  exact (productShuffleDerivative p q σ).hasFDerivAt

/-- The actual tangent map, expressed in the original product basis,
not a freely chosen orientation character. -/
theorem productShuffle_tangent_det (p q : ℕ) (σ : Equiv.Perm (Fin (p+q))) :
    LinearMap.det ((productShuffleLinear p q σ).comp (splitLinearEquiv p q).symm.toLinearMap) =
      (σ.sign : ℤ) := by
  have he : (productShuffleLinear p q σ).comp (splitLinearEquiv p q).symm.toLinearMap =
      ((inverseCumulative p).toLinearMap.prodMap (inverseCumulative q).toLinearMap).comp
        ((splitLinearEquiv p q).toLinearMap.comp
          (((permutationLinear (p+q) σ).comp (cumulativeLinear (p+q))).comp
            (splitLinearEquiv p q).symm.toLinearMap)) := by
    rfl
  rw [he, LinearMap.det_comp, LinearMap.det_prodMap,
    inverseCumulative_det, inverseCumulative_det, one_mul, one_mul,
    LinearMap.det_conj, LinearMap.det_comp, permutationLinear_det, cumulativeLinear_det, mul_one]

/-- The source frame is the original numbered coordinate frame, indexed
by its left and right blocks. -/
theorem splitLinearEquiv_source_basis (p q : ℕ) (k : Fin p ⊕ Fin q) :
    (splitLinearEquiv p q).symm (productBasis p q k) =
      (Pi.basisFun ℝ (Fin (p+q))) (finSumFinEquiv k) := by
  apply (splitLinearEquiv p q).injective
  rw [LinearEquiv.apply_symm_apply]
  change productBasis p q k = splitCoordinates p q ((Pi.basisFun ℝ (Fin (p+q))) (finSumFinEquiv k))
  rw [splitCoordinates_apply]
  cases k with
  | inl k =>
    ext j <;> simp [productBasis, Module.Basis.prod_apply, Pi.basisFun_apply,
      Pi.single_apply, finSumFinEquiv_apply_left, Fin.ext_iff] <;> omega
  | inr k =>
    ext j <;> simp [productBasis, Module.Basis.prod_apply, Pi.basisFun_apply,
      Pi.single_apply, finSumFinEquiv_apply_right, Fin.ext_iff] <;> omega

/-- Exact original alternating product-form pullback along the actual
shuffle simplex. This is the same map whose scalar integral was proved. -/
theorem productTopForm_shuffle_pullback (p q : ℕ)
    (a : (IF01.Coordinates p) [⋀^Fin p]→ₗ[ℝ] ℂ)
    (b : (IF01.Coordinates q) [⋀^Fin q]→ₗ[ℝ] ℂ)
    (σ : Equiv.Perm (Fin (p+q))) :
    productTopForm p q a b
      (fun k => productShuffleDerivative p q σ ((Pi.basisFun ℝ (Fin (p+q))) (finSumFinEquiv k))) =
      (σ.sign : ℤ) • (a (Pi.basisFun ℝ (Fin p)) * b (Pi.basisFun ℝ (Fin q))) := by
  have he : (fun k => productShuffleDerivative p q σ ((Pi.basisFun ℝ (Fin (p+q))) (finSumFinEquiv k))) =
      fun k => ((productShuffleLinear p q σ).comp (splitLinearEquiv p q).symm.toLinearMap)
        (productBasis p q k) := by
    funext k
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [splitLinearEquiv_source_basis]
    rfl
  rw [he]
  change (productBasis p q).det (fun k =>
    ((productShuffleLinear p q σ).comp (splitLinearEquiv p q).symm.toLinearMap) (productBasis p q k)) •
    (a (Pi.basisFun ℝ (Fin p)) * b (Pi.basisFun ℝ (Fin q))) = _
  change (productBasis p q).det
    (((productShuffleLinear p q σ).comp (splitLinearEquiv p q).symm.toLinearMap) ∘ (productBasis p q)) •
    (a (Pi.basisFun ℝ (Fin p)) * b (Pi.basisFun ℝ (Fin q))) = _
  rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one, productShuffle_tangent_det]
  simp only [Complex.real_smul, zsmul_eq_mul, Complex.ofReal_intCast]

theorem permutation_sign_smul_twice (d : ℕ) (σ : Equiv.Perm (Fin d)) (z : ℂ) :
    (σ.sign : ℤ) • ((σ.sign : ℤ) • z) = z := by
  have hs : σ.sign * σ.sign = 1 := by
    calc
      σ.sign * σ.sign = Equiv.Perm.sign σ.symm * σ.sign := by rw [Equiv.Perm.sign_symm]
      _ = Equiv.Perm.sign ((σ.symm : Equiv.Perm (Fin d)) * σ) := (Equiv.Perm.sign_mul σ.symm σ).symm
      _ = 1 := by simp
  have hh : σ.sign • (σ.sign • z) = z := by rw [smul_smul, hs, one_smul]
  simpa only [Units.smul_def] using hh

/-- Oriented pullback integral on an actual shuffle simplex. The chain
coefficient is its derived permutation sign, not a new normalization. -/
def signedProductShuffleIntegral (p q : ℕ)
    (a : IF01.Coordinates p → ContinuousAlternatingMap ℝ (IF01.Coordinates p) ℂ (Fin p))
    (b : IF01.Coordinates q → ContinuousAlternatingMap ℝ (IF01.Coordinates q) ℂ (Fin q))
    (σ : Equiv.Perm (Fin (p+q))) : ℂ :=
  ∫ x in IF01.coordinateSimplex (p+q), (σ.sign : ℤ) •
    productTopForm p q (a (productShuffleMap p q σ x).1).toAlternatingMap
      (b (productShuffleMap p q σ x).2).toAlternatingMap
      (fun k => productShuffleDerivative p q σ ((Pi.basisFun ℝ (Fin (p+q))) (finSumFinEquiv k)))

theorem signedProductShuffleIntegral_coefficient (p q : ℕ)
    (a : IF01.Coordinates p → ContinuousAlternatingMap ℝ (IF01.Coordinates p) ℂ (Fin p))
    (b : IF01.Coordinates q → ContinuousAlternatingMap ℝ (IF01.Coordinates q) ℂ (Fin q))
    (σ : Equiv.Perm (Fin (p+q))) :
    signedProductShuffleIntegral p q a b σ =
      ∫ x in IF01.coordinateSimplex (p+q),
        topCoefficient p a (productShuffleMap p q σ x).1 *
        topCoefficient q b (productShuffleMap p q σ x).2 := by
  unfold signedProductShuffleIntegral
  apply integral_congr_ae
  filter_upwards [] with x
  rw [productTopForm_shuffle_pullback, permutation_sign_smul_twice]
  rfl

/-- Full original-form geometric shuffle product integration. Both the
actual tangent determinant and the actual product volume are proved. -/
theorem product_forms_shuffle_integral (p q : ℕ)
    (a : IF01.Coordinates p → ContinuousAlternatingMap ℝ (IF01.Coordinates p) ℂ (Fin p))
    (b : IF01.Coordinates q → ContinuousAlternatingMap ℝ (IF01.Coordinates q) ℂ (Fin q))
    (ha : Continuous a) (hb : Continuous b) :
    (∫ x in IF01.coordinateSimplex p, topCoefficient p a x) *
      (∫ y in IF01.coordinateSimplex q, topCoefficient q b y) =
      ∑ j : Fin (Fintype.card (Equiv.Perm (Fin (p+q)))),
        if IsOrderShuffle (p+q) (blockOrder p q) ((Fintype.equivFin (Equiv.Perm (Fin (p+q)))).symm j) then
          signedProductShuffleIntegral p q a b ((Fintype.equivFin (Equiv.Perm (Fin (p+q)))).symm j)
        else 0 := by
  simp only [signedProductShuffleIntegral_coefficient]
  exact product_simplex_shuffle_integral p q (topCoefficient p a) (topCoefficient q b)
    (topCoefficient_continuous p a ha) (topCoefficient_continuous q b hb)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.relative_face_integral_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.one_simplex_stokes

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.native_alternating_D_coefficient
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.affineFace_sum

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.coordinateFace_mem

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.coordinateFace_hasFDerivAt

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.faceCoefficient_integrable
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.relative_form_boundary_zero

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.simplex_slice_integral

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.simplex_directional_ftc

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.vertexSwap_mem_iff

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.vertexSwap_integral

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.upperReparam_integral

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.upperSlice_integral_eq_zero_chart

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.slantedFrame_det
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.slantedExtension_frame

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.faceCoefficient_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.faceCoefficient_succ

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.integral_signed_sum

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.simplex_stokes
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.relative_simplex_stokes

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.product_stokes_left
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.product_stokes_right

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.product_shuffle_frame_integral

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.productTopForm_block_vectors

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.cube_chamber_integral

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.cumulativeLinear_det
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.cumulativeLinear_mem_chamber_iff

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.cumulative_chamber_integral

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.cube_affine_simplex_integral

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.order_domain_shuffle_integral

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.blockOrder_product_integral

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.product_simplex_shuffle_integral

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.productShuffle_tangent_det

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.productTopForm_shuffle_pullback

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.IF03.product_forms_shuffle_integral

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open IF03
attribute [local instance] Classical.propDecidable

/-- Fixed IF03 material contract. Every map is the literal constructed map;
no Stokes, triangulation, orientation, or vanishing law is supplied as input. -/
structure IF03Data where
  faceMaps (n : ℕ) (i : Fin (n+2))
      {x : IF01.Coordinates n} (hx : x ∈ IF01.coordinateSimplex n) :
      coordinateFace n i x ∈ IF01.coordinateSimplex (n+1)
  faceDifferential (n : ℕ) (i : Fin (n+2))
      (x : IF01.Coordinates n) :
      HasFDerivAt (coordinateFace n i) (coordinateFaceDerivative n i) x
  simplexStokes (n : ℕ)
      (form : IF01.Coordinates (n+1) →
        ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
      (hf : ContDiff ℝ ∞ form) :
      (∫ y in IF01.coordinateSimplex (n+1),
        extDeriv form y (Pi.basisFun ℝ (Fin (n+1)))) = boundaryIntegral n form
  shuffleProduct (p q : ℕ)
      (a : IF01.Coordinates p → ContinuousAlternatingMap ℝ (IF01.Coordinates p) ℂ (Fin p))
      (b : IF01.Coordinates q → ContinuousAlternatingMap ℝ (IF01.Coordinates q) ℂ (Fin q))
      (ha : Continuous a) (hb : Continuous b) :
      (∫ x in IF01.coordinateSimplex p, topCoefficient p a x) *
        (∫ y in IF01.coordinateSimplex q, topCoefficient q b y) =
        ∑ j : Fin (Fintype.card (Equiv.Perm (Fin (p+q)))),
          if IsOrderShuffle (p+q) (blockOrder p q) ((Fintype.equivFin (Equiv.Perm (Fin (p+q)))).symm j) then
            signedProductShuffleIntegral p q a b ((Fintype.equivFin (Equiv.Perm (Fin (p+q)))).symm j)
          else 0
  shuffleMapMem (p q : ℕ) (σ : Equiv.Perm (Fin (p+q)))
      (hσ : IsOrderShuffle (p+q) (blockOrder p q) σ)
      (x : IF01.Coordinates (p+q)) (hx : x ∈ IF01.coordinateSimplex (p+q)) :
      productShuffleMap p q σ x ∈ IF01.coordinateSimplex p ×ˢ IF01.coordinateSimplex q
  shufflePullback (p q : ℕ)
      (a : (IF01.Coordinates p) [⋀^Fin p]→ₗ[ℝ] ℂ)
      (b : (IF01.Coordinates q) [⋀^Fin q]→ₗ[ℝ] ℂ)
      (σ : Equiv.Perm (Fin (p+q))) :
      productTopForm p q a b
        (fun k => productShuffleDerivative p q σ ((Pi.basisFun ℝ (Fin (p+q))) (finSumFinEquiv k))) =
        (σ.sign : ℤ) • (a (Pi.basisFun ℝ (Fin p)) * b (Pi.basisFun ℝ (Fin q)))
  productLeft (n q : ℕ)
      (a : IF01.Coordinates (n+1) →
        ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
      (b : IF01.Coordinates q → ContinuousAlternatingMap ℝ (IF01.Coordinates q) ℂ (Fin q))
      (ha : ContDiff ℝ ∞ a) (hb : Continuous b) :
      (∫ z in IF01.coordinateSimplex (n+1) ×ˢ IF01.coordinateSimplex q,
        extDeriv a z.1 (Pi.basisFun ℝ (Fin (n+1))) * topCoefficient q b z.2
        ∂((volume : Measure (IF01.Coordinates (n+1))).prod (volume : Measure (IF01.Coordinates q)))) =
        boundaryIntegral n a * ∫ y in IF01.coordinateSimplex q, topCoefficient q b y
  productRight (p n : ℕ)
      (a : IF01.Coordinates p → ContinuousAlternatingMap ℝ (IF01.Coordinates p) ℂ (Fin p))
      (b : IF01.Coordinates (n+1) →
        ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
      (ha : Continuous a) (hb : ContDiff ℝ ∞ b) :
      (∫ z in IF01.coordinateSimplex p ×ˢ IF01.coordinateSimplex (n+1),
        faceSign p • (topCoefficient p a z.1 * extDeriv b z.2 (Pi.basisFun ℝ (Fin (n+1))))
        ∂((volume : Measure (IF01.Coordinates p)).prod (volume : Measure (IF01.Coordinates (n+1))))) =
        faceSign p • ((∫ x in IF01.coordinateSimplex p, topCoefficient p a x) * boundaryIntegral n b)
  relativeBoundary (n : ℕ)
      (form : IF01.Coordinates (n+1) →
        ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
      (hrel : RelativeForm n form) : boundaryIntegral n form = 0
  relativeStokes (n : ℕ)
      (form : IF01.Coordinates (n+1) →
        ContinuousAlternatingMap ℝ (IF01.Coordinates (n+1)) ℂ (Fin n))
      (hf : ContDiff ℝ ∞ form) (hr : RelativeForm n form) :
      (∫ y in IF01.coordinateSimplex (n+1),
        extDeriv form y (Pi.basisFun ℝ (Fin (n+1)))) = 0
  sameD (d k : ℕ)
    (form : IF01.Coordinates d → ContinuousAlternatingMap ℝ (IF01.Coordinates d) ℂ (Fin k))
    (x : IF01.Coordinates d) (hf : DifferentiableAt ℝ form x) (v : Fin (k+1) → IF01.Coordinates d) :
    extDeriv form x v = ∑ i : Fin (k+1), faceSign i.val •
      (fderiv ℝ (fun y => form y (i.removeNth v)) x) (v i)

/-- Constructed from IF01/IF02 and the actual proofs above, with no desired
conclusions added to the original inputs. -/
def actualIF03Data : IF03Data where
  faceMaps := coordinateFace_mem
  faceDifferential := coordinateFace_hasFDerivAt
  simplexStokes := simplex_stokes
  shuffleProduct := product_forms_shuffle_integral
  shuffleMapMem := productShuffleMap_mem
  shufflePullback := productTopForm_shuffle_pullback
  productLeft := product_stokes_left
  productRight := product_stokes_right
  relativeBoundary := relative_form_boundary_zero
  relativeStokes := relative_simplex_stokes
  sameD := fun _ _ form x hf v => alternating_D_coefficient form x hf v

/-- Actual four-dimensional original-form consumer of the returned Data. -/
theorem actualIF03Data_four_simplex_consumer
    (form : IF01.Coordinates 4 → ContinuousAlternatingMap ℝ (IF01.Coordinates 4) ℂ (Fin 3))
    (hf : ContDiff ℝ ∞ form) (hrel : RelativeForm 3 form) :
    ((∫ y in IF01.coordinateSimplex 4, extDeriv form y (Pi.basisFun ℝ (Fin 4))) = boundaryIntegral 3 form) ∧
    ((∫ y in IF01.coordinateSimplex 4, extDeriv form y (Pi.basisFun ℝ (Fin 4))) = 0) :=
  ⟨actualIF03Data.simplexStokes 3 form hf, actualIF03Data.relativeStokes 3 form hf hrel⟩

/-- Actual 2-by-2 oriented shuffle consumer, retaining the same original forms. -/
theorem actualIF03Data_two_by_two_consumer
    (a b : IF01.Coordinates 2 → ContinuousAlternatingMap ℝ (IF01.Coordinates 2) ℂ (Fin 2))
    (ha : Continuous a) (hb : Continuous b) :
    (∫ x in IF01.coordinateSimplex 2, topCoefficient 2 a x) *
      (∫ y in IF01.coordinateSimplex 2, topCoefficient 2 b y) =
      ∑ j : Fin (Fintype.card (Equiv.Perm (Fin 4))),
        if IsOrderShuffle 4 (blockOrder 2 2) ((Fintype.equivFin (Equiv.Perm (Fin 4))).symm j) then
          signedProductShuffleIntegral 2 2 a b ((Fintype.equivFin (Equiv.Perm (Fin 4))).symm j)
        else 0 :=
  actualIF03Data.shuffleProduct 2 2 a b ha hb

end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.actualIF03Data
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.actualIF03Data_four_simplex_consumer
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.actualIF03Data_two_by_two_consumer
