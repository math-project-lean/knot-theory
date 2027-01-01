import KnotHolonomy.ContractRevision20261117.SourceForward0306.Common.CommonSchema0
import KnotHolonomy.ContractRevision20261020.PositiveWeightTwoFormFrames
import KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
import KnotHolonomy.ContractRevision20261020.NativeTwoSlotAlgebra
import KnotHolonomy.ContractRevision20261114.NormalizedTarget058
import KnotHolonomy.ContractRevision20261114.ActualPositiveInverseSqrtMetricFrame074
import Mathlib.Tactic

/-
GG37 SOURCE PREFIX, UNBUILT. Actual chart-indexed alternating tensors and the
SAME supplied geometric star, not the ambient ordered-array SD surrogate.
The existing finite sixteen/six identity is REUSED. New work binds the
normalization to the genuine star-fixed fibre and its actual deck transport.
No operator-norm is identified with a coefficient Hilbert norm. Actual
orthonormal frame construction/piece calibration remains GG08/35/36 input;
this prefix does not discharge the whole GG37 contract or any completion.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG37
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.FullContracts20261013

universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (H : NativeHodgeTwoData A V)

/-- Genuine fixed space of the SAME geometric star at this native chart point. -/
def selfDualAt (i : A.Chart) (x : A.Model) :
    Submodule ℝ (NativeAlternating A.dimension 2 (V i)) where
  carrier := {T | H.star i x T = T}
  zero_mem' := by simp
  add_mem' := by
    intro T U hT hU
    change H.star i x T = T at hT
    change H.star i x U = U at hU
    change H.star i x (T + U) = T + U
    rw [map_add, hT, hU]
  smul_mem' := by
    intro c T hT
    change H.star i x T = T at hT
    change H.star i x (c • T) = c • T
    rw [map_smul, hT]

/-- Algebraic pointwise normalization on the genuine scalar/SD fibre.
The two coefficient energies below, not the inherited product/operator norm,
are the metrics being compared. -/
def normalization (i : A.Chart) (x : A.Model) :
    (V i × selfDualAt A V H i x) ≃ₗ[ℝ] (V i × selfDualAt A V H i x) where
  toFun p := (-p.1, Real.sqrt 2 • p.2)
  invFun p := (-p.1, (Real.sqrt 2)⁻¹ • p.2)
  left_inv p := by
    have hs : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext <;> simp [smul_smul, hs]
  right_inv p := by
    have hs : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext <;> simp [smul_smul, hs]
  map_add' p q := by ext <;> simp [smul_add, add_comm]
  map_smul' c p := by ext <;> simp [smul_smul, mul_comm]

@[simp] theorem normalization_apply (i : A.Chart) (x : A.Model)
    (p : V i × selfDualAt A V H i x) :
    normalization A V H i x p = (-p.1, Real.sqrt 2 • p.2) := rfl

@[simp] theorem normalization_inverse (i : A.Chart) (x : A.Model)
    (p : V i × selfDualAt A V H i x) :
    (normalization A V H i x).symm p = (-p.1, (Real.sqrt 2)⁻¹ • p.2) := rfl

/-- Literal sixteen evaluations on the actual tangent frame, not an operator norm. -/
def orderedEnergy (i : A.Chart) (e : Fin 4 → A.Model)
    (f : V i) (T : NativeAlternating A.dimension 2 (V i)) : ℝ :=
  ‖f‖^2 + ∑ a : Fin 4, ∑ b : Fin 4, ‖T ![e a, e b]‖^2

/-- Independent six coefficients of that SAME alternating tensor. -/
def exteriorEnergy (i : A.Chart) (e : Fin 4 → A.Model)
    (f : V i) (T : NativeAlternating A.dimension 2 (V i)) : ℝ :=
  ‖f‖^2 + ∑ k : Fin 6, ‖actualTwoFormFrameCoefficient T e k‖^2

theorem orderedEnergy_eq_twice (i : A.Chart) (e : Fin 4 → A.Model)
    (f : V i) (T : NativeAlternating A.dimension 2 (V i)) :
    orderedEnergy A V i e f T =
      ‖f‖^2 + 2 * (∑ k : Fin 6, ‖actualTwoFormFrameCoefficient T e k‖^2) := by
  unfold orderedEnergy
  rw [actualTwoForm_ordered_norm_sq]

/-- Direct finite-slot proof of energy calibration, for the SAME genuine form.
No desired norm-preservation equation is a hypothesis. -/
theorem normalized_energy (i : A.Chart) (e : Fin 4 → A.Model)
    (f : V i) (T : NativeAlternating A.dimension 2 (V i)) :
    exteriorEnergy A V i e (-f) (Real.sqrt 2 • T) =
      orderedEnergy A V i e f T := by
  have hs (z : V i) : ‖Real.sqrt 2 • z‖^2 = 2 * ‖z‖^2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [orderedEnergy_eq_twice]
  unfold exteriorEnergy
  rw [norm_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change ‖actualTwoFormFrameCoefficient (Real.sqrt 2 • T) e k‖^2 = _
  fin_cases k <;> simp [actualTwoFormFrameCoefficient, hs]

theorem genuine_normalized_energy (i : A.Chart) (x : A.Model)
    (e : Fin 4 → A.Model) (p : V i × selfDualAt A V H i x) :
    exteriorEnergy A V i e (normalization A V H i x p).1
      (normalization A V H i x p).2.val =
        orderedEnergy A V i e p.1 p.2.val :=
  normalized_energy A V i e p.1 p.2.val

/-- Actual GG35 naturality transports genuine SD values, including fixed-axis
chart points; no arbitrary axis-value section is constructed. -/
theorem deck_preserves_selfDual
    (B : NativeAdjointData A V) (R : NativeAlternatingTensorData A V B 2)
    (L : NativeHodgeTwoLaws A V B R H)
    (i : A.Chart) (g : ZMod (A.order i)) (x : A.Model)
    (hx : x ∈ A.domain i) (T : selfDualAt A V H i x) :
    R.toNativeLinearTransport.deck i g x T.val ∈
      selfDualAt A V H i (A.deck i g x) := by
  change H.star i (A.deck i g x) (R.toNativeLinearTransport.deck i g x T.val) = _
  rw [L.deck i g x hx T.val, T.property]

/-- Actual overlap transport preserves the genuine SD equation on its domain. -/
theorem overlap_preserves_selfDual
    (B : NativeAdjointData A V) (R : NativeAlternatingTensorData A V B 2)
    (L : NativeHodgeTwoLaws A V B R H)
    (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (T : selfDualAt A V H (A.sourceChart a) x) :
    R.toNativeLinearTransport.overlap a x T.val ∈
      selfDualAt A V H (A.targetChart a) (A.arrow a x) := by
  change H.star (A.targetChart a) (A.arrow a x)
    (R.toNativeLinearTransport.overlap a x T.val) = _
  rw [L.overlap a x hx T.val, T.property]

/-- Scalar sign and sqrt(2) commute with the literal tensor/fibre maps.
This binds U to actual chart transports without assuming an isometry of U. -/
theorem overlap_normalization_slots
    (B : NativeAdjointData A V) (R : NativeAlternatingTensorData A V B 2)
    (a : A.Arrow) (x : A.Model) (f : V (A.sourceChart a))
    (T : NativeAlternating A.dimension 2 (V (A.sourceChart a))) :
    (B.transition a x (-f), R.toNativeLinearTransport.overlap a x (Real.sqrt 2 • T)) =
      (-B.transition a x f, Real.sqrt 2 • R.toNativeLinearTransport.overlap a x T) := by
  simp only [map_neg, map_smul]

/-- The actual metric covariance preserves the same orthonormal frame equations.
This theorem transports a constructed frame; it does not postulate its existence. -/
theorem overlap_orthonormal_frame
    (g : NativeMetricData A) (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) (e : Fin 4 → A.Model)
    (he : ∀ i j, g.tensor (A.sourceChart a) x (e i) (e j) =
      if i = j then 1 else 0) :
    ∀ i j, g.tensor (A.targetChart a) (A.arrow a x)
      (A.derivative a x (e i)) (A.derivative a x (e j)) =
        if i = j then 1 else 0 := by
  intro i j
  rw [g.arrow_covariant a x hx, he]

/-- Metric-Lie transition data yield squared-norm preservation, not an
unproved conversion of a continuous linear equivalence into an isometry. -/
theorem transition_norm_sq
    (B : NativeAdjointData A V) (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) (z : V (A.sourceChart a)) :
    ‖B.transition a x z‖^2 = ‖z‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using B.transition_inner a x hx z z

/-- All sixteen slots of the genuine form transform with the SAME derivative
and coefficient transition. Thus coefficient energy is chart independent when
using the transported frame, before any completion or measure integration. -/
theorem orderedEnergy_overlap
    (B : NativeAdjointData A V) (R : NativeAlternatingTensorData A V B 2)
    (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (e : Fin 4 → A.Model) (f : V (A.sourceChart a))
    (T : NativeAlternating A.dimension 2 (V (A.sourceChart a))) :
    orderedEnergy A V (A.targetChart a) (fun k => A.derivative a x (e k))
      (B.transition a x f) (R.toNativeLinearTransport.overlap a x T) =
        orderedEnergy A V (A.sourceChart a) e f T := by
  unfold orderedEnergy
  rw [transition_norm_sq A V B a x hx f]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [R.overlap_apply a x hx]
  have hv : (fun k : Fin 2 => (A.derivative a x).symm
      (![A.derivative a x (e i), A.derivative a x (e j)] k)) = ![e i, e j] := by
    funext k
    fin_cases k <;> simp
  rw [hv, transition_norm_sq A V B a x hx]

/-- Actual frame evaluation in every ordered slot and all three orthonormal
colour coordinates. The frame is an invertible map, not an arbitrary tuple. -/
def frameCoefficients (i : A.Chart) (e : A.Model ≃L[ℝ] A.Model)
    (colour : V i ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    NativeAlternating A.dimension 2 (V i) →ₗ[ℝ]
      EuclideanSpace ℝ ((Fin 2 → Fin A.dimension) × Fin 3) where
  toFun T := WithLp.toLp 2 (fun a => colour
    (T (fun j => e (EuclideanSpace.basisFun (Fin A.dimension) ℝ (a.1 j)))) a.2)
  map_add' T U := by
    apply PiLp.ext
    intro a
    simp
  map_smul' c T := by
    apply PiLp.ext
    intro a
    simp

/-- Faithfulness is proved by the retained actual native tensor basis theorem,
then the inverse of the SAME frame. It is not a new norm/calibration premise. -/
theorem frameCoefficients_injective (i : A.Chart) (e : A.Model ≃L[ℝ] A.Model)
    (colour : V i ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (frameCoefficients A V i e colour) := by
  intro T U h
  let Te := T.toContinuousMultilinearMap.compContinuousLinearMap
    (fun _ : Fin 2 => e.toContinuousLinearMap)
  let Ue := U.toContinuousMultilinearMap.compContinuousLinearMap
    (fun _ : Fin 2 => e.toContinuousLinearMap)
  have hb : Te = Ue := by
    apply KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients.actualModelTensor_ext_basis
    intro index
    apply colour.injective
    apply PiLp.ext
    intro c
    exact congrArg (fun z => z (index,c)) h
  ext v
  have hv := congrArg (fun F => F (fun j => e.symm (v j))) hb
  simpa [Te, Ue] using hv

/-- Positive definiteness of the actual finite coefficient norm. No zero-energy
quotient removes a nonzero genuine form. This is the missing injectivity input
for transporting a Hilbert norm to the actual star-fixed fibre. -/
theorem frameCoefficients_norm_eq_zero_iff
    (i : A.Chart) (e : A.Model ≃L[ℝ] A.Model)
    (colour : V i ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (T : NativeAlternating A.dimension 2 (V i)) :
    ‖frameCoefficients A V i e colour T‖ = 0 ↔ T = 0 := by
  rw [norm_eq_zero]
  constructor
  · intro h
    apply frameCoefficients_injective A V i e colour
    simpa using h
  · intro h
    simp [h]

/-- Independent coefficient norm formula, still on the actual tensor carrier. -/
theorem frameCoefficients_norm_sq
    (i : A.Chart) (e : A.Model ≃L[ℝ] A.Model)
    (colour : V i ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (T : NativeAlternating A.dimension 2 (V i)) :
    ‖frameCoefficients A V i e colour T‖^2 =
      ∑ index : Fin 2 → Fin A.dimension,
        ‖T (fun j => e (EuclideanSpace.basisFun (Fin A.dimension) ℝ (index j)))‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [frameCoefficients, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro index _
  rw [← EuclideanSpace.real_norm_sq_eq, colour.norm_map]

/-- Separate metric type on the ACTUAL geometric SD fibre. Its coefficients
remain the original tensor, not a quotient or a free sixteen-array carrier. -/
def GenuineSDMetric (i : A.Chart) (x : A.Model) (e : A.Model ≃L[ℝ] A.Model)
    (colour : V i ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) : Type v :=
  ↥(selfDualAt A V H i x)

section InducedMetric
variable (i : A.Chart) (x : A.Model) (e : A.Model ≃L[ℝ] A.Model)
  (colour : V i ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))

instance genuineMetricAddCommGroup : AddCommGroup (GenuineSDMetric A V H i x e colour) :=
  inferInstanceAs (AddCommGroup (selfDualAt A V H i x))
instance genuineMetricModule : Module ℝ (GenuineSDMetric A V H i x e colour) :=
  inferInstanceAs (Module ℝ (selfDualAt A V H i x))

def genuineMetricCoefficients : GenuineSDMetric A V H i x e colour →ₗ[ℝ]
    EuclideanSpace ℝ ((Fin 2 → Fin A.dimension) × Fin 3) :=
  (frameCoefficients A V i e colour).comp (selfDualAt A V H i x).subtype

theorem genuineMetricCoefficients_injective :
    Function.Injective (genuineMetricCoefficients A V H i x e colour) := by
  intro T U h
  apply Subtype.ext
  exact frameCoefficients_injective A V i e colour h

instance genuineMetricNormedAddCommGroup :
    NormedAddCommGroup (GenuineSDMetric A V H i x e colour) :=
  NormedAddCommGroup.induced _ _ (genuineMetricCoefficients A V H i x e colour)
    (genuineMetricCoefficients_injective A V H i x e colour)
instance genuineMetricNormedSpace : NormedSpace ℝ (GenuineSDMetric A V H i x e colour) :=
  NormedSpace.induced ℝ _ _ (genuineMetricCoefficients A V H i x e colour)
instance genuineMetricInnerProductSpace :
    InnerProductSpace ℝ (GenuineSDMetric A V H i x e colour) :=
  InnerProductSpace.induced (genuineMetricCoefficients A V H i x e colour)

theorem genuineMetric_norm_sq (T : GenuineSDMetric A V H i x e colour) :
    ‖T‖^2 = ∑ index : Fin 2 → Fin A.dimension,
      ‖T.val (fun j => e (EuclideanSpace.basisFun (Fin A.dimension) ℝ (index j)))‖^2 :=
  frameCoefficients_norm_sq A V i e colour T.val

open KnotHolonomy.ContractRevision20261114.NormalizedTarget058 in
/-- Pointwise metric isometry on the ACTUAL star-fixed carrier, by applying
retained058 to its newly constructed faithful coefficient metric. -/
def pointwiseMetricNormalization :
    OrderedTarget (V i) (GenuineSDMetric A V H i x e colour) ≃ₗᵢ[ℝ]
      ExteriorTarget (V i) (GenuineSDMetric A V H i x e colour) :=
  KnotHolonomy.ContractRevision20261114.NormalizedTarget058.normalization
    (V i) (GenuineSDMetric A V H i x e colour)

open KnotHolonomy.ContractRevision20261114.NormalizedTarget058 in
theorem pointwiseMetricNormalization_apply
    (p : OrderedTarget (V i) (GenuineSDMetric A V H i x e colour)) :
    pointwiseMetricNormalization A V H i x e colour p =
      (-(WithLp.ofLp p).1, Real.sqrt 2 • (WithLp.ofLp p).2) := rfl

open KnotHolonomy.ContractRevision20261114.NormalizedTarget058 in
theorem pointwiseMetricNormalization_inverse
    (p : ExteriorTarget (V i) (GenuineSDMetric A V H i x e colour)) :
    (pointwiseMetricNormalization A V H i x e colour).symm p =
      WithLp.toLp 2 (-p.1, (Real.sqrt 2)⁻¹ • p.2) := rfl

open KnotHolonomy.ContractRevision20261114.NormalizedTarget058 in
theorem pointwiseMetricNormalization_energy
    (p : OrderedTarget (V i) (GenuineSDMetric A V H i x e colour)) :
    ‖(pointwiseMetricNormalization A V H i x e colour p).1‖^2 +
      ‖(pointwiseMetricNormalization A V H i x e colour p).2‖^2 / 2 =
        ‖(WithLp.ofLp p).1‖^2 + ‖(WithLp.ofLp p).2‖^2 :=
  normalization_energy (V i) (GenuineSDMetric A V H i x e colour) p
end InducedMetric

/-- Pointwise native metric frame from the SAME full chart metric, including
axis points. This is the actual retained inverse-positive-square-root formula,
not a caller-supplied orthonormal frame. Smooth parameter dependence and the
original-piece metric identity remain the GG08 producer's separate obligation. -/
def nativeMetricFrame (g : NativeMetricData A) (i : A.Chart) (x : A.Model) :
    Fin A.dimension → A.Model :=
  KnotHolonomy.ContractRevision20261114.ActualPositiveInverseSqrtMetricFrame074.inverseSqrtMetricFrame
    (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis (g.tensor i x)

open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram in
/-- Exact actual tensor Gram normalization and positive frame determinant.
Only the declared NativeMetricData positivity/symmetry is used, so this covers
all native chart points without differentiating a coarse branched projection. -/
theorem nativeMetricFrame_positive_Gram
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
    0 < (b.toMatrix (nativeMetricFrame A g i x)).det ∧
      (b.toMatrix (nativeMetricFrame A g i x)).transpose * metricGram b (g.tensor i x) *
        (b.toMatrix (nativeMetricFrame A g i x)) = 1 := by
  exact KnotHolonomy.ContractRevision20261114.ActualPositiveInverseSqrtMetricFrame074.inverseSqrtMetricFrame_positive_Gram
    (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis (g.tensor i x)
    (g.symmetric i x hx) (g.positive i x hx)

open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram in
/-- Expand the matrix Gram conclusion into actual all-slot metric evaluations.
This supplies the orthonormality equation for the constructed native frame. -/
theorem nativeMetricFrame_orthonormal
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (a b : Fin A.dimension) :
    g.tensor i x (nativeMetricFrame A g i x a) (nativeMetricFrame A g i x b) =
      if a = b then 1 else 0 := by
  classical
  let basis := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
  let G := metricGram basis (g.tensor i x)
  let P := (CFC.sqrt G)⁻¹
  have hGram : P.transpose * G * P = 1 := by
    have h := (nativeMetricFrame_positive_Gram A g i x hx).2
    simpa only [nativeMetricFrame,
      KnotHolonomy.ContractRevision20261114.ActualPositiveInverseSqrtMetricFrame074.inverseSqrtMetricFrame_toMatrix]
      using h
  have hleft : g.tensor i x (nativeMetricFrame A g i x a)
      (nativeMetricFrame A g i x b) =
        ∑ j, ∑ k, P j a * P k b * g.tensor i x (basis j) (basis k) := by
    change g.tensor i x (∑ j, P j a • basis j) (∑ k, P k b • basis k) = _
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hright : (P.transpose * G * P) a b =
      ∑ j, ∑ k, P j a * P k b * g.tensor i x (basis j) (basis k) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    change P j a * g.tensor i x (basis j) (basis k) * P k b = _
    ring
  rw [hleft, ← hright, hGram]
  simp only [Matrix.one_apply]

/-- Actual inverse-positive-Gram frame as a continuous linear equivalence.
Invertibility comes from the already proved positive determinant. -/
def nativeMetricFrameCLE (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) : A.Model ≃L[ℝ] A.Model :=
  let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
  (Matrix.toLinearEquiv b (b.toMatrix (nativeMetricFrame A g i x))
    (isUnit_iff_ne_zero.mpr (ne_of_gt (nativeMetricFrame_positive_Gram A g i x hx).1))).toContinuousLinearEquiv

/-- The CLE sends each literal coordinate basis vector to the produced frame,
not to an unrelated basis chosen after the metric construction. -/
theorem nativeMetricFrameCLE_apply_basis
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (k : Fin A.dimension) :
    nativeMetricFrameCLE A g i x hx (EuclideanSpace.basisFun (Fin A.dimension) ℝ k) =
      nativeMetricFrame A g i x k := by
  classical
  let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
  have hm : b.toMatrix (nativeMetricFrame A g i x) =
      LinearMap.toMatrix b b (b.constr ℝ (nativeMetricFrame A g i x)) := by
    ext a c
    simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  have hA : IsUnit (b.toMatrix (nativeMetricFrame A g i x)).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt (nativeMetricFrame_positive_Gram A g i x hx).1)
  change (Matrix.toLinearEquiv b (b.toMatrix (nativeMetricFrame A g i x)) hA)
    (b k) = _
  rw [Matrix.toLinearEquiv_apply, hm, Matrix.toLin_toMatrix]
  simp

/-- Genuine fibre normalization now uses the constructed metric frame, rather
than accepting a tangent-frame equivalence as an independent caller input. -/
def nativePointwiseMetricNormalization
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (colour : V i ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  pointwiseMetricNormalization A V H i x (nativeMetricFrameCLE A g i x hx) colour

/-- Literal actual metric-frame norm integrand for the analytic consumer. -/
theorem nativeGenuineMetric_norm_sq
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (colour : V i ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (T : GenuineSDMetric A V H i x (nativeMetricFrameCLE A g i x hx) colour) :
    ‖T‖^2 = ∑ index : Fin 2 → Fin A.dimension,
      ‖T.val (fun j => nativeMetricFrame A g i x (index j))‖^2 := by
  rw [genuineMetric_norm_sq]
  simp only [nativeMetricFrameCLE_apply_basis]

/-- Orthonormal colour coordinates are CONSTRUCTED on the original actual
chart fibre from its metric and proved rank three. They are constant in the
chart variable; no new rank-three replacement fibre is introduced. Their
orientation is irrelevant to the coefficient norm and is not asserted here. -/
def nativeColour (B : NativeAdjointData A V) (i : A.Chart) :
    V i ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := by
  letI : FiniteDimensional ℝ (V i) := B.finiteDimensional i
  exact ((stdOrthonormalBasis ℝ (V i)).reindex (finCongr (B.dimension i))).repr

theorem nativeColour_norm (B : NativeAdjointData A V) (i : A.Chart) (z : V i) :
    ‖nativeColour A V B i z‖ = ‖z‖ :=
  (nativeColour A V B i).norm_map z

theorem nativeColour_smooth (B : NativeAdjointData A V) (i : A.Chart) :
    ContDiff ℝ ∞ (fun _ : A.Model => (nativeColour A V B i).toContinuousLinearEquiv.toContinuousLinearMap) :=
  contDiff_const

/-- Both metric frame and colour map are now constructed from SAME g/B.
The original physical/global suppliers g,B,H still have to be constructed by
GG08/28/35; this theorem does not add them to the SOURCE Input. -/
def actualPointwiseMetricNormalization (g : NativeMetricData A)
    (B : NativeAdjointData A V) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :=
  nativePointwiseMetricNormalization A V H g i x hx (nativeColour A V B i)

/-- Literal actual integrand with no independently supplied frame or colour. -/
theorem actualGenuineMetric_norm_sq (g : NativeMetricData A)
    (B : NativeAdjointData A V) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (T : GenuineSDMetric A V H i x (nativeMetricFrameCLE A g i x hx)
      (nativeColour A V B i)) :
    ‖T‖^2 = ∑ index : Fin 2 → Fin A.dimension,
      ‖T.val (fun j => nativeMetricFrame A g i x (index j))‖^2 :=
  nativeGenuineMetric_norm_sq A V H g i x hx (nativeColour A V B i) T

/-- Canonical normalization is strictly determined by the actual metric tensor.
This is the readback adapter used AFTER GG08 proves a literal original-piece
metric equation; no desired original-piece equality is assumed globally. -/
theorem nativeMetricFrame_tensor_congr (g₁ g₂ : NativeMetricData A)
    (i : A.Chart) (x : A.Model) (h : g₁.tensor i x = g₂.tensor i x) :
    nativeMetricFrame A g₁ i x = nativeMetricFrame A g₂ i x := by
  simp only [nativeMetricFrame, h]

open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram in
/-- The constructed-frame contraction is the SAME inverse metric Gram.
This eliminates preferred-frame choices from actual norm readbacks. -/
theorem nativeMetricFrame_inverseGram
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
    (metricGram b (g.tensor i x))⁻¹ =
      b.toMatrix (nativeMetricFrame A g i x) *
        (b.toMatrix (nativeMetricFrame A g i x)).transpose := by
  classical
  let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
  let P := b.toMatrix (nativeMetricFrame A g i x)
  let G := metricGram b (g.tensor i x)
  have hGram : P.transpose * G * P = 1 :=
    (nativeMetricFrame_positive_Gram A g i x hx).2
  have hu : IsUnit P.transpose.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (ne_of_gt (nativeMetricFrame_positive_Gram A g i x hx).1)
  have hi : P.transpose⁻¹ * P.transpose = 1 := Matrix.nonsing_inv_mul _ hu
  apply Matrix.inv_eq_right_inv
  change G * (P * P.transpose) = 1
  calc
    _ = (P.transpose⁻¹ * P.transpose) * (G * (P * P.transpose)) := by rw [hi, Matrix.one_mul]
    _ = P.transpose⁻¹ * (P.transpose * G * P) * P.transpose := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hGram, Matrix.mul_one, hi]

open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram in
/-- Native one-slot inner contraction in fixed actual coordinates. The result
uses only the inverse Gram and original fibre inner product. -/
theorem nativeMetricFrame_inner_sum
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (L R : A.Model →ₗ[ℝ] V i) :
    let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
    (∑ s : Fin A.dimension, inner ℝ (L (nativeMetricFrame A g i x s))
      (R (nativeMetricFrame A g i x s))) =
        ∑ j : Fin A.dimension, ∑ k : Fin A.dimension,
          (metricGram b (g.tensor i x))⁻¹ j k * inner ℝ (L (b j)) (R (b k)) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
  let P := b.toMatrix (nativeMetricFrame A g i x)
  have hv (s : Fin A.dimension) : nativeMetricFrame A g i x s =
      ∑ j : Fin A.dimension, P j s • b j := by
    simpa only [P, Module.Basis.toMatrix_apply] using (b.sum_repr (nativeMetricFrame A g i x s)).symm
  have hP (j k : Fin A.dimension) : (∑ s, P j s * P k s) =
      (metricGram b (g.tensor i x))⁻¹ j k := by
    rw [nativeMetricFrame_inverseGram A g i x hx]
    rfl
  calc
    _ = ∑ s : Fin A.dimension, ∑ j : Fin A.dimension, ∑ k : Fin A.dimension,
        (P j s * P k s) * inner ℝ (L (b j)) (R (b k)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hv s]
      simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ j : Fin A.dimension, ∑ k : Fin A.dimension,
        (∑ s : Fin A.dimension, P j s * P k s) * inner ℝ (L (b j)) (R (b k)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp only [hP, b]

open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
  KnotHolonomy.ContractRevision20261020.NativeTwoSlotAlgebra in
/-- Actual two-slot metric coefficient energy expressed solely in the SAME
inverse Gram and fixed-coordinate tensor values. This is the intrinsic
original-piece comparison interface: preferred-frame regularity is not used. -/
theorem nativeTwoTensor_norm_sq_in_basis
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (T : NativeAlternating A.dimension 2 (V i)) :
    let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
    (∑ s : Fin A.dimension, ∑ t : Fin A.dimension,
      ‖T ![nativeMetricFrame A g i x s, nativeMetricFrame A g i x t]‖^2) =
      ∑ j : Fin A.dimension, ∑ l : Fin A.dimension,
        ∑ a : Fin A.dimension, ∑ k : Fin A.dimension,
          (metricGram b (g.tensor i x))⁻¹ j l *
            ((metricGram b (g.tensor i x))⁻¹ a k *
              inner ℝ (T ![b a,b j]) (T ![b k,b l])) := by
  let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
  let TT := twoSlotLinear A.Model (V i) T.toContinuousMultilinearMap.toMultilinearMap
  let Ginv := (metricGram b (g.tensor i x))⁻¹
  have hT (v w : A.Model) : TT v w = T ![v,w] :=
    twoSlotLinear_apply _ _ _ v w
  calc
    _ = ∑ s : Fin A.dimension, ∑ j : Fin A.dimension, ∑ l : Fin A.dimension,
        Ginv j l * inner ℝ (TT (nativeMetricFrame A g i x s) (b j))
          (TT (nativeMetricFrame A g i x s) (b l)) := by
      apply Finset.sum_congr rfl
      intro s _
      have h := nativeMetricFrame_inner_sum A V g i x hx
        (TT (nativeMetricFrame A g i x s)) (TT (nativeMetricFrame A g i x s))
      simpa only [hT, real_inner_self_eq_norm_sq, Ginv, b] using h
    _ = ∑ j : Fin A.dimension, ∑ l : Fin A.dimension, Ginv j l *
        (∑ s : Fin A.dimension, inner ℝ (TT (nativeMetricFrame A g i x s) (b j))
          (TT (nativeMetricFrame A g i x s) (b l))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      have h := nativeMetricFrame_inner_sum A V g i x hx (TT.flip (b j)) (TT.flip (b l))
      change (∑ s : Fin A.dimension, inner ℝ (TT (nativeMetricFrame A g i x s) (b j))
        (TT (nativeMetricFrame A g i x s) (b l))) =
        ∑ a : Fin A.dimension, ∑ k : Fin A.dimension,
          Ginv a k * inner ℝ (TT (b a) (b j)) (TT (b k) (b l)) at h
      rw [h]
      simp only [Finset.mul_sum, hT, Ginv, b]

/-- Fixed native coordinate metric entries are smooth on the full chart,
without assuming any regularity of a selected orthonormal frame. -/
theorem nativeGramEntry_smooth (g : NativeMetricData A) (i : A.Chart)
    (a b : Fin A.dimension) :
    ContDiffOn ℝ ∞ (fun x => g.tensor i x
      (EuclideanSpace.basisFun (Fin A.dimension) ℝ a)
      (EuclideanSpace.basisFun (Fin A.dimension) ℝ b)) (A.domain i) :=
  ((g.smooth i).clm_apply contDiffOn_const).clm_apply contDiffOn_const

open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram in
/-- The actual Gram determinant is a finite polynomial in the proved smooth
entries. No unverified matrix calculus theorem or SOURCE hypothesis is used. -/
theorem nativeGramDet_smooth (g : NativeMetricData A) (i : A.Chart) :
    ContDiffOn ℝ ∞ (fun x =>
      (metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
        (g.tensor i x)).det) (A.domain i) := by
  classical
  have hf (a b : Fin A.dimension) : ContDiffOn ℝ ∞ (fun x =>
      metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
        (g.tensor i x) a b) (A.domain i) :=
    nativeGramEntry_smooth A g i a b
  simp only [Matrix.det_apply]
  fun_prop

open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram in
/-- Cofactors are finite determinant polynomials; actual full-chart smoothness
follows without an assumed matrix-inverse calculus API. -/
theorem nativeGramAdjugateEntry_smooth (g : NativeMetricData A) (i : A.Chart)
    (a b : Fin A.dimension) :
    ContDiffOn ℝ ∞ (fun x =>
      (metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
        (g.tensor i x)).adjugate a b) (A.domain i) := by
  classical
  have hf (j k : Fin A.dimension) : ContDiffOn ℝ ∞ (fun x =>
      metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
        (g.tensor i x) j k) (A.domain i) :=
    nativeGramEntry_smooth A g i j k
  have hu (j k : Fin A.dimension) : ContDiffOn ℝ ∞ (fun x =>
      if j = b then (Pi.single a (1 : ℝ) : Fin A.dimension → ℝ) k else
        metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
          (g.tensor i x) j k) (A.domain i) := by
    by_cases h : j = b
    · simpa only [h, if_true] using
        (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : A.Model => (Pi.single a (1 : ℝ) : Fin A.dimension → ℝ) k) (A.domain i))
    · simpa only [h, if_false] using hf j k
  simp only [Matrix.adjugate_apply, Matrix.det_apply, Matrix.updateRow_apply]
  fun_prop

open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram in
/-- The actual inverse Gram entries are smooth on EVERY full-native chart.
Positivity supplies the nonzero determinant; there is no regular-locus-only
or desired smooth inverse matrix hypothesis. -/
theorem nativeInverseGramEntry_smooth (g : NativeMetricData A) (i : A.Chart)
    (a b : Fin A.dimension) :
    ContDiffOn ℝ ∞ (fun x =>
      (metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
        (g.tensor i x))⁻¹ a b) (A.domain i) := by
  classical
  let basis := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
  have hn (x : A.Model) (hx : x ∈ A.domain i) :
      (metricGram basis (g.tensor i x)).det ≠ 0 :=
    ne_of_gt (metricGram_det_pos basis (g.tensor i x)
      (g.symmetric i x hx) (g.positive i x hx))
  have hs := ((nativeGramDet_smooth A g i).inv hn).mul
    (nativeGramAdjugateEntry_smooth A g i a b)
  apply hs.congr
  intro x hx
  rw [Matrix.nonsing_inv_apply _ (isUnit_iff_ne_zero.mpr (hn x hx))]
  simp [basis]

/-- Local bounded fixed-tuple evaluation, used only to avoid an I02 import
cycle. This is not another counted unit or a norm/evaluation hypothesis. -/
def alternatingEvaluation (i : A.Chart) (w : Fin 2 → A.Model) :
    NativeAlternating A.dimension 2 (V i) →L[ℝ] V i :=
  ({ toFun := fun T => T w
     map_add' := by intro T U; rfl
     map_smul' := by intro c T; rfl } :
      NativeAlternating A.dimension 2 (V i) →ₗ[ℝ] V i).mkContinuous
    (∏ j : Fin 2, ‖w j‖) (by
      intro T
      simpa [mul_comm] using T.toContinuousMultilinearMap.le_opNorm w)

open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram in
/-- Actual metric-frame squared energy of a smooth two-form is smooth on
full native charts, proved through fixed coordinates and inverse Gram.
In particular no smoothness of selected frame vectors was postulated. -/
theorem nativeTwoTensor_energy_smooth
    (g : NativeMetricData A) (i : A.Chart)
    (T : A.Model → NativeAlternating A.dimension 2 (V i))
    (hT : ContDiffOn ℝ ∞ T (A.domain i)) :
    ContDiffOn ℝ ∞ (fun x => ∑ s : Fin A.dimension, ∑ t : Fin A.dimension,
      ‖T x ![nativeMetricFrame A g i x s, nativeMetricFrame A g i x t]‖^2)
      (A.domain i) := by
  let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
  have ht (a c : Fin A.dimension) : ContDiffOn ℝ ∞
      (fun x => T x ![b a,b c]) (A.domain i) :=
    (alternatingEvaluation A V i ![b a,b c]).contDiff.comp_contDiffOn hT
  have hg (a c : Fin A.dimension) : ContDiffOn ℝ ∞
      (fun x => (metricGram b (g.tensor i x))⁻¹ a c) (A.domain i) :=
    nativeInverseGramEntry_smooth A g i a c
  have hs : ContDiffOn ℝ ∞ (fun x =>
      ∑ j : Fin A.dimension, ∑ l : Fin A.dimension,
        ∑ a : Fin A.dimension, ∑ k : Fin A.dimension,
          (metricGram b (g.tensor i x))⁻¹ j l *
            ((metricGram b (g.tensor i x))⁻¹ a k *
              inner ℝ (T x ![b a,b j]) (T x ![b k,b l]))) (A.domain i) := by
    apply ContDiffOn.sum
    intro j hj
    apply ContDiffOn.sum
    intro l hl
    apply ContDiffOn.sum
    intro a ha
    apply ContDiffOn.sum
    intro k hk
    exact (hg j l).mul ((hg a k).mul ((ht a j).inner ℝ (ht k l)))
  apply hs.congr
  intro x hx
  exact nativeTwoTensor_norm_sq_in_basis A V g i x hx (T x)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG37

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG37.actualPointwiseMetricNormalization
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG37.nativeTwoTensor_energy_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG37.nativeTwoTensor_norm_sq_in_basis
