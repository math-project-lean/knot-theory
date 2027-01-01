import KnotHolonomy.ContractRevision20261114.NormalizedTarget058
import KnotHolonomy.ContractRevision20261020.PositiveWeightTwoFormFrames

/-!
SOURCE-FIRST, NOT COMPILED. The existing generic alternating norm theorem is
CONSUMED, not reproved. This unit explicitly embeds actual alternating-map
values into the genuine Euclidean full16 and independent six coefficient
carriers used by058. No Raw/old-cap constructor is coerced to theta_ad.
Native fields, actual covariant-jet slices and core completions are later ports.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators InnerProductSpace
open KnotHolonomy.ContractRevision20261114.NormalizedTarget058
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.FullContracts20261013

namespace KnotHolonomy.ContractRevision20261114.ExteriorCoefficients061

universe u v w
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
variable {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {C : Type w} [Fintype C]

/-- Actual independent 01,02,03,23,31,12 coefficients and orthonormal colours. -/
abbrev SixCoefficients (C : Type w) := EuclideanSpace ℝ (Fin 6 × C)

/-- All sixteen ORDERED evaluations of the SAME actual alternating map.
No multilinear operator norm is substituted for this coefficient Hilbert norm. -/
def coeff16 (colour : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ C) (e : Fin 4 → V)
    (A : V [⋀^Fin 2]→L[ℝ] W) : Tensor16 C :=
  WithLp.toLp 2 (fun index => colour (A ![e index.1.1, e index.1.2]) index.2)

/-- The SAME physical form's six actual independent coefficients, not a free array. -/
def coeff6 (colour : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ C) (e : Fin 4 → V)
    (A : V [⋀^Fin 2]→L[ℝ] W) : SixCoefficients C :=
  WithLp.toLp 2 (fun index =>
    colour (actualTwoFormFrameCoefficient A e index.1) index.2)

@[simp] theorem coeff16_apply (colour : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ C)
    (e : Fin 4 → V) (A : V [⋀^Fin 2]→L[ℝ] W) (i j : Fin 4) (c : C) :
    coeff16 colour e A ((i,j),c) = colour (A ![e i,e j]) c := rfl

@[simp] theorem coeff6_apply (colour : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ C)
    (e : Fin 4 → V) (A : V [⋀^Fin 2]→L[ℝ] W) (k : Fin 6) (c : C) :
    coeff6 colour e A (k,c) = colour (actualTwoFormFrameCoefficient A e k) c := rfl

/-- Read the existing058 FULL16 norm into the SAME actual form evaluations. -/
theorem coeff16_norm_sq (colour : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ C)
    (e : Fin 4 → V) (A : V [⋀^Fin 2]→L[ℝ] W) :
    ‖coeff16 colour e A‖^2 =
      ∑ i : Fin 4, ∑ j : Fin 4, ‖A ![e i,e j]‖^2 := by
  rw [tensor16_norm_sq]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (∑ c : C, (colour (A ![e i,e j]) c)^2) = ‖A ![e i,e j]‖^2
  rw [← EuclideanSpace.real_norm_sq_eq, colour.norm_map]

/-- Independently defined six-coefficient carrier, with its actual Euclidean norm. -/
theorem coeff6_norm_sq (colour : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ C)
    (e : Fin 4 → V) (A : V [⋀^Fin 2]→L[ℝ] W) :
    ‖coeff6 colour e A‖^2 =
      ∑ k : Fin 6, ‖actualTwoFormFrameCoefficient A e k‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [coeff6, PiLp.toLp_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [← EuclideanSpace.real_norm_sq_eq, colour.norm_map]

/-- Actual bridge to058. The generic sixteen/six theorem is reused, NOT reproved. -/
theorem half_coeff16_norm_sq_eq_coeff6 (colour : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ C)
    (e : Fin 4 → V) (A : V [⋀^Fin 2]→L[ℝ] W) :
    ‖coeff16 colour e A‖^2 / 2 = ‖coeff6 colour e A‖^2 := by
  rw [coeff16_norm_sq, coeff6_norm_sq, actualTwoForm_ordered_norm_sq]
  ring

/-- Pair of actual scalar and alternating-form evaluations in the separate058 metric. -/
def physicalExteriorPair (colour : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ C)
    (e : Fin 4 → V) (r0 : W) (A : V [⋀^Fin 2]→L[ℝ] W) :
    ExteriorTarget (ScalarColour C) (Tensor16 C) :=
  (colour r0, coeff16 colour e A)

/-- Preferred primary NEW head: independent six-form energy of actual evaluations,
not an expected norm/U identity passed as a caller assumption. -/
theorem actualAlternating_exteriorHalf_energy
    (colour : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ C) (e : Fin 4 → V)
    (r0 : W) (A : V [⋀^Fin 2]→L[ℝ] W) :
    ‖physicalExteriorPair colour e r0 A‖^2 =
      ‖r0‖^2 + ‖coeff6 colour e A‖^2 := by
  rw [exterior_norm_sq]
  change ‖colour r0‖^2+‖coeff16 colour e A‖^2/2 = _
  rw [colour.norm_map, half_coeff16_norm_sq_eq_coeff6]

/-- The actual ordered pair, before the058 minus/sqrt2 normalization. -/
def physicalOrderedPair (colour : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ C)
    (e : Fin 4 → V) (r0 : W) (A : V [⋀^Fin 2]→L[ℝ] W) :
    OrderedTarget (ScalarColour C) (Tensor16 C) :=
  WithLp.toLp 2 (colour r0, coeff16 colour e A)

/-- The058 U on these actual coefficients, including its unchanged scalar sign. -/
theorem actual_normalization_coefficients
    (colour : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ C) (e : Fin 4 → V)
    (r0 : W) (A : V [⋀^Fin 2]→L[ℝ] W) :
    normalization (ScalarColour C) (Tensor16 C) (physicalOrderedPair colour e r0 A) =
      (-colour r0, Real.sqrt 2 • coeff16 colour e A) := rfl

/-- The normalized pair retains the ORDERED physical energy; it is not the
un-normalized exterior pair, whose energy is the previous theorem. -/
theorem actualNormalization_energy
    (colour : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ C) (e : Fin 4 → V)
    (r0 : W) (A : V [⋀^Fin 2]→L[ℝ] W) :
    ‖normalization (ScalarColour C) (Tensor16 C)
        (physicalOrderedPair colour e r0 A)‖^2 =
      ‖r0‖^2 + 2 * ‖coeff6 colour e A‖^2 := by
  rw [(normalization (ScalarColour C) (Tensor16 C)).norm_map, ordered_norm_sq]
  change ‖colour r0‖^2+‖coeff16 colour e A‖^2 = _
  rw [colour.norm_map, coeff16_norm_sq, coeff6_norm_sq, actualTwoForm_ordered_norm_sq]

/-- The SAME explicit058 SD submodule is characterized by the actual physical
three-pair equalities. Alternation follows from A itself, not a new premise.
The actual geometric HodgeAt equivalence remains a separate native-frame port. -/
theorem coeff16_mem_selfDual16_iff
    (colour : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ C) (e : Fin 4 → V)
    (A : V [⋀^Fin 2]→L[ℝ] W) :
    coeff16 colour e A ∈ selfDual16 C ↔
      A ![e 0,e 1] = A ![e 2,e 3] ∧
      A ![e 0,e 2] = A ![e 3,e 1] ∧
      A ![e 0,e 3] = A ![e 1,e 2] := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · apply colour.injective
      apply PiLp.ext
      intro c
      exact h.2.1 c
    · apply colour.injective
      apply PiLp.ext
      intro c
      exact h.2.2.1 c
    · apply colour.injective
      apply PiLp.ext
      intro c
      exact h.2.2.2 c
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j c
      change colour (A ![e i,e j]) c = -colour (A ![e j,e i]) c
      rw [actualTwoForm_swap A (e j) (e i), map_neg]
      rfl
    · intro c
      change colour (A ![e 0,e 1]) c = colour (A ![e 2,e 3]) c
      exact congrArg (fun x : W => colour x c) h.1
    · intro c
      change colour (A ![e 0,e 2]) c = colour (A ![e 3,e 1]) c
      exact congrArg (fun x : W => colour x c) h.2.1
    · intro c
      change colour (A ![e 0,e 3]) c = colour (A ![e 1,e 2]) c
      exact congrArg (fun x : W => colour x c) h.2.2

end KnotHolonomy.ContractRevision20261114.ExteriorCoefficients061
