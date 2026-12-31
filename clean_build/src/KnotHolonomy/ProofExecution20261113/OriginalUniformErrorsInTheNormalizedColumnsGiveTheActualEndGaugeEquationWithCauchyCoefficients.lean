import KnotHolonomy.ProofExecution20261113.OriginalTheSpatialConnectionInTheEndFrameIsTheExactDerivativeChangeOfTheNormalizedColumns
import KnotHolonomy.ProofExecution20261113.OriginalTheSameChangingUnitaryFrameTransfersTheGaugeEquationWithVanishingCoreErrors

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput EndRestrictionRelation)
open private endUnitary endUnitary_apply endSlice end_slice_smooth end_slice_derivative sliceParameter
  slice_off_axis slice_parameter_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private boundary_inclusion_derivative_is_invertible from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
open private endPointExt endPointExt_eq endOffAxis_open endPointExt_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature
open private originalFiberSmooth from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
set_option synthInstance.maxHeartbeats 1900000
set_option maxRecDepth 58000
set_option maxHeartbeats 97000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheSpatialConnectionInTheEndFrameIsTheExactDerivativeChangeOfTheNormalizedColumns
open OriginalTheSameChangingUnitaryFrameTransfersTheGaugeEquationWithVanishingCoreErrors
open private conjugation_bound from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameChangingUnitaryFrameTransfersTheGaugeEquationWithVanishingCoreErrors

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformErrorsInTheNormalizedColumnsGiveTheActualEndGaugeEquationWithCauchyCoefficients

universe u

private theorem fiber_intertwining
    {X : Type u} (e c : X → SU2Model) (he : Surjective e)
    (f : X → X)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (D G Q : Matrix2)
    (hD : ∀ w, op D (e w) = c w)
    (hG : ∀ w, op G (c w) = c (f w))
    (hQ : ∀ w, op Q (e w) = e (f w)) :
    G * D = D * Q := by
  apply op.injective
  rw [map_mul, map_mul]
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := he z
  change op G (op D (e w)) = op D (op Q (e w))
  calc
    op G (op D (e w)) = op G (c w) := congrArg (op G) (hD w)
    _ = c (f w) := hG w
    _ = op D (e (f w)) := (hD (f w)).symm
    _ = op D (op Q (e w)) := congrArg (op D) (hQ w).symm

private theorem local_frame_change
    {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega)
    (side : Bool) (r : Completion.PositiveTime)
    (a : P S) (β : ℝ → Complement (ASDGeometry.endKnot (K := K) side))
    (t : ℝ) (I₀ : Set ℝ)
    (f : ∀ p : P S, S.bundle.Fiber p ≃L[ℂ] S.bundle.Fiber p)
    (G : Complement (ASDGeometry.endKnot (K := K) side) → SU2)
    (D Q : ℝ → Matrix2) :
    let E := S.bundle
    let q := endSlice S.completion side r
    let γ := q ∘ β
    let C := fun x => ASDReference.endCoefficient E side (q x)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ s, D s * star (D s) = 1) →
    (∀ s w, op (D s) (restrictedFrame E a (γ s) w) = C (β s) w) →
    (∀ x w, op (G x : Matrix2) (C x w) = C x (f (q x) w)) →
    (∀ᶠ s in 𝓝 t, ∀ w,
      op (Q s) (restrictedFrame E a (γ s) w) =
        restrictedFrame E a (γ s) (f (γ s) w)) →
    ∀ᶠ s in 𝓝[I₀] t, (G (β s) : Matrix2) = D s * Q s * star (D s) := by
  intro E q γ C op hu hD hG hQ
  filter_upwards [hQ.filter_mono nhdsWithin_le_nhds] with s hs
  let e := restrictedFrame E a (γ s)
  have h := fiber_intertwining (X := E.Fiber (γ s))
    e (C (β s)) e.surjective (f (γ s)) op
    (D s) (G (β s) : Matrix2) (Q s)
    (hD s) (hG (β s)) hs
  calc
    (G (β s) : Matrix2) = (G (β s) : Matrix2) * 1 := (mul_one _).symm
    _ = (G (β s) : Matrix2) * (D s * star (D s)) := by rw [hu]
    _ = ((G (β s) : Matrix2) * D s) * star (D s) := (mul_assoc _ _ _).symm
    _ = D s * Q s * star (D s) := congrArg (fun X => X * star (D s)) h

private theorem restriction_at_equal_connection
    {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega)
    (side : Bool) (r : Completion.PositiveTime) (ht : 1 < r.val)
    (x : Complement (ASDGeometry.endKnot (K := K) side))
    (u : TangentSpace (𝓡 3) x)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (W : S.bundle.NativeConnection) (R : EndRestrictionOutput S W)
    (hW : A.val.val = W) (T : Matrix2)
    (h : ∀ R' : EndRestrictionOutput S A.val.val,
      (R'.connection side r ht).val x u = T) :
    (R.connection side r ht).val x u = T := by
  cases hW
  exact h R

private theorem difference_of_transformed_coefficients
    (D dD A L : Matrix2) (hu : D * star D = 1) :
    ‖(D * A - dD) * star D - (D * L - dD) * star D‖ ≤
      4 * ‖A - L‖ := by
  have heq :
      (D * A - dD) * star D - (D * L - dD) * star D =
        D * (A - L) * star D := by
    rw [← sub_mul, sub_sub_sub_cancel_right, mul_sub]
  rw [heq]
  exact conjugation_bound D (A - L) hu

private theorem uniform_error_in_the_end_frame
    (Y : Type u) (D dD : Y → Matrix2)
    (A L M : ℕ → Y → Matrix2)
    (hu : ∀ y, D y * star (D y) = 1)
    (hM : ∀ n y, M n y = (D y * A n y - dD y) * star (D y))
    (hL : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ y,
      ‖A n y - L n y‖ < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ y,
      ‖M n y - (D y * L n y - dD y) * star (D y)‖ < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := hL (ε / 4) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn y
  rw [hM n y]
  apply lt_of_le_of_lt
    (difference_of_transformed_coefficients (D y) (dD y) (A n y) (L n y) (hu y))
  calc
    4 * ‖A n y - L n y‖ < 4 * (ε / 4) :=
      mul_lt_mul_of_pos_left (hN n hn y) (by norm_num)
    _ = ε := by ring

theorem the_same_uniformly_approximated_columns_control_the_original_spatial_connection_in_the_end_frame :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (side : Bool) (r : Completion.PositiveTime) (ht : 1 < r.val),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
    let q := endSlice S.completion side r
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ (Y : Type u) (τ : Y → ℝ) (β : Y → ℝ → Z)
      (a : Y → P S) (χ : Y → P S → ℝ)
      (A : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (W : ℕ → E.NativeConnection) (R : ∀ n, EndRestrictionOutput S (W n))
      (f : ℕ → ∀ p : P S, E.Fiber p ≃L[ℂ] E.Fiber p)
      (G : ℕ → Z → SU2) (Q : ℕ → Y → ℝ → Matrix2) (L B : ℕ → Y → Matrix2),
      let γ := fun y => q ∘ β y
      let p := fun y => γ y (τ y)
      let v := fun y => realCurveTangent (𝓡 4) (γ y) (τ y)
      let I₀ := Icc (0 : ℝ) 1
      let C := fun x => ASDReference.endCoefficient E side (q x)
      let M := fun n y => ((R n).connection side r ht).val (β y (τ y))
        (realCurveTangent (𝓡 3) (β y) (τ y))
      (∀ y, τ y ∈ I₀) →
      (∀ y, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (β y)) →
      (∀ y j, ASDConfiguration.SmoothSection E (cutColumn E (a y) (χ y) j)) →
      (∀ y, χ y =ᶠ[𝓝 (p y)] (fun _ => 1)) →
      (∀ n, (A n).val.val = W n) →
      (∀ n x w, op (G n x : Matrix2) (C x w) = C x (f n (q x) w)) →
      (∀ n y, ∀ᶠ s in 𝓝 (τ y), ∀ w,
        op (Q n y s) (restrictedFrame E (a y) (γ y s) w) =
          restrictedFrame E (a y) (γ y s) (f n (γ y s) w)) →
      (∀ n y, HasDerivWithinAt (Q n y)
        (Q n y (τ y) * L n y - B n y * Q n y (τ y)) I₀ (τ y)) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y, ‖B m y - B n y‖ < ε) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ y,
        ‖cutColumnMatrix E (a y) (χ y) (A n) (p y) (v y) - L n y‖ < ε) →
      ∃ H : ℕ → Y → Matrix2,
        (∀ n y, HasDerivWithinAt (fun s => (G n (β y s) : Matrix2))
          ((G n (β y (τ y)) : Matrix2) * M n y - H n y * (G n (β y (τ y)) : Matrix2)) I₀ (τ y)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y, ‖H m y - H n y‖ < ε) := by
  intro Knot disk ν omega S side r ht
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E Z q op Y τ β a χ A W R f G Q L B γ p v I₀ C M hτ hβ hs hχ hW hG hQ hdQ hB hL
  have hframes := fun y : Y =>
    the_actual_spatial_restriction_and_the_normalized_core_columns_differ_by_one_unitary_derivative
      S side r ht (a y) (χ y) (β y) (τ y) (hs y) (hχ y) (hβ y (τ y))
  choose D dD hu hread hder heq using hframes
  let T := fun (n : ℕ) (y : Y) =>
    cutColumnMatrix E (a y) (χ y) (A n) (p y) (v y)
  have hM (n : ℕ) (y : Y) :
      M n y = (D y (τ y) * T n y - dD y) * star (D y (τ y)) := by
    exact restriction_at_equal_connection S side r ht (β y (τ y))
      (realCurveTangent (𝓡 3) (β y) (τ y))
      (A n) (W n) (R n) (hW n)
      ((D y (τ y) * T n y - dD y) * star (D y (τ y)))
      (heq y (A n))
  have herror : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ y,
      ‖M n y - (D y (τ y) * L n y - dD y) * star (D y (τ y))‖ < ε :=
    uniform_error_in_the_end_frame Y (fun y => D y (τ y)) dD T L M
      (fun y => (hu y (τ y)).1) hM hL
  let g := fun (n : ℕ) (y : Y) (s : ℝ) => G n (β y s)
  have hg (n : ℕ) (y : Y) : ∀ᶠ s in 𝓝[I₀] (τ y),
      (g n y s : Matrix2) = D y s * Q n y s * star (D y s) :=
    local_frame_change S side r (a y) (β y) (τ y) I₀ (f n) (G n)
      (D y) (Q n y) (fun s => (hu y s).1) (hread y) (hG n) (hQ n y)
  have hd (y : Y) : HasDerivWithinAt (D y) (dD y) I₀ (τ y) :=
    (hder y).hasDerivWithinAt
  have hunit (y : Y) : ∀ᶠ s in 𝓝[I₀] (τ y),
      D y s * star (D y s) = 1 ∧ star (D y s) * D y s = 1 :=
    Filter.Eventually.of_forall (hu y)
  exact one_uniformly_cauchy_family_of_corrected_coefficients_transfers_the_actual_intertwining_equations
    Y τ g D dD Q L B M hτ hd hunit hg hdQ hB herror

end KnotHolonomy.ProofExecution20261113.OriginalUniformErrorsInTheNormalizedColumnsGiveTheActualEndGaugeEquationWithCauchyCoefficients
