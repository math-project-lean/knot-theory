import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26Data
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG28Construction
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261020
open NativeWeakCurvatureConstruction NativeAdjointDerivationMetric
open Geometry.GG16 Geometry.GG26 Geometry.GG26CanonicalFibre

/-- The actual original matrix commutator, with both arguments continuous. -/
def nativeBracket : AdjointModel →L[ℝ] AdjointModel →L[ℝ] AdjointModel :=
  commutatorContinuous SU2Model

theorem nativeBracket_original (a b : AdjointModel) :
    nativeBracket a b = actualModelBracket a b := rfl

theorem nativeBracket_skew (a b : AdjointModel) : nativeBracket a b = -nativeBracket b a := by
  apply nativeAdjointRealCoordinates.injective
  change nativeAdjointRealCoordinates (actualCommutator SU2Model a b) = _
  rw [map_neg]
  change _ = -nativeAdjointRealCoordinates (actualCommutator SU2Model b a)
  rw [nativeAdjointRealCoordinates_commutator, nativeAdjointRealCoordinates_commutator]
  funext i
  fin_cases i <;> simp [nativeCrossBracket] <;> ring

theorem nativeBracket_jacobi (a b c : AdjointModel) :
    nativeBracket a (nativeBracket b c) + nativeBracket b (nativeBracket c a) +
      nativeBracket c (nativeBracket a b) = 0 := by
  apply nativeAdjointRealCoordinates.injective
  change nativeAdjointRealCoordinates
    (actualCommutator SU2Model a (actualCommutator SU2Model b c) +
     actualCommutator SU2Model b (actualCommutator SU2Model c a) +
     actualCommutator SU2Model c (actualCommutator SU2Model a b)) = _
  simp only [map_add, map_zero, nativeAdjointRealCoordinates_commutator]
  funext i
  fin_cases i <;> simp [nativeCrossBracket] <;> ring

theorem native_rank_three : Module.finrank ℝ AdjointModel = 3 := by
  rw [nativeAdjointRealCoordinates.finrank_eq]
  simp

/-- This determinant form has the original intrinsic volume readback below. -/
def nativeOrientation : ContinuousAlternatingMap ℝ AdjointModel ℝ (Fin 3) where
  toAlternatingMap := Matrix.detRowAlternating.compLinearMap nativeAdjointRealCoordinates.toLinearMap
  cont := by
    change Continuous (fun v : Fin 3 → AdjointModel =>
      Matrix.det (fun i => nativeAdjointRealCoordinates (v i)))
    have hc : Continuous nativeAdjointRealCoordinates :=
      nativeAdjointRealCoordinates.toLinearMap.continuous_of_finiteDimensional
    fun_prop

theorem nativeOrientation_original (v : Fin 3 → AdjointModel) :
    nativeOrientation v = originalNativeVolume (v 0) (v 1) (v 2) := by
  change Matrix.det (fun i => nativeAdjointRealCoordinates (v i)) = _
  rw [Matrix.det_fin_three]
  simp [originalNativeVolume, nativeAdjointRealCoordinates,
    nativeHilbertRealCoordinates]
  ring

theorem nativeOrientation_metric_bracket (v : Fin 3 → AdjointModel) :
    nativeOrientation v = (1/2 : ℝ) * inner ℝ (nativeBracket (v 0) (v 1)) (v 2) := by
  rw [nativeOrientation_original, nativeBracket_original, originalNative_bracket_volume]
  ring

theorem nativeOrientation_nonzero : nativeOrientation ≠ 0 := by
  intro h
  let v : Fin 3 → AdjointModel := fun i => nativeAdjointRealCoordinates.symm (Pi.single i 1)
  have hm : (fun i => nativeAdjointRealCoordinates (v i)) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    funext i j
    simp [v, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hv := congrArg (fun f : ContinuousAlternatingMap ℝ AdjointModel ℝ (Fin 3) => f v) h
  change Matrix.det (fun i => nativeAdjointRealCoordinates (v i)) = 0 at hv
  rw [hm, Matrix.det_one] at hv
  norm_num at hv

theorem nativeOrientation_isometry_bracket
    (e : AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (he : ∀ a b, e (nativeBracket a b) = nativeBracket (e a) (e b))
    (v : Fin 3 → AdjointModel) : nativeOrientation (fun j => e (v j)) = nativeOrientation v := by
  rw [nativeOrientation_metric_bracket, nativeOrientation_metric_bracket, ← he,
    e.inner_map_map]

universe u
variable {K : KnotHolonomy.Unknotting.KnotType.Representative}
  {d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K} {n : ℕ} {ω : ℝ}
  (S : ASDSetup.Raw.{u} d n ω) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)

/-- Caps use the same chosen physical initial fibre and its original bracket. -/
def capBracket : V S hS hAb anchor →L[ℝ] V S hS hAb anchor →L[ℝ] V S hS hAb anchor :=
  commutatorContinuous (S.bundle.Fiber (initialPoint S hS hAb anchor))

theorem capBracket_original (a b : V S hS hAb anchor) :
    capBracket S hS hAb anchor a b = originalFibreBracket a b := rfl

def capOrientation : ContinuousAlternatingMap ℝ (V S hS hAb anchor) ℝ (Fin 3) :=
  nativeOrientation.compContinuousLinearMap
    (initialFrame S hS hAb anchor).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem capOrientation_original (v : Fin 3 → V S hS hAb anchor) :
    capOrientation S hS hAb anchor v = fibreVolume S hS hAb anchor (v 0) (v 1) (v 2) := by
  change nativeOrientation (fun j => (initialFrame S hS hAb anchor).symm (v j)) = _
  rw [nativeOrientation_original]
  have h := initialFrame_volume S hS hAb anchor
    ((initialFrame S hS hAb anchor).symm (v 0))
    ((initialFrame S hS hAb anchor).symm (v 1))
    ((initialFrame S hS hAb anchor).symm (v 2))
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h.symm

theorem cap_rank_three : Module.finrank ℝ (V S hS hAb anchor) = 3 := by
  rw [← (initialFrame S hS hAb anchor).toLinearEquiv.finrank_eq]
  exact native_rank_three

theorem capOrientation_nonzero : capOrientation S hS hAb anchor ≠ 0 := by
  intro h
  apply nativeOrientation_nonzero
  apply ContinuousAlternatingMap.ext
  intro v
  have hv := congrArg (fun f : ContinuousAlternatingMap ℝ (V S hS hAb anchor) ℝ (Fin 3) =>
    f (fun j => initialFrame S hS hAb anchor (v j))) h
  change nativeOrientation (fun j => (initialFrame S hS hAb anchor).symm
    (initialFrame S hS hAb anchor (v j))) = 0 at hv
  change nativeOrientation v = 0
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hv

theorem capBracket_skew (a b : V S hS hAb anchor) :
    capBracket S hS hAb anchor a b = -capBracket S hS hAb anchor b a := by
  apply (initialFrame S hS hAb anchor).symm.injective
  rw [map_neg]
  simp only [capBracket_original, initialFrame_inverse_bracket]
  exact nativeBracket_skew _ _

theorem capBracket_jacobi (a b c : V S hS hAb anchor) :
    capBracket S hS hAb anchor a (capBracket S hS hAb anchor b c) +
      capBracket S hS hAb anchor b (capBracket S hS hAb anchor c a) +
      capBracket S hS hAb anchor c (capBracket S hS hAb anchor a b) = 0 := by
  apply (initialFrame S hS hAb anchor).symm.injective
  simp only [map_add, map_zero, capBracket_original, initialFrame_inverse_bracket]
  exact nativeBracket_jacobi _ _ _

theorem cap_deck_orientation (g : ZMod n) (v : Fin 3 → V S hS hAb anchor) :
    capOrientation S hS hAb anchor (fun j => rho S hS hAb anchor g (v j)) =
      capOrientation S hS hAb anchor v := by
  rw [capOrientation_original, capOrientation_original]
  exact rho_volume S hS hAb anchor g _ _ _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG28Construction

