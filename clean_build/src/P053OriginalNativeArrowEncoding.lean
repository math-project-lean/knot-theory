import KnotHolonomy.P002I02.OriginalAdjointModel
import Mathlib.Analysis.Complex.Cardinality

/-!
A set-theoretic reversible encoding for otherwise unobserved off-domain
extensions of an actual partial arrow. It is never used on a geometric
arrow domain, and is not claimed to be continuous, linear, or an isometry.
The actual coordinate space and actual colour-isometry type are unchanged.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Cardinal

namespace KnotHolonomy.P002I02
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection

abbrev OriginalNativeColourIsometry :=
  ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel

theorem originalAdjointModel_cardinal :
    Cardinal.mk ASDAdjoint.AdjointModel = Cardinal.continuum := by
  rw [Cardinal.mk_congr (originalModelMatrixEquiv.trans coordinateEquiv.symm).toEquiv]
  simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real,
    Cardinal.mk_complex, Cardinal.continuum_mul_self]

theorem originalModelFour_cardinal : Cardinal.mk (Model 4) = Cardinal.continuum := by
  rw [Cardinal.mk_congr (WithLp.equiv 2 (Fin 4 → ℝ)), Cardinal.mk_arrow]
  simp only [Cardinal.lift_id, Cardinal.mk_real, Cardinal.mk_fintype, Fintype.card_fin]
  exact Cardinal.power_nat_eq Cardinal.aleph0_le_continuum (by norm_num)

theorem originalNativeColourIsometry_cardinal_le :
    Cardinal.mk OriginalNativeColourIsometry ≤ Cardinal.continuum := by
  let b := Module.finBasis ℝ ASDAdjoint.AdjointModel
  let readout := fun e : OriginalNativeColourIsometry => fun i => e (b i)
  have hi : Function.Injective readout := by
    intro e f h
    have he : e.toLinearEquiv = f.toLinearEquiv := b.ext' (fun i => congrFun h i)
    apply LinearIsometryEquiv.ext
    intro x
    exact DFunLike.congr_fun he x
  have hc := Cardinal.mk_le_of_injective hi
  calc
    Cardinal.mk OriginalNativeColourIsometry ≤
        Cardinal.mk (Fin (Module.finrank ℝ ASDAdjoint.AdjointModel) → ASDAdjoint.AdjointModel) := hc
    _ = Cardinal.continuum ^ (3 : Cardinal) := by
      simp only [Cardinal.mk_arrow, Cardinal.lift_id, originalAdjointModel_cardinal,
        Cardinal.mk_fintype, Fintype.card_fin, originalAdjointModel_finrank, Nat.cast_ofNat]
    _ ≤ Cardinal.continuum := Cardinal.power_nat_le Cardinal.aleph0_le_continuum

/-- The fixed encoding used solely outside the open source/target of an arrow.
Its existence follows from the cardinality of the actual finite-dimensional
spaces, without any additional input to the geometry or analytic API. -/
def originalNativeArrowEncoding : Model 4 ≃ (Model 4 × OriginalNativeColourIsometry) := by
  classical
  apply Classical.choice
  apply Cardinal.eq.mp
  apply le_antisymm
  · exact Cardinal.mk_le_of_injective
      (f := fun x : Model 4 => (x, LinearIsometryEquiv.refl ℝ ASDAdjoint.AdjointModel))
      (fun _ _ h => congrArg Prod.fst h)
  · calc
      Cardinal.mk (Model 4 × OriginalNativeColourIsometry) =
          Cardinal.mk (Model 4) * Cardinal.mk OriginalNativeColourIsometry := by
        simp only [Cardinal.mk_prod, Cardinal.lift_id]
      _ ≤ Cardinal.continuum * Cardinal.continuum := by
        rw [originalModelFour_cardinal]
        exact mul_le_mul' le_rfl originalNativeColourIsometry_cardinal_le
      _ = Cardinal.continuum := Cardinal.continuum_mul_self
      _ = Cardinal.mk (Model 4) := originalModelFour_cardinal.symm

#print axioms originalNativeArrowEncoding

end KnotHolonomy.P002I02
