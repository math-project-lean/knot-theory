import P026SelectedCoefficients

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function Set
open scoped ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Connection
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u v
variable {V : Type u} {W : Type v}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (eV : V ≃ₗᵢ[ℝ] AdjointModel) (eW : W ≃ₗᵢ[ℝ] AdjointModel)

def coordinateIsometry (F : AdjointModel ≃ₗᵢ[ℝ] AdjointModel) : V ≃ₗᵢ[ℝ] W :=
  (eV.trans F).trans eW.symm

theorem coordinateIsometry_apply (F : AdjointModel ≃ₗᵢ[ℝ] AdjointModel) (a : V) :
    coordinateIsometry eV eW F a = eW.symm (F (eV a)) := rfl

def coordinateOperator : (AdjointModel →L[ℝ] AdjointModel) →L[ℝ] (V →L[ℝ] W) :=
  ((ContinuousLinearMap.compL ℝ V AdjointModel W).flip
      eV.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousLinearMap.compL ℝ AdjointModel AdjointModel W
      eW.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem coordinateOperator_apply (F : AdjointModel →L[ℝ] AdjointModel) (a : V) :
    coordinateOperator eV eW F a = eW.symm (F (eV a)) := rfl

theorem coordinateIsometry_operator (F : AdjointModel ≃ₗᵢ[ℝ] AdjointModel) :
    (coordinateIsometry eV eW F).toContinuousLinearEquiv.toContinuousLinearMap =
      coordinateOperator eV eW F.toContinuousLinearEquiv.toContinuousLinearMap := rfl

theorem coordinateIsometry_smooth (F : Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (U : Set (Model 4))
    (hF : ContDiffOn ℝ ∞ (fun z => (F z).toContinuousLinearEquiv.toContinuousLinearMap) U) :
    ContDiffOn ℝ ∞ (fun z => (coordinateIsometry eV eW (F z)).toContinuousLinearEquiv.toContinuousLinearMap) U :=
  (coordinateOperator eV eW).contDiff.comp_contDiffOn hF

theorem coordinateIsometry_derivative (F : Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (z : Model 4)
    (hF : DifferentiableAt ℝ (fun y => (F y).toContinuousLinearEquiv.toContinuousLinearMap) z)
    (w : Model 4) (a : V) :
    fderiv ℝ (fun y => (coordinateIsometry eV eW (F y)).toContinuousLinearEquiv.toContinuousLinearMap) z w a =
      eW.symm (fderiv ℝ (fun y => (F y).toContinuousLinearEquiv.toContinuousLinearMap) z w (eV a)) := by
  have h := (coordinateOperator eV eW).hasFDerivAt.comp z hF.hasFDerivAt
  exact congrArg (fun D : Model 4 →L[ℝ] V →L[ℝ] W => D w a) h.fderiv

theorem conjugateCoefficients_change
    (A B : LocalCoefficients AdjointModel) (f : Model 4 → Model 4)
    (F : Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel) (z : Model 4)
    (hF : DifferentiableAt ℝ (fun y => (F y).toContinuousLinearEquiv.toContinuousLinearMap) z)
    (hchange : ∀ w a, B (f z) (fderiv ℝ f z w) (F z a) =
      F z (A z w a) - fderiv ℝ (fun y => (F y).toContinuousLinearEquiv.toContinuousLinearMap) z w a)
    (w : Model 4) (a : V) :
    conjugateCoefficients eW B (f z) (fderiv ℝ f z w)
      (coordinateIsometry eV eW (F z) a) =
    coordinateIsometry eV eW (F z) (conjugateCoefficients eV A z w a) -
      fderiv ℝ (fun y => (coordinateIsometry eV eW (F y)).toContinuousLinearEquiv.toContinuousLinearMap) z w a := by
  rw [conjugateCoefficients_apply, coordinateIsometry_apply, LinearIsometryEquiv.apply_symm_apply,
    conjugateCoefficients_apply, coordinateIsometry_apply, LinearIsometryEquiv.apply_symm_apply,
    coordinateIsometry_derivative eV eW F z hF w a, hchange, map_sub]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Connection
