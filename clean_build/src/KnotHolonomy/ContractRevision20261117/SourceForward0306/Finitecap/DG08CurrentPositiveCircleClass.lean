import KnotHolonomy.Topology.RationalHurewiczEquiv
import KnotHolonomy.Topology.CircleFundamentalGroup

/-! The literal positively oriented circle loop is an actual generator
of the ORIGINAL rational singular H1. The rational coefficient object is
unchanged. Both inverse laws come from actual rational Hurewicz, and the
sign comes from the proved positive exponential lift, not a chosen H1 basis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentPositiveCircleClass
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.RationalHurewicz KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.SingularPathOpcycles

def circleAbelianCoordinates : AbelianLoopModule (1:Circle) ≃ₗ[ℤ] ℤ :=
  (circlePi1EquivInt.abelianizationCongr.trans
    (Abelianization.equivOfComm (H:=Multiplicative ℤ)).symm).toAdditiveLeft.toIntLinearEquiv

theorem circleAbelianCoordinates_positive :
    circleAbelianCoordinates (Additive.ofMul (Abelianization.of positiveClass))=1 := by
  change Multiplicative.toAdd ((Abelianization.equivOfComm (H:=Multiplicative ℤ)).symm
    (circlePi1EquivInt.abelianizationCongr (Abelianization.of positiveClass)))=1
  rw [abelianizationCongr_of,positive_generator_normalization]
  rfl

def rationalTensorIntRight : (ℚ ⊗[ℤ] ℤ) ≃ₗ[ℚ] ℚ :=
  LinearEquiv.ofBijective (TensorProduct.rid ℤ ℚ).toAddMonoidHom.toRatLinearMap
    (TensorProduct.rid ℤ ℚ).bijective

theorem rationalTensorIntRight_tmul (q:ℚ) (n:ℤ) :
    rationalTensorIntRight (q ⊗ₜ[ℤ] n)=n • q :=
  TensorProduct.rid_tmul q n

def circleTensorCoordinates : (ℚ ⊗[ℤ] AbelianLoopModule (1:Circle)) ≃ₗ[ℚ] ℚ :=
  (circleAbelianCoordinates.baseChange ℤ ℚ).trans rationalTensorIntRight

theorem circleTensorCoordinates_positive (q:ℚ) :
    circleTensorCoordinates (q ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of positiveClass))=q := by
  simp [circleTensorCoordinates,circleAbelianCoordinates_positive,rationalTensorIntRight_tmul]

def circleH1Coordinates : H1Q Circle ≃ₗ[ℚ] ℚ :=
  (degreeOneHurewiczQ (1:Circle)).symm.trans circleTensorCoordinates

theorem circleH1Coordinates_positive : circleH1Coordinates (loopClass positiveLoop)=1 := by
  have h := degreeOneHurewiczQ_loop (1:Circle) (1:ℚ) positiveLoop
  rw [one_smul] at h
  rw [←h]
  change circleTensorCoordinates ((degreeOneHurewiczQ (1:Circle)).symm
    (degreeOneHurewiczQ (1:Circle)
      ((1:ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of positiveClass))))=1
  rw [LinearEquiv.symm_apply_apply,circleTensorCoordinates_positive]

theorem circleH1_positive_spans (h:H1Q Circle) :
    circleH1Coordinates h • loopClass positiveLoop=h := by
  apply circleH1Coordinates.injective
  rw [map_smul,circleH1Coordinates_positive]
  exact mul_one _

def positiveCircleH1Iso : rationalCoefficient ≅ H1Object Circle :=
  rationalCoefficientLinearEquiv.toModuleIso ≪≫ circleH1Coordinates.toModuleIso.symm

theorem positiveCircleH1Iso_actual_loop : positiveCircleH1Iso.hom=loopClassMap positiveLoop := by
  apply rationalCoefficient_hom_ext
  change circleH1Coordinates.symm 1=loopClass positiveLoop
  apply circleH1Coordinates.injective
  rw [LinearEquiv.apply_symm_apply,circleH1Coordinates_positive]

theorem positiveCircleLoopClass_isIso : IsIso (loopClassMap positiveLoop) := by
  rw [←positiveCircleH1Iso_actual_loop]
  infer_instance

#print axioms circleH1Coordinates_positive
#print axioms positiveCircleLoopClass_isIso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentPositiveCircleClass
