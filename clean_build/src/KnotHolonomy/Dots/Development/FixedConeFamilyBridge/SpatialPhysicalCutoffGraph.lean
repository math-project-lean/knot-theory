import KnotHolonomy.Dots.Development.FixedConeBridge.RealVariableWeakDistribution
import KnotHolonomy.Dots.Development.FixedConeBridge.ArclengthScalarLocalization

/-!
# Actual physical cutoff graph identities

These formulas retain the literal real matrix coefficients, the genuine
derivative of the compact scalar cutoff, and the actual L² matrix multiplier.
They will be applied to the frozen original native Hessian coefficients.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open Set Function Filter Topology MeasureTheory
open scoped SchwartzMap LineDeriv InnerProductSpace ContDiff

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open SingularAnalysis SU2OneForm SpatialHessian FixedConeBridge EuclideanDirac

/-- The actual bounded real L² multiplier of a real Schwartz matrix. -/
def physicalSchwartzMatrixL2 (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) :
    RealSpatialL2 →L[ℝ] RealSpatialL2 :=
  OperatorFieldMultiplier.clm volume a a.continuous.aestronglyMeasurable
    ‖a.toBoundedContinuousFunction‖
    (Eventually.of_forall a.toBoundedContinuousFunction.norm_coe_le_norm)

theorem physicalSchwartzMatrixL2_ae (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (U : RealSpatialL2) :
    physicalSchwartzMatrixL2 a U =ᵐ[volume] fun x => a x (U x) :=
  OperatorFieldMultiplier.clm_ae volume a a.continuous.aestronglyMeasurable
    ‖a.toBoundedContinuousFunction‖
    (Eventually.of_forall a.toBoundedContinuousFunction.norm_coe_le_norm) U

theorem physicalSchwartzMatrixL2_eq (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (U : RealSpatialL2) : physicalSchwartzMatrixL2 a U = realMatrixLpProduct a U := by
  apply Lp.ext
  exact (physicalSchwartzMatrixL2_ae a U).trans (realMatrixLpProduct_ae a U).symm

/-- Literal multiplication of a scalar Schwartz cutoff and a physical field. -/
def physicalScalarSchwartzProduct (eta : 𝓢(Spatial, ℝ)) (f : 𝓢(Spatial, RealForm)) :
    𝓢(Spatial, RealForm) :=
  SchwartzMap.pairing (ContinuousLinearMap.lsmul ℝ ℝ) eta f

@[simp] theorem physicalScalarSchwartzProduct_apply
    (eta : 𝓢(Spatial, ℝ)) (f : 𝓢(Spatial, RealForm)) (x : Spatial) :
    physicalScalarSchwartzProduct eta f x = eta x • f x := rfl

theorem physicalScalarSchwartzProduct_derivative
    (eta : 𝓢(Spatial, ℝ)) (f : 𝓢(Spatial, RealForm)) (x v : Spatial) :
    fderiv ℝ (physicalScalarSchwartzProduct eta f) x v =
      fderiv ℝ eta x v • f x + eta x • fderiv ℝ f x v := by
  change fderiv ℝ (fun y => eta y • f y) x v = _
  rw [((eta.hasFDerivAt x).fun_smul (f.hasFDerivAt x)).fderiv]
  exact add_comm _ _

/-- The original principal part's actual cutoff commutator matrix. -/
def physicalCutoffCommutatorMatrix (eta : 𝓢(Spatial, ℝ))
    (Q : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm)) :
    𝓢(Spatial, RealForm →L[ℝ] RealForm) :=
  ∑ j : Fin 3, SchwartzMap.pairing (ContinuousLinearMap.lsmul ℝ ℝ)
    (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} eta) (Q j)

theorem physicalCutoffCommutatorMatrix_apply (eta : 𝓢(Spatial, ℝ))
    (Q : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (x : Spatial) :
    physicalCutoffCommutatorMatrix eta Q x = ∑ j : Fin 3,
      fderiv ℝ eta x (EuclideanSpace.basisFun (Fin 3) ℝ j) • Q j x := by
  simp only [physicalCutoffCommutatorMatrix, sum_apply, SchwartzMap.pairing_apply_apply,
    ContinuousLinearMap.lsmul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]

theorem physicalCutoffCommutatorMatrix_zero (eta : 𝓢(Spatial, ℝ))
    (Q : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (x : Spatial)
    (hx : x ∉ tsupport eta) : physicalCutoffCommutatorMatrix eta Q x = 0 := by
  rw [physicalCutoffCommutatorMatrix_apply, fderiv_of_notMem_tsupport ℝ hx]
  simp only [zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  apply norm_eq_zero.mp
  rw [norm_smul, norm_zero, zero_mul]

/-- Exact cutoff product rule for the physical variable expression.  The
coefficient assumption only identifies the displayed original matrices on
the actual cutoff support; it is neither a graph nor a regularity premise. -/
theorem physicalVariableCutoff_pointwise
    (a Q : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (eta : 𝓢(Spatial, ℝ)) (f : 𝓢(Spatial, RealForm))
    (hcoeff : ∀ x ∈ tsupport eta, ∀ j : Fin 3,
      clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) + a j x = Q j x)
    (x : Spatial) :
    spatialRealPrincipal (physicalScalarSchwartzProduct eta f) x +
      (∑ j : Fin 3, a j x (fderiv ℝ (physicalScalarSchwartzProduct eta f) x
        (EuclideanSpace.basisFun (Fin 3) ℝ j))) =
      eta x • (∑ j : Fin 3, Q j x (fderiv ℝ f x
        (EuclideanSpace.basisFun (Fin 3) ℝ j))) +
      physicalCutoffCommutatorMatrix eta Q x (f x) := by
  classical
  by_cases hx : x ∈ tsupport eta
  · simp only [spatialRealPrincipal, ← Finset.sum_add_distrib,
      ← add_apply, hcoeff x hx]
    simp only [physicalScalarSchwartzProduct_derivative, map_add, map_smul,
      Finset.sum_add_distrib, Finset.smul_sum, physicalCutoffCommutatorMatrix_apply,
      sum_apply, smul_apply]
    exact add_comm _ _
  · have hz : eta x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hd : fderiv ℝ eta x = 0 := fderiv_of_notMem_tsupport ℝ hx
    have hp (v : Spatial) : fderiv ℝ (physicalScalarSchwartzProduct eta f) x v = 0 := by
      rw [physicalScalarSchwartzProduct_derivative, hd, zero_apply, hz]
      simp only [zero_smul, add_zero]
    simp only [spatialRealPrincipal, hp, map_zero, Finset.sum_const_zero, zero_add, hz,
      zero_smul, physicalCutoffCommutatorMatrix_zero eta Q x hx,
      zero_apply, add_zero]

/-- The exact actual L² variable output of the compactly localized field. -/
theorem physicalVariableCutoff_ae
    (a Q : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (eta : 𝓢(Spatial, ℝ)) (f : 𝓢(Spatial, RealForm))
    (hcoeff : ∀ x ∈ tsupport eta, ∀ j : Fin 3,
      clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) + a j x = Q j x) :
    realVariableSchwartzOutput a 0 (physicalScalarSchwartzProduct eta f) =ᵐ[volume]
      fun x => eta x • (∑ j : Fin 3, Q j x (fderiv ℝ f x
        (EuclideanSpace.basisFun (Fin 3) ℝ j))) +
        physicalCutoffCommutatorMatrix eta Q x (f x) := by
  filter_upwards [realVariableSchwartzOutput_ae a 0 (physicalScalarSchwartzProduct eta f)]
    with x hx
  rw [hx]
  simp only [zero_apply, zero_apply, add_zero]
  exact physicalVariableCutoff_pointwise a Q eta f hcoeff x

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
