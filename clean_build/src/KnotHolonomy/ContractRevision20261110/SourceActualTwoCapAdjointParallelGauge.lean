import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapFrameConnection

/-!
Actual SU(2) parallel transport, in the SAME trace-Hilbert adjoint model.
Smoothness is proved as an operator-valued assertion from literal matrix
entries. The parallel equation is obtained by differentiating actual
conjugation and the actual inverse, at a point; no global smooth extension
of a local phase, logarithm, or gauge is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapAdjointParallelGauge
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeAdjointModelIdentification NativeProductEndHilbertConnection
open NativeCoverCoefficientCurvature
open SourceActualTwoCapFrameConnection

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
local instance : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

def actualMatrixColumn (j : Fin 2) : Matrix2 →L[ℝ] SU2Model :=
  LinearMap.toContinuousLinearMap {
    toFun A := WithLp.toLp 2 (fun i => A i j)
    map_add' A B := by ext i; rfl
    map_smul' r A := by ext i; rfl }

def actualMatrixHilbertRetraction : Matrix2 →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
  nativeEndHilbertReadout.comp ((actualMatrixColumn 0).prod (actualMatrixColumn 1))

theorem actualMatrixHilbertRetraction_toMatrix (p : SU2HilbertTrace.HilbertSU2) :
    actualMatrixHilbertRetraction (SU2HilbertTrace.toMatrix p) = p := by
  obtain ⟨A,rfl⟩ := nativeHilbertIsometry.surjective p
  change actualMatrixHilbertRetraction (SU2HilbertTrace.toMatrix (nativeHilbertEquiv A)) =
    nativeHilbertEquiv A
  rw [toMatrix_nativeHilbertEquiv]
  exact nativeEndHilbertReadout_model A

/-- Matrix multiplication retains the existing Elementwise norm.
Finite-dimensional linear continuity supplies the bounded operators. -/
def actualMatrixLeftOperator : Matrix2 →L[ℝ] (Matrix2 →L[ℝ] Matrix2) :=
  LinearMap.toContinuousLinearMap {
    toFun A := (mulLeftLinearMap (Fin 2) ℝ A).toContinuousLinearMap
    map_add' A B := by
      apply ContinuousLinearMap.ext
      intro X
      exact add_mul A B X
    map_smul' r A := by
      apply ContinuousLinearMap.ext
      intro X
      exact smul_mul_assoc r A X }

def actualMatrixRightOperator : Matrix2 →L[ℝ] (Matrix2 →L[ℝ] Matrix2) :=
  LinearMap.toContinuousLinearMap {
    toFun A := (mulRightLinearMap (Fin 2) ℝ A).toContinuousLinearMap
    map_add' A B := by
      apply ContinuousLinearMap.ext
      intro X
      exact mul_add X A B
    map_smul' r A := by
      apply ContinuousLinearMap.ext
      intro X
      exact mul_smul_comm r X A }

def actualHilbertConjugationOperator (G Q : Matrix2) :
    SU2HilbertTrace.HilbertSU2 →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
  actualMatrixHilbertRetraction.comp
    ((actualMatrixRightOperator Q).comp
      ((actualMatrixLeftOperator G).comp SU2HilbertTrace.toMatrix))

theorem actualHilbertConjugationOperator_apply (G Q : Matrix2)
    (p : SU2HilbertTrace.HilbertSU2) :
    actualHilbertConjugationOperator G Q p =
      actualMatrixHilbertRetraction (G * SU2HilbertTrace.toMatrix p * Q) := rfl

theorem actualHilbertConjugationOperator_unitary (g : SU2)
    (p : SU2HilbertTrace.HilbertSU2) :
    actualHilbertConjugationOperator (g : Matrix2) ((g⁻¹ : SU2) : Matrix2) p =
      SU2HilbertTrace.gaugeIsometry g p := by
  rw [actualHilbertConjugationOperator_apply,←SU2HilbertTrace.toMatrix_gaugeLinear]
  exact actualMatrixHilbertRetraction_toMatrix _

theorem actualHilbertConjugationOperator_contDiff :
    ContDiff ℝ ∞ (fun p : Matrix2 × Matrix2 => actualHilbertConjugationOperator p.1 p.2) := by
  have hL : ContDiff ℝ ∞ (fun p : Matrix2 × Matrix2 => actualMatrixLeftOperator p.1) :=
    actualMatrixLeftOperator.contDiff.comp contDiff_fst
  have hR : ContDiff ℝ ∞ (fun p : Matrix2 × Matrix2 => actualMatrixRightOperator p.2) :=
    actualMatrixRightOperator.contDiff.comp contDiff_snd
  exact contDiff_const.clm_comp (hR.clm_comp (hL.clm_comp contDiff_const))

def actualModelGaugeIsometry (g : SU2) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  nativeHilbertIsometry.trans ((SU2HilbertTrace.gaugeIsometry g).trans nativeHilbertIsometry.symm)

def actualModelGaugeOperator (g : SU2) : ModelEnd :=
  (actualModelGaugeIsometry g).toContinuousLinearEquiv.toContinuousLinearMap

theorem actualModelGaugeOperator_apply (g : SU2) (A : AdjointModel) :
    actualModelGaugeOperator g A =
      nativeHilbertIsometry.symm (SU2HilbertTrace.gaugeIsometry g (nativeHilbertIsometry A)) := rfl

theorem actualModelGaugeOperator_norm (g : SU2) (A : AdjointModel) :
    ‖actualModelGaugeOperator g A‖ = ‖A‖ := (actualModelGaugeIsometry g).norm_map A

theorem actualModelGaugeOperator_one (A : AdjointModel) : actualModelGaugeOperator 1 A = A := by
  simp only [actualModelGaugeOperator_apply,SU2HilbertTrace.gaugeIsometry_apply,
    SU2HilbertTrace.gaugeLinear_one,LinearIsometryEquiv.symm_apply_apply]

theorem actualModelGaugeOperator_mul (g h : SU2) (A : AdjointModel) :
    actualModelGaugeOperator (g*h) A = actualModelGaugeOperator g (actualModelGaugeOperator h A) := by
  simp only [actualModelGaugeOperator_apply,SU2HilbertTrace.gaugeIsometry_apply,
    SU2HilbertTrace.gaugeLinear_mul,LinearIsometryEquiv.apply_symm_apply]

theorem actualModelGaugeOperator_left_inverse (g : SU2) (A : AdjointModel) :
    actualModelGaugeOperator g⁻¹ (actualModelGaugeOperator g A) = A := by
  rw [←actualModelGaugeOperator_mul,inv_mul_cancel,actualModelGaugeOperator_one]

theorem actualModelGaugeOperator_right_inverse (g : SU2) (A : AdjointModel) :
    actualModelGaugeOperator g (actualModelGaugeOperator g⁻¹ A) = A := by
  rw [←actualModelGaugeOperator_mul,mul_inv_cancel,actualModelGaugeOperator_one]

def actualMatrixModelConjugationOperator (G Q : Matrix2) : ModelEnd :=
  nativeHilbertIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((actualHilbertConjugationOperator G Q).comp
      nativeHilbertIsometry.toContinuousLinearEquiv.toContinuousLinearMap)

theorem actualModelGaugeOperator_matrix (g : SU2) :
    actualModelGaugeOperator g = actualMatrixModelConjugationOperator (g : Matrix2) ((g⁻¹ : SU2) : Matrix2) := by
  apply ContinuousLinearMap.ext
  intro A
  change nativeHilbertIsometry.symm (SU2HilbertTrace.gaugeIsometry g (nativeHilbertIsometry A)) =
    nativeHilbertIsometry.symm (actualHilbertConjugationOperator (g : Matrix2) ((g⁻¹ : SU2) : Matrix2)
      (nativeHilbertIsometry A))
  rw [actualHilbertConjugationOperator_unitary]

theorem actualMatrixModelConjugationOperator_contDiff :
    ContDiff ℝ ∞ (fun p : Matrix2 × Matrix2 => actualMatrixModelConjugationOperator p.1 p.2) :=
  contDiff_const.clm_comp (actualHilbertConjugationOperator_contDiff.clm_comp contDiff_const)

section Manifold
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem actualModelGaugeOperator_contMDiffAt (g : M → SU2) {p : M}
    (hg : ContMDiffAt I 𝓘(ℝ,Matrix2) ∞ (fun q => (g q : Matrix2)) p) :
    ContMDiffAt I 𝓘(ℝ,ModelEnd) ∞ (fun q => actualModelGaugeOperator (g q)) p := by
  have hi : ContMDiffAt I 𝓘(ℝ,Matrix2) ∞ (fun q => (((g q)⁻¹ : SU2) : Matrix2)) p :=
    matrix_conjTranspose_contDiff.contDiffAt.comp_contMDiffAt hg
  have hs := actualMatrixModelConjugationOperator_contDiff.contDiffAt.comp_contMDiffAt
    (hg.prodMk_space hi)
  apply hs.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun q => actualModelGaugeOperator_matrix (g q))

variable [I.Boundaryless]

/-- Full matrix parallelism implies actual adjoint parallelism by the
genuine derivative of conjugation. The only derivative input is the
displayed full matrix equation at this same point and tangent. -/
theorem actualHilbertGauge_parallel (g : M → SU2) {p : M}
    (hg : MDifferentiableAt I 𝓘(ℝ,Matrix2) (fun q => (g q : Matrix2)) p)
    (B : su2) (v : TangentSpace I p)
    (hparallel : mvfderiv I (fun q => (g q : Matrix2)) p v + (B : Matrix2)*(g p : Matrix2) = 0)
    (A : SU2HilbertTrace.HilbertSU2) :
    mvfderiv I (fun q => SU2HilbertTrace.gaugeIsometry (g q) A) p v +
      SU2HilbertTrace.adjoint B (SU2HilbertTrace.gaugeIsometry (g p) A) = 0 := by
  let G : Matrix2 := g p
  let Q : Matrix2 := ((g p)⁻¹ : SU2)
  let Gu := mvfderiv I (fun q => (g q : Matrix2)) p v
  let Phi := SU2HilbertTrace.toMatrix A
  have hQG : Q*G=1 := by
    change (((g p)⁻¹ * g p : SU2) : Matrix2) = 1
    simp
  have hGQ : G*Q=1 := by
    change ((g p * (g p)⁻¹ : SU2) : Matrix2) = 1
    simp
  have hGu : Gu = -((B : Matrix2)*G) := eq_neg_of_add_eq_zero_left hparallel
  have hcoef : G*(0 : Matrix2)*Q - Gu*Q = (B : Matrix2) := by
    rw [hGu,mul_zero,zero_mul,zero_sub,neg_mul,neg_neg,mul_assoc,hGQ,mul_one]
  have hσ : MDifferentiableAt I 𝓘(ℝ,SU2HilbertTrace.HilbertSU2)
      (fun q => SU2HilbertTrace.gaugeIsometry (g q) A) p :=
    hilbertGauge_mdifferentiableAt I g (fun _ => A) hg mdifferentiableAt_const
  have hread := congrArg (fun L => L v)
    (KnotHolonomy.Dots.Development.GaugeGeometry.clm_mvfderiv_comp I SU2HilbertTrace.toMatrix hσ)
  change mvfderiv I (fun q => SU2HilbertTrace.toMatrix (SU2HilbertTrace.gaugeIsometry (g q) A)) p v =
    SU2HilbertTrace.toMatrix (mvfderiv I (fun q => SU2HilbertTrace.gaugeIsometry (g q) A) p v) at hread
  have hfun : (fun q => SU2HilbertTrace.toMatrix (SU2HilbertTrace.gaugeIsometry (g q) A)) =
      fun q => (g q : Matrix2)*Phi*((g q)⁻¹ : SU2) := by
    funext q
    exact SU2HilbertTrace.toMatrix_gaugeLinear (g q) A
  have hi := su2Inverse_mdifferentiableAt I g hg
  have hconstant : MDifferentiableAt I 𝓘(ℝ,Matrix2) (fun _ : M => Phi) p := mdifferentiableAt_const
  have hd : mvfderiv I (fun q => (g q : Matrix2)*Phi*((g q)⁻¹ : SU2)) p v =
      (Gu*Phi + G*0)*Q + (G*Phi)*(-(Q*Gu*Q)) := by
    rw [matrix_mvfderiv_mul_apply I v (matrix_mdifferentiableAt_mul I hg hconstant) hi,
      matrix_mvfderiv_mul_apply I v hg hconstant,su2Inverse_mvfderiv_apply I g v hg,mvfderiv_const]
    rfl
  apply SU2HilbertTrace.toActual.injective
  apply Subtype.ext
  change SU2HilbertTrace.toMatrix
    (mvfderiv I (fun q => SU2HilbertTrace.gaugeIsometry (g q) A) p v +
      SU2HilbertTrace.adjoint B (SU2HilbertTrace.gaugeIsometry (g p) A)) =
    SU2HilbertTrace.toMatrix 0
  rw [map_add,map_zero,SU2HilbertTrace.toMatrix_adjoint,←hread,hfun,hd,
    SU2HilbertTrace.gaugeIsometry_apply,SU2HilbertTrace.toMatrix_gaugeLinear]
  have ha := adjoint_covariance_algebra G Q Gu (0 : Matrix2) Phi (0 : Matrix2) hQG
  rw [hcoef] at ha
  simpa only [mul_zero,zero_mul,sub_zero,zero_sub,add_zero] using ha

theorem actualModelGauge_parallel (g : M → SU2) {p : M}
    (hg : MDifferentiableAt I 𝓘(ℝ,Matrix2) (fun q => (g q : Matrix2)) p)
    (B : su2) (v : TangentSpace I p)
    (hparallel : mvfderiv I (fun q => (g q : Matrix2)) p v + (B : Matrix2)*(g p : Matrix2) = 0)
    (A : AdjointModel) :
    mvfderiv I (fun q => actualModelGaugeOperator (g q) A) p v +
      actualEndModelCoefficient B (actualModelGaugeOperator (g p) A) = 0 := by
  let J := nativeHilbertIsometry
  let L := J.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hh := actualHilbertGauge_parallel I g hg B v hparallel (J A)
  have hσ := hilbertGauge_mdifferentiableAt I g (fun _ => J A) hg mdifferentiableAt_const
  have hd := congrArg (fun Q => Q v)
    (KnotHolonomy.Dots.Development.GaugeGeometry.clm_mvfderiv_comp I L hσ)
  change mvfderiv I (fun q => actualModelGaugeOperator (g q) A) p v =
    J.symm (mvfderiv I (fun q => SU2HilbertTrace.gaugeIsometry (g q) (J A)) p v) at hd
  rw [hd]
  change J.symm (mvfderiv I (fun q => SU2HilbertTrace.gaugeIsometry (g q) (J A)) p v) +
    J.symm (SU2HilbertTrace.adjoint B (J (J.symm (SU2HilbertTrace.gaugeIsometry (g p) (J A))))) = 0
  rw [LinearIsometryEquiv.apply_symm_apply,←map_add,hh,map_zero]

end Manifold

#print axioms actualModelGaugeOperator_contMDiffAt
#print axioms actualHilbertGauge_parallel
#print axioms actualModelGauge_parallel
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapAdjointParallelGauge
