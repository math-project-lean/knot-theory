import KnotHolonomy.Dots.Development.FixedConeBridge.RealVariableWeakDistribution

/-!
# Actual physical Schwartz fields in the spatial H1 graph

The real physical embedding is applied pointwise to the original Schwartz
field.  Its genuine H1 lift has precisely the embedded value and the full
embedded variable-coefficient output, including every lower-order term.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function Filter Topology MeasureTheory
open scoped SchwartzMap LineDeriv InnerProductSpace ContDiff

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.FixedConeBridge
open SU2OneForm SpatialHessian

/-- The literal physical real embedding applied to the original Schwartz field. -/
def spatialPhysicalSchwartz (f : 𝓢(Spatial, RealForm)) : 𝓢(Spatial, ComplexForm) :=
  SchwartzMap.postcompCLM realEmbedding.toContinuousLinearMap f

@[simp] theorem spatialPhysicalSchwartz_apply
    (f : 𝓢(Spatial, RealForm)) (x : Spatial) :
    spatialPhysicalSchwartz f x = realEmbedding (f x) := rfl

theorem spatialPhysicalSchwartz_derivative (f : 𝓢(Spatial, RealForm)) (v : Spatial) :
    spatialPhysicalSchwartz (∂_{v} f) = ∂_{v} (spatialPhysicalSchwartz f) := by
  apply SchwartzMap.ext
  intro x
  simp only [spatialPhysicalSchwartz_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd : fderiv ℝ (spatialPhysicalSchwartz f) x =
      realEmbedding.toContinuousLinearMap.comp (fderiv ℝ f x) :=
    (realEmbedding.toContinuousLinearMap.hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv
  rw [hd]
  rfl

theorem spatialPhysicalSchwartz_toLp (f : 𝓢(Spatial, RealForm)) :
    (spatialPhysicalSchwartz f).toLp 2 volume = complexifyRealL2 (f.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(spatialPhysicalSchwartz f).coeFn_toLp 2 volume,
    complexifyRealL2_ae (f.toLp 2 volume), f.coeFn_toLp 2 volume] with x hl hr hf
  rw [hl, hr, hf]
  rfl

/-- The genuine H1 lift of the embedded original physical field. -/
def spatialPhysicalSchwartzLift (f : 𝓢(Spatial, RealForm)) : SpatialH1 :=
  EuclideanSchwartzCore.lift (spatialPhysicalSchwartz f)

theorem spatialPhysicalSchwartzLift_value (f : 𝓢(Spatial, RealForm)) :
    EuclideanDerivatives.value (spatialPhysicalSchwartzLift f) =
      complexifyRealL2 (f.toLp 2 volume) := by
  rw [spatialPhysicalSchwartzLift, EuclideanSchwartzCore.value_lift,
    spatialPhysicalSchwartz_toLp]

theorem spatialPhysicalSchwartzLift_principal (f : 𝓢(Spatial, RealForm)) :
    spatialH1Operator (spatialPhysicalSchwartzLift f) =
      complexifyRealL2 (spatialRealSchwartzOutput f) := by
  apply Lp.ext
  filter_upwards [spatialH1Operator_onSchwartz_ae (spatialPhysicalSchwartz f),
    complexifyRealL2_ae (spatialRealSchwartzOutput f),
    spatialRealSchwartzOutput_ae f] with x hl hr hf
  change spatialH1Operator (EuclideanSchwartzCore.lift (spatialPhysicalSchwartz f)) x = _
  rw [hl, hr, hf]
  have hd : fderiv ℝ (spatialPhysicalSchwartz f) x =
      realEmbedding.toContinuousLinearMap.comp (fderiv ℝ f x) :=
    (realEmbedding.toContinuousLinearMap.hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv
  simp only [spatialRealPrincipal, hd, ContinuousLinearMap.comp_apply, map_sum,
    spatialCoefficient]
  exact Finset.sum_congr rfl (fun j _ =>
    complexClifford_realEmbedding (EuclideanSpace.basisFun (Fin 3) ℝ j)
      (fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ j)))

theorem spatialPhysicalSchwartz_matrix
    (a : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (f : 𝓢(Spatial, RealForm)) :
    matrixL2Multiplier (complexifiedSchwartzCoefficient a).toBoundedContinuousFunction
      ((spatialPhysicalSchwartz f).toLp 2 volume) =
      complexifyRealL2 ((realMatrixSchwartzProduct a f).toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [matrixL2Multiplier_ae
      (complexifiedSchwartzCoefficient a).toBoundedContinuousFunction
      ((spatialPhysicalSchwartz f).toLp 2 volume),
    (spatialPhysicalSchwartz f).coeFn_toLp 2 volume,
    complexifyRealL2_ae ((realMatrixSchwartzProduct a f).toLp 2 volume),
    (realMatrixSchwartzProduct a f).coeFn_toLp 2 volume] with x hm hf he hp
  rw [hm, hf, he, hp, spatialPhysicalSchwartz_apply, realMatrixSchwartzProduct_apply]
  exact physicalCoefficientComplexification_embedding (a x) (f x)

/-- Exact actual output of the full variable H1 operator on the physical lift. -/
theorem spatialPhysicalSchwartzLift_variable
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (f : 𝓢(Spatial, RealForm)) :
    variableH1Operator
      (fun j => (complexifiedSchwartzCoefficient (a j)).toBoundedContinuousFunction)
      (complexifiedSchwartzCoefficient b).toBoundedContinuousFunction
      (spatialPhysicalSchwartzLift f) =
      complexifyRealL2 (realVariableSchwartzOutput a b f) := by
  simp only [variableH1Operator_apply, principalPerturbation_apply,
    spatialPhysicalSchwartzLift,
    EuclideanSchwartzCore.derivative_lift, EuclideanSchwartzCore.value_lift,
    ← spatialPhysicalSchwartz_derivative, spatialPhysicalSchwartz_matrix,
    realVariableSchwartzOutput, map_add, map_sum]
  rw [show spatialH1Operator (EuclideanSchwartzCore.lift (spatialPhysicalSchwartz f)) =
    complexifyRealL2 (spatialRealSchwartzOutput f) from spatialPhysicalSchwartzLift_principal f]

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
