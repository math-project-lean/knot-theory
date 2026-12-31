import KnotHolonomy.Dots.Development.SingularAnalysis.SU2ConnectionPerturbation
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeCoordinateCurvature

/-!
# The coupled operator is the literal native connection formula on a smooth core

An actual L4 coefficient A need not be smooth. The native formula requires only a
smooth section, and is used only on genuine Schwartz fields. The H1 extension is
owned by the proved weak derivative plus Holder construction, never by applying a
native totalized derivative to L2 equivalence classes.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise SchwartzMap
open KnotHolonomy.Analysis.SU2AngularConnection

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open SU2HilbertTrace

attribute [local instance] LieRing.ofAssociativeRing
local instance nativeCoreModule : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

private theorem realRecovery_vec (a b c d : SU2ComplexCoefficient.Color) :
    realRecovery (WithLp.toLp 2 ![a, b, c, d]) = WithLp.toLp 2
      ![SU2ComplexCoefficient.realRecovery a, SU2ComplexCoefficient.realRecovery b,
        SU2ComplexCoefficient.realRecovery c, SU2ComplexCoefficient.realRecovery d] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- Literal real-valued component rows of the actual derivative tensor. -/
theorem realApplyDerivative_components (L : Base →L[ℝ] RealForm) :
    realApplyDerivative L = WithLp.toLp 2
      ![-(L (direction 0) 0) - L (direction 1) 1 - L (direction 2) 2 - L (direction 3) 3,
        L (direction 0) 1 - L (direction 1) 0 + L (direction 2) 3 - L (direction 3) 2,
        L (direction 0) 2 - L (direction 2) 0 + L (direction 3) 1 - L (direction 1) 3,
        L (direction 0) 3 - L (direction 3) 0 + L (direction 1) 2 - L (direction 2) 1] := by
  have he (v : RealForm) (j : Fin 4) :
      (realEmbedding.toContinuousLinearMap v) j = SU2ComplexCoefficient.realEmbedding (v j) := rfl
  rw [realApplyDerivative, applyDerivative_components, realRecovery_vec]
  simp only [ContinuousLinearMap.comp_apply, he, map_sub, map_add, map_neg]
  simp only [SU2ComplexCoefficient.realRecovery_apply, SU2ComplexCoefficient.realEmbedding_apply,
    SU2ComplexCoefficient.realRecover_realEmbed]

/-- The actual original-su(2) component section map. -/
def actualComponent (j : Fin 4) : RealForm →L[ℝ] su2 :=
  toActual.toContinuousLinearMap.comp (PiLp.proj 2 (fun _ : Fin 4 => HilbertSU2) j)

@[simp] theorem actualComponent_coe (j : Fin 4) (a : RealForm) :
    (actualComponent j a : Matrix2) = toMatrix (a j) := rfl

private def componentMatrix (j : Fin 4) : RealForm →L[ℝ] Matrix2 :=
  SU2Coordinates.inclusion.comp (actualComponent j)

/-- Actual matrix Frechet derivative of each real coefficient section. -/
theorem component_matrix_fderiv (a : 𝓢(Base, RealForm)) (j : Fin 4) (p u : Base) :
    fderiv ℝ (fun q => (actualComponent j (a q) : Matrix2)) p u = toMatrix (fderiv ℝ a p u j) := by
  exact congrArg (fun L : Base →L[ℝ] Matrix2 => L u)
    (((componentMatrix j).hasFDerivAt.comp p (a.hasFDerivAt p)).fderiv)

/-- The existing native adjoint connection, evaluated on an actual smooth component section. -/
def nativeEntry (A : RealL4) (a : 𝓢(Base, RealForm)) (p : Base) (i j : Fin 4) : Matrix2 :=
  (GaugeGeometry.coordinateNativeDerivative (connectionField A) (connectionField_mem_su2 A)
    (fun q => actualComponent j (a q)) p (direction i) : Matrix2)

/-- No differentiability of the L4 input A is used; only the Schwartz section is differentiated. -/
theorem nativeEntry_formula (A : RealL4) (a : 𝓢(Base, RealForm)) (p : Base) (i j : Fin 4) :
    nativeEntry A a p i j = toMatrix (fderiv ℝ a p (direction i) j) +
      (toMatrix (A p i) * toMatrix (a p j) - toMatrix (a p j) * toMatrix (A p i)) := by
  have hs : DifferentiableAt ℝ (fun q => actualComponent j (a q)) p :=
    (actualComponent j).differentiableAt.comp p a.differentiableAt
  rw [nativeEntry, GaugeGeometry.coordinateNativeDerivative_matrix_apply _ _ _ _ _ hs]
  rw [GaugeGeometry.adjointCovariantDerivative, component_matrix_fderiv, connectionField_basis]
  rfl

/-- Literal normalized Coulomb/selfdual rows assembled from the existing native derivative. -/
def nativeRows (A : RealL4) (a : 𝓢(Base, RealForm)) (p : Base) : Fin 4 → Matrix2 :=
  ![-nativeEntry A a p 0 0 - nativeEntry A a p 1 1 - nativeEntry A a p 2 2 - nativeEntry A a p 3 3,
    nativeEntry A a p 0 1 - nativeEntry A a p 1 0 + nativeEntry A a p 2 3 - nativeEntry A a p 3 2,
    nativeEntry A a p 0 2 - nativeEntry A a p 2 0 + nativeEntry A a p 3 1 - nativeEntry A a p 1 3,
    nativeEntry A a p 0 3 - nativeEntry A a p 3 0 + nativeEntry A a p 1 2 - nativeEntry A a p 2 1]

/-- Pointwise matrix identity connecting all signs and all sixteen actual commutators. -/
theorem nativeRows_formula (A : RealL4) (a : 𝓢(Base, RealForm)) (p : Base) :
    (fun j => toMatrix ((realApplyDerivative (fderiv ℝ a p) + connectionBlock (A p) (a p)) j)) =
      nativeRows A a p := by
  funext j
  fin_cases j <;>
    simp [realApplyDerivative_components, connectionBlock, nativeRows, nativeEntry_formula,
      SU2HolderBracket.bracket_matrix, map_add, map_sub, map_neg,
      -SU2HolderBracket.bracket_apply, -SU2HilbertTrace.adjoint_apply,
      -SU2HilbertTrace.toMatrix_apply] <;> abel

/-- The genuine H1 coupled operator agrees with the literal native first-order formula on real Schwartz fields. -/
theorem coupledOperator_native_core_ae (A : RealL4) (a : 𝓢(Base, RealForm)) :
    ∀ᵐ x ∂volume, ∀ j : Fin 4,
      toMatrix (coupledOperator A (physicalSchwartz a) x j) = nativeRows A a x j := by
  filter_upwards [physicalFlatOperator_onSchwartz_ae a,
    perturbation_ae_value A (physicalSchwartz a),
    Lp.coeFn_add (physicalFlatOperator (physicalSchwartz a)) (perturbation A (physicalSchwartz a)),
    a.coeFn_toLp 2 volume] with x hd hp hs ha
  rw [physicalValue_physicalSchwartz] at hp
  rw [ha] at hp
  intro j
  rw [coupledOperator_apply, hs]
  change toMatrix ((physicalFlatOperator (physicalSchwartz a) x + perturbation A (physicalSchwartz a) x) j) = _
  rw [hd, hp]
  exact congrFun (nativeRows_formula A a x) j

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
