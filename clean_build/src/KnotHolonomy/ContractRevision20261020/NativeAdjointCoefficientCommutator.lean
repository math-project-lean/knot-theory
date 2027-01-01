import KnotHolonomy.ContractRevision20261020.NativeUniformCommutatorBound
import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricBases

/-! The actual preferred adjoint frame has one fixed model Gram matrix,
because every permitted frame is the prescribed unitary conjugation isometry.
Consequently its metric-adjusted commutator is one fixed continuous bilinear
coordinate operation. No measurable preferred-frame selection is assumed. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace
  Matrix MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeAdjointCoefficientCommutator
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev
open NativeWeakCurvatureConstruction NativeUniformCommutatorBound NativeAdjointChartIsometry
open NativeMetricCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)

def modelGram : Matrix (Fin r) (Fin r) ℝ := Matrix.gram ℝ b

theorem modelGram_posDef : (modelGram b).PosDef :=
  Matrix.posDef_gram_of_linearIndependent b.linearIndependent

theorem modelGram_sqrt_isUnit : IsUnit (CFC.sqrt (modelGram b)) :=
  (CFC.isUnit_sqrt_iff _ (modelGram_posDef b).posSemidef.nonneg).mpr
    (modelGram_posDef b).isUnit

/-- One fixed coefficient equivalence on the original trace-Hilbert model. -/
def modelMetricCoordinates : AdjointModel ≃L[ℝ] (Fin r → ℝ) :=
  (b.equivFun.trans (Matrix.toLinearEquiv' (CFC.sqrt (modelGram b))
    (modelGram_sqrt_isUnit b).invertible)).toContinuousLinearEquiv

theorem modelMetricCoordinates_apply (A : AdjointModel) (i : Fin r) :
    modelMetricCoordinates b A i =
      ∑ j : Fin r, CFC.sqrt (modelGram b) i j * b.repr A j := rfl

/-- The actual native endomorphism commutator, expressed in that same fixed
coefficient equivalence. Both operands use the same equivalence. -/
def modelCoefficientCommutator (a c : Fin r → ℝ) : Fin r → ℝ :=
  modelMetricCoordinates b (actualCommutator SU2Model
    ((modelMetricCoordinates b).symm a) ((modelMetricCoordinates b).symm c))

theorem modelCoefficientCommutator_continuous :
    Continuous (fun p : (Fin r → ℝ) × (Fin r → ℝ) =>
      modelCoefficientCommutator b p.1 p.2) := by
  change Continuous (fun p : (Fin r → ℝ) × (Fin r → ℝ) =>
    modelMetricCoordinates b (commutatorContinuous SU2Model
      ((modelMetricCoordinates b).symm p.1) ((modelMetricCoordinates b).symm p.2)))
  fun_prop

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- The originally defined preferred-frame Gram matrix is literally constant
in the base point for the actual adjoint geometry. -/
theorem nativeFiberGram_constant (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    fiberGram AdjointModel (V := Fiber E) b q = modelGram b := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  ext i j
  change inner ℝ ((fiberCoordinates AdjointModel (V := Fiber E) q).symm (b i))
      ((fiberCoordinates AdjointModel (V := Fiber E) q).symm (b j)) = inner ℝ (b i) (b j)
  have hq := mem_baseSet_trivializationAt AdjointModel (Fiber E) q
  simpa only [fiberCoordinates, ContinuousLinearEquiv.apply_symm_apply] using
    (continuousLinearEquivAt_inner E J q q hq
      ((fiberCoordinates AdjointModel (V := Fiber E) q).symm (b i))
      ((fiberCoordinates AdjointModel (V := Fiber E) q).symm (b j))).symm

/-- Exact identification of every original metric fiber coefficient with
the same fixed model coefficient map after the actual preferred chart. -/
theorem nativeMetricFiberCoefficient_eq_model (q : ASDGeometry.Complement G)
    (T : Fiber E q) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    metricFiberCoefficient AdjointModel b q T =
      modelMetricCoordinates b (fiberCoordinates AdjointModel (V := Fiber E) q T) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  funext i
  unfold metricFiberCoefficient
  rw [nativeFiberGram_constant b E J q]
  rfl

/-- Exact commutator covariance in the ORIGINAL metric coefficient array.
Its coordinate polynomial is independent of the chosen base point. -/
theorem nativeMetricFiberCoefficient_commutator (q : ASDGeometry.Complement G)
    (A B : Fiber E q) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    metricFiberCoefficient AdjointModel (V := Fiber E) b q
      (actualCommutator (E.Fiber q) A B) =
      modelCoefficientCommutator b
        (metricFiberCoefficient AdjointModel b q A)
        (metricFiberCoefficient AdjointModel b q B) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  rw [nativeMetricFiberCoefficient_eq_model b E J q,
    nativeMetricFiberCoefficient_eq_model b E J q A,
    nativeMetricFiberCoefficient_eq_model b E J q B]
  unfold modelCoefficientCommutator
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  congr 1
  exact chart_actualCommutator E J q q
    (mem_baseSet_trivializationAt AdjointModel (Fiber E) q) A B

#print axioms nativeFiberGram_constant
#print axioms nativeMetricFiberCoefficient_commutator
#print axioms modelCoefficientCommutator_continuous

end KnotHolonomy.ContractRevision20261020.NativeAdjointCoefficientCommutator
