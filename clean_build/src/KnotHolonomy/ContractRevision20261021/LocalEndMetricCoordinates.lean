import KnotHolonomy.ContractRevision20261021.LocalMetricMeasurability

/-!
The E21 coefficient measurability supplier for the actual full endomorphism
bundle used by the gauge group.  This is separate from the adjoint subbundle:
its normalized Frobenius inner product is preserved by the unitary
conjugations required by the ORIGINAL EndGeometry.  No new Raw admission
condition or analytic conclusion is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261021.LocalEndMetricCoordinates
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021.BorelTensorCoordinates
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261021.LocalMetricMeasurability

section FrobeniusConjugation
universe v w
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [CompleteSpace W]

/-- Literal unitary conjugation of the same continuous endomorphism,
viewed with its original normalized Frobenius norm. -/
def frobeniusUnitaryConjugate (U : V ≃ₗᵢ[ℂ] W) (A : ASDAdjoint.FrobeniusEnd V) :
    ASDAdjoint.FrobeniusEnd W :=
  U.conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd V A)

theorem frobeniusUnitaryConjugate_inner (U : V ≃ₗᵢ[ℂ] W)
    (A B : ASDAdjoint.FrobeniusEnd V) :
    inner ℂ (frobeniusUnitaryConjugate U A) (frobeniusUnitaryConjugate U B) =
      inner ℂ A B := by
  rw [ASDAdjoint.FrobeniusEnd.inner_eq_trace,
    ASDAdjoint.FrobeniusEnd.inner_eq_trace]
  have hc :
      (((ASDAdjoint.FrobeniusEnd.toEnd W (frobeniusUnitaryConjugate U A)).adjoint).comp
        (ASDAdjoint.FrobeniusEnd.toEnd W (frobeniusUnitaryConjugate U B))).toLinearMap =
      U.toLinearEquiv.conj
        (((ASDAdjoint.FrobeniusEnd.toEnd V A).adjoint).comp
          (ASDAdjoint.FrobeniusEnd.toEnd V B)).toLinearMap := by
    change ((star (U.conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd V A))) *
      U.conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd V B)).toLinearMap = _
    rw [← map_star, ← map_mul]
    ext x
    rfl
  rw [hc, LinearMap.trace_conj']

theorem frobeniusUnitaryConjugate_real_inner (U : V ≃ₗᵢ[ℂ] W)
    (A B : ASDAdjoint.FrobeniusEnd V) :
    inner ℝ (frobeniusUnitaryConjugate U A) (frobeniusUnitaryConjugate U B) =
      inner ℝ A B := by
  change (inner ℂ (frobeniusUnitaryConjugate U A)
    (frobeniusUnitaryConjugate U B)).re = (inner ℂ A B).re
  rw [frobeniusUnitaryConjugate_inner]

theorem frobeniusUnitaryConjugate_norm (U : V ≃ₗᵢ[ℂ] W)
    (A : ASDAdjoint.FrobeniusEnd V) :
    ‖frobeniusUnitaryConjugate U A‖ = ‖A‖ := by
  have h := frobeniusUnitaryConjugate_real_inner U A A
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end FrobeniusConjugation

section ActualEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open ASDSectors ASDWeightedGauge
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E)

theorem endChart_eq_unitaryConjugation (a q : ASDGeometry.Complement G) :
    letI := H.fiberBundle; letI := H.vectorBundle
    ∀ (hq : q ∈ (trivializationAt EndModel (EndFiber E) a).baseSet)
      (T : EndFiber E q),
      (trivializationAt EndModel (EndFiber E) a).continuousLinearEquivAt ℝ q hq T =
        frobeniusUnitaryConjugate (H.unitaryFrame a q hq) T := by
  letI := H.fiberBundle; letI := H.vectorBundle
  intro hq T
  change ASDAdjoint.FrobeniusEnd.toEnd SU2Model
      ((trivializationAt EndModel (EndFiber E) a).continuousLinearEquivAt ℝ q hq T) =
    ASDAdjoint.FrobeniusEnd.toEnd SU2Model
      (frobeniusUnitaryConjugate (H.unitaryFrame a q hq) T)
  rw [H.frame_conjugation]
  ext x
  rfl

/-- Every actual fixed endomorphism chart preserves the same physical
normalized trace pairing, including the non-skew gauge directions. -/
theorem endContinuousLinearEquivAt_inner (a q : ASDGeometry.Complement G) :
    letI := H.fiberBundle; letI := H.vectorBundle
    ∀ (hq : q ∈ (trivializationAt EndModel (EndFiber E) a).baseSet)
      (T S : EndFiber E q),
      inner ℝ ((trivializationAt EndModel (EndFiber E) a).continuousLinearEquivAt ℝ q hq T)
        ((trivializationAt EndModel (EndFiber E) a).continuousLinearEquivAt ℝ q hq S) =
      inner ℝ T S := by
  letI := H.fiberBundle; letI := H.vectorBundle
  intro hq T S
  rw [endChart_eq_unitaryConjugation E H a q hq T,
    endChart_eq_unitaryConjugation E H a q hq S]
  exact frobeniusUnitaryConjugate_real_inner (H.unitaryFrame a q hq) T S

variable {r : ℕ} (b : Module.Basis (Fin r) ℝ EndModel)

theorem fixedEndFiberGram_constant (a q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (hq : q ∈ nativeTensorChartBase (n := 4) EndModel (V := EndFiber E) a),
      basisFiberGram (fixedFiberBasis EndModel b a q hq) = basisFiberGram b := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro hq
  ext i j
  simp only [basisFiberGram, LinearMap.BilinForm.toMatrix_apply,
    fixedFiberBasis, Module.Basis.map_apply]
  change inner ℝ
      (((trivializationAt EndModel (EndFiber E) a).continuousLinearEquivAt ℝ q hq.2).symm
        (b i))
      (((trivializationAt EndModel (EndFiber E) a).continuousLinearEquivAt ℝ q hq.2).symm
        (b j)) = inner ℝ (b i) (b j)
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (endContinuousLinearEquivAt_inner E H a q hq.2
      (((trivializationAt EndModel (EndFiber E) a).continuousLinearEquivAt ℝ q hq.2).symm
        (b i))
      (((trivializationAt EndModel (EndFiber E) a).continuousLinearEquivAt ℝ q hq.2).symm
        (b j))).symm

/-- EndGeometry supplies the generic fiber-Gram premise for every Raw,
every actual gauge-bundle tensor, and every legal joint Borel selection. -/
theorem selectedEndMetricTensorCoefficient_measurable :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ∀ (g : ASDGeometry.Metric G)
      (C : CountableJointCover (n := 4) EndModel (V := EndFiber E))
      (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := EndFiber E) p),
      CovariantSobolev.SmoothTensor EndModel T →
        Measurable (selectedMetricTensorCoefficient EndModel g b C T) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g C p T hT
  apply selectedMetricTensorCoefficient_measurable_of_fixed_fiber_gram
    EndModel g b C (basisFiberGram b) _ T hT
  intro k x hx
  exact fixedEndFiberGram_constant E H b (C.anchor k) x hx

end ActualEnd

#print axioms frobeniusUnitaryConjugate_inner
#print axioms frobeniusUnitaryConjugate_norm
#print axioms endContinuousLinearEquivAt_inner
#print axioms fixedEndFiberGram_constant
#print axioms selectedEndMetricTensorCoefficient_measurable

end KnotHolonomy.ContractRevision20261021.LocalEndMetricCoordinates
