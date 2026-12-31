import KnotHolonomy.Dots.Development.FixedConeBridge.VariableMollifierGraph
import KnotHolonomy.Dots.Development.FixedConeBridge.RealVariableWeakDistribution
import KnotHolonomy.Dots.Development.EuclideanDirac.NormalizedMollifier
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Actual weak H¹ regularity for a small variable principal perturbation

The coefficient hypothesis is the literal sum of sup operator norms of the
three matrix principal perturbations.  The existing variable graph estimate
and genuine Friedrichs graph approximation imply closedness of the H¹ graph
and first regularity for an arbitrary L² distributional pair.  No H¹ membership,
elliptic estimate, graph density, or compactness certificate is an input.

This is a Euclidean analytic helper for the native exterior compactness proof.
Its small principal hypothesis still has to be supplied by a normalized native
chart and coefficient localization before it gives native exterior regularity.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

open Set Function Filter Topology MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv NNReal

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.FixedConeBridge
open SU2OneForm SpatialHessian

/-- The actual value/output pair for the previously defined variable spatial
operator, on the original Bessel H¹ carrier. -/
def spatialVariableGraph (a : Fin 3 → MatrixCoefficient) (b : MatrixCoefficient) :
    SpatialH1 →L[ℂ] SpatialL2 × SpatialL2 :=
  EuclideanDerivatives.value.prod (variableH1Operator a b)

@[simp] theorem spatialVariableGraph_apply (a : Fin 3 → MatrixCoefficient)
    (b : MatrixCoefficient) (v : SpatialH1) :
    spatialVariableGraph a b v = (EuclideanDerivatives.value v, variableH1Operator a b v) := rfl

/-- The displayed finite graph constant includes the Fourier normalization
and the actual principal and zeroth coefficient norms. -/
def spatialSmallPrincipalGraphConstant (a : Fin 3 → MatrixCoefficient)
    (b : MatrixCoefficient) : ℝ :=
  ((1 + (2 * Real.pi)⁻¹ * ‖b‖) + (2 * Real.pi)⁻¹) / (1 - principalSize a)

theorem spatialSmallPrincipalGraphConstant_pos (a : Fin 3 → MatrixCoefficient)
    (b : MatrixCoefficient) (ha : principalSize a < 1) :
    0 < spatialSmallPrincipalGraphConstant a b := by
  unfold spatialSmallPrincipalGraphConstant
  apply div_pos
  · positivity
  · exact sub_pos.mpr ha

/-- The proved variable graph estimate is a genuine lower bound for the
actual graph map; this does not yet assert compactness. -/
theorem spatialVariableGraph_bound (a : Fin 3 → MatrixCoefficient)
    (b : MatrixCoefficient) (ha : principalSize a < 1) (v : SpatialH1) :
    ‖v‖ ≤ spatialSmallPrincipalGraphConstant a b * ‖spatialVariableGraph a b v‖ := by
  have hvalue : ‖EuclideanDerivatives.value v‖ ≤ ‖spatialVariableGraph a b v‖ :=
    le_max_left _ _
  have houtput : ‖variableH1Operator a b v‖ ≤ ‖spatialVariableGraph a b v‖ :=
    le_max_right _ _
  calc
    _ ≤ ((1 + (2 * Real.pi)⁻¹ * ‖b‖) * ‖EuclideanDerivatives.value v‖ +
        (2 * Real.pi)⁻¹ * ‖variableH1Operator a b v‖) / (1 - principalSize a) :=
      variable_graph_estimate a b ha v
    _ ≤ ((1 + (2 * Real.pi)⁻¹ * ‖b‖) * ‖spatialVariableGraph a b v‖ +
        (2 * Real.pi)⁻¹ * ‖spatialVariableGraph a b v‖) / (1 - principalSize a) := by
      gcongr
    _ = _ := by unfold spatialSmallPrincipalGraphConstant; ring

/-- Completeness of the actual Bessel carrier and the proved graph estimate
make the value/output range closed. -/
theorem spatialVariableGraph_isClosed_range (a : Fin 3 → MatrixCoefficient)
    (b : MatrixCoefficient) (ha : principalSize a < 1) :
    IsClosed (Set.range (spatialVariableGraph a b)) := by
  let C : ℝ≥0 := ⟨spatialSmallPrincipalGraphConstant a b,
    (spatialSmallPrincipalGraphConstant_pos a b ha).le⟩
  have hanti : AntilipschitzWith C (spatialVariableGraph a b) :=
    (spatialVariableGraph a b).antilipschitz_of_bound (spatialVariableGraph_bound a b ha)
  exact hanti.isClosed_range (spatialVariableGraph a b).uniformContinuous

/-- An arbitrary literal L² weak pair has a genuine H¹ representative under
the explicit small-principal coefficient condition.  The mollifier and scale
sequence are constructed from the pinned normalized bump, not assumed. -/
theorem spatialWeakH1_of_small_principal
    (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (b : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (ha : principalSize (fun j => (a j).toBoundedContinuousFunction) < 1)
    (u g : SpatialL2)
    (hg : variableDistributionOperator a b (u : 𝓢'(Spatial, ComplexForm)) =
      (g : 𝓢'(Spatial, ComplexForm))) :
    ∃ v : SpatialH1,
      EuclideanDerivatives.value v = u ∧
      variableH1Operator (fun j => (a j).toBoundedContinuousFunction)
        b.toBoundedContinuousFunction v = g ∧
      ‖v‖ ≤ ((1 + (2 * Real.pi)⁻¹ * ‖b.toBoundedContinuousFunction‖) * ‖u‖ +
          (2 * Real.pi)⁻¹ * ‖g‖) /
        (1 - principalSize (fun j => (a j).toBoundedContinuousFunction)) := by
  let A : Fin 3 → MatrixCoefficient := fun j => (a j).toBoundedContinuousFunction
  let B : MatrixCoefficient := b.toBoundedContinuousFunction
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨v, _, hv⟩ := exists_variable_H1_graph_sequence a b
    normalizedMollifier normalizedMollifier_compact normalizedMollifier_integral
    e he ht u g hg
  have hc := spatialVariableGraph_isClosed_range A B ha
  have hmem : (u, g) ∈ Set.range (spatialVariableGraph A B) :=
    hc.mem_of_tendsto hv (Eventually.of_forall fun n => ⟨v n, rfl⟩)
  obtain ⟨w, hw⟩ := hmem
  have hwvalue : EuclideanDerivatives.value w = u := congrArg Prod.fst hw
  have hwoutput : variableH1Operator A B w = g := congrArg Prod.snd hw
  refine ⟨w, hwvalue, hwoutput, ?_⟩
  simpa only [hwvalue, hwoutput] using variable_graph_estimate A B ha w

/-- The same result for the actual real physical weak equation.  The output
remains the original physical complexification, with an explicit coefficient
smallness condition on the exact complexified physical matrix fields. -/
theorem spatialRealWeakH1_of_small_principal
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (ha : principalSize
      (fun j => (complexifiedSchwartzCoefficient (a j)).toBoundedContinuousFunction) < 1)
    (u g : RealSpatialL2) (hg : RealVariableWeakPairing a b u g) :
    ∃ v : SpatialH1,
      EuclideanDerivatives.value v = complexifyRealL2 u ∧
      variableH1Operator
        (fun j => (complexifiedSchwartzCoefficient (a j)).toBoundedContinuousFunction)
        (complexifiedSchwartzCoefficient b).toBoundedContinuousFunction v =
          complexifyRealL2 g ∧
      ‖v‖ ≤ ((1 + (2 * Real.pi)⁻¹ *
          ‖(complexifiedSchwartzCoefficient b).toBoundedContinuousFunction‖) *
          ‖complexifyRealL2 u‖ + (2 * Real.pi)⁻¹ * ‖complexifyRealL2 g‖) /
        (1 - principalSize
          (fun j => (complexifiedSchwartzCoefficient (a j)).toBoundedContinuousFunction)) :=
  spatialWeakH1_of_small_principal
    (fun j => complexifiedSchwartzCoefficient (a j)) (complexifiedSchwartzCoefficient b)
    ha (complexifyRealL2 u) (complexifyRealL2 g)
    (real_variable_weak_pairing_distribution a b u g hg)

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
