import KnotHolonomy.ContractRevision20261021.LocalMetricMeasurability
import KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev

/-!
UNVERIFIED DRAFT. Continuity of the intrinsic scalar norm, derived from
actual fixed smooth charts. The Borel-selected coefficient ARRAY need not
be continuous. Equality with each fixed-chart norm is only a scalar norm
identity, and no old vector eLpNorm is transported.

The compact bound in this module is for a genuine compact subset of its
base. Applying it to the deleted complement does not make an ambient
compact middle compact in that complement; full normal-cover suppliers
are still needed at the deleted axis.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261021.IntrinsicMetricNormContinuity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261021.LocalMetricMeasurability

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (G0 : Matrix (Fin r) (Fin r) ℝ)
  (hG : ∀ a x (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a),
    basisFiberGram (fixedFiberBasis F b a x hx) = G0)

include hG in
theorem actualMetricTensor_norm_continuous {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T) :
    Continuous (fun q =>
      ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        F g b (fun _ => 1) T q‖) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hx := nativeTensorChartBase_self (n := n) F (V := V) x
  have hopen := nativeTensorChartBase_isOpen (n := n) F (V := V) x
  have hc := ((fixedMetricCoefficientFormula_continuousOn
    F g b G0 T hT x).norm).continuousAt (hopen.mem_nhds hx)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hopen.mem_nhds hx] with y hy
  have hfixed := fixedMetricTensorCoefficient_eq_formula F g b T x y hy
  rw [hG x y hy] at hfixed
  calc
    ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        F g b (fun _ => 1) T y‖ =
        ‖KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
          F g b (fun _ => 1) T y‖ :=
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original
        F g b (fun _ => 1) T y
    _ = ‖fixedMetricTensorCoefficient F g b T x y hy‖ :=
      (fixedMetricTensorCoefficient_norm_eq_original F g b T x y hy).symm
    _ = ‖fixedMetricCoefficientFormula F g b G0 T x y‖ := congrArg norm hfixed

include hG in
theorem actualMetricTensor_norm_compact_bound {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (C : Set M) (hC : IsCompact C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ C,
      ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        F g b (fun _ => 1) T q‖ ≤ B := by
  obtain ⟨B,hB⟩ := hC.exists_bound_of_continuousOn
    (actualMetricTensor_norm_continuous F g b G0 hG T hT).continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro q hq
  have h := hB q hq
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at h
  exact h.trans (le_max_right _ _)

#print axioms actualMetricTensor_norm_continuous
#print axioms actualMetricTensor_norm_compact_bound

end KnotHolonomy.ContractRevision20261021.IntrinsicMetricNormContinuity
