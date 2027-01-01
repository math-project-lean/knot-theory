import KnotHolonomy.ContractRevision20261021.CovariantSobolev
import KnotHolonomy.ContractRevision20261021.LocalEndMetricCoordinates

/-!
Consumption of the proved joint-chart selection in the E21 covariant Sobolev
coordinates.  Actual adjoint and full endomorphism geometries supply all
fiber-Gram premises; no measurability admission field is added to Raw.

For smooth physical tensors, any two legal joint Borel selections have the
same Lp membership and norm.  An OLD admitted smooth tensor is admitted by the
new coordinates.  The converse is deliberately not asserted for the old
possibly nonmeasurable coordinate selector.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder
  Matrix.Norms.L2Operator InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261021.CanonicalMetricMeasurability
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.BorelTensorCoordinates
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261021.LocalMetricMeasurability
open KnotHolonomy.ContractRevision20261021.LocalEndMetricCoordinates
open KnotHolonomy.ContractRevision20261021.CovariantSobolev

section Generic
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

theorem metricTensorCoefficient_eq_selected [Nonempty M] {p : ℕ}
    (T : Tensor (n := n) (V := V) p) :
    metricTensorCoefficient F g b T =
      selectedMetricTensorCoefficient F g b (canonicalCover (n := n) F (V := V)) T := by
  funext x
  rfl

variable [MeasurableSpace M] [BorelSpace M]

/-- A generic structural lemma; the actual adjoint and endomorphism suppliers
below discharge its Gram premise for every existing Raw object. -/
theorem metricTensorCoefficient_measurable_of_fixed_fiber_gram {p : ℕ}
    (G0 : Matrix (Fin r) (Fin r) ℝ)
    (hG : ∀ a x (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a),
      basisFiberGram (fixedFiberBasis F b a x hx) = G0)
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T) :
    Measurable (metricTensorCoefficient F g b T) := by
  classical
  by_cases hm : Nonempty M
  · letI : Nonempty M := hm
    rw [metricTensorCoefficient_eq_selected]
    exact selectedMetricTensorCoefficient_measurable_of_fixed_fiber_gram
      F g b (canonicalCover (n := n) F (V := V)) G0
      (fun k x hx => hG _ x hx) T hT
  · intro s hs
    have he : (metricTensorCoefficient F g b T) ⁻¹' s = ∅ := by
      ext x
      exact (hm ⟨x⟩).elim
    rw [he]
    exact MeasurableSet.empty

theorem weightedTensorCoefficients_measurable_of_fixed_fiber_gram {p : ℕ}
    (G0 : Matrix (Fin r) (Fin r) ℝ)
    (hG : ∀ a x (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a),
      basisFiberGram (fixedFiberBasis F b a x hx) = G0)
    (weight : M → ℝ) (hweight : Measurable weight)
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T) :
    Measurable (weightedTensorCoefficients F g b weight T) :=
  hweight.smul (metricTensorCoefficient_measurable_of_fixed_fiber_gram F g b G0 hG T hT)

theorem selectedWeightedTensorCoefficient_measurable_of_fixed_fiber_gram {p : ℕ}
    (C : CountableJointCover (n := n) F (V := V))
    (G0 : Matrix (Fin r) (Fin r) ℝ)
    (hG : ∀ a x (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a),
      basisFiberGram (fixedFiberBasis F b a x hx) = G0)
    (weight : M → ℝ) (hweight : Measurable weight)
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T) :
    Measurable (selectedWeightedTensorCoefficient F g b C weight T) :=
  hweight.smul (selectedMetricTensorCoefficient_measurable_of_fixed_fiber_gram
    F g b C G0 (fun k x hx => hG _ x hx) T hT)

/-- Legitimate selection independence for smooth tensors: BOTH selections
have derived measurable coefficients of the SAME physical tensor. -/
theorem selectedWeightedTensorCoefficient_memLp_iff {p : ℕ}
    (C D : CountableJointCover (n := n) F (V := V))
    (G0 : Matrix (Fin r) (Fin r) ℝ)
    (hG : ∀ a x (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a),
      basisFiberGram (fixedFiberBasis F b a x hx) = G0)
    (weight : M → ℝ) (hweight : Measurable weight)
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (q : ℝ≥0∞) (μ : Measure M) :
    MemLp (selectedWeightedTensorCoefficient F g b C weight T) q μ ↔
      MemLp (selectedWeightedTensorCoefficient F g b D weight T) q μ := by
  apply memLp_congr_norm
    (selectedWeightedTensorCoefficient_measurable_of_fixed_fiber_gram
      F g b C G0 hG weight hweight T hT).aestronglyMeasurable
    (selectedWeightedTensorCoefficient_measurable_of_fixed_fiber_gram
      F g b D G0 hG weight hweight T hT).aestronglyMeasurable
  exact Filter.Eventually.of_forall
    (selectedWeightedTensorCoefficient_norm_independent F g b C D weight T)

theorem selectedWeightedTensorCoefficient_eLpNorm_independent {p : ℕ}
    (C D : CountableJointCover (n := n) F (V := V))
    (G0 : Matrix (Fin r) (Fin r) ℝ)
    (hG : ∀ a x (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a),
      basisFiberGram (fixedFiberBasis F b a x hx) = G0)
    (weight : M → ℝ) (hweight : Measurable weight)
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (q : ℝ≥0∞) (μ : Measure M) :
    eLpNorm (selectedWeightedTensorCoefficient F g b C weight T) q μ =
      eLpNorm (selectedWeightedTensorCoefficient F g b D weight T) q μ :=
  eLpNorm_congr_norm_ae
    (selectedWeightedTensorCoefficient_measurable_of_fixed_fiber_gram
      F g b C G0 hG weight hweight T hT).aestronglyMeasurable
    (selectedWeightedTensorCoefficient_measurable_of_fixed_fiber_gram
      F g b D G0 hG weight hweight T hT).aestronglyMeasurable
    (Filter.Eventually.of_forall
      (selectedWeightedTensorCoefficient_norm_independent F g b C D weight T))

/-- Safe one-way reuse of old smooth core admission.  This theorem never
infers measurability of the old preferred coefficient array. -/
theorem weightedTensorCoefficients_memLp_of_old {p : ℕ}
    (G0 : Matrix (Fin r) (Fin r) ℝ)
    (hG : ∀ a x (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a),
      basisFiberGram (fixedFiberBasis F b a x hx) = G0)
    (weight : M → ℝ) (hweight : Measurable weight)
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (q : ℝ≥0∞) (μ : Measure M)
    (hold : MemLp (KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
      F g b weight T) q μ) :
    MemLp (weightedTensorCoefficients F g b weight T) q μ := by
  apply hold.congr_norm
    (weightedTensorCoefficients_measurable_of_fixed_fiber_gram
      F g b G0 hG weight hweight T hT).aestronglyMeasurable
  exact Filter.Eventually.of_forall
    (fun x => (weightedTensorCoefficients_norm_eq_original F g b weight T x).symm)

theorem weightedJet_measurable_of_fixed_fiber_gram [T2Space M]
    (A : CovariantDerivative (𝓡 n) F V)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (G0 : Matrix (Fin r) (Fin r) ℝ)
    (hG : ∀ a x (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a),
      basisFiberGram (fixedFiberBasis F b a x hx) = G0)
    {p : ℕ} (weight : M → ℝ) (hweight : Measurable weight)
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T) (k : ℕ) :
    Measurable (weightedJet F g A b weight T k) := by
  rw [weightedJet_eq_nativeSmoothTensorJet F g A b hA weight T hT k]
  exact weightedTensorCoefficients_measurable_of_fixed_fiber_gram F g b G0 hG
    weight hweight (nativeSmoothTensorJet F b g A hA T hT k).val
      (nativeSmoothTensorJet F b g A hA T hT k).property

end Generic

section ActualSuppliers
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open ASDSectors
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

theorem actualAdjoint_metricTensorCoefficient_measurable
    (J : ASDAdjoint.Geometry E) {r : ℕ}
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ∀ (g : ASDGeometry.Metric G) (p : ℕ)
      (T : KnotHolonomy.FullContracts20261013.CovariantSobolev.Tensor
        (n := 4) (V := ASDAdjoint.Fiber E) p),
      KnotHolonomy.FullContracts20261013.CovariantSobolev.SmoothTensor
        ASDAdjoint.AdjointModel T →
      Measurable (KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient
        ASDAdjoint.AdjointModel g b T) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g p T hT
  exact metricTensorCoefficient_measurable_of_fixed_fiber_gram
    ASDAdjoint.AdjointModel g b (basisFiberGram b)
      (fixedAdjointFiberGram_constant E J b) T hT

theorem actualEnd_metricTensorCoefficient_measurable
    (H : ASDWeightedGauge.EndGeometry E) {r : ℕ}
    (b : Module.Basis (Fin r) ℝ ASDWeightedGauge.EndModel) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ∀ (g : ASDGeometry.Metric G) (p : ℕ)
      (T : KnotHolonomy.FullContracts20261013.CovariantSobolev.Tensor
        (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
      KnotHolonomy.FullContracts20261013.CovariantSobolev.SmoothTensor
        ASDWeightedGauge.EndModel T →
      Measurable (KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient
        ASDWeightedGauge.EndModel g b T) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g p T hT
  exact metricTensorCoefficient_measurable_of_fixed_fiber_gram
    ASDWeightedGauge.EndModel g b (basisFiberGram b)
      (fixedEndFiberGram_constant E H b) T hT

end ActualSuppliers

#print axioms metricTensorCoefficient_eq_selected
#print axioms metricTensorCoefficient_measurable_of_fixed_fiber_gram
#print axioms selectedWeightedTensorCoefficient_memLp_iff
#print axioms selectedWeightedTensorCoefficient_eLpNorm_independent
#print axioms weightedTensorCoefficients_memLp_of_old
#print axioms weightedJet_measurable_of_fixed_fiber_gram
#print axioms actualAdjoint_metricTensorCoefficient_measurable
#print axioms actualEnd_metricTensorCoefficient_measurable

end KnotHolonomy.ContractRevision20261021.CanonicalMetricMeasurability
