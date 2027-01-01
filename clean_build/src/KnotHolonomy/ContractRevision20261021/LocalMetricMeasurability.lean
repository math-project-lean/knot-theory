import KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Topology.Instances.Matrix

/-!
E21 measurability of the actual metric-normalized coefficients. The fixed
tangent Gram is supplied by the original smooth metric. For the actual
adjoint bundle, fixed fiber Gram constancy is proved from its prescribed
unitary conjugation, rather than assumed as a new Raw admission condition.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder
  Matrix.Norms.L2Operator InnerProductSpace

namespace KnotHolonomy.ContractRevision20261021.LocalMetricMeasurability
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021.BorelTensorCoordinates
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

theorem inverseSqrtChartMetric_continuousOn (g : SmoothMetric (n := n) M) (a : M) :
    ContinuousOn (fun z => (CFC.sqrt (chartMetric g a z))⁻¹)
      (extChartAt (𝓡 n) a).target := by
  have hs : ContinuousOn (fun z => CFC.sqrt (chartMetric g a z))
      (extChartAt (𝓡 n) a).target :=
    CFC.continuousOn_sqrt.comp (actualChartMetric_continuousOn g a)
      (fun z hz => (actualChartMetric_posDef g a z hz).posSemidef.nonneg)
  intro z hz
  have hu : IsUnit (CFC.sqrt (chartMetric g a z)) :=
    (CFC.isUnit_sqrt_iff _ (actualChartMetric_posDef g a z hz).posSemidef.nonneg).mpr
      (actualChartMetric_posDef g a z hz).isUnit
  have hd : (CFC.sqrt (chartMetric g a z)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hdet : ContinuousAt Ring.inverse (CFC.sqrt (chartMetric g a z)).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd
  exact (continuousAt_matrix_inv (CFC.sqrt (chartMetric g a z)) hdet).comp_continuousWithinAt
    (f := fun y => CFC.sqrt (chartMetric g a y)) (hs z hz)

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)

/-- Explicit finite expression in the SAME tensor's fixed-chart coefficients.
Outside that chart the expression is auxiliary; all applications use its
genuine joint base set. -/
def fixedMetricCoefficientFormula {p : ℕ} (G0 : Matrix (Fin r) (Fin r) ℝ)
    (T : Tensor (n := n) (V := V) p) (a x : M) :
    EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) :=
  WithLp.toLp 2 (fun index => ∑ input : Fin p → Fin n,
    (∏ j : Fin p,
      (CFC.sqrt (chartMetric g a (extChartAt (𝓡 n) a x)))⁻¹ (input j) (index.1 j)) *
      (∑ out : Fin r, CFC.sqrt G0 index.2 out *
        tensorCoefficient F basis T a input out (extChartAt (𝓡 n) a x)))

theorem fixedMetricTensorCoefficient_eq_formula {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (a x : M)
    (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a) :
    fixedMetricTensorCoefficient F g basis T a x hx =
      fixedMetricCoefficientFormula F g basis
        (basisFiberGram (fixedFiberBasis F basis a x hx)) T a x := by
  ext index
  rcases index with ⟨index,out⟩
  rw [fixedMetricTensorCoefficient, normalizedTensorCoefficient_expansion,
    fixedTangentBasis_gram]
  change (∑ input : Fin p → Fin n,
    (∏ j : Fin p,
      (CFC.sqrt (chartMetric g a (extChartAt (𝓡 n) a x)))⁻¹ (input j) (index j)) *
      normalizedFiberCoefficient (fixedFiberBasis F basis a x hx)
        (T x (fun j => fixedTangentBasis F a x hx (input j))) out) = _
  apply Finset.sum_congr rfl
  intro input _
  congr 1
  change (∑ o : Fin r, CFC.sqrt (basisFiberGram (fixedFiberBasis F basis a x hx)) out o *
      (fixedFiberBasis F basis a x hx).repr
        (T x (fun j => fixedTangentBasis F a x hx (input j))) o) = _
  simp only [fixedTensorCoefficient_eq_actual]

theorem fixedMetricCoefficientFormula_continuousOn {p : ℕ}
    (G0 : Matrix (Fin r) (Fin r) ℝ) (T : Tensor (n := n) (V := V) p)
    (hT : SmoothTensor F T) (a : M) :
    ContinuousOn (fixedMetricCoefficientFormula F g basis G0 T a)
      (nativeTensorChartBase (n := n) F (V := V) a) := by
  have hA (i j : Fin n) : ContinuousOn
      (fun x => (CFC.sqrt (chartMetric g a (extChartAt (𝓡 n) a x)))⁻¹ i j)
      (nativeTensorChartBase (n := n) F (V := V) a) :=
    (continuousOn_pi.mp (continuousOn_pi.mp
      (inverseSqrtChartMetric_continuousOn g a) i) j).comp
        ((continuousOn_extChartAt a).mono (fun x hx => hx.1))
        (fun x hx => (extChartAt (𝓡 n) a).map_source hx.1)
  have hC (input : Fin p → Fin n) (out : Fin r) : ContinuousOn
      (fun x => tensorCoefficient F basis T a input out (extChartAt (𝓡 n) a x))
      (nativeTensorChartBase (n := n) F (V := V) a) :=
    (nativeSmoothTensorCoefficient_contDiffOn F basis T hT a input out).continuousOn.comp
      ((continuousOn_extChartAt a).mono (fun x hx => hx.1))
      (fun x hx => nativeTensorChartBase_chart_mem F a x hx)
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  rintro ⟨index,out⟩
  apply continuousOn_finsetSum
  intro input _
  apply ContinuousOn.mul
  · apply continuousOn_finsetProd
    intro j _
    exact hA (input j) (index j)
  · apply continuousOn_finsetSum
    intro o _
    exact continuousOn_const.mul (hC input o)

section Measurable
variable [MeasurableSpace M] [BorelSpace M]

/-- The fiber-Gram premise is structural and is supplied unconditionally for
the actual adjoint geometry below. It is not a new 03.06 input hypothesis. -/
theorem selectedMetricTensorCoefficient_measurable_of_fixed_fiber_gram {p : ℕ}
    (C : CountableJointCover (n := n) F (V := V))
    (G0 : Matrix (Fin r) (Fin r) ℝ)
    (hG : ∀ k x (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) (C.anchor k)),
      basisFiberGram (fixedFiberBasis F basis (C.anchor k) x hx) = G0)
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T) :
    Measurable (selectedMetricTensorCoefficient F g basis C T) := by
  have he : selectedMetricTensorCoefficient F g basis C T =
      (fun x => fixedMetricCoefficientFormula F g basis G0 T (selectedAnchor F C x) x) := by
    funext x
    unfold selectedMetricTensorCoefficient
    rw [fixedMetricTensorCoefficient_eq_formula]
    dsimp only [selectedAnchor]
    rw [hG (selectedIndex F C x) x (selectedAnchor_mem F C x)]
  rw [he]
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_lambda
  rintro ⟨index,out⟩
  exact selectedLocal_measurable F C
    (fun k x => fixedMetricCoefficientFormula F g basis G0 T (C.anchor k) x (index,out))
    (fun k => (PiLp.continuous_apply 2 _ (index,out)).comp_continuousOn
      (fixedMetricCoefficientFormula_continuousOn F g basis G0 T hT (C.anchor k)))

end Measurable

section ActualAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open ASDSectors ASDAdjoint
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {s : ℕ} (b : Module.Basis (Fin s) ℝ AdjointModel)

/-- Actual all-Raw supplier: metric-normalized coefficients are measurable
for every smooth physical adjoint tensor and every constructed joint cover.
No measurability, Fredholmness, Realizes, or index conclusion is assumed. -/
theorem selectedAdjointMetricTensorCoefficient_measurable :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ∀ (g : ASDGeometry.Metric G)
      (C : CountableJointCover (n := 4) AdjointModel (V := Fiber E))
      (p : ℕ) (T : Tensor (n := 4) (V := Fiber E) p),
      SmoothTensor AdjointModel T →
        Measurable (selectedMetricTensorCoefficient AdjointModel g b C T) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g C p T hT
  apply selectedMetricTensorCoefficient_measurable_of_fixed_fiber_gram
    AdjointModel g b C (basisFiberGram b) _ T hT
  intro k x hx
  exact fixedAdjointFiberGram_constant E J b (C.anchor k) x hx

end ActualAdjoint

#print axioms inverseSqrtChartMetric_continuousOn
#print axioms fixedMetricTensorCoefficient_eq_formula
#print axioms fixedMetricCoefficientFormula_continuousOn
#print axioms selectedMetricTensorCoefficient_measurable_of_fixed_fiber_gram
#print axioms selectedAdjointMetricTensorCoefficient_measurable

end KnotHolonomy.ContractRevision20261021.LocalMetricMeasurability
