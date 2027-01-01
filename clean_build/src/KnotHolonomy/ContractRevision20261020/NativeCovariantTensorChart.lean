import KnotHolonomy.ContractRevision20261020.NativeCovariantTensor
import KnotHolonomy.ContractRevision20261020.NativeTensorCorrectionCoordinates
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeFixedChartLeviCivita
import KnotHolonomy.ContractRevision20261020.NativeSmoothTensorChartFormula
import KnotHolonomy.ContractRevision20261020.NativeSmoothWeakAdmission

/-! The actual tensor of the SAME original covariantStep has the literal
original weak-partial formula. Thus it is genuinely smooth and is the original
weak covariant derivative of the same input tensor. Every coordinate and
correction is derived from the fixed native metric and native connection. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

theorem nativeLeviCivita_fixedChartBasis_coefficient (g : SmoothMetric (n := n) M)
    (q : M) (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) q).target)
    (out i j : Fin n) :
    (actualChartTangentBasis q z hz).repr
      (leviCivitaFormula g (nativeFixedChartField q j) (nativeFixedChartField q i)
        ((extChartAt (𝓡 n) q).symm z)) out = christoffel g q z out i j := by
  have hLC : leviCivitaFormula g (nativeFixedChartField q j) (nativeFixedChartField q i)
      ((extChartAt (𝓡 n) q).symm z) =
      ∑ l : Fin n, christoffel g q z l i j • actualChartTangentBasis q z hz l := by
    simpa only [actualChartTangentBasis_apply] using nativeLeviCivita_fixedChartFields g q z hz i j
  rw [hLC]
  exact congrFun ((actualChartTangentBasis q z hz).repr_sum_self
    (fun l => christoffel g q z l i j)) out

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- Literal scalar coefficients of the SAME actual covariant tensor. -/
theorem nativeCovariantTensor_coefficient_formula {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (q : M) (z : Model n) (hz : z ∈ chartDomain (n := n) F (V := V) q)
    (i : Fin n) (index : Fin p → Fin n) (out : Fin r) :
    tensorCoefficient F b (nativeCovariantTensor F g A a ha) q (Fin.cases i index) out z =
      fderiv ℝ (tensorCoefficient F b a q index out) z (EuclideanSpace.basisFun (Fin n) ℝ i) +
      (∑ input : Fin r, connectionCoefficient F A b q i out input z *
        tensorCoefficient F b a q index input z) -
      ∑ slot : Fin p, ∑ j : Fin n, christoffel g q z j i (index slot) *
        tensorCoefficient F b a q (Function.update index slot j) out z := by
  let fields : Fin (p + 1) → VectorField (n := n) (M := M) :=
    Fin.cases (nativeFixedChartField q i) (fun j => nativeFixedChartField q (index j))
  have hx : (extChartAt (𝓡 n) q).symm z ∈
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡 n) q).map_target hz.1
  have hfields (j : Fin (p + 1)) : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, fields j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) q).symm z) := by
    refine Fin.cases ?_ (fun l => ?_) j
    · exact (nativeFixedChartField_contMDiffAt q i _ hx).mdifferentiableAt (by simp)
    · exact (nativeFixedChartField_contMDiffAt q (index l) _ hx).mdifferentiableAt (by simp)
  have hargs : (fun j => fields j ((extChartAt (𝓡 n) q).symm z)) =
      (fun j => chartFrame q z (Fin.cases i index j)) := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · exact nativeFixedChartField_on_chart q z hz.1 i
    · exact nativeFixedChartField_on_chart q z hz.1 (index l)
  have hT := nativeCovariantTensor_on_differentiable_fields F g A a ha fields
    ((extChartAt (𝓡 n) q).symm z) hfields
  rw [hargs] at hT
  have hcoefficient := nativeCovariantStep_fixedChart_coefficient F b g A a ha q z hz i index out
  simp_rw [nativeLeviCivita_fixedChartBasis_coefficient] at hcoefficient
  change b.repr ((trivializationAt F V q)
    ⟨(extChartAt (𝓡 n) q).symm z,
      nativeCovariantTensor F g A a ha ((extChartAt (𝓡 n) q).symm z)
        (fun j => chartFrame q z (Fin.cases i index j))⟩).2 out = _
  rw [hT]
  exact hcoefficient

/-- The literal weak-partial coefficient of the actual native covariant
tensor is exactly the actual ordinary chart derivative. -/
theorem nativeCovariantTensor_weakPartial_formula {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (q : M) (i : Fin n) (index : Fin p → Fin n) (out : Fin r)
    (z : Model n) (hz : z ∈ chartDomain (n := n) F (V := V) q) :
    weakPartialCoefficient F g A b a (nativeCovariantTensor F g A a ha) q i index out z =
      fderiv ℝ (tensorCoefficient F b a q index out) z (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  unfold weakPartialCoefficient
  rw [nativeCovariantTensor_coefficient_formula F b g A a ha q z hz i index out]
  ring

include b in
/-- Unconditional propagation of original tensor smoothness by the actual
native covariant tensor construction, for the given smooth native connection. -/
theorem nativeCovariantTensor_smooth {p : ℕ}
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) :
    SmoothTensor F (nativeCovariantTensor F g A a ha) :=
  nativeSmoothTensor_of_actual_chart_formula F b g A hA a ha
    (nativeCovariantTensor F g A a ha) (nativeCovariantTensor_weakPartial_formula F b g A a ha)

/-- The SAME actual native covariant tensor satisfies the exact original
WeakCovariantDerivative, including both local-L² fields and all original tests. -/
theorem nativeCovariantTensor_weakDerivative {p : ℕ}
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) :
    WeakCovariantDerivative F g A b a (nativeCovariantTensor F g A a ha) :=
  nativeWeakDerivative_of_actual_chart_formula F b g A hA a ha
    (nativeCovariantTensor F g A a ha) (nativeCovariantTensor_weakPartial_formula F b g A a ha)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
