import KnotHolonomy.ContractRevision20261020.NativeConnectionCoefficientFormula
import KnotHolonomy.ContractRevision20261020.PositiveWeightChartMetric

/-! Finite coordinate expansion of the SAME actual tensor and its SAME
native covariantStep. The Levi-Civita correction is retained as the actual
vector expressed in the actual fixed-chart tangent basis. A subsequent
intrinsic Levi-Civita theorem identifies those coordinates with the literal
Christoffel coefficients; no replacement connection is introduced here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- A finite linear combination in one original tangent slot expands into
the literal scalar coefficients of the same original tensor. -/
theorem nativeTensorCoefficient_update_sum {p : ℕ}
    (a : Tensor (n := n) (V := V) p)
    (q : M) (z : Model n) (hz : z ∈ chartDomain (n := n) F (V := V) q)
    (index : Fin p → Fin n) (slot : Fin p) (c : Fin n → ℝ) (out : Fin r) :
    b.repr ((trivializationAt F V q)
      ⟨(extChartAt (𝓡 n) q).symm z,
        a ((extChartAt (𝓡 n) q).symm z)
          (Function.update (fun j => chartFrame q z (index j)) slot
            (∑ j : Fin n, c j • chartFrame q z j))⟩).2 out =
      ∑ j : Fin n, c j * tensorCoefficient F b a q (Function.update index slot j) out z := by
  classical
  let x := (extChartAt (𝓡 n) q).symm z
  let e := trivializationAt F V q
  let L : V x →ₗ[ℝ] ℝ := (b.coord out).comp
    (e.continuousLinearEquivAt ℝ x hz.2).toLinearMap
  let T : TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ := L.comp
    ((a x).toMultilinearMap.toLinearMap (fun j => chartFrame q z (index j)) slot)
  have hcoord (j : Fin n) :
      T (chartFrame q z j) = tensorCoefficient F b a q (Function.update index slot j) out z := by
    have hargs : Function.update (fun l => chartFrame q z (index l)) slot (chartFrame q z j) =
        (fun l => chartFrame q z (Function.update index slot j l)) := by
      funext l
      by_cases h : l = slot
      · subst l
        simp only [Function.update_self]
      · simp only [Function.update_of_ne h]
    change b.repr (e ⟨x, a x
      (Function.update (fun l => chartFrame q z (index l)) slot (chartFrame q z j))⟩).2 out = _
    rw [hargs]
    rfl
  change T (∑ j : Fin n, c j • chartFrame q z j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul, hcoord]
  rfl

/-- The same tensor evaluated on any original tangent vector in one slot
has the exact finite expansion in the actual chart basis. -/
theorem nativeTensorCoefficient_update_vector {p : ℕ}
    (a : Tensor (n := n) (V := V) p)
    (q : M) (z : Model n) (hz : z ∈ chartDomain (n := n) F (V := V) q)
    (index : Fin p → Fin n) (slot : Fin p)
    (v : TangentSpace (𝓡 n) ((extChartAt (𝓡 n) q).symm z)) (out : Fin r) :
    b.repr ((trivializationAt F V q)
      ⟨(extChartAt (𝓡 n) q).symm z,
        a ((extChartAt (𝓡 n) q).symm z)
          (Function.update (fun j => chartFrame q z (index j)) slot v)⟩).2 out =
      ∑ j : Fin n, (actualChartTangentBasis q z hz.1).repr v j *
        tensorCoefficient F b a q (Function.update index slot j) out z := by
  have hv : (∑ j : Fin n, (actualChartTangentBasis q z hz.1).repr v j • chartFrame q z j) = v := by
    simpa only [actualChartTangentBasis_apply] using (actualChartTangentBasis q z hz.1).sum_repr v
  calc
    _ = b.repr ((trivializationAt F V q)
        ⟨(extChartAt (𝓡 n) q).symm z,
          a ((extChartAt (𝓡 n) q).symm z)
            (Function.update (fun j => chartFrame q z (index j)) slot
              (∑ j : Fin n, (actualChartTangentBasis q z hz.1).repr v j • chartFrame q z j))⟩).2 out := by
      rw [hv]
    _ = _ := nativeTensorCoefficient_update_sum F b a q z hz index slot _ out

variable (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- Exact scalar coordinates of the original covariantStep on original
fixed-chart fields. Both correction terms are calculated from the original
connections and the same original smooth tensor. -/
theorem nativeCovariantStep_fixedChart_coefficient {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (q : M) (z : Model n) (hz : z ∈ chartDomain (n := n) F (V := V) q)
    (i : Fin n) (index : Fin p → Fin n) (out : Fin r) :
    b.repr ((trivializationAt F V q)
      ⟨(extChartAt (𝓡 n) q).symm z,
        covariantStep F g A p (fun X x => a x (fun j => X j x))
          (Fin.cases (nativeFixedChartField q i) (fun j => nativeFixedChartField q (index j)))
          ((extChartAt (𝓡 n) q).symm z)⟩).2 out =
      fderiv ℝ (tensorCoefficient F b a q index out) z (EuclideanSpace.basisFun (Fin n) ℝ i) +
      (∑ input : Fin r, connectionCoefficient F A b q i out input z *
        tensorCoefficient F b a q index input z) -
      ∑ slot : Fin p, ∑ j : Fin n,
        (actualChartTangentBasis q z hz.1).repr
          (leviCivitaFormula g (nativeFixedChartField q (index slot))
            (nativeFixedChartField q i) ((extChartAt (𝓡 n) q).symm z)) j *
          tensorCoefficient F b a q (Function.update index slot j) out z := by
  classical
  let x := (extChartAt (𝓡 n) q).symm z
  let e := trivializationAt F V q
  let L : V x →ₗ[ℝ] ℝ := (b.coord out).comp
    (e.continuousLinearEquivAt ℝ x hz.2).toLinearMap
  let fields : Fin p → VectorField (n := n) (M := M) :=
    fun j => nativeFixedChartField q (index j)
  have hcorrection (slot : Fin p) :
      L (a x (fun j => Function.update fields slot
        (leviCivitaFormula g (fields slot) (nativeFixedChartField q i)) j x)) =
      ∑ j : Fin n, (actualChartTangentBasis q z hz.1).repr
        (leviCivitaFormula g (nativeFixedChartField q (index slot))
          (nativeFixedChartField q i) x) j *
        tensorCoefficient F b a q (Function.update index slot j) out z := by
    have hargs : (fun j => Function.update fields slot
        (leviCivitaFormula g (fields slot) (nativeFixedChartField q i)) j x) =
        Function.update (fun j => chartFrame q z (index j)) slot
          (leviCivitaFormula g (fields slot) (nativeFixedChartField q i) x) := by
      funext j
      by_cases h : j = slot
      · subst j
        simp only [Function.update_self]
      · simp only [Function.update_of_ne h]
        exact nativeFixedChartField_on_chart q z hz.1 (index j)
    rw [hargs]
    exact nativeTensorCoefficient_update_vector F b a q z hz index slot _ out
  change L (A (fun y => a y (fun j => fields j y)) x (nativeFixedChartField q i x) -
    ∑ slot : Fin p, a x (fun j => Function.update fields slot
      (leviCivitaFormula g (fields slot) (nativeFixedChartField q i)) j x)) = _
  rw [map_sub, map_sum]
  simp_rw [hcorrection]
  rw [nativeFixedChartField_on_chart q z hz.1 i]
  congr 1
  exact nativeConnection_tensorCoefficient_formula F A b a ha q z hz i index out

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
