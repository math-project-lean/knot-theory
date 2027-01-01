import KnotHolonomy.ContractRevision20261020.NativeConnectionFrameExpansion
import KnotHolonomy.ContractRevision20261020.NativeFixedChartFields

/-! The ORIGINAL native connection in a fixed actual bundle/manifold chart
is the actual scalar derivative plus its ORIGINAL connectionCoefficient.
All scalar functions are literal coefficients of the same original section
or tensor; no independently supplied coefficient array is substituted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (A : CovariantDerivative (𝓡 n) F V)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- Exact fixed-chart scalar formula for the same original section and
native connection. The section only needs genuine smoothness at the point. -/
theorem nativeConnection_sectionCoefficient_formula
    (q : M) (z : Model n) (hz : z ∈ chartDomain (n := n) F (V := V) q)
    (s : (x : M) → V x)
    (hs : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace F V)) ((extChartAt (𝓡 n) q).symm z))
    (i : Fin n) (out : Fin r) :
    b.repr ((trivializationAt F V q)
      ⟨(extChartAt (𝓡 n) q).symm z,
        A s ((extChartAt (𝓡 n) q).symm z) (chartFrame q z i)⟩).2 out =
      fderiv ℝ (fun w => nativeSectionCoefficient F b q s out ((extChartAt (𝓡 n) q).symm w)) z
        (EuclideanSpace.basisFun (Fin n) ℝ i) +
      ∑ input : Fin r, connectionCoefficient F A b q i out input z *
        nativeSectionCoefficient F b q s input ((extChartAt (𝓡 n) q).symm z) := by
  classical
  let x := (extChartAt (𝓡 n) q).symm z
  let e := trivializationAt F V q
  let L : V x →ₗ[ℝ] ℝ := (b.coord out).comp
    (e.continuousLinearEquivAt ℝ x hz.2).toLinearMap
  have hL (v : V x) : L v = b.repr (e ⟨x, v⟩).2 out := rfl
  have hframe (input : Fin r) :
      L (frameSection F b q input x) = if input = out then 1 else 0 := by
    rw [hL]
    have he : (e ⟨x, frameSection F b q input x⟩).2 = b input :=
      congrArg (fun pair : M × F => pair.2) (e.apply_mk_symm hz.2 (b input))
    rw [he, Module.Basis.repr_self]
    simp only [Finsupp.single_apply]
  have hconnection (input : Fin r) :
      L (A (frameSection F b q input) x (chartFrame q z i)) =
        connectionCoefficient F A b q i out input z := rfl
  have hexp : A s x (chartFrame q z i) = ∑ input : Fin r,
      (nativeSectionCoefficient F b q s input x •
          A (frameSection F b q input) x (chartFrame q z i) +
        mvfderiv (𝓡 n) (nativeSectionCoefficient F b q s input) x (chartFrame q z i) •
          frameSection F b q input x) := by
    have h := congrArg (fun T : TangentSpace (𝓡 n) x →L[ℝ] V x => T (chartFrame q z i))
      (nativeConnection_frame_expansion F A b q s x hz.2 hs)
    simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply] using h
  have hscalar := nativeScalarChartDerivative q z hz.1
    (nativeSectionCoefficient F b q s out)
    ((nativeSectionCoefficient_contMDiffAt F b q s x hz.2 hs out).mdifferentiableAt (by simp)) i
  calc
    _ = L (A s x (chartFrame q z i)) := rfl
    _ = ∑ input : Fin r,
        (nativeSectionCoefficient F b q s input x * connectionCoefficient F A b q i out input z +
          mvfderiv (𝓡 n) (nativeSectionCoefficient F b q s input) x (chartFrame q z i) *
            (if input = out then 1 else 0)) := by
      rw [hexp, map_sum]
      apply Finset.sum_congr rfl
      intro input hinput
      rw [map_add, map_smul, map_smul, hconnection, hframe]
      rfl
    _ = (∑ input : Fin r,
        nativeSectionCoefficient F b q s input x * connectionCoefficient F A b q i out input z) +
        mvfderiv (𝓡 n) (nativeSectionCoefficient F b q s out) x (chartFrame q z i) := by
      rw [Finset.sum_add_distrib]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    _ = _ := by
      rw [← hscalar, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro input hinput
      exact mul_comm _ _

/-- For the same original smooth tensor contracted with actual fixed-chart
fields, the section formula is exactly the literal tensorCoefficient formula. -/
theorem nativeConnection_tensorCoefficient_formula {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (q : M) (z : Model n) (hz : z ∈ chartDomain (n := n) F (V := V) q)
    (i : Fin n) (index : Fin p → Fin n) (out : Fin r) :
    b.repr ((trivializationAt F V q)
      ⟨(extChartAt (𝓡 n) q).symm z,
        A (fun y => a y (fun j => nativeFixedChartField q (index j) y))
          ((extChartAt (𝓡 n) q).symm z) (chartFrame q z i)⟩).2 out =
      fderiv ℝ (tensorCoefficient F b a q index out) z (EuclideanSpace.basisFun (Fin n) ℝ i) +
      ∑ input : Fin r, connectionCoefficient F A b q i out input z *
        tensorCoefficient F b a q index input z := by
  let s : (x : M) → V x := fun x => a x (fun j => nativeFixedChartField q (index j) x)
  have hx : (extChartAt (𝓡 n) q).symm z ∈
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡 n) q).map_target hz.1
  have hs := nativeSmoothTensor_fixedChart_contraction_contMDiffAt F a ha q
    ((extChartAt (𝓡 n) q).symm z) hx index
  have hcoefficient (input : Fin r) :
      (fun w => nativeSectionCoefficient F b q s input ((extChartAt (𝓡 n) q).symm w)) =ᶠ[𝓝 z]
        tensorCoefficient F b a q index input := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds hz.1] with w hw
    have hfields : (fun j => nativeFixedChartField q (index j) ((extChartAt (𝓡 n) q).symm w)) =
        (fun j => chartFrame q w (index j)) := by
      funext j
      exact nativeFixedChartField_on_chart q w hw (index j)
    change b.repr ((trivializationAt F V q)
      ⟨(extChartAt (𝓡 n) q).symm w,
        a ((extChartAt (𝓡 n) q).symm w)
          (fun j => nativeFixedChartField q (index j) ((extChartAt (𝓡 n) q).symm w))⟩).2 input = _
    rw [hfields]
    rfl
  have hpoint (input : Fin r) :
      nativeSectionCoefficient F b q s input ((extChartAt (𝓡 n) q).symm z) =
        tensorCoefficient F b a q index input z := (hcoefficient input).self_of_nhds
  have h := nativeConnection_sectionCoefficient_formula F A b q z hz s hs i out
  rw [(hcoefficient out).fderiv_eq] at h
  simp_rw [hpoint] at h
  exact h

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
