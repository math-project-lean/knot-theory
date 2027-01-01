import KnotHolonomy.ContractRevision20261021.ActualHodgeSmoothTensor
import KnotHolonomy.ContractRevision20261021.ActualHodgeCovariantCoefficient
import KnotHolonomy.ContractRevision20261020.NativeCovariantTensorChart

/-!
SOURCE ONLY. The derived fixed-chart identity is applied to the SAME original
physical two-form and the actual native covariant tensor. The two tangent-slot
corrections are identified with the literal Levi-Civita corrections, and the
same reference connection acts on every spatial pair. Output smoothness is
derived by ActualHodgeSmoothTensor, not assumed.

This is the first derivative adapter. It makes no all-jet, orbifold-core,
completion, old/new vector Lp, or whole-contract claim. In particular it does
not differentiate a selected chart/frame or assume Hodge parallelness.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261021.ActualHodgeNativeFirstDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualHodgeCoefficientAlgebra ActualHodgeCoefficientDerivative
open ActualHodgeCovariantCoefficient ActualHodgeSmoothTensor

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

/-- The pair connection matrix is exactly the sum of the two original
Levi-Civita slot substitutions of the SAME physical two-form. -/
theorem actualTwoForm_tensorCoefficient_lcSlots (g : ASDGeometry.Metric G)
    (F : ASDClosedGraph.TwoForm E) (a : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
      (direction : Fin 4) (k : Fin 6) (out : Fin r),
      (∑ slot : Fin 2, ∑ j : Fin 4,
        christoffel g a z j direction
            (![ASDGeometry.pairFirst k, ASDGeometry.pairSecond k] slot) *
          tensorCoefficient ASDAdjoint.AdjointModel b
            (fun x => (F x).toContinuousMultilinearMap) a
            (Function.update ![ASDGeometry.pairFirst k, ASDGeometry.pairSecond k] slot j)
            out z) =
      ∑ l : Fin 6, actualChartTwoFormConnectionCoefficient G g a z direction k l *
        tensorCoefficient ASDAdjoint.AdjointModel b
          (fun x => (F x).toContinuousMultilinearMap) a
          ![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] out z := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz direction k out
  let x := (extChartAt (𝓡 4) a).symm z
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let L : ASDAdjoint.Fiber E x →ₗ[ℝ] ℝ :=
    (b.coord out).comp (e.continuousLinearEquivAt ℝ x hz.2).toLinearMap
  let C : Matrix (Fin 4) (Fin 4) ℝ := fun i j => christoffel g a z i direction j
  have hcoeff (index : Fin 2 → Fin 4) :
      tensorCoefficient ASDAdjoint.AdjointModel b
          (fun y => (F y).toContinuousMultilinearMap) a index out z =
        L ((F x) ![chartFrame a z (index 0), chartFrame a z (index 1)]) := by
    have hargs : (fun j : Fin 2 => chartFrame a z (index j)) =
        ![chartFrame a z (index 0), chartFrame a z (index 1)] := by
      funext j
      fin_cases j <;> rfl
    unfold tensorCoefficient
    change b.repr (e ⟨x, (F x) (fun j => chartFrame a z (index j))⟩).2 out = _
    rw [hargs]
    rfl
  have h := congrArg L (pairConnectionMatrix_apply_actual C (F x) (chartFrame a z) k)
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at h
  simpa only [Fin.sum_univ_two, realPair_update_zero, realPair_update_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, hcoeff,
    actualChartTwoFormConnectionCoefficient, C] using h.symm

variable (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The SAME native first covariant tensor of the actual Hodge two-form has
the actual Hodge matrix applied to the last two slots of the original native
first covariant tensor. Both tensors use the same metric and reference
connection; no independent derivative witness is selected. -/
theorem actualHodge_nativeCovariantTensor_coefficients
    (F : ASDClosedGraph.TwoForm E) (a : ASDGeometry.Complement G) (z : Model 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hF : SmoothTensor ASDAdjoint.AdjointModel
        (fun x => (F x).toContinuousMultilinearMap))
      (hz : z ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
      (direction : Fin 4) (k : Fin 6) (out : Fin r),
      tensorCoefficient ASDAdjoint.AdjointModel b
        (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val
          (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap)
          (actualHodge_smoothTensor E J b g F hF))
        a (Fin.cases direction ![ASDGeometry.pairFirst k, ASDGeometry.pairSecond k]) out z =
      ∑ l : Fin 6, nativeChartHodgeCoefficient G g a z k l *
        tensorCoefficient ASDAdjoint.AdjointModel b
          (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val
            (fun x => (F x).toContinuousMultilinearMap) hF)
          a (Fin.cases direction ![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l]) out z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hF hz direction k out
  let T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2 :=
    fun x => (F x).toContinuousMultilinearMap
  let starT : Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2 :=
    fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap
  have hstarT : SmoothTensor ASDAdjoint.AdjointModel starT :=
    actualHodge_smoothTensor E J b g F hF
  let f : Fin r → Fin 6 → Model 4 → ℝ := fun input l =>
    tensorCoefficient ASDAdjoint.AdjointModel b T a
      ![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] input
  let u : Fin r → Fin 6 → Model 4 → ℝ := fun input l =>
    tensorCoefficient ASDAdjoint.AdjointModel b starT a
      ![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] input
  let Q : Model 4 → Matrix (Fin 6) (Fin 6) ℝ := nativeChartHodgeCoefficient G g a
  let R : Matrix (Fin 6) (Fin 6) ℝ :=
    actualChartTwoFormConnectionCoefficient G g a z direction
  let C : Fin r → ℝ := fun input =>
    connectionCoefficient ASDAdjoint.AdjointModel Dref.val b a direction out input z
  let v : Model 4 := EuclideanSpace.basisFun (Fin 4) ℝ direction
  have hf (input : Fin r) (l : Fin 6) : DifferentiableAt ℝ (f input l) z :=
    ((nativeSmoothTensorCoefficient_contDiffOn ASDAdjoint.AdjointModel b T hF a
      ![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] input).contDiffAt
      ((nativeWeakChartDomain_isOpen ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) a).mem_nhds hz)).differentiableAt (by simp)
  have hstar (input : Fin r) (l : Fin 6) (w : Model 4)
      (hw : w ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a) :
      u input l w = ∑ s : Fin 6, Q w l s * f input s w :=
    nativeHodgeAt_tensorCoefficient G g E J b F a w hw l input
  have hdstar (input : Fin r) (l : Fin 6) :
      fderiv ℝ (u input l) z =
        fderiv ℝ (fun w => ∑ s : Fin 6, Q w l s * f input s w) z := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [(nativeWeakChartDomain_isOpen ASDAdjoint.AdjointModel
      (V := ASDAdjoint.Fiber E) a).mem_nhds hz] with w hw
    exact hstar input l w hw
  have hinput (l : Fin 6) :
      tensorCoefficient ASDAdjoint.AdjointModel b
        (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hF)
        a (Fin.cases direction ![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l]) out z =
      fderiv ℝ (f out l) z v + (∑ input : Fin r, C input * f input l z) -
        ∑ s : Fin 6, R l s * f out s z := by
    rw [nativeCovariantTensor_coefficient_formula ASDAdjoint.AdjointModel b g Dref.val
      T hF a z hz direction ![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l] out]
    rw [actualTwoForm_tensorCoefficient_lcSlots E J b g F a z hz direction l out]
  have houtput :
      tensorCoefficient ASDAdjoint.AdjointModel b
        (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val starT hstarT)
        a (Fin.cases direction ![ASDGeometry.pairFirst k, ASDGeometry.pairSecond k]) out z =
      fderiv ℝ (u out k) z v + (∑ input : Fin r, C input * u input k z) -
        ∑ s : Fin 6, R k s * u out s z := by
    rw [nativeCovariantTensor_coefficient_formula ASDAdjoint.AdjointModel b g Dref.val
      starT hstarT a z hz direction ![ASDGeometry.pairFirst k, ASDGeometry.pairSecond k] out]
    rw [actualTwoForm_tensorCoefficient_lcSlots E J b g
      (fun x => ASDGeometry.hodgeAt G g x (F x)) a z hz direction k out]
  have hbase :
      fderiv ℝ (fun w => ∑ l : Fin 6, Q w k l * f out l w) z v -
          (∑ s : Fin 6, R k s * (∑ l : Fin 6, Q z s l * f out l z)) =
        ∑ l : Fin 6, Q z k l *
          (fderiv ℝ (f out l) z v - ∑ s : Fin 6, R l s * f out s z) := by
    simpa only [LinearMap.zero_apply, add_zero, smul_eq_mul] using
      actualHodgeCoefficient_covariantDerivative G g a z hz.1 direction
        (f out) (hf out) (0 : ℝ →ₗ[ℝ] ℝ) k
  have hconnection :
      (∑ input : Fin r, C input * (∑ l : Fin 6, Q z k l * f input l z)) =
        ∑ l : Fin 6, Q z k l * (∑ input : Fin r, C input * f input l z) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro input _
    ring
  change tensorCoefficient ASDAdjoint.AdjointModel b
    (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val starT hstarT)
    a (Fin.cases direction ![ASDGeometry.pairFirst k, ASDGeometry.pairSecond k]) out z =
      ∑ l : Fin 6, Q z k l *
        tensorCoefficient ASDAdjoint.AdjointModel b
          (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hF)
          a (Fin.cases direction ![ASDGeometry.pairFirst l, ASDGeometry.pairSecond l]) out z
  rw [houtput, hdstar out k]
  simp only [hstar _ _ z hz, hinput]
  calc
    _ = (fderiv ℝ (fun w => ∑ l : Fin 6, Q w k l * f out l w) z v -
        (∑ s : Fin 6, R k s * (∑ l : Fin 6, Q z s l * f out l z))) +
          (∑ input : Fin r, C input * (∑ l : Fin 6, Q z k l * f input l z)) := by ring
    _ = (∑ l : Fin 6, Q z k l *
        (fderiv ℝ (f out l) z v - ∑ s : Fin 6, R l s * f out s z)) +
          ∑ l : Fin 6, Q z k l * (∑ input : Fin r, C input * f input l z) := by
      rw [hbase, hconnection]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      ring

#print axioms actualTwoForm_tensorCoefficient_lcSlots
#print axioms actualHodge_nativeCovariantTensor_coefficients
end KnotHolonomy.ContractRevision20261021.ActualHodgeNativeFirstDerivative
