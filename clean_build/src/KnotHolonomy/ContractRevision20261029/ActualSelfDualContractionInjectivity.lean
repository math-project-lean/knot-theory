import KnotHolonomy.ContractRevision20261029.ActualParallelTimeSelfDualAlgebra
import KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualPairing

/-! A selfdual two-form is determined by contraction with any nonzero
vector.  The tested vectors need not be orthogonal for the current metric.
The finite algebra uses the original oriented pair order 01,02,03,23,31,12
and the actual metric Hodge formula, with no new geometric premise. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualSelfDualContractionInjectivity
open KnotHolonomy.ContractRevision20261029.ActualParallelTimeSelfDualAlgebra
open KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualPairing
open KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeTwoSlotAlgebra

section FiniteAlgebra
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def actualSelfDualContractionLeftInverse (sigma : ℝ) (x : Fin 4 → ℝ)
    (y : Fin 4 → W) : Fin 3 → W :=
  ![-x 1 • y 0 + x 0 • y 1 - (sigma*x 3) • y 2 + (sigma*x 2) • y 3,
    -x 2 • y 0 + (sigma*x 3) • y 1 + x 0 • y 2 - (sigma*x 1) • y 3,
    -x 3 • y 0 - (sigma*x 2) • y 1 + (sigma*x 1) • y 2 + x 0 • y 3]

theorem actualSelfDualContraction_leftInverse
    (sigma : ℝ) (hsigma : sigma*sigma=1) (x : Fin 4 → ℝ) (v : Fin 3 → W)
    (r : Fin 3) :
    actualSelfDualContractionLeftInverse sigma x
      (fun i => ∑ j : Fin 4, x j • actualSelfDualFrameArray sigma v j i) r =
        (∑ j : Fin 4, (x j)^2) • v r := by
  rcases mul_self_eq_one_iff.mp hsigma with rfl | rfl <;>
  fin_cases r <;>
    simp [actualSelfDualContractionLeftInverse,actualSelfDualFrameArray,
      Fin.sum_univ_succ,smul_add,smul_smul,smul_neg,
      sub_eq_add_neg,neg_smul] <;> module

theorem actualSelfDualContraction_injective
    (sigma : ℝ) (hsigma : sigma*sigma=1) (x : Fin 4 → ℝ) (hx : x ≠ 0)
    (v : Fin 3 → W)
    (h : ∀ i, (∑ j : Fin 4, x j • actualSelfDualFrameArray sigma v j i) = 0) : v=0 := by
  have hx2 : (∑ j : Fin 4, (x j)^2) ≠ 0 := by
    intro hz
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg (x j))).mp hz
    apply hx
    funext j
    have hj := he j (Finset.mem_univ j)
    simpa only [Pi.zero_apply, sq_eq_zero_iff] using hj
  funext r
  have hr := actualSelfDualContraction_leftInverse sigma hsigma x v r
  simp only [h] at hr
  have hzero : actualSelfDualContractionLeftInverse sigma x (fun _ => (0 : W)) r = 0 := by
    fin_cases r <;> simp [actualSelfDualContractionLeftInverse]
  rw [hzero] at hr
  exact (smul_eq_zero.mp hr.symm).resolve_left hx2

theorem actualSelfDualRows_contraction_zero
    (sigma : ℝ) (hsigma : sigma*sigma=1) (x : Fin 4 → ℝ) (hx : x ≠ 0)
    (F : Fin 4 → Fin 4 → W)
    (hdiag : ∀ i, F i i = 0) (hskew : ∀ i j, F j i = -F i j)
    (h23 : F 2 3 = sigma • F 0 1)
    (h31 : F 3 1 = sigma • F 0 2)
    (h12 : F 1 2 = sigma • F 0 3)
    (h : ∀ i, (∑ j : Fin 4, x j • F j i) = 0) : F=0 := by
  have hF := actualSelfDualFrameArray_reconstruct sigma F hdiag hskew h23 h31 h12
  have hv := actualSelfDualContraction_injective sigma hsigma x hx
    ![F 0 1,F 0 2,F 0 3] (by simpa only [← hF] using h)
  rw [hF,hv]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [actualSelfDualFrameArray]
end FiniteAlgebra

section Physical
variable {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The original metric Hodge equation implies the original three signed
complementary-pair equations. -/
theorem actualSelfDual_metric_rows (q : ASDGeometry.Complement G)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W)
    (hA : ASDGeometry.hodgeAt G g q A = A) :
    let e := metricFrame g q
    A ![e 2,e 3] = nativeOrientationSign G q • A ![e 0,e 1] ∧
    A ![e 3,e 1] = nativeOrientationSign G q • A ![e 0,e 2] ∧
    A ![e 1,e 2] = nativeOrientationSign G q • A ![e 0,e 3] := by
  have hh := nativeHodgeAt_metricCoefficients G g q A
  rw [hA] at hh
  refine ⟨?_,?_,?_⟩
  · simpa [actualTwoFormFrameCoefficient,actualTwoFormCoefficientHodge,
      ASDGeometry.pairFirst,ASDGeometry.pairSecond,ASDGeometry.complementaryPair]
      using congrFun hh (3 : Fin 6)
  · simpa [actualTwoFormFrameCoefficient,actualTwoFormCoefficientHodge,
      ASDGeometry.pairFirst,ASDGeometry.pairSecond,ASDGeometry.complementaryPair]
      using congrFun hh (4 : Fin 6)
  · simpa [actualTwoFormFrameCoefficient,actualTwoFormCoefficientHodge,
      ASDGeometry.pairFirst,ASDGeometry.pairSecond,ASDGeometry.complementaryPair]
      using congrFun hh (5 : Fin 6)

/-- Contraction with ANY nonzero physical vector determines the selfdual
form. There is no current-point orthogonality condition on this vector. -/
theorem actualSelfDual_eq_zero_of_contraction (q : ASDGeometry.Complement G)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W)
    (hA : ASDGeometry.hodgeAt G g q A = A)
    (v : TangentSpace (𝓡 4) q) (hv : v ≠ 0)
    (h : ∀ w, A ![v,w] = 0) : A=0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let e := metricFrame g q
  let x := (actualMetricBasis g q).repr v
  have hx : (fun i => x i) ≠ 0 := by
    intro hz
    apply hv
    apply (actualMetricBasis g q).repr.injective
    ext i
    simpa only [x,map_zero,Finsupp.zero_apply,Pi.zero_apply] using congrFun hz i
  have hvsum : (∑ i : Fin 4, x i • e i) = v := by
    simpa only [x,e,actualMetricBasis_apply] using (actualMetricBasis g q).sum_repr v
  have hcontract (i : Fin 4) : (∑ j : Fin 4, x j • A ![e j,e i])=0 := by
    have hh := h (e i)
    change A.toContinuousMultilinearMap.toMultilinearMap ![v,e i]=0 at hh
    rw [← hvsum,← twoSlotLinear_apply _ _ A.toContinuousMultilinearMap.toMultilinearMap] at hh
    change (∑ j : Fin 4, x j • A.toContinuousMultilinearMap.toMultilinearMap ![e j,e i])=0
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      twoSlotLinear_apply] using hh
  obtain ⟨h23,h31,h12⟩ := actualSelfDual_metric_rows G g q A hA
  have hzero := actualSelfDualRows_contraction_zero (nativeOrientationSign G q)
    (by simpa only [pow_two] using nativeOrientationSign_sq G q) x hx
    (fun i j => A ![e i,e j]) (fun i => actualTwoForm_same A (e i))
    (fun i j => actualTwoForm_swap A (e i) (e j)) h23 h31 h12 hcontract
  apply actualTwoForm_eq_of_metricCoefficients G g q
  funext k
  exact congrFun (congrFun hzero (ASDGeometry.pairFirst k)) (ASDGeometry.pairSecond k)

theorem actualSelfDual_eq_of_contraction (q : ASDGeometry.Complement G)
    (A B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W)
    (hA : ASDGeometry.hodgeAt G g q A = A)
    (hB : ASDGeometry.hodgeAt G g q B = B)
    (v : TangentSpace (𝓡 4) q) (hv : v ≠ 0)
    (h : ∀ w, A ![v,w] = B ![v,w]) : A=B := by
  apply sub_eq_zero.mp
  refine actualSelfDual_eq_zero_of_contraction G g q (A-B) ?_ v hv ?_
  · rw [sub_eq_add_neg,← neg_one_smul ℝ B,nativeHodgeAt_add,nativeHodgeAt_smul,hA,hB]
  · intro w
    simpa only [ContinuousAlternatingMap.sub_apply,sub_eq_zero] using h w
end Physical

#print axioms actualSelfDualContraction_leftInverse
#print axioms actualSelfDualContraction_injective
#print axioms actualSelfDualRows_contraction_zero
#print axioms actualSelfDual_metric_rows
#print axioms actualSelfDual_eq_zero_of_contraction
#print axioms actualSelfDual_eq_of_contraction
end KnotHolonomy.ContractRevision20261029.ActualSelfDualContractionInjectivity
end
