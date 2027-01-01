import KnotHolonomy.ContractRevision20261020.NativeCovariantTwoFormBianchi
import KnotHolonomy.ContractRevision20261020.NativeCurvatureCyclicChart
import KnotHolonomy.ContractRevision20261020.NativeCurvatureBianchiDistribution
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorCoefficientAlgebra

/-! Exact original tensor algebra converting the corrected weak chart
partials into the intrinsic cyclic covariant curvature equation.  The
actual Christoffel corrections cancel by symmetry and alternation; no
smoothness of the curvature or its derivative is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.WeakCurvatureCyclicAlgebra
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeWeakCurvatureConstruction NativeSmoothBianchi NativeMetricCoordinates

private theorem cyclic_symmetric_correction_zero {n : ℕ}
    (gamma : Fin n → Fin n → Fin n → ℝ)
    (hgamma : ∀ l i j, gamma l i j = gamma l j i)
    (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = -f j i)
    (i j k : Fin n) :
    ((∑ l, gamma l i j * f l k) + ∑ l, gamma l i k * f j l) -
      ((∑ l, gamma l j i * f l k) + ∑ l, gamma l j k * f i l) +
      ((∑ l, gamma l k i * f l j) + ∑ l, gamma l k j * f i l) = 0 := by
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro l hl
  rw [hgamma l j i,hgamma l k i,hgamma l k j,hf j l]
  ring

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- Only cyclic permutation of the SAME actual rank-three tensor. -/
def tensorCyclicThree (T : CovariantTensor E 3) : CovariantTensor E 3 :=
  T - nativeTensorReindex (Equiv.swap (0 : Fin 3) 1) T +
    nativeTensorReindex ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)) T

theorem tensorCyclicThree_apply (T : CovariantTensor E 3)
    (q : ASDGeometry.Complement G) (X Y Z : TangentSpace (𝓡 4) q) :
    tensorCyclicThree E T q ![X,Y,Z] = T q ![X,Y,Z] - T q ![Y,X,Z] + T q ![Z,X,Y] := by
  have h1 : (fun i : Fin 3 => (![X,Y,Z] : Fin 3 → TangentSpace (𝓡 4) q)
      ((Equiv.swap (0 : Fin 3) 1) i)) = ![Y,X,Z] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (fun i : Fin 3 => (![X,Y,Z] : Fin 3 → TangentSpace (𝓡 4) q)
      (((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)) i)) = ![Z,X,Y] := by
    funext i
    fin_cases i <;> rfl
  change T q ![X,Y,Z] - T q (fun i => ![X,Y,Z] ((Equiv.swap (0 : Fin 3) 1) i)) +
    T q (fun i => ![X,Y,Z] (((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)) i)) = _
  rw [h1,h2]

variable {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)

theorem tensorCyclicThree_coefficient (T : CovariantTensor E 3)
    (q : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain AdjointModel (V := Fiber E) q)
      (i j k : Fin 4) (out : Fin r),
      tensorCoefficient AdjointModel b (tensorCyclicThree E T) q ![i,j,k] out z =
        tensorCoefficient AdjointModel b T q ![i,j,k] out z -
          tensorCoefficient AdjointModel b T q ![j,i,k] out z +
          tensorCoefficient AdjointModel b T q ![k,i,j] out z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz i j k out
  let x := (extChartAt (𝓡 4) q).symm z
  let L : Fiber E x →ₗ[ℝ] ℝ := (b.coord out).comp
    ((trivializationAt AdjointModel (Fiber E) q).continuousLinearEquivAt ℝ x hz.2).toLinearMap
  have ht (i j k : Fin 4) : (fun a : Fin 3 => chartFrame q z (![i,j,k] a)) =
      ![chartFrame q z i,chartFrame q z j,chartFrame q z k] := by
    funext a
    fin_cases a <;> rfl
  change L (tensorCyclicThree E T x (fun a => chartFrame q z (![i,j,k] a))) =
    L (T x (fun a => chartFrame q z (![i,j,k] a))) -
      L (T x (fun a => chartFrame q z (![j,i,k] a))) +
      L (T x (fun a => chartFrame q z (![k,i,j] a)))
  simp only [ht,tensorCyclicThree_apply,map_sub,map_add]

theorem twoForm_chart_coefficient_swap (F : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain AdjointModel (V := Fiber E) q)
      (i j : Fin 4) (out : Fin r),
      tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap) q ![i,j] out z =
        -tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap) q ![j,i] out z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz i j out
  let x := (extChartAt (𝓡 4) q).symm z
  let L : Fiber E x →ₗ[ℝ] ℝ := (b.coord out).comp
    ((trivializationAt AdjointModel (Fiber E) q).continuousLinearEquivAt ℝ x hz.2).toLinearMap
  have ht (i j : Fin 4) : (fun a : Fin 2 => chartFrame q z (![i,j] a)) =
      ![chartFrame q z i,chartFrame q z j] := by
    funext a
    fin_cases a <;> rfl
  change L (F x (fun a => chartFrame q z (![i,j] a))) =
    -L (F x (fun a => chartFrame q z (![j,i] a)))
  rw [ht,ht,nativeAlternatingPair_swap,map_neg]

variable (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
    (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The exact original tensor residual; no alternate curvature or
independent derivative is hidden in its definition. -/
def covariantBianchiTensor (a : CovariantTensor E 1) (F : ASDClosedGraph.TwoForm E)
    (D : CovariantTensor E 3) : CovariantTensor E 3 :=
  tensorCyclicThree E (D + nativeTensorCommutator E a (fun x => (F x).toContinuousMultilinearMap))

/-- Literal weak chart partials minus the original Bianchi source are
precisely the actual cyclic covariant tensor coefficient. -/
theorem covariantBianchiTensor_coefficient
    (a : CovariantTensor E 1) (F : ASDClosedGraph.TwoForm E) (D : CovariantTensor E 3)
    (q : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain AdjointModel (V := Fiber E) q)
      (i j k : Fin 4) (out : Fin r),
      tensorCoefficient AdjointModel b (covariantBianchiTensor E a F D) q ![i,j,k] out z =
        weakPartialCoefficient AdjointModel g Dref.val b
          (fun x => (F x).toContinuousMultilinearMap) D q i ![j,k] out z -
        weakPartialCoefficient AdjointModel g Dref.val b
          (fun x => (F x).toContinuousMultilinearMap) D q j ![i,k] out z +
        weakPartialCoefficient AdjointModel g Dref.val b
          (fun x => (F x).toContinuousMultilinearMap) D q k ![i,j] out z -
        nativeCurvatureBianchiSource E J Aref Dref b a F q i j k out z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz i j k out
  let f := fun i j => tensorCoefficient AdjointModel b
    (fun x => (F x).toContinuousMultilinearMap) q ![i,j] out z
  have hcorr := cyclic_symmetric_correction_zero (fun l i j => christoffel g q z l i j)
    (fun l i j => christoffel_symmetric g q z l i j) f
    (fun i j => twoForm_chart_coefficient_swap E J b F q z hz i j out) i j k
  have hu0 (i j l : Fin 4) : Function.update (![i,j] : Fin 2 → Fin 4) 0 l = ![l,j] := by
    funext s
    fin_cases s <;> simp
  have hu1 (i j l : Fin 4) : Function.update (![i,j] : Fin 2 → Fin 4) 1 l = ![i,l] := by
    funext s
    fin_cases s <;> simp
  have hcase (i j k : Fin 4) : Fin.cases i (![j,k] : Fin 2 → Fin 4) = ![i,j,k] := rfl
  rw [covariantBianchiTensor,tensorCyclicThree_coefficient E J b _ q z hz]
  rw [actualTensorCoefficient_add AdjointModel b q z hz,
    actualTensorCoefficient_add AdjointModel b q z hz,
    actualTensorCoefficient_add AdjointModel b q z hz]
  rw [nativeCurvatureBianchiSource,
    nativeCurvatureLowerCoefficient_eq_bracket E J b Aref Dref a F q z hz i j k out,
    nativeCurvatureLowerCoefficient_eq_bracket E J b Aref Dref a F q z hz j i k out,
    nativeCurvatureLowerCoefficient_eq_bracket E J b Aref Dref a F q z hz k i j out]
  simp only [weakPartialCoefficient,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,hu0,hu1,hcase]
  dsimp only [f] at hcorr
  linarith

theorem covariantBianchiTensor_apply
    (a : CovariantTensor E 1) (F : ASDClosedGraph.TwoForm E) (D : CovariantTensor E 3)
    (q : ASDGeometry.Complement G) (X Y Z : TangentSpace (𝓡 4) q) :
    covariantBianchiTensor E a F D q ![X,Y,Z] =
      (D q ![X,Y,Z] + actualCommutator (E.Fiber q) (a q (fun _ => X)) (F q ![Y,Z])) -
      (D q ![Y,X,Z] + actualCommutator (E.Fiber q) (a q (fun _ => Y)) (F q ![X,Z])) +
      (D q ![Z,X,Y] + actualCommutator (E.Fiber q) (a q (fun _ => Z)) (F q ![X,Y])) := by
  rw [covariantBianchiTensor,tensorCyclicThree_apply]
  have hl (X Y Z : TangentSpace (𝓡 4) q) :
      (fun i : Fin 1 => (![X,Y,Z] : Fin 3 → TangentSpace (𝓡 4) q) (Fin.castAdd 2 i)) =
        (fun _ => X) := by
    funext i
    fin_cases i
    rfl
  have hr (X Y Z : TangentSpace (𝓡 4) q) :
      (fun i : Fin 2 => (![X,Y,Z] : Fin 3 → TangentSpace (𝓡 4) q) (Fin.natAdd 1 i)) =
        ![Y,Z] := by
    funext i
    fin_cases i <;> rfl
  simp only [Pi.add_apply,ContinuousMultilinearMap.add_apply,
    nativeTensorCommutator_apply (p := 1) (r := 2),hl,hr,
    ContinuousAlternatingMap.coe_toContinuousMultilinearMap]

#print axioms covariantBianchiTensor_coefficient
#print axioms covariantBianchiTensor_apply
end KnotHolonomy.ContractRevision20261029.WeakCurvatureCyclicAlgebra
end
