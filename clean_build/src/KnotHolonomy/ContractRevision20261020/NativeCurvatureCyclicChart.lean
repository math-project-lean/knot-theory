import KnotHolonomy.ContractRevision20261020.NativeCurvatureCubicCancellation
import KnotHolonomy.ContractRevision20261020.NativeScalarCurvatureBianchi
import KnotHolonomy.ContractRevision20261020.NativeChartTensorCommutator

/-! The cubic Bianchi cancellation in the literal original fixed-chart
coefficients. The same actual chart and its linear fiber coordinate map
are used on every term. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeWeakCurvatureConstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)

/-- Rank-three commutator coefficients evaluate the exact one-form and
two-tensor on the same chart-frame triple. -/
theorem nativeTensorCommutator_chart_triple
    (a : ASDAdjoint.CovariantTensor E 1) (B : ASDAdjoint.CovariantTensor E 2)
    (q : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (i j k : Fin 4) (out : Fin r),
      tensorCoefficient AdjointModel b (nativeTensorCommutator E a B) q ![i,j,k] out z =
        b.repr ((trivializationAt AdjointModel (Fiber E) q)
          ⟨(extChartAt (𝓡 4) q).symm z,
            actualCommutator (E.Fiber ((extChartAt (𝓡 4) q).symm z))
              (a ((extChartAt (𝓡 4) q).symm z) ![chartFrame q z i])
              (B ((extChartAt (𝓡 4) q).symm z) ![chartFrame q z j,chartFrame q z k])⟩).2 out := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro i j k out
  have hleft : (fun ell : Fin 1 => chartFrame q z (![i,j,k] (Fin.castAdd 2 ell))) =
      ![chartFrame q z i] := by
    funext ell
    fin_cases ell
    rfl
  have hright : (fun ell : Fin 2 => chartFrame q z (![i,j,k] (Fin.natAdd 1 ell))) =
      ![chartFrame q z j,chartFrame q z k] := by
    funext ell
    fin_cases ell <;> rfl
  simp only [tensorCoefficient,nativeTensorCommutator_apply,hleft,hright]

/-- The original lower Bianchi coefficient is its fixed connection term
plus the coefficient of the actual native bracket tensor. -/
theorem nativeCurvatureLowerCoefficient_eq_bracket
    (Aref : ASDConfiguration.SmoothSU2Connection E)
    (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
    (a : ASDAdjoint.CovariantTensor E 1) (F : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain AdjointModel (V := Fiber E) q)
      (i j k : Fin 4) (out : Fin r),
      nativeCurvatureLowerCoefficient E J Aref Dref b a F q i j k out z =
        (∑ input : Fin r, connectionCoefficient AdjointModel Dref.val b q i out input z *
          tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
            q ![j,k] input z) +
        tensorCoefficient AdjointModel b
          (nativeTensorCommutator E a (fun x => (F x).toContinuousMultilinearMap))
            q ![i,j,k] out z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz i j k out
  have hleft : (fun ell : Fin 1 => (![i,j,k] : Fin 3 → Fin 4) (Fin.castAdd 2 ell)) = ![i] := by
    funext ell
    fin_cases ell
    rfl
  have hright : (fun ell : Fin 2 => (![i,j,k] : Fin 3 → Fin 4) (Fin.natAdd 1 ell)) = ![j,k] := by
    funext ell
    fin_cases ell <;> rfl
  have hcoef := nativeTensorCommutator_fixedChartCoefficient E J b a
    (fun x => (F x).toContinuousMultilinearMap) q z hz ![i,j,k] out
  simp only [hleft,hright] at hcoef
  exact congrArg
    (fun c => (∑ input : Fin r, connectionCoefficient AdjointModel Dref.val b q i out input z *
      tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
        q ![j,k] input z) + c) hcoef.symm

/-- Literal scalar chart form of the SAME curvature's cyclic bracket
cancellation. The right side contains only actual [a,Fref] and [a,da]
coefficients at six explicit permutations. -/
theorem nativeActualCurvature_cyclicBracket_coefficient
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain AdjointModel (V := Fiber E) q)
      (i j k : Fin 4) (out : Fin r),
      let cF := fun idx => tensorCoefficient AdjointModel b
        (nativeTensorCommutator E a
          (fun x => (actualWeakCurvature E a da Fref x).toContinuousMultilinearMap)) q idx out z
      let cR := fun idx => tensorCoefficient AdjointModel b
        (nativeTensorCommutator E a (fun x => (Fref x).toContinuousMultilinearMap)) q idx out z
      let cD := fun idx => tensorCoefficient AdjointModel b (nativeTensorCommutator E a da) q idx out z
      cF ![i,j,k] - cF ![j,i,k] + cF ![k,i,j] =
        (cR ![i,j,k] - cR ![j,i,k] + cR ![k,i,j]) +
        ((cD ![i,j,k]-cD ![i,k,j]) - (cD ![j,i,k]-cD ![j,k,i]) +
          (cD ![k,i,j]-cD ![k,j,i])) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz i j k out
  dsimp only
  let x := (extChartAt (𝓡 4) q).symm z
  let e := trivializationAt AdjointModel (Fiber E) q
  let L : Fiber E x →ₗ[ℝ] ℝ :=
    (b.coord out).comp (e.continuousLinearEquivAt ℝ x hz.2).toLinearMap
  have hcoord (B : ASDAdjoint.CovariantTensor E 2) (t v w : Fin 4) :
      L (actualCommutator (E.Fiber x) (a x ![chartFrame q z t])
        (B x ![chartFrame q z v,chartFrame q z w])) =
        tensorCoefficient AdjointModel b (nativeTensorCommutator E a B) q ![t,v,w] out z := by
    exact (nativeTensorCommutator_chart_triple E J b a B q z t v w out).symm
  have hformcoord (F : ASDClosedGraph.TwoForm E) (t v w : Fin 4) :
      L (actualCommutator (E.Fiber x) (a x ![chartFrame q z t])
        (F x ![chartFrame q z v,chartFrame q z w])) =
        tensorCoefficient AdjointModel b
          (nativeTensorCommutator E a (fun y => (F y).toContinuousMultilinearMap))
          q ![t,v,w] out z := by
    change L (actualCommutator (E.Fiber x) (a x ![chartFrame q z t])
      ((F x).toContinuousMultilinearMap ![chartFrame q z v,chartFrame q z w])) = _
    exact hcoord (fun y => (F y).toContinuousMultilinearMap) t v w
  have hsub (A B C : Fiber E x) :
      actualCommutator (E.Fiber x) A (B-C) =
        actualCommutator (E.Fiber x) A B - actualCommutator (E.Fiber x) A C :=
    (commutatorLinear (E.Fiber x) A).map_sub B C
  have h := congrArg L (actualWeakCurvature_cyclic_commutator E a da Fref x
    (chartFrame q z i) (chartFrame q z j) (chartFrame q z k))
  simp only [hsub,map_add,map_sub] at h
  rw [hformcoord (actualWeakCurvature E a da Fref) i j k,
    hformcoord (actualWeakCurvature E a da Fref) j i k,
    hformcoord (actualWeakCurvature E a da Fref) k i j,
    hformcoord Fref i j k,hformcoord Fref j i k,hformcoord Fref k i j,
    hcoord da i j k,hcoord da i k j,hcoord da j i k,hcoord da j k i,
    hcoord da k i j,hcoord da k j i] at h
  exact h

end KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
