import KnotHolonomy.ContractRevision20261020.NativeFixedChartCurvatureBianchi
import KnotHolonomy.ContractRevision20261020.NativeChartCommutatorCoefficients

/-! The literal original scalar Bianchi equation in a fixed actual chart.
The derivative is the actual Euclidean scalar derivative, the connection
coefficients are the original Dref coefficients, and the nonlinear term is
the exact original fiber commutator polynomial. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeWeakCurvatureConstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)

/-- Only the original fixed-chart zeroth-order terms in the derivative
of the SAME curvature, expressed in the given actual basis. -/
def nativeCurvatureLowerCoefficient (a : ASDAdjoint.CovariantTensor E 1)
    (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G)
    (i j k : Fin 4) (out : Fin r) : Model 4 → ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact fun z =>
    (∑ input : Fin r, connectionCoefficient AdjointModel Dref.val b q i out input z *
      tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap) q ![j,k] input z) +
    ∑ left : Fin r, ∑ right : Fin r,
      nativeCommutatorConstant b out left right * tensorCoefficient AdjointModel b a q ![i] left z *
        tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap) q ![j,k] right z

/-- Every original smooth-core curvature satisfies the actual scalar
fixed-chart Bianchi equation, with no extra curvature regularity premise. -/
theorem nativeScalarCurvature_bianchi
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (Fref F : ASDClosedGraph.TwoForm E)
    (hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref)
    (hF : ASDClosedGraph.CurvatureRepresents E (addToConnection E Aref.val.val a) F)
    (q : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain (n := 4) AdjointModel (V := Fiber E) q)
      (i j k : Fin 4) (out : Fin r),
      fderiv ℝ (tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
        q ![j,k] out) z (EuclideanSpace.basisFun (Fin 4) ℝ i) -
      fderiv ℝ (tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
        q ![i,k] out) z (EuclideanSpace.basisFun (Fin 4) ℝ j) +
      fderiv ℝ (tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
        q ![i,j] out) z (EuclideanSpace.basisFun (Fin 4) ℝ k) +
      (nativeCurvatureLowerCoefficient E J Aref Dref b a F q i j k out z -
        nativeCurvatureLowerCoefficient E J Aref Dref b a F q j i k out z +
        nativeCurvatureLowerCoefficient E J Aref Dref b a F q k i j out z) = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz i j k out
  let x := (extChartAt (𝓡 4) q).symm z
  let e := trivializationAt AdjointModel (Fiber E) q
  let L : Fiber E x →ₗ[ℝ] ℝ :=
    (b.coord out).comp (e.continuousLinearEquivAt ℝ x hz.2).toLinearMap
  have hFT := originalPerturbedCurvature_smoothTensor E J Aref Dref a ha Fref F hFref hF
  have hD (t u v : Fin 4) :
      L (Dref.val (nativeFixedTwoFormSection E F q u v) x (chartFrame q z t)) =
        fderiv ℝ (tensorCoefficient AdjointModel b (fun y => (F y).toContinuousMultilinearMap)
          q ![u,v] out) z (EuclideanSpace.basisFun (Fin 4) ℝ t) +
        ∑ input : Fin r, connectionCoefficient AdjointModel Dref.val b q t out input z *
          tensorCoefficient AdjointModel b (fun y => (F y).toContinuousMultilinearMap)
            q ![u,v] input z :=
    nativeConnection_tensorCoefficient_formula AdjointModel Dref.val b
      (fun y => (F y).toContinuousMultilinearMap) hFT q z hz t ![u,v] out
  have hcomm (t u v : Fin 4) :
      L (actualCommutator (E.Fiber x) (a x (fun _ => chartFrame q z t))
        (F x ![chartFrame q z u,chartFrame q z v])) =
      ∑ left : Fin r, ∑ right : Fin r,
        nativeCommutatorConstant b out left right * tensorCoefficient AdjointModel b a q ![t] left z *
          tensorCoefficient AdjointModel b (fun y => (F y).toContinuousMultilinearMap)
            q ![u,v] right z := by
    have haCoord (input : Fin r) : b.repr (e ⟨x,a x (fun _ => chartFrame q z t)⟩).2 input =
        tensorCoefficient AdjointModel b a q ![t] input z := by
      simp only [tensorCoefficient, Matrix.cons_fin_one]
      rfl
    have hFCoord (input : Fin r) :
        b.repr (e ⟨x,F x ![chartFrame q z u,chartFrame q z v]⟩).2 input =
          tensorCoefficient AdjointModel b (fun y => (F y).toContinuousMultilinearMap)
            q ![u,v] input z := by
      change b.repr (e ⟨x,F x ![chartFrame q z u,chartFrame q z v]⟩).2 input =
        b.repr (e ⟨x,F x (fun l => chartFrame q z (![u,v] l))⟩).2 input
      apply congrArg (fun args : Fin 2 → TangentSpace (𝓡 4) x => b.repr (e ⟨x,F x args⟩).2 input)
      funext l
      fin_cases l <;> rfl
    have hc := nativeChartCommutator_coefficient b E J q x hz.2
      (a x (fun _ => chartFrame q z t)) (F x ![chartFrame q z u,chartFrame q z v]) out
    change b.repr (e ⟨x,actualCommutator (E.Fiber x) (a x (fun _ => chartFrame q z t))
      (F x ![chartFrame q z u,chartFrame q z v])⟩).2 out = _
    dsimp only [e] at haCoord hFCoord ⊢
    simpa only [haCoord, hFCoord] using hc
  have h := congrArg L (nativeFixedChart_curvature_bianchi E J Aref Dref a ha Fref F hFref hF
    q z hz i j k)
  dsimp only [x] at hD hcomm
  simp only [map_add, map_sub, map_zero] at h
  rw [hD i j k, hD j i k, hD k i j, hcomm i j k, hcomm j i k, hcomm k i j] at h
  dsimp only [nativeCurvatureLowerCoefficient]
  linarith

end KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
