import KnotHolonomy.ContractRevision20261020.NativeSmoothCurvatureBianchi
import KnotHolonomy.ContractRevision20261020.NativePerturbedCurvatureTensor
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeFixedChartBracket
import KnotHolonomy.ContractRevision20261020.NativeConnectionCoefficientFormula

/-! Actual Bianchi in one fixed original chart. Global smooth fields are
chosen only as genuine tests and agree as germs with the SAME fixed chart
frame. Native derivative locality and the actual zero bracket of coordinate
fields remove them from the resulting equation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeWeakCurvatureConstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

/-- A literal contraction of the SAME two-form by two original fixed-chart
fields. Its values away from this chart are never used in chart identities. -/
def nativeFixedTwoFormSection (F : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) (i j : Fin 4) : Section E :=
  fun x => F x (fun l => nativeFixedChartField (n := 4) q (![i,j] l) x)

variable (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The same actual curvature satisfies the native coordinate-frame
Bianchi equation at every point of the ORIGINAL common chart domain. -/
theorem nativeFixedChart_curvature_bianchi
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (Fref F : ASDClosedGraph.TwoForm E)
    (hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref)
    (hF : ASDClosedGraph.CurvatureRepresents E (addToConnection E Aref.val.val a) F)
    (q : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain (n := 4) AdjointModel (V := Fiber E) q) (i j k : Fin 4),
      let x := (extChartAt (𝓡 4) q).symm z
      (Dref.val (nativeFixedTwoFormSection E F q j k) x (chartFrame q z i) +
          actualCommutator (E.Fiber x) (a x (fun _ => chartFrame q z i))
            (F x ![chartFrame q z j,chartFrame q z k])) -
        (Dref.val (nativeFixedTwoFormSection E F q i k) x (chartFrame q z j) +
          actualCommutator (E.Fiber x) (a x (fun _ => chartFrame q z j))
            (F x ![chartFrame q z i,chartFrame q z k])) +
        (Dref.val (nativeFixedTwoFormSection E F q i j) x (chartFrame q z k) +
          actualCommutator (E.Fiber x) (a x (fun _ => chartFrame q z k))
            (F x ![chartFrame q z i,chartFrame q z j])) = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz i j k
  let x := (extChartAt (𝓡 4) q).symm z
  have hxc : x ∈ (extChartAt (𝓡 4) q).source := (extChartAt (𝓡 4) q).map_target hz.1
  have hxt : x ∈ (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hxc
  obtain ⟨X,hX,hXloc⟩ := exists_globalFixedChartFieldsAt (n := 4) q x hxc
  have hvalue (t : Fin 4) : X t x = chartFrame q z t :=
    ((hXloc.self_of_nhds) t).trans (nativeFixedChartField_on_chart q z hz.1 t)
  have hbracket (t u : Fin 4) : _root_.VectorField.mlieBracket (𝓡 4) (X t) (X u) x = 0 := by
    have ht : X t =ᶠ[𝓝 x] nativeFixedChartField q t := by
      filter_upwards [hXloc] with y hy
      exact hy t
    have hu : X u =ᶠ[𝓝 x] nativeFixedChartField q u := by
      filter_upwards [hXloc] with y hy
      exact hy u
    exact (ht.mlieBracket_vectorField_eq hu).trans
      (nativeFixedChartField_mlieBracket_zero q x hxc t u)
  have hFT : SmoothTensor AdjointModel (fun y => (F y).toContinuousMultilinearMap) :=
    originalPerturbedCurvature_smoothTensor E J Aref Dref a ha Fref F hFref hF
  have hD (t u v : Fin 4) :
      Dref.val (fun y => F y ![X u y,X v y]) x (X t x) =
        Dref.val (nativeFixedTwoFormSection E F q u v) x (chartFrame q z t) := by
    have hleft := originalPerturbedCurvature_contraction_smooth E J Aref Dref a ha
      Fref F hFref hF (X u) (X v) (hX u) (hX v)
    have hright := nativeSmoothTensor_fixedChart_contraction_contMDiffAt AdjointModel
      (fun y => (F y).toContinuousMultilinearMap) hFT q x hxt ![u,v]
    have heq : ∀ᶠ y in 𝓝 x,
        F y ![X u y,X v y] = nativeFixedTwoFormSection E F q u v y := by
      filter_upwards [hXloc] with y hy
      apply congrArg (F y)
      funext l
      fin_cases l
      · exact hy u
      · exact hy v
    have hnative := Dref.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hleft x).mdifferentiableAt (by simp)) (hright.mdifferentiableAt (by simp))
      (by simp) heq
    rw [hvalue t]
    exact congrArg (fun L : TangentSpace (𝓡 4) x →L[ℝ] Fiber E x => L (chartFrame q z t)) hnative
  have h := nativePerturbedCurvature_bianchi E J Aref Dref a ha Fref F hFref hF
    (X i) (X j) (X k) (hX i) (hX j) (hX k) x
  rw [hD i j k, hD j i k, hD k i j,
    hbracket i j, hbracket i k, hbracket j k] at h
  have hzero (v : TangentSpace (𝓡 4) x) : F x ![0,v] = 0 :=
    (F x).map_coord_zero 0 rfl
  simp only [hzero, sub_zero, add_zero] at h
  simp only [hvalue] at h
  exact h

end KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
