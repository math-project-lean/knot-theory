import KnotHolonomy.ContractRevision20261020.NativeBianchiTestFunctional
import KnotHolonomy.ContractRevision20261020.NativeLocalL2LimitMembership

/-! Distributional Bianchi is closed under local L² convergence of the SAME
actual original a and F in every fixed chart. The original connection
coefficients and compact tests remain fixed. The genuinely nonlinear
commutator terms pass by L²×L² compact product tests, and no Bianchi relation
or local L² membership for the limit is supplied as an input conclusion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)

/-- The literal original compact-test Bianchi relation passes to the same
two actual tensor limits. Every coefficient limit is for the same a/F. -/
theorem nativeWeakCurvatureBianchi_of_localL2_limits
    (sequence : ℕ → ASDAdjoint.CovariantTensor E 1)
    (curvatures : ℕ → ASDClosedGraph.TwoForm E)
    (a : ASDAdjoint.CovariantTensor E 1) (F : ASDClosedGraph.TwoForm E)
    (hsequence : ∀ N,
      nativeWeakCurvatureBianchi E J Aref Dref b (sequence N) (curvatures N))
    (hconvA : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      ∀ (q : ASDGeometry.Complement G) (index : Fin 1 → Fin 4) (out : Fin r)
        (C : Set (Model 4)), IsCompact C →
        C ⊆ chartDomain (n := 4) AdjointModel (V := Fiber E) q →
        Tendsto (fun N => eLpNorm
          (tensorCoefficient AdjointModel b (sequence N) q index out -
            tensorCoefficient AdjointModel b a q index out) 2 (volume.restrict C)) atTop (𝓝 0))
    (hconvF : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      ∀ (q : ASDGeometry.Complement G) (index : Fin 2 → Fin 4) (out : Fin r)
        (C : Set (Model 4)), IsCompact C →
        C ⊆ chartDomain (n := 4) AdjointModel (V := Fiber E) q →
        Tendsto (fun N => eLpNorm
          (tensorCoefficient AdjointModel b
              (fun x => ((curvatures N) x).toContinuousMultilinearMap) q index out -
            tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
              q index out) 2 (volume.restrict C)) atTop (𝓝 0)) :
    nativeWeakCurvatureBianchi E J Aref Dref b a F := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  classical
  have ha (q : ASDGeometry.Complement G) (index : Fin 1 → Fin 4) (out : Fin r) :
      LocallyL2 (chartDomain (n := 4) AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel b a q index out) :=
    nativeLocallyL2_of_eLpNorm_sub_tendsto
      (chartDomain (n := 4) AdjointModel (V := Fiber E) q)
      (fun N => tensorCoefficient AdjointModel b (sequence N) q index out)
      (tensorCoefficient AdjointModel b a q index out)
      (fun N => (hsequence N).1 q index out) (hconvA q index out)
  have hF (q : ASDGeometry.Complement G) (index : Fin 2 → Fin 4) (out : Fin r) :
      LocallyL2 (chartDomain (n := 4) AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
          q index out) :=
    nativeLocallyL2_of_eLpNorm_sub_tendsto
      (chartDomain (n := 4) AdjointModel (V := Fiber E) q)
      (fun N => tensorCoefficient AdjointModel b
        (fun x => ((curvatures N) x).toContinuousMultilinearMap) q index out)
      (tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap) q index out)
      (fun N => (hsequence N).2.1 q index out) (hconvF q index out)
  refine ⟨ha,hF,?_⟩
  intro q i j k out test htest hsupp hsub
  let U := chartDomain (n := 4) AdjointModel (V := Fiber E) q
  have hzero : ∀ z, z ∉ tsupport test → test z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have hlinear (t u v : Fin 4) : Tendsto
      (fun N => ∫ z, tensorCoefficient AdjointModel b
        (fun x => ((curvatures N) x).toContinuousMultilinearMap) q ![u,v] out z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ t)) atTop
      (𝓝 (∫ z, tensorCoefficient AdjointModel b
        (fun x => (F x).toContinuousMultilinearMap) q ![u,v] out z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ t))) := by
    apply nativeLocalL2_testPairing_tendsto U
      (fun N => tensorCoefficient AdjointModel b
        (fun x => ((curvatures N) x).toContinuousMultilinearMap) q ![u,v] out)
      (tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap) q ![u,v] out)
      (fun N => (hsequence N).2.1 q ![u,v] out) (hF q ![u,v] out)
      (hconvF q ![u,v] out) (tsupport test) hsupp hsub
      (fun z => fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ t))
    · exact ((htest.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
    · intro z hz
      rw [fderiv_of_notMem_tsupport ℝ hz]
      rfl
  have hconnection (t u v : Fin 4) (input : Fin r) : Tendsto
      (fun N => ∫ z, tensorCoefficient AdjointModel b
        (fun x => ((curvatures N) x).toContinuousMultilinearMap) q ![u,v] input z *
          (connectionCoefficient AdjointModel Dref.val b q t out input z * test z)) atTop
      (𝓝 (∫ z, tensorCoefficient AdjointModel b
        (fun x => (F x).toContinuousMultilinearMap) q ![u,v] input z *
          (connectionCoefficient AdjointModel Dref.val b q t out input z * test z))) := by
    apply nativeLocalL2_testPairing_tendsto U
      (fun N => tensorCoefficient AdjointModel b
        (fun x => ((curvatures N) x).toContinuousMultilinearMap) q ![u,v] input)
      (tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap) q ![u,v] input)
      (fun N => (hsequence N).2.1 q ![u,v] input) (hF q ![u,v] input)
      (hconvF q ![u,v] input) (tsupport test) hsupp hsub
      (fun z => connectionCoefficient AdjointModel Dref.val b q t out input z * test z)
    · exact ((nativeConnectionCoefficient_continuousOn AdjointModel Dref.val b Dref.property.1
        q t out input).mono hsub).mul htest.continuous.continuousOn
    · intro z hz
      rw [hzero z hz, mul_zero]
  have hproduct (t u v : Fin 4) (left right : Fin r) : Tendsto
      (fun N => nativeCommutatorConstant b out left right * ∫ z,
        (tensorCoefficient AdjointModel b (sequence N) q ![t] left z *
          tensorCoefficient AdjointModel b
            (fun x => ((curvatures N) x).toContinuousMultilinearMap) q ![u,v] right z) * test z)
      atTop (𝓝 (nativeCommutatorConstant b out left right * ∫ z,
        (tensorCoefficient AdjointModel b a q ![t] left z *
          tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
            q ![u,v] right z) * test z)) := by
    exact tendsto_const_nhds.mul (nativeLocalL2_product_test_tendsto U
      (fun N => tensorCoefficient AdjointModel b (sequence N) q ![t] left)
      (fun N => tensorCoefficient AdjointModel b
        (fun x => ((curvatures N) x).toContinuousMultilinearMap) q ![u,v] right)
      (tensorCoefficient AdjointModel b a q ![t] left)
      (tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap) q ![u,v] right)
      (fun N => (hsequence N).1 q ![t] left) (fun N => (hsequence N).2.1 q ![u,v] right)
      (ha q ![t] left) (hF q ![u,v] right) (hconvA q ![t] left) (hconvF q ![u,v] right)
      (tsupport test) hsupp hsub test htest.continuous.continuousOn hzero)
  have hlower (t u v : Fin 4) : Tendsto
      (fun N => nativeCurvatureLowerTestPairing E J Aref Dref b
        (sequence N) (curvatures N) q t u v out test) atTop
      (𝓝 (nativeCurvatureLowerTestPairing E J Aref Dref b a F q t u v out test)) := by
    exact (tendsto_finsetSum Finset.univ (fun input _ => hconnection t u v input)).add
      (tendsto_finsetSum Finset.univ (fun left _ =>
        tendsto_finsetSum Finset.univ (fun right _ => hproduct t u v left right)))
  have htotal := (((hlinear i j k).neg.add (hlinear j i k)).sub (hlinear k i j)).add
    (((hlower i j k).sub (hlower j i k)).add (hlower k i j))
  exact tendsto_nhds_unique htotal (tendsto_const_nhds.congr' (Eventually.of_forall
    (fun N => ((hsequence N).2.2 q i j k out test htest hsupp hsub).symm)))

end KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
