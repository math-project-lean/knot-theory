import KnotHolonomy.ContractRevision20261020.NativeBianchiTestFunctional
import KnotHolonomy.ContractRevision20261020.NativeSmoothWeakTests

/-! Every genuine original smooth-core connection and its SAME actual
curvature satisfy all original fixed-chart distributional Bianchi tests.
Only genuine compact tests are integrated; all integrands are proved
integrable before the pointwise native Bianchi equation is integrated. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus

private theorem nativeIntegral_sixTerms {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (a b c d e f : T → ℝ)
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hd : Integrable d μ) (he : Integrable e μ) (hf : Integrable f μ) :
    (∫ z, a z-b z+c z+(d z-e z+f z) ∂μ) =
      ((∫ z, a z ∂μ)-(∫ z, b z ∂μ)+(∫ z, c z ∂μ)) +
        ((∫ z, d z ∂μ)-(∫ z, e z ∂μ)+(∫ z, f z ∂μ)) := by
  calc
    _ = (∫ z, ((a-b)+c) z ∂μ) + (∫ z, ((d-e)+f) z ∂μ) := by
      simpa only [Pi.add_apply, Pi.sub_apply] using
        integral_add ((ha.sub hb).add hc) ((hd.sub he).add hf)
    _ = _ := by
      have habc := integral_add (ha.sub hb) hc
      have hdef := integral_add (hd.sub he) hf
      have hab := integral_sub ha hb
      have hde := integral_sub hd he
      simp only [Pi.add_apply, Pi.sub_apply] at habc hdef hab hde ⊢
      rw [habc, hab, hdef, hde]

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)

/-- Every genuine smooth original Aref+a obeys the full compact-test
Bianchi identity for its SAME specified native curvature. -/
theorem nativeSmoothCurvature_weakBianchi
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (Fref F : ASDClosedGraph.TwoForm E)
    (hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref)
    (hF : ASDClosedGraph.CurvatureRepresents E (addToConnection E Aref.val.val a) F) :
    nativeWeakCurvatureBianchi E J Aref Dref b a F := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hFT := originalPerturbedCurvature_smoothTensor E J Aref Dref a ha Fref F hFref hF
  have haLocal := nativeSmoothTensorCoefficient_locallyL2 AdjointModel b a ha
  have hFLocal := nativeSmoothTensorCoefficient_locallyL2 AdjointModel b
    (fun x => (F x).toContinuousMultilinearMap) hFT
  refine ⟨haLocal, hFLocal, ?_⟩
  intro q i j k out test htest hsupp hsub
  let U := chartDomain (n := 4) AdjointModel (V := Fiber E) q
  let f : Fin 4 → Fin 4 → Model 4 → ℝ := fun u v =>
    tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap) q ![u,v] out
  let df : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun t u v z =>
    fderiv ℝ (f u v) z (EuclideanSpace.basisFun (Fin 4) ℝ t)
  let c : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun t u v =>
    nativeCurvatureLowerCoefficient E J Aref Dref b a F q t u v out
  have hzero : ∀ z, z ∉ tsupport test → test z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have hD (t u v : Fin 4) : Integrable (fun z => df t u v z * test z) := by
    have hdcont : ContinuousOn (df t u v) U :=
      ((nativeSmoothTensorCoefficient_contDiffOn AdjointModel b
        (fun x => (F x).toContinuousMultilinearMap) hFT q ![u,v] out).continuousOn_fderiv_of_isOpen
          (nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber E) q) (by simp)).clm_apply
            continuousOn_const
    have hdloc : LocallyL2 U (df t u v) := by
      intro C hC hCU
      exact nativeContinuousOn_compact_memLp C hC _ (hdcont.mono hCU)
    exact nativeLocalL2_testPairing_integrable U (df t u v) hdloc (tsupport test) hsupp hsub
      test htest.continuous.continuousOn hzero
  have hC (t u v : Fin 4) := nativeCurvatureLower_testIntegral_eq E J Aref Dref b a F q t u v out
    test (haLocal q) (hFLocal q) htest.continuous hsupp hsub
  have hpoint (z : Model 4) :
      ((df i j k z-df j i k z+df k i j z)+(c i j k z-c j i k z+c k i j z))*test z = 0 := by
    by_cases hz : z ∈ tsupport test
    · have h := nativeScalarCurvature_bianchi E J Aref Dref b a ha Fref F hFref hF
        q z (hsub hz) i j k out
      change (df i j k z-df j i k z+df k i j z)+(c i j k z-c j i k z+c k i j z) = 0 at h
      rw [h, zero_mul]
    · rw [hzero z hz, mul_zero]
  have hIntegral :
      (∫ z, ((df i j k z-df j i k z+df k i j z)+
        (c i j k z-c j i k z+c k i j z))*test z) = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall hpoint)
  have hexpand :
      (fun z => ((df i j k z-df j i k z+df k i j z)+
        (c i j k z-c j i k z+c k i j z))*test z) =
      (fun z => ((df i j k z*test z-df j i k z*test z)+df k i j z*test z) +
        ((c i j k z*test z-c j i k z*test z)+c k i j z*test z)) := by
    funext z
    ring
  rw [hexpand] at hIntegral
  have hIntegrate := nativeIntegral_sixTerms volume
    (fun z => df i j k z*test z) (fun z => df j i k z*test z)
    (fun z => df k i j z*test z) (fun z => c i j k z*test z)
    (fun z => c j i k z*test z) (fun z => c k i j z*test z)
    (hD i j k) (hD j i k) (hD k i j) (hC i j k).1 (hC j i k).1 (hC k i j).1
  rw [hIntegrate] at hIntegral
  rw [(hC i j k).2, (hC j i k).2, (hC k i j).2] at hIntegral
  have hIBP (t u v : Fin 4) :
      (∫ z, df t u v z*test z) =
        -(∫ z, f u v z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ t)) :=
    nativeSmoothTensorCoefficient_test_identity AdjointModel b
      (fun x => (F x).toContinuousMultilinearMap) hFT q t ![u,v] out test htest hsupp hsub
  rw [hIBP i j k, hIBP j i k, hIBP k i j] at hIntegral
  change -(∫ z, f j k z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) +
    (∫ z, f i k z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ j)) -
    (∫ z, f i j z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ k)) +
    (nativeCurvatureLowerTestPairing E J Aref Dref b a F q i j k out test -
      nativeCurvatureLowerTestPairing E J Aref Dref b a F q j i k out test +
      nativeCurvatureLowerTestPairing E J Aref Dref b a F q k i j out test) = 0
  linarith

end KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
