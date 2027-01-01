import KnotHolonomy.ContractRevision20261020.NativeLocalBianchiDistribution
import KnotHolonomy.ContractRevision20261020.NativeBianchiTestFunctional

/-! The original scalar weak Bianchi identity is the genuine local
first-order system for the same curvature coefficients. Its exact source
is the negative original cyclic connection/commutator term. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeFourierRegularity

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

def nativeCurvatureBianchiSource (a : ASDAdjoint.CovariantTensor E 1)
    (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G)
    (i j k : Fin 4) (out : Fin r) (z : Model 4) : ℝ :=
  -(nativeCurvatureLowerCoefficient E J Aref Dref b a F q i j k out z -
    nativeCurvatureLowerCoefficient E J Aref Dref b a F q j i k out z +
    nativeCurvatureLowerCoefficient E J Aref Dref b a F q k i j out z)

/-- No regularity of the source is assumed here. The original weak
Bianchi tests themselves give this exact integral identity, with all
individual lower-order integrals justified by the same local L² data. -/
theorem nativeWeakCurvatureBianchi_cyclic_test
    (a : ASDAdjoint.CovariantTensor E 1) (F : ASDClosedGraph.TwoForm E)
    (hB : nativeWeakCurvatureBianchi E J Aref Dref b a F)
    (q : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (i j k : Fin 4) (out : Fin r) (test : Model 4 → ℝ),
      ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      -(∫ z, tensorCoefficient ASDAdjoint.AdjointModel b
        (fun x => (F x).toContinuousMultilinearMap) q ![j,k] out z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) +
      (∫ z, tensorCoefficient ASDAdjoint.AdjointModel b
        (fun x => (F x).toContinuousMultilinearMap) q ![i,k] out z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ j)) -
      (∫ z, tensorCoefficient ASDAdjoint.AdjointModel b
        (fun x => (F x).toContinuousMultilinearMap) q ![i,j] out z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ k)) =
        ∫ z, nativeCurvatureBianchiSource E J Aref Dref b a F q i j k out z*test z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro i j k out test ht hc hsub
  have h1 := nativeCurvatureLower_testIntegral_eq E J Aref Dref b a F q i j k out test
    (hB.1 q) (hB.2.1 q) ht.continuous hc hsub
  have h2 := nativeCurvatureLower_testIntegral_eq E J Aref Dref b a F q j i k out test
    (hB.1 q) (hB.2.1 q) ht.continuous hc hsub
  have h3 := nativeCurvatureLower_testIntegral_eq E J Aref Dref b a F q k i j out test
    (hB.1 q) (hB.2.1 q) ht.continuous hc hsub
  have h := hB.2.2 q i j k out test ht hc hsub
  have hsum := integral_add (h1.1.sub h2.1) h3.1
  simp only [Pi.sub_apply] at hsum
  simp only [nativeCurvatureBianchiSource,neg_mul,add_mul,sub_mul]
  rw [integral_neg,hsum,integral_sub h1.1 h2.1,
    h1.2,h2.2,h3.2]
  linarith

/-- Actual local Fourier data for the SAME original curvature and actual
Bianchi source imply the genuine H^s bound for d(psi F). This statement
uses the native first-order derivatives of the original chart functions. -/
theorem nativeCurvature_cutoff_Bianchi_memSobolev
    (a : ASDAdjoint.CovariantTensor E 1) (F : ASDClosedGraph.TwoForm E)
    (hB : nativeWeakCurvatureBianchi E J Aref Dref b a F)
    (q : ASDGeometry.Complement G) (out : Fin r) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let U := chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
    let f := fun i j => tensorCoefficient ASDAdjoint.AdjointModel b
      (fun x => (F x).toContinuousMultilinearMap) q ![i,j] out
    ∀ (s : ℝ) (hf : ∀ i j, nativeLocalFourierSobolev U (f i j) s)
      (hg : ∀ i j k, nativeLocalFourierSobolev U
        (nativeCurvatureBianchiSource E J Aref Dref b a F q i j k out) s)
      (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi)
      (hc : HasCompactSupport psi) (hsub : tsupport psi ⊆ U) (i j k : Fin 4),
      MemSobolev s 2 (nativeDistributionExteriorTwo
        (nativeLocalizedTwoFormDistribution U f (fun i j => (hf i j).1)
          psi hpsi hc hsub) i j k) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  intro s hf hg psi hpsi hc hsub i j k
  apply nativeLocalBianchi_cutoff_exterior_memSobolev
    (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
    (fun i j => tensorCoefficient ASDAdjoint.AdjointModel b
      (fun x => (F x).toContinuousMultilinearMap) q ![i,j] out)
    (fun i j k => nativeCurvatureBianchiSource E J Aref Dref b a F q i j k out)
    s hf hg _ psi hpsi hc hsub i j k
  exact fun i j k test ht hc hsub =>
    nativeWeakCurvatureBianchi_cyclic_test E J Aref Dref b a F hB q i j k out test ht hc hsub

end KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
