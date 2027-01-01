import KnotHolonomy.ContractRevision20261020.NativeScalarCurvatureBianchi
import KnotHolonomy.ContractRevision20261020.NativeLocalL2ProductLimits

/-! Compact distributional Bianchi tests for the SAME original a and F.
The actual fixed-chart zeroth-order term is proved integrable and is
identified with a finite sum of linear L² tests and genuine L²×L² product
tests. Every sum and integral refers to the same two actual tensors. -/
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

private theorem nativeLowerPolynomial_mul_test {r : ℕ}
    (B A T : Fin r → ℝ) (c : Fin r → Fin r → ℝ) (s : ℝ) :
    ((∑ input : Fin r, B input*T input) +
      ∑ left : Fin r, ∑ right : Fin r, c left right*A left*T right)*s =
      (∑ input : Fin r, T input*(B input*s)) +
        ∑ left : Fin r, ∑ right : Fin r, c left right*((A left*T right)*s) := by
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro input hinput
    ring
  · apply Finset.sum_congr rfl
    intro left hleft
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro right hright
    ring

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)

/-- The literal finite zeroth-order compact test expression. -/
def nativeCurvatureLowerTestPairing (a : ASDAdjoint.CovariantTensor E 1)
    (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G)
    (i j k : Fin 4) (out : Fin r) (test : Model 4 → ℝ) : ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact (∑ input : Fin r, ∫ z,
    tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap) q ![j,k] input z *
      (connectionCoefficient AdjointModel Dref.val b q i out input z * test z)) +
    ∑ left : Fin r, ∑ right : Fin r, nativeCommutatorConstant b out left right *
      ∫ z, (tensorCoefficient AdjointModel b a q ![i] left z *
        tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
          q ![j,k] right z) * test z

/-- The original scalar weak Bianchi property. In addition to local L²
of the same actual coefficient functions, it quantifies over every genuine
smooth compact test in every original common chart domain. -/
def nativeWeakCurvatureBianchi (a : ASDAdjoint.CovariantTensor E 1)
    (F : ASDClosedGraph.TwoForm E) : Prop := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact
    (∀ (q : ASDGeometry.Complement G) (index : Fin 1 → Fin 4) (out : Fin r),
      LocallyL2 (chartDomain (n := 4) AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel b a q index out)) ∧
    (∀ (q : ASDGeometry.Complement G) (index : Fin 2 → Fin 4) (out : Fin r),
      LocallyL2 (chartDomain (n := 4) AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap) q index out)) ∧
    ∀ (q : ASDGeometry.Complement G) (i j k : Fin 4) (out : Fin r)
      (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ chartDomain (n := 4) AdjointModel (V := Fiber E) q →
      -(∫ z, tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
        q ![j,k] out z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) +
      (∫ z, tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
        q ![i,k] out z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ j)) -
      (∫ z, tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
        q ![i,j] out z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ k)) +
      (nativeCurvatureLowerTestPairing E J Aref Dref b a F q i j k out test -
        nativeCurvatureLowerTestPairing E J Aref Dref b a F q j i k out test +
        nativeCurvatureLowerTestPairing E J Aref Dref b a F q k i j out test) = 0

/-- Actual integrability and the exact finite test decomposition, proved
before using Bochner linearity. Only local L² of the same a and F is used. -/
theorem nativeCurvatureLower_testIntegral_eq
    (a : ASDAdjoint.CovariantTensor E 1) (F : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) (i j k : Fin 4) (out : Fin r)
    (test : Model 4 → ℝ) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    (∀ (index : Fin 1 → Fin 4) (input : Fin r),
      LocallyL2 (chartDomain (n := 4) AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel b a q index input)) →
    (∀ (index : Fin 2 → Fin 4) (input : Fin r),
      LocallyL2 (chartDomain (n := 4) AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap) q index input)) →
    Continuous test → HasCompactSupport test →
    tsupport test ⊆ chartDomain (n := 4) AdjointModel (V := Fiber E) q →
    Integrable (fun z => nativeCurvatureLowerCoefficient E J Aref Dref b a F q i j k out z * test z) ∧
      (∫ z, nativeCurvatureLowerCoefficient E J Aref Dref b a F q i j k out z * test z) =
        nativeCurvatureLowerTestPairing E J Aref Dref b a F q i j k out test := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hF htest hsupp hsub
  classical
  let f1 : Fin r → Model 4 → ℝ := fun input z =>
    tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap) q ![j,k] input z *
      (connectionCoefficient AdjointModel Dref.val b q i out input z * test z)
  let f2 : Fin r → Fin r → Model 4 → ℝ := fun left right z =>
    nativeCommutatorConstant b out left right *
      ((tensorCoefficient AdjointModel b a q ![i] left z *
        tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
          q ![j,k] right z) * test z)
  have hzero : ∀ z, z ∉ tsupport test → test z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have h1 (input : Fin r) : Integrable (f1 input) := by
    apply nativeLocalL2_testPairing_integrable
      (chartDomain (n := 4) AdjointModel (V := Fiber E) q)
      (tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
        q ![j,k] input) (hF ![j,k] input) (tsupport test) hsupp hsub
      (fun z => connectionCoefficient AdjointModel Dref.val b q i out input z * test z)
    · exact ((nativeConnectionCoefficient_continuousOn AdjointModel Dref.val b
        Dref.property.1 q i out input).mono hsub).mul htest.continuousOn
    · intro z hz
      rw [hzero z hz, mul_zero]
  have h2 (left right : Fin r) : Integrable (f2 left right) :=
    (nativeLocalL2_product_test_integrable
      (chartDomain (n := 4) AdjointModel (V := Fiber E) q)
      (tensorCoefficient AdjointModel b a q ![i] left)
      (tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap) q ![j,k] right)
      (ha ![i] left) (hF ![j,k] right) (tsupport test) hsupp hsub test htest.continuousOn hzero).const_mul
        (nativeCommutatorConstant b out left right)
  have hsum1 : Integrable (fun z => ∑ input : Fin r, f1 input z) :=
    integrable_finsetSum Finset.univ (fun input _ => h1 input)
  have hsum2a (left : Fin r) : Integrable (fun z => ∑ right : Fin r, f2 left right z) :=
    integrable_finsetSum Finset.univ (fun right _ => h2 left right)
  have hsum2 : Integrable (fun z => ∑ left : Fin r, ∑ right : Fin r, f2 left right z) :=
    integrable_finsetSum Finset.univ (fun left _ => hsum2a left)
  have hexpand :
      (fun z => nativeCurvatureLowerCoefficient E J Aref Dref b a F q i j k out z * test z) =
      (fun z => (∑ input : Fin r, f1 input z) + ∑ left : Fin r, ∑ right : Fin r, f2 left right z) := by
    funext z
    exact nativeLowerPolynomial_mul_test
      (fun input => connectionCoefficient AdjointModel Dref.val b q i out input z)
      (fun input => tensorCoefficient AdjointModel b a q ![i] input z)
      (fun input => tensorCoefficient AdjointModel b
        (fun x => (F x).toContinuousMultilinearMap) q ![j,k] input z)
      (nativeCommutatorConstant b out) (test z)
  refine ⟨?_, ?_⟩
  · rw [hexpand]
    exact hsum1.add hsum2
  · rw [hexpand, integral_add hsum1 hsum2,
      integral_finsetSum Finset.univ (fun input _ => h1 input),
      integral_finsetSum Finset.univ (fun left _ => hsum2a left)]
    change (∑ input : Fin r, ∫ z, f1 input z) + (∑ left : Fin r, ∫ z, ∑ right : Fin r, f2 left right z) =
      (∑ input : Fin r, ∫ z, f1 input z) +
        ∑ left : Fin r, ∑ right : Fin r, nativeCommutatorConstant b out left right *
          ∫ z, (tensorCoefficient AdjointModel b a q ![i] left z *
            tensorCoefficient AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
              q ![j,k] right z) * test z
    congr 1
    apply Finset.sum_congr rfl
    intro left hleft
    rw [integral_finsetSum Finset.univ (fun right _ => h2 left right)]
    apply Finset.sum_congr rfl
    intro right hright
    exact integral_const_mul _ _

end KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
