import KnotHolonomy.ContractRevision20261020.NativeLocalL2Limits
import KnotHolonomy.ContractRevision20261020.NativeWeakDerivativeUniqueness
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Integration by parts for the literal coefficients of an ORIGINAL
smooth tensor on its ORIGINAL common chart domain. The coefficient is only
assumed smooth on that domain; no global smoothness of a partial chart off
its source, and no support restriction on the tensor, is introduced. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ}

/-- A locally smooth coefficient has the literal compact-test integration
by parts identity. The global integration theorem only needs coefficient
differentiability on the test support, exactly where the actual chart exists. -/
theorem nativeLocalSmooth_partial_test_identity
    (U : Set (Model n)) (hU : IsOpen U) (f : Model n → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (v : Model n)
    (test : Model n → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupp : HasCompactSupport test) (hsub : tsupport test ⊆ U) :
    (∫ z, fderiv ℝ f z v * test z) = -(∫ z, f z * fderiv ℝ test z v) := by
  have hflocal : LocallyL2 U f := by
    intro C hC hCU
    exact nativeContinuousOn_compact_memLp C hC f (hf.continuousOn.mono hCU)
  have hdfcont : ContinuousOn (fun z => fderiv ℝ f z v) U :=
    (hf.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hdflocal : LocallyL2 U (fun z => fderiv ℝ f z v) := by
    intro C hC hCU
    exact nativeContinuousOn_compact_memLp C hC _ (hdfcont.mono hCU)
  have hzero : ∀ z, z ∉ tsupport test → test z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have hIderivative : Integrable (fun z => fderiv ℝ f z v * test z) :=
    nativeLocalL2_testPairing_integrable U (fun z => fderiv ℝ f z v) hdflocal
      (tsupport test) hsupp hsub test htest.continuous.continuousOn hzero
  have hIproduct : Integrable (fun z => f z * test z) :=
    nativeLocalL2_testPairing_integrable U f hflocal
      (tsupport test) hsupp hsub test htest.continuous.continuousOn hzero
  have htestD : Continuous (fun z => fderiv ℝ test z v) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have hItest : Integrable (fun z => f z * fderiv ℝ test z v) := by
    apply nativeLocalL2_testPairing_integrable U f hflocal
      (tsupport test) hsupp hsub (fun z => fderiv ℝ test z v) htestD.continuousOn
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Model n))) (f := f) (g := test) (v := v)
    hIderivative hItest hIproduct
    (fun z hz => ((hf z (hsub hz)).contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp))
    (fun z _ => (htest.differentiable (by simp)) z)
  simpa only [neg_neg] using congrArg Neg.neg h.symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- The original SmoothTensor condition gives actual smoothness of every
literal scalar coefficient in every fixed original common chart. -/
theorem nativeSmoothTensorCoefficient_contDiffOn {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (q : M) (index : Fin p → Fin n) (out : Fin r) :
    ContDiffOn ℝ ∞ (tensorCoefficient F b a q index out)
      (chartDomain (n := n) F (V := V) q) := by
  letI : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  have h := (b.coord out).toContinuousLinearMap.contDiff.comp_contDiffOn (ha q index)
  convert h using 1 <;> rfl

/-- Original smooth tensor coefficients are locally L², without any
global finite norm or support condition on the tensor. -/
theorem nativeSmoothTensorCoefficient_locallyL2 {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (q : M) (index : Fin p → Fin n) (out : Fin r) :
    LocallyL2 (chartDomain (n := n) F (V := V) q)
      (tensorCoefficient F b a q index out) := by
  intro C hC hCU
  exact nativeContinuousOn_compact_memLp C hC _
    ((nativeSmoothTensorCoefficient_contDiffOn F b a ha q index out).continuousOn.mono hCU)

/-- The literal actual coefficient satisfies the exact original compact
test identity with its actual chart partial derivative. -/
theorem nativeSmoothTensorCoefficient_test_identity {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (q : M) (i : Fin n) (index : Fin p → Fin n) (out : Fin r)
    (test : Model n → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupp : HasCompactSupport test)
    (hsub : tsupport test ⊆ chartDomain (n := n) F (V := V) q) :
    (∫ z, fderiv ℝ (tensorCoefficient F b a q index out) z
      (EuclideanSpace.basisFun (Fin n) ℝ i) * test z) =
      -(∫ z, tensorCoefficient F b a q index out z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) :=
  nativeLocalSmooth_partial_test_identity
    (chartDomain (n := n) F (V := V) q) (nativeWeakChartDomain_isOpen (n := n) F (V := V) q)
    (tensorCoefficient F b a q index out)
    (nativeSmoothTensorCoefficient_contDiffOn F b a ha q index out)
    (EuclideanSpace.basisFun (Fin n) ℝ i) test htest hsupp hsub

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
