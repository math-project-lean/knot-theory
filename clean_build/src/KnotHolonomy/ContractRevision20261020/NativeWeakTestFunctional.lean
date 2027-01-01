import KnotHolonomy.ContractRevision20261020.NativeLocalL2Limits
import KnotHolonomy.ContractRevision20261020.NativeLocalConnectionRegularity
import KnotHolonomy.ContractRevision20261020.NativeChristoffelRegularity

/-! The original covariant weak test expression is exactly a finite sum of
continuous scalar L² pairings. Every integral is proved integrable before
using Bochner linearity, with the same actual tensor and fixed chart. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- The literal scalar pairing of an actual tensor coefficient and test. -/
def nativeTensorTestPairing {p : ℕ} (a : Tensor (n := n) (V := V) p)
    (q : M) (index : Fin p → Fin n) (out : Fin r) (test : Model n → ℝ) : ℝ :=
  ∫ z, tensorCoefficient F b a q index out z * test z

/-- The literal original corrected weak-derivative test integral. -/
def nativeWeakPartialTestPairing {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (da : Tensor (n := n) (V := V) (p + 1))
    (q : M) (i : Fin n) (index : Fin p → Fin n) (out : Fin r) (test : Model n → ℝ) : ℝ :=
  ∫ z, weakPartialCoefficient F g A b a da q i index out z * test z

/-- Exact decomposition of the literal original corrected test integral.
Only local L² of the two actual tensors is needed, so this also applies to
limits before the weak derivative relation has been established. -/
theorem nativeWeakPartial_testIntegral_eq {p : ℕ}
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (a : Tensor (n := n) (V := V) p)
    (da : Tensor (n := n) (V := V) (p + 1))
    (q : M) (i : Fin n) (index : Fin p → Fin n) (out : Fin r)
    (fullIndex : Fin (p + 1) → Fin n) (hfull : fullIndex = Fin.cases i index)
    (ha : ∀ (j : Fin p → Fin n) (l : Fin r), LocallyL2 (chartDomain (n := n) F (V := V) q)
      (tensorCoefficient (n := n) F (V := V) b a q j l))
    (hda : LocallyL2 (chartDomain (n := n) F (V := V) q)
      (tensorCoefficient (n := n) F (V := V) b da q fullIndex out))
    (test : Model n → ℝ) (htest : Continuous test) (hsupp : HasCompactSupport test)
    (hsub : tsupport test ⊆ chartDomain (n := n) F (V := V) q) :
    nativeWeakPartialTestPairing F b g A a da q i index out test =
      nativeTensorTestPairing F b da q fullIndex out test -
      (∑ input : Fin r, nativeTensorTestPairing F b a q index input
        (fun z => connectionCoefficient F A b q i out input z * test z)) +
      ∑ slot : Fin p, ∑ j : Fin n,
        nativeTensorTestPairing F b a q (Function.update index slot j) out
          (fun z => christoffel g q z j i (index slot) * test z) := by
  classical
  let f0 : Model n → ℝ := fun z =>
    tensorCoefficient F b da q fullIndex out z * test z
  let f1 : Fin r → Model n → ℝ := fun input z =>
    tensorCoefficient F b a q index input z *
      (connectionCoefficient F A b q i out input z * test z)
  let f2 : Fin p → Fin n → Model n → ℝ := fun slot j z =>
    tensorCoefficient F b a q (Function.update index slot j) out z *
      (christoffel g q z j i (index slot) * test z)
  have hzero : ∀ z, z ∉ tsupport test → test z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have h0 : Integrable f0 :=
    nativeLocalL2_testPairing_integrable (chartDomain (n := n) F (V := V) q)
      (tensorCoefficient F b da q fullIndex out) hda
      (tsupport test) hsupp hsub test htest.continuousOn hzero
  have h1 (input : Fin r) : Integrable (f1 input) := by
    apply nativeLocalL2_testPairing_integrable
      (chartDomain (n := n) F (V := V) q)
      (tensorCoefficient F b a q index input) (ha index input)
      (tsupport test) hsupp hsub
      (fun z => connectionCoefficient F A b q i out input z * test z)
    · exact ((nativeConnectionCoefficient_continuousOn F A b hA q i out input).mono hsub).mul
        htest.continuousOn
    · intro z hz
      rw [hzero z hz, mul_zero]
  have h2 (slot : Fin p) (j : Fin n) : Integrable (f2 slot j) := by
    apply nativeLocalL2_testPairing_integrable
      (chartDomain (n := n) F (V := V) q)
      (tensorCoefficient F b a q (Function.update index slot j) out)
      (ha (Function.update index slot j) out) (tsupport test) hsupp hsub
      (fun z => christoffel g q z j i (index slot) * test z)
    · exact ((nativeChristoffel_continuousOn g q j i (index slot)).mono
        (hsub.trans inter_subset_left)).mul htest.continuousOn
    · intro z hz
      rw [hzero z hz, mul_zero]
  have hsum1 : Integrable (fun z => ∑ input : Fin r, f1 input z) :=
    integrable_finsetSum Finset.univ (fun input _ => h1 input)
  have hsum2a (slot : Fin p) : Integrable (fun z => ∑ j : Fin n, f2 slot j z) :=
    integrable_finsetSum Finset.univ (fun j _ => h2 slot j)
  have hsum2 : Integrable (fun z => ∑ slot : Fin p, ∑ j : Fin n, f2 slot j z) :=
    integrable_finsetSum Finset.univ (fun slot _ => hsum2a slot)
  have hexpand :
      (fun z => weakPartialCoefficient F g A b a da q i index out z * test z) =
      (fun z => f0 z - (∑ input : Fin r, f1 input z) +
        ∑ slot : Fin p, ∑ j : Fin n, f2 slot j z) := by
    funext z
    simp only [weakPartialCoefficient, hfull.symm, f0, f1, f2, sub_mul, add_mul,
      Finset.sum_mul, mul_assoc, mul_left_comm]
  change (∫ z, weakPartialCoefficient F g A b a da q i index out z * test z) =
    (∫ z, f0 z) - (∑ input : Fin r, ∫ z, f1 input z) +
    ∑ slot : Fin p, ∑ j : Fin n, ∫ z, f2 slot j z
  have haddIntegral :
      (∫ z, (f0 z - ∑ input : Fin r, f1 input z) +
        ∑ slot : Fin p, ∑ j : Fin n, f2 slot j z) =
      (∫ z, f0 z - ∑ input : Fin r, f1 input z) +
        ∫ z, ∑ slot : Fin p, ∑ j : Fin n, f2 slot j z := by
    simpa only [Pi.sub_apply] using integral_add (h0.sub hsum1) hsum2
  have hsubIntegral :
      (∫ z, f0 z - ∑ input : Fin r, f1 input z) =
      (∫ z, f0 z) - ∫ z, ∑ input : Fin r, f1 input z :=
    integral_sub h0 hsum1
  rw [hexpand, haddIntegral, hsubIntegral,
    integral_finsetSum Finset.univ (fun input _ => h1 input),
    integral_finsetSum Finset.univ (fun slot _ => hsum2a slot)]
  congr 1
  apply Finset.sum_congr rfl
  intro slot hslot
  exact integral_finsetSum Finset.univ (fun j _ => h2 slot j)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
