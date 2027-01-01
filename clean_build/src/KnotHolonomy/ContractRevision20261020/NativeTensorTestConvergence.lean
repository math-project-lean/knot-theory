import KnotHolonomy.ContractRevision20261020.NativeWeakTestFunctional
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorCoefficientAlgebra
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorReindex

/-! Convergence of the literal fixed-chart compact test pairings of the
same actual tensor. This permits products at the highest derivative to
pass in local L¹, while their final L² membership is proved separately
for the same explicit limit tensor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeMetricCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)

/-- This property records only the actual scalar test integrals in every
original chart; it does not introduce a replacement tensor or derivative. -/
def nativeTensorTestTendsto {p : ℕ}
    (sequence : ℕ → Tensor (n := n) (V := V) p)
    (a : Tensor (n := n) (V := V) p) : Prop :=
  ∀ (q : M) (index : Fin p → Fin n) (out : Fin r)
    (C : Set (Model n)), IsCompact C → C ⊆ chartDomain F (V := V) q →
    ∀ (test : Model n → ℝ), ContinuousOn test C →
      (∀ z, z ∉ C → test z = 0) →
      Tendsto (fun N => nativeTensorTestPairing F basis (sequence N) q index out test)
        atTop (𝓝 (nativeTensorTestPairing F basis a q index out test))

theorem nativeTensorTestTendsto_of_localL2_limits {p : ℕ}
    (sequence : ℕ → Tensor (n := n) (V := V) p)
    (a : Tensor (n := n) (V := V) p)
    (hsequence : ∀ N q index out, LocallyL2 (chartDomain F (V := V) q)
      (tensorCoefficient F basis (sequence N) q index out))
    (ha : ∀ q index out, LocallyL2 (chartDomain F (V := V) q)
      (tensorCoefficient F basis a q index out))
    (hconv : ∀ (q : M) (index : Fin p → Fin n) (out : Fin r)
      (C : Set (Model n)), IsCompact C → C ⊆ chartDomain F (V := V) q →
        Tendsto (fun N => eLpNorm
          (tensorCoefficient F basis (sequence N) q index out -
            tensorCoefficient F basis a q index out) 2 (volume.restrict C)) atTop (𝓝 0)) :
    nativeTensorTestTendsto F basis sequence a := by
  intro q index out C hC hCU test htest hzero
  exact nativeLocalL2_testPairing_tendsto (chartDomain F (V := V) q)
    (fun N => tensorCoefficient F basis (sequence N) q index out)
    (tensorCoefficient F basis a q index out)
    (fun N => hsequence N q index out) (ha q index out) (hconv q index out)
    C hC hCU test htest hzero

theorem nativeTensorTestPairing_add {p : ℕ}
    (a c : Tensor (n := n) (V := V) p) (q : M)
    (index : Fin p → Fin n) (out : Fin r)
    (ha : LocallyL2 (chartDomain F (V := V) q)
      (tensorCoefficient F basis a q index out))
    (hc : LocallyL2 (chartDomain F (V := V) q)
      (tensorCoefficient F basis c q index out))
    (C : Set (Model n)) (hC : IsCompact C)
    (hCU : C ⊆ chartDomain F (V := V) q)
    (test : Model n → ℝ) (htest : ContinuousOn test C)
    (hzero : ∀ z, z ∉ C → test z = 0) :
    nativeTensorTestPairing F basis (a+c) q index out test =
      nativeTensorTestPairing F basis a q index out test +
        nativeTensorTestPairing F basis c q index out test := by
  have hI1 := nativeLocalL2_testPairing_integrable (chartDomain F (V := V) q)
    (tensorCoefficient F basis a q index out) ha C hC hCU test htest hzero
  have hI2 := nativeLocalL2_testPairing_integrable (chartDomain F (V := V) q)
    (tensorCoefficient F basis c q index out) hc C hC hCU test htest hzero
  have hexact : (fun z => tensorCoefficient F basis (a+c) q index out z*test z) =
      (fun z => tensorCoefficient F basis a q index out z*test z +
        tensorCoefficient F basis c q index out z*test z) := by
    funext z
    by_cases hz : z ∈ C
    · rw [actualTensorCoefficient_add F basis q z (hCU hz),add_mul]
    · simp only [hzero z hz,mul_zero,add_zero]
  change (∫ z, tensorCoefficient F basis (a+c) q index out z*test z) = _
  rw [hexact,integral_add hI1 hI2] <;> rfl

theorem nativeTensorTestTendsto_add {p : ℕ}
    (aN cN : ℕ → Tensor (n := n) (V := V) p)
    (a c : Tensor (n := n) (V := V) p)
    (haN : ∀ N q index out, LocallyL2 (chartDomain F (V := V) q)
      (tensorCoefficient F basis (aN N) q index out))
    (hcN : ∀ N q index out, LocallyL2 (chartDomain F (V := V) q)
      (tensorCoefficient F basis (cN N) q index out))
    (ha : ∀ q index out, LocallyL2 (chartDomain F (V := V) q)
      (tensorCoefficient F basis a q index out))
    (hc : ∀ q index out, LocallyL2 (chartDomain F (V := V) q)
      (tensorCoefficient F basis c q index out))
    (hconvA : nativeTensorTestTendsto F basis aN a)
    (hconvC : nativeTensorTestTendsto F basis cN c) :
    nativeTensorTestTendsto F basis (fun N => aN N+cN N) (a+c) := by
  intro q index out C hC hCU test htest hzero
  rw [nativeTensorTestPairing_add F basis a c q index out (ha q index out)
    (hc q index out) C hC hCU test htest hzero]
  exact ((hconvA q index out C hC hCU test htest hzero).add
    (hconvC q index out C hC hCU test htest hzero)).congr'
    (Eventually.of_forall (fun N =>
      (nativeTensorTestPairing_add F basis (aN N) (cN N) q index out
        (haN N q index out) (hcN N q index out) C hC hCU test htest hzero).symm))

/-- Only the positions of the same original arguments change. -/
theorem nativeTensorTestTendsto_reindex {p s : ℕ}
    (e : Fin p ≃ Fin s) (aN : ℕ → Tensor (n := n) (V := V) p)
    (a : Tensor (n := n) (V := V) p)
    (hconv : nativeTensorTestTendsto F basis aN a) :
    nativeTensorTestTendsto F basis (fun N => nativeTensorReindex e (aN N))
      (nativeTensorReindex e a) := by
  intro q index out C hC hCU test htest hzero
  exact hconv q (fun i => index (e i)) out C hC hCU test htest hzero

theorem nativeTensorCoefficient_add_locallyL2 {p : ℕ}
    (a c : Tensor (n := n) (V := V) p) (q : M)
    (index : Fin p → Fin n) (out : Fin r)
    (ha : LocallyL2 (chartDomain F (V := V) q)
      (tensorCoefficient F basis a q index out))
    (hc : LocallyL2 (chartDomain F (V := V) q)
      (tensorCoefficient F basis c q index out)) :
    LocallyL2 (chartDomain F (V := V) q)
      (tensorCoefficient F basis (a+c) q index out) := by
  intro C hC hCU
  have heq : tensorCoefficient F basis (a+c) q index out =ᵐ[volume.restrict C]
      tensorCoefficient F basis a q index out + tensorCoefficient F basis c q index out := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact actualTensorCoefficient_add F basis q z (hCU hz) a c index out
  exact (memLp_congr_ae heq).mpr ((ha C hC hCU).add (hc C hC hCU))

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
