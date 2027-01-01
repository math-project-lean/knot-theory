import KnotHolonomy.ContractRevision20261020.NativeLocalFourierCongruence
import KnotHolonomy.ContractRevision20261020.NativeTensorTestConvergence

/-! Local Fourier regularity of the actual fixed-chart coefficients
respects addition and the literal reindexing of tensor arguments. The
addition identity is used only on the original common chart domain. -/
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

theorem nativeTensorCoefficient_add_localFourierSobolev {p : ℕ}
    (a b : Tensor (n := n) (V := V) p) (q : M) (s : ℝ)
    (ha : ∀ index out, nativeLocalFourierSobolev (chartDomain F (V := V) q)
      (tensorCoefficient F basis a q index out) s)
    (hb : ∀ index out, nativeLocalFourierSobolev (chartDomain F (V := V) q)
      (tensorCoefficient F basis b q index out) s) :
    ∀ index out, nativeLocalFourierSobolev (chartDomain F (V := V) q)
      (tensorCoefficient F basis (a+b) q index out) s := by
  intro index out
  have heq : tensorCoefficient F basis a q index out + tensorCoefficient F basis b q index out
      =ᵐ[volume.restrict (chartDomain F (V := V) q)] tensorCoefficient F basis (a+b) q index out := by
    filter_upwards [ae_restrict_mem (nativeWeakChartDomain_isOpen F (V := V) q).measurableSet]
      with z hz
    exact (actualTensorCoefficient_add F basis q z hz a b index out).symm
  exact nativeLocalFourierSobolev_of_ae_eq
    (nativeLocalFourierSobolev_add (ha index out) (hb index out)) heq

theorem nativeTensorCoefficient_reindex_localFourierSobolev {p t : ℕ}
    (e : Fin p ≃ Fin t) (a : Tensor (n := n) (V := V) p) (q : M) (s : ℝ)
    (ha : ∀ index out, nativeLocalFourierSobolev (chartDomain F (V := V) q)
      (tensorCoefficient F basis a q index out) s) :
    ∀ index out, nativeLocalFourierSobolev (chartDomain F (V := V) q)
      (tensorCoefficient F basis (nativeTensorReindex e a) q index out) s := by
  intro index out
  exact ha (fun i => index (e i)) out

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
