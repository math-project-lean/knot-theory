import KnotHolonomy.ContractRevision20261020.NativeSmoothCoreWeakAdmission
import KnotHolonomy.ContractRevision20261020.NativeWeakJetClassReconstruction
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Exact L² convergence from the literal original finite jet product.
The approximating tensors are the SAME native tensors of each smooth core
member; the limit at every order is the SAME canonical actual reconstruction
from the one limiting jet class. No derivative or physical witness is changed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open CovariantSobolev CovariantWeakSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  [MeasurableSpace M] (μ : Measure M) (p k : ℕ)

/-- Literal original jetLpMap convergence yields L² convergence of every
actual weightedJet to the coefficient array of the SAME canonical tensor. -/
theorem nativeCoreJet_weightedJet_tendsto
    (sequence : ℕ → SmoothFiniteNormCore F g A b μ (fun _ => 1) p k)
    (u : JetL2 (n := n) (r := r) μ p k)
    (hconv : Tendsto (fun N => jetLpMap F g A b μ (fun _ => 1) p k (sequence N)) atTop (𝓝 u))
    (j : Fin (k + 1)) :
    Tendsto (fun N => eLpNorm
      (weightedJet F g A b (fun _ => 1) (sequence N).val j.val -
        weightedTensor F g b (fun _ => 1)
          (nativeJetClassTensorFamily F (V := V) g b μ p k u j)) 2 μ) atTop (𝓝 0) := by
  have hcoordinate : Tendsto
      (fun N => jetLpMap F g A b μ (fun _ => 1) p k (sequence N) j) atTop (𝓝 (u j)) :=
    ((PiLp.continuous_apply 2
      (fun s : Fin (k + 1) => Lp (JetValue (n := n) (r := r) p s.val) 2 μ) j).tendsto u).comp hconv
  have hnorm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun N => jetLpMap F g A b μ (fun _ => 1) p k (sequence N) j) (u j)).mp hcoordinate
  apply hnorm.congr'
  apply Eventually.of_forall
  intro N
  have hsequence :
      (fun x => jetLpMap F g A b μ (fun _ => 1) p k (sequence N) j x) =ᵐ[μ]
        weightedJet F g A b (fun _ => 1) (sequence N).val j.val :=
    ((sequence N).property.2 j).coeFn_toLp
  have hlimit : (fun x => u j x) =ᵐ[μ]
      weightedTensor F g b (fun _ => 1)
        (nativeJetClassTensorFamily F (V := V) g b μ p k u j) :=
    Eventually.of_forall (fun x =>
      (congrFun (nativeJetClassTensorFamily_weighted F (V := V) g b μ p k u j) x).symm)
  exact eLpNorm_congr_ae (hsequence.sub hlimit)

/-- The preceding convergence for the actual smooth native tensors,
after the proved all-order agreement with the literal original jetAt. -/
theorem nativeCoreJet_nativeTensor_tendsto
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (sequence : ℕ → SmoothFiniteNormCore F g A b μ (fun _ => 1) p k)
    (u : JetL2 (n := n) (r := r) μ p k)
    (hconv : Tendsto (fun N => jetLpMap F g A b μ (fun _ => 1) p k (sequence N)) atTop (𝓝 u))
    (j : Fin (k + 1)) :
    Tendsto (fun N => eLpNorm
      (weightedTensor F g b (fun _ => 1)
        (nativeSmoothTensorJet F b g A hA (sequence N).val (sequence N).property.1 j.val).val -
        weightedTensor F g b (fun _ => 1)
          (nativeJetClassTensorFamily F (V := V) g b μ p k u j)) 2 μ) atTop (𝓝 0) := by
  simpa only [nativeSmoothTensorJet_weighted_eq] using
    nativeCoreJet_weightedJet_tendsto F g A b μ p k sequence u hconv j

/-- In particular the original core tensor itself converges to the SAME
canonical zero tensor. -/
theorem nativeCoreJet_zeroTensor_tendsto
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (sequence : ℕ → SmoothFiniteNormCore F g A b μ (fun _ => 1) p k)
    (u : JetL2 (n := n) (r := r) μ p k)
    (hconv : Tendsto (fun N => jetLpMap F g A b μ (fun _ => 1) p k (sequence N)) atTop (𝓝 u)) :
    Tendsto (fun N => eLpNorm
      (weightedTensor F g b (fun _ => 1) (sequence N).val -
        weightedTensor F g b (p := p) (fun _ => 1)
          (nativeJetClassTensorFamily F (V := V) g b μ p k u 0)) 2 μ) atTop (𝓝 0) :=
  nativeCoreJet_nativeTensor_tendsto F g A b μ p k hA sequence u hconv 0

/-- The SAME literal native first tensor converges to the canonical
first tensor whose coefficient array is exactly the original u at index one. -/
theorem nativeCoreJet_firstTensor_tendsto
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞) (hk : 0 < k)
    (sequence : ℕ → SmoothFiniteNormCore F g A b μ (fun _ => 1) p k)
    (u : JetL2 (n := n) (r := r) μ p k)
    (hconv : Tendsto (fun N => jetLpMap F g A b μ (fun _ => 1) p k (sequence N)) atTop (𝓝 u)) :
    Tendsto (fun N => eLpNorm
      (weightedTensor F g b (fun _ => 1)
        (nativeCovariantTensor F g A (sequence N).val (sequence N).property.1) -
        weightedTensor F g b (p := p + 1) (fun _ => 1)
          (nativeJetClassTensorFamily F (V := V) g b μ p k u ⟨1, Nat.succ_lt_succ hk⟩)) 2 μ)
      atTop (𝓝 0) :=
  nativeCoreJet_nativeTensor_tendsto F g A b μ p k hA sequence u hconv ⟨1, Nat.succ_lt_succ hk⟩

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
