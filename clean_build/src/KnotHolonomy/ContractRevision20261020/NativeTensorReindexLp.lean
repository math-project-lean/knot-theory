import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorReindex
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! A fixed permutation of the actual tensor slots acts by a fixed
continuous permutation on the entire original metric coefficient vector.
This includes coefficient measurability, not only pointwise norm bounds. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeTensorReindexLp
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeCovariantCalculus

def nativeReindexCoefficient (n s : ℕ) {p r : ℕ} (e : Fin p ≃ Fin r)
    (c : EuclideanSpace ℝ ((Fin p → Fin n) × Fin s)) :
    EuclideanSpace ℝ ((Fin r → Fin n) × Fin s) :=
  WithLp.toLp 2 fun index => c (fun i => index.1 (e i),index.2)

theorem nativeReindexCoefficient_continuous (n s : ℕ) {p r : ℕ}
    (e : Fin p ≃ Fin r) : Continuous (nativeReindexCoefficient n s e) := by
  unfold nativeReindexCoefficient
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro index
  fun_prop

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  {s : ℕ} (basis : Module.Basis (Fin s) ℝ F) (weight : M → ℝ)

theorem nativeWeightedJet_reindex_coefficient {p r : ℕ} (e : Fin p ≃ Fin r)
    (T : Tensor (n := n) (V := V) p) (j : ℕ) (q : M) :
    weightedJet F g A basis weight (nativeTensorReindex e T) j q =
      nativeReindexCoefficient n s (nativeJetReindex e j)
        (weightedJet F g A basis weight T j q) := by
  apply PiLp.ext
  rintro ⟨index,out⟩
  simp only [weightedJet,nativeReindexCoefficient,PiLp.toLp_apply,nativeJetAt_reindex]

variable [MeasurableSpace M] (mu : Measure M)

theorem nativeWeightedJet_reindex_aestronglyMeasurable {p r : ℕ}
    (e : Fin p ≃ Fin r) (T : Tensor (n := n) (V := V) p) (j : ℕ)
    (hT : AEStronglyMeasurable (weightedJet F g A basis weight T j) mu) :
    AEStronglyMeasurable (weightedJet F g A basis weight
      (nativeTensorReindex e T) j) mu := by
  have heq : weightedJet F g A basis weight (nativeTensorReindex e T) j =
      nativeReindexCoefficient n s (nativeJetReindex e j) ∘
        weightedJet F g A basis weight T j := by
    funext q
    exact nativeWeightedJet_reindex_coefficient F g A basis weight e T j q
  rw [heq]
  exact (nativeReindexCoefficient_continuous n s (nativeJetReindex e j)).comp_aestronglyMeasurable hT

/-- The bound applies even when the source coefficients are nonmeasurable;
their original seminorm is then infinite. No frame-selection hypothesis is added. -/
theorem nativeWeightedJet_reindex_eLpNorm_le {p r : ℕ}
    (e : Fin p ≃ Fin r) (T : Tensor (n := n) (V := V) p) (j : ℕ) (exponent : ℝ≥0∞) :
    eLpNorm (weightedJet F g A basis weight (nativeTensorReindex e T) j) exponent mu ≤
      eLpNorm (weightedJet F g A basis weight T j) exponent mu := by
  by_cases hT : AEStronglyMeasurable (weightedJet F g A basis weight T j) mu
  · have hR := nativeWeightedJet_reindex_aestronglyMeasurable F g A basis weight mu e T j hT
    apply le_of_eq
    exact eLpNorm_congr_norm_ae hR hT
      (Eventually.of_forall (nativeWeightedJet_reindex_norm F g A basis weight e T j))
  · rw [eLpNorm_of_not_aestronglyMeasurable hT]
    exact le_top

#print axioms nativeWeightedJet_reindex_coefficient
#print axioms nativeWeightedJet_reindex_eLpNorm_le

end KnotHolonomy.ContractRevision20261020.NativeTensorReindexLp
