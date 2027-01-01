import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeJetShift
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorReindex

/-!
The verified exact jet shift and slot reindexing also preserve the literal
original Lp admission. Rank transports are retained, and no pointwise norm
identity is used to silently infer measurability in a different fiber type.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev

def nativeJetCoefficientReindex {n dim p r : ℕ} (e : Fin p ≃ Fin r) (j : ℕ)
    (a : JetValue (n := n) (r := dim) p j) : JetValue (n := n) (r := dim) r j :=
  WithLp.toLp 2 fun index => a ((fun i => index.1 (nativeJetReindex e j i)),index.2)

theorem nativeJetCoefficientReindex_continuous {n dim p r : ℕ}
    (e : Fin p ≃ Fin r) (j : ℕ) :
    Continuous (nativeJetCoefficientReindex (n := n) (dim := dim) e j) := by
  unfold nativeJetCoefficientReindex
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro index
  exact PiLp.continuous_apply 2 _ ((fun i => index.1 (nativeJetReindex e j i)),index.2)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {dim : ℕ} (basis : Module.Basis (Fin dim) ℝ F)
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  [MeasurableSpace M] (mu : Measure M) (weight : M → ℝ)

theorem nativeWeightedJet_reindex_coefficient {p r : ℕ}
    (e : Fin p ≃ Fin r) (a : Tensor (n := n) (V := V) p) (j : ℕ) (q : M) :
    weightedJet F g A basis weight (nativeTensorReindex e a) j q =
      nativeJetCoefficientReindex e j (weightedJet F g A basis weight a j q) := by
  apply PiLp.ext
  rintro ⟨index,out⟩
  simp only [weightedJet,nativeJetCoefficientReindex,PiLp.toLp_apply,nativeJetAt_reindex]

theorem nativeWeightedJet_reindex_aestronglyMeasurable {p r : ℕ}
    (e : Fin p ≃ Fin r) (a : Tensor (n := n) (V := V) p) (j : ℕ)
    (ha : AEStronglyMeasurable (weightedJet F g A basis weight a j) mu) :
    AEStronglyMeasurable (weightedJet F g A basis weight (nativeTensorReindex e a) j) mu := by
  have heq : weightedJet F g A basis weight (nativeTensorReindex e a) j =
      nativeJetCoefficientReindex e j ∘ weightedJet F g A basis weight a j := by
    funext q
    exact nativeWeightedJet_reindex_coefficient F basis g A weight e a j q
  rw [heq]
  exact (nativeJetCoefficientReindex_continuous e j).comp_aestronglyMeasurable ha

theorem nativeWeightedJet_reindex_eLpNorm {p r : ℕ}
    (e : Fin p ≃ Fin r) (a : Tensor (n := n) (V := V) p) (j : ℕ) (s : ℝ≥0∞)
    (ha : AEStronglyMeasurable (weightedJet F g A basis weight a j) mu) :
    eLpNorm (weightedJet F g A basis weight (nativeTensorReindex e a) j) s mu =
      eLpNorm (weightedJet F g A basis weight a j) s mu := by
  exact eLpNorm_congr_norm_ae
    (nativeWeightedJet_reindex_aestronglyMeasurable F basis g A mu weight e a j ha) ha
    (Eventually.of_forall (fun q => nativeWeightedJet_reindex_norm F g A basis weight e a j q))

theorem nativeWeightedJet_reindex_memLp {p r : ℕ}
    (e : Fin p ≃ Fin r) (a : Tensor (n := n) (V := V) p) (j : ℕ) (s : ℝ≥0∞)
    (ha : MemLp (weightedJet F g A basis weight a j) s mu) :
    MemLp (weightedJet F g A basis weight (nativeTensorReindex e a) j) s mu := by
  show eLpNorm (weightedJet F g A basis weight (nativeTensorReindex e a) j) s mu < (⊤ : ℝ≥0∞)
  rw [nativeWeightedJet_reindex_eLpNorm F basis g A mu weight e a j s ha.aestronglyMeasurable]
  exact ha.eLpNorm_lt_top

variable (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
include hA

/-- Measurability follows by transport of the SAME recursively specified
rank/tensor pair, before any Lp norm assertion. -/
theorem nativeWeightedJet_nativeCovariantTensor_aestronglyMeasurable_iff {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (j : ℕ) :
    AEStronglyMeasurable
      (weightedJet F g A basis weight (nativeCovariantTensor F g A a ha) j) mu ↔
    AEStronglyMeasurable (weightedJet F g A basis weight a (j+1)) mu := by
  have h := congrArg
    (fun T : NativeSmoothTensorRanks (n := n) F (V := V) =>
      AEStronglyMeasurable (weightedTensor F g basis weight T.2.val) mu)
    (nativeSmoothTensorJet_shift_rank F basis g A hA a ha j)
  simpa only [nativeSmoothTensorJet_weighted_eq] using h.to_iff

theorem nativeWeightedJet_nativeCovariantTensor_memLp_iff {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (j : ℕ) (s : ℝ≥0∞) :
    MemLp (weightedJet F g A basis weight (nativeCovariantTensor F g A a ha) j) s mu ↔
      MemLp (weightedJet F g A basis weight a (j+1)) s mu := by
  have h := congrArg
    (fun T : NativeSmoothTensorRanks (n := n) F (V := V) =>
      MemLp (weightedTensor F g basis weight T.2.val) s mu)
    (nativeSmoothTensorJet_shift_rank F basis g A hA a ha j)
  simpa only [nativeSmoothTensorJet_weighted_eq] using h.to_iff

theorem nativeWeightedJet_nativeCovariantTensor_eLpNorm {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (j : ℕ) (s : ℝ≥0∞) :
    eLpNorm (weightedJet F g A basis weight (nativeCovariantTensor F g A a ha) j) s mu =
      eLpNorm (weightedJet F g A basis weight a (j+1)) s mu := by
  have h := congrArg
    (fun T : NativeSmoothTensorRanks (n := n) F (V := V) =>
      eLpNorm (weightedTensor F g basis weight T.2.val) s mu)
    (nativeSmoothTensorJet_shift_rank F basis g A hA a ha j)
  simpa only [nativeSmoothTensorJet_weighted_eq] using h

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
