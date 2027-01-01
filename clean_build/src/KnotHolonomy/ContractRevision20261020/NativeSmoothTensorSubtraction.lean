import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeJetLinearity

/-! Subtraction identities for the original smooth tensor and every
literal original weightedJet, used for the actual core Cauchy estimates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

theorem smoothTensor_sub {p : ℕ} (a b : Tensor (n := n) (V := V) p)
    (ha : SmoothTensor F a) (hb : SmoothTensor F b) :
    SmoothTensor F (fun q => a q - b q) := by
  have hn := smoothTensor_smul F b hb (fun _ => (-1 : ℝ)) contMDiff_const
  simpa only [neg_one_smul, sub_eq_add_neg] using
    smoothTensor_add F a (fun q => (-1 : ℝ) • b q) ha hn

theorem weightedJet_sub_of_smoothTensor
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    {r : ℕ} (basis : Module.Basis (Fin r) ℝ F) (weight : M → ℝ)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    {p : ℕ} (a b : Tensor (n := n) (V := V) p)
    (ha : SmoothTensor F a) (hb : SmoothTensor F b) (k : ℕ) :
    weightedJet F g A basis weight (fun q => a q - b q) k =
      weightedJet F g A basis weight a k - weightedJet F g A basis weight b k := by
  have hn := smoothTensor_smul F b hb (fun _ => (-1 : ℝ)) contMDiff_const
  have h := weightedJet_add_of_smoothTensor F g A basis weight hA
    a (fun q => (-1 : ℝ) • b q) ha hn k
  rw [weightedJet_const_smul_of_smoothTensor F g A basis weight hA b hb (-1) k] at h
  simpa only [neg_one_smul, sub_eq_add_neg] using h

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
