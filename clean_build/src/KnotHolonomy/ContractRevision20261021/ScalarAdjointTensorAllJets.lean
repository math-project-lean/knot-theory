import KnotHolonomy.ContractRevision20261021.ScalarAdjointTensorJetStep
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorAllJets

/-!
SOURCE ONLY. Every actual mixed scalar/adjoint jet is bounded by the finite
Leibniz convolution of the SAME two actual jet families. The derivative slots
are only permuted; no commutation of covariant derivatives is assumed.

The arbitrary original weight occurs once on the product and once on the
adjoint factor. The scalar factor is unweighted. The base product constant
is one, not the constant two for the distinct adjoint commutator operation.
All public norms are NEW Borel-coordinate norms. Old norm identities are
used pointwise only inside the generic shift helper, never as vector Lp or
measurability transport. No Raw/Input condition, native lambda bound, core
admission, completed multiplier, or full contract is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ScalarAdjointTensorAllJets
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ScalarNativeJets ScalarAdjointTensorLeibniz ScalarAdjointTensorJetStep

section SameJetHelpers
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)

include hA in
private theorem revisedJet_zero_norm {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (weight : M → ℝ) (q : M) :
    ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      F g A basis weight a 0 q‖ =
      ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        F g basis weight a q‖ := by
  rw [KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_eq_nativeSmoothTensorJet
    F g A basis hA weight a ha 0]
  rfl

include hA in
private theorem revisedJet_nativeCovariantTensor_norm {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (weight : M → ℝ) (j : ℕ) (q : M) :
    ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      F g A basis weight (nativeCovariantTensor F g A a ha) j q‖ =
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        F g A basis weight a (j+1) q‖ := by
  rw [KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
      F g A basis hA weight (nativeCovariantTensor F g A a ha)
      (nativeCovariantTensor_smooth F basis g A hA a ha) j q,
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
      F g A basis hA weight a ha (j+1) q]
  exact nativeWeightedJet_nativeCovariantTensor_norm F basis g A hA a ha weight j q

private theorem revisedTensor_weight_norm {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (weight : M → ℝ) (q : M) :
    ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      F g basis weight a q‖ = |weight q| *
      ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        F g basis (fun _ => 1) a q‖ := by
  change ‖weight q •
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient
        F g basis a q‖ = _
  simp only [norm_smul, Real.norm_eq_abs,
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor,
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedTensorCoefficients,
    one_smul]
end SameJetHelpers

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open ASDAdjoint
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- Exact derivative-budget estimate for the SAME scalar and adjoint
factors, with the SAME arbitrary weight on the latter and the product. -/
theorem nativeScalarAdjointTensorProduct_allJet_norm_bound (j : ℕ) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {p r : ℕ}
      (a : Tensor (n := 4) (V := Bundle.Trivial (ASDGeometry.Complement G) ℝ) p)
      (b : ASDAdjoint.CovariantTensor E r)
      (ha : SmoothTensor ℝ a) (hb : SmoothTensor AdjointModel b)
      (weight : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G),
    ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      AdjointModel g Dref.val ASDDomains.coefficientBasis weight
      (nativeScalarAdjointTensorProduct E a b) j q‖ ≤
      nativeLeibnizConvolution j
        (fun i => ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          ℝ g scalarConnection scalarBasis (fun _ => 1) a i q‖)
        (fun k => ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          AdjointModel g Dref.val ASDDomains.coefficientBasis weight b k q‖) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  induction j with
  | zero =>
      intro p r a b ha hb weight q
      simp only [nativeLeibnizConvolution]
      rw [revisedJet_zero_norm AdjointModel g Dref.val ASDDomains.coefficientBasis
          Dref.property.1 (nativeScalarAdjointTensorProduct E a b)
          (nativeScalarAdjointTensorProduct_smooth E J a b ha hb) weight q,
        revisedJet_zero_norm ℝ g scalarConnection scalarBasis
          (scalarConnection_contMDiff (n := 4)) a ha (fun _ => 1) q,
        revisedJet_zero_norm AdjointModel g Dref.val ASDDomains.coefficientBasis
          Dref.property.1 b hb weight q,
        revisedTensor_weight_norm AdjointModel g ASDDomains.coefficientBasis
          (nativeScalarAdjointTensorProduct E a b) weight q,
        nativeScalarAdjointTensorProduct_norm E J g a b q,
        revisedTensor_weight_norm AdjointModel g ASDDomains.coefficientBasis b weight q]
      exact le_of_eq (by ring)
  | succ j ih =>
      intro p r a b ha hb weight q
      let da := nativeCovariantTensor ℝ g scalarConnection a ha
      let db := nativeCovariantTensor AdjointModel g Dref.val b hb
      have hda : SmoothTensor ℝ da :=
        nativeCovariantTensor_smooth ℝ scalarBasis g scalarConnection
          (scalarConnection_contMDiff (n := 4)) a ha
      have hdb : SmoothTensor AdjointModel db :=
        nativeCovariantTensor_smooth AdjointModel ASDDomains.coefficientBasis g Dref.val
          Dref.property.1 b hb
      have hleft := ih da b hda hb weight q
      have hright := ih a db ha hdb weight q
      have hleftShift :
          (fun i => ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
            ℝ g scalarConnection scalarBasis (fun _ => 1) da i q‖) =
          (fun i => ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
            ℝ g scalarConnection scalarBasis (fun _ => 1) a (i+1) q‖) := by
        funext i
        exact revisedJet_nativeCovariantTensor_norm ℝ g scalarConnection scalarBasis
          (scalarConnection_contMDiff (n := 4)) a ha (fun _ => 1) i q
      have hrightShift :
          (fun i => ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
            AdjointModel g Dref.val ASDDomains.coefficientBasis weight db i q‖) =
          (fun i => ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
            AdjointModel g Dref.val ASDDomains.coefficientBasis weight b (i+1) q‖) := by
        funext i
        exact revisedJet_nativeCovariantTensor_norm AdjointModel g Dref.val
          ASDDomains.coefficientBasis Dref.property.1 b hb weight i q
      have hstep := nativeScalarAdjointTensorProduct_weightedJet_succ_norm_le
        E J g Aref Dref a b ha hb weight j q
      exact hstep.trans (by
        have hsum := add_le_add hleft hright
        rw [hleftShift, hrightShift] at hsum
        exact hsum)

/-- A finite coefficient after supplying only factor orders whose sum is j.
This auxiliary pointwise estimate is not an extra assumption on Raw/Input. -/
theorem nativeScalarAdjointTensorProduct_allJet_budget_bound (j : ℕ) {p r : ℕ}
    (a : Tensor (n := 4) (V := Bundle.Trivial (ASDGeometry.Complement G) ℝ) p)
    (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : SmoothTensor ℝ a) (hb : SmoothTensor AdjointModel b)
      (weight : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G) (c : ℝ),
    (∀ i k : ℕ, i+k=j →
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ℝ g scalarConnection scalarBasis (fun _ => 1) a i q‖ *
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        AdjointModel g Dref.val ASDDomains.coefficientBasis weight b k q‖ ≤ c) →
    ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      AdjointModel g Dref.val ASDDomains.coefficientBasis weight
      (nativeScalarAdjointTensorProduct E a b) j q‖ ≤ (2 : ℝ)^j * c := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb weight q c h
  exact (nativeScalarAdjointTensorProduct_allJet_norm_bound
    E J g Aref Dref j a b ha hb weight q).trans
      (nativeLeibnizConvolution_bound j _ _ c h)

#print axioms nativeScalarAdjointTensorProduct_allJet_norm_bound
#print axioms nativeScalarAdjointTensorProduct_allJet_budget_bound
end KnotHolonomy.ContractRevision20261021.ScalarAdjointTensorAllJets
