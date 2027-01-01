import KnotHolonomy.ContractRevision20261021.ScalarAdjointTensorAllJets
import KnotHolonomy.ContractRevision20261021.ScalarMetricCoordinates

/-!
SOURCE ONLY. The scalar-rank-zero specialization of the actual mixed
tensor product is the literal scalar action on the SAME adjoint tensor.
The explicit Fin (0+p) equivalence removes only an empty slot block.
All derivative orders retain the original scalar connection, native
adjoint connection and Levi-Civita slot corrections. The original weight
occurs once on the adjoint factor and once on the output. Old/new norm
comparison is pointwise only; no old vector Lp statement is transported.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ScalarAdjointScalarAction
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ScalarNativeJets ScalarAdjointTensorLeibniz ScalarAdjointTensorAllJets

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- The finite reindexing identifies the empty scalar-slot block. No
nonempty tangent slot is changed or differentiated. -/
theorem nativeScalarZeroProduct_reindex (p : ℕ)
    (f : ASDGeometry.Complement G → ℝ) (b : ASDAdjoint.CovariantTensor E p) :
    letI := G.ambientCharts; letI := G.ambientManifold
    nativeTensorReindex (finCongr (Nat.zero_add p))
      (nativeScalarAdjointTensorProduct E (scalarTensor f) b) =
        (fun q => f q • b q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  rw [nativeTensorReindex_apply,nativeScalarAdjointTensorProduct_apply,
    scalarTensor_apply,ContinuousMultilinearMap.smul_apply]
  congr 1
  congr 1
  funext i
  have hi : (finCongr (Nat.zero_add p)) (Fin.natAdd 0 i) = i := by
    apply Fin.ext
    simp
  rw [hi]

variable (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The SAME scalar jets used by the geometric ratio estimates are the
new coefficient norms of the genuine scalar zero-tensor's actual jets. -/
theorem scalarJetNorm_eq_revisedJet
    (f : ASDGeometry.Complement G → ℝ)
    (hf : letI := G.ambientCharts; letI := G.ambientManifold
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) (j : ℕ) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    scalarJetNorm g f hf j q =
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ℝ g scalarConnection scalarBasis (fun _ => 1) (scalarTensor f) j q‖ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_eq_nativeSmoothTensorJet
    ℝ g scalarConnection scalarBasis (scalarConnection_contMDiff (n := 4))
      (fun _ => 1) (scalarTensor f) (scalarTensor_smooth f hf) j]
  rfl

/-- Exact derivative-budget convolution for literal scalar multiplication
of an arbitrary-rank actual adjoint tensor. -/
theorem nativeScalarAction_allJet_norm_bound (p j : ℕ)
    (f : ASDGeometry.Complement G → ℝ) (b : ASDAdjoint.CovariantTensor E p) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f)
      (hb : SmoothTensor ASDAdjoint.AdjointModel b)
      (weight : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G),
    ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis weight
      (fun x => f x • b x) j q‖ ≤
      nativeLeibnizConvolution j (fun i => scalarJetNorm g f hf i q)
        (fun l => ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis weight b l q‖) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hf hb weight q
  let T := nativeScalarAdjointTensorProduct E (scalarTensor f) b
  let e := finCongr (Nat.zero_add p)
  have hT : SmoothTensor ASDAdjoint.AdjointModel T :=
    nativeScalarAdjointTensorProduct_smooth E J (scalarTensor f) b
      (scalarTensor_smooth f hf) hb
  have hR : SmoothTensor ASDAdjoint.AdjointModel (nativeTensorReindex e T) :=
    nativeTensorReindex_smooth ASDAdjoint.AdjointModel e T hT
  have hn :
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis weight
        (nativeTensorReindex e T) j q‖ =
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis weight T j q‖ := by
    rw [KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
      ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis Dref.property.1
        weight (nativeTensorReindex e T) hR j q,
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
      ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis Dref.property.1
        weight T hT j q]
    exact nativeWeightedJet_reindex_norm ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis weight e T j q
  have heq : nativeTensorReindex e T = (fun x => f x • b x) :=
    nativeScalarZeroProduct_reindex E p f b
  rw [heq] at hn
  rw [hn]
  have hm := nativeScalarAdjointTensorProduct_allJet_norm_bound E J g Aref Dref
    j (scalarTensor f) b (scalarTensor_smooth f hf) hb weight q
  simpa only [← scalarJetNorm_eq_revisedJet g f hf] using hm

#print axioms nativeScalarZeroProduct_reindex
#print axioms scalarJetNorm_eq_revisedJet
#print axioms nativeScalarAction_allJet_norm_bound
end KnotHolonomy.ContractRevision20261021.ScalarAdjointScalarAction
