import KnotHolonomy.ContractRevision20261021.ScalarAdjointTensorLeibniz

set_option maxHeartbeats 8000000

/-!
SOURCE ONLY. The actual scalar/adjoint first derivative is a sum of the two
literal mixed products, with the derivative slot moved by the existing finite
slot equivalences. Those equivalences are pure Fin permutations; no bracket
or Lie-algebra property is transferred to the scalar factor.

Every further jet of this equality satisfies a two-term norm estimate in the
NEW coordinate representation. Only pointwise scalar norm equalities are
temporarily read through the original representation. No old vector eLpNorm,
MemLp, measurable selector, H1 premise, or completed operator is used.
The all-order convolution and actual lambda multiplier are subsequent units.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ScalarAdjointTensorJetStep
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ScalarNativeJets ScalarAdjointTensorLeibniz

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- Exact equality of the SAME actual tensor fields, with their ranks and
all slots retained. The scalar derivative uses its actual trivial connection;
the adjoint derivative uses the same original Dref. -/
theorem nativeScalarAdjointTensorProduct_covariantTensor_eq_reindex {p r : ℕ}
    (a : Tensor (n := 4) (V := Bundle.Trivial (ASDGeometry.Complement G) ℝ) p)
    (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : SmoothTensor ℝ a) (hb : SmoothTensor AdjointModel b),
    nativeCovariantTensor AdjointModel g Dref.val
      (nativeScalarAdjointTensorProduct E a b)
      (nativeScalarAdjointTensorProduct_smooth E J a b ha hb) =
    fun q =>
      nativeTensorReindex (nativeCommLeftDerivativeReindex p r)
        (nativeScalarAdjointTensorProduct E
          (nativeCovariantTensor ℝ g scalarConnection a ha) b) q +
      nativeTensorReindex (nativeCommRightDerivativeReindex p r)
        (nativeScalarAdjointTensorProduct E a
          (nativeCovariantTensor AdjointModel g Dref.val b hb)) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  have h := nativeScalarAdjointTensorProduct_covariantTensor_apply
    E J g Aref Dref a b ha hb q (v 0) (fun i => v i.succ)
  have hv : Fin.cons (v 0) (fun i => v i.succ) = v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have hl :
      (fun i : Fin (p+1) =>
        v (nativeCommLeftDerivativeReindex p r (Fin.castAdd r i))) =
      Fin.cons (v 0) (fun i => v (Fin.castAdd r i).succ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg v (nativeCommLeftDerivativeReindex_zero p r)
    · exact congrArg v (nativeCommLeftDerivativeReindex_succ p r j)
  have hr :
      (fun i : Fin (r+1) =>
        v (nativeCommRightDerivativeReindex p r (Fin.natAdd p i))) =
      Fin.cons (v 0) (fun i => v (Fin.natAdd p i).succ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg v (nativeCommRightDerivativeReindex_zero p r)
    · exact congrArg v (nativeCommRightDerivativeReindex_succ p r j)
  have hlright :
      (fun i : Fin r => v (nativeCommLeftDerivativeReindex p r (Fin.natAdd (p+1) i))) =
        (fun i : Fin r => v (Fin.natAdd p i).succ) := by
    funext i
    exact congrArg v (nativeCommLeftDerivativeReindex_right p r i)
  have hrleft :
      (fun i : Fin p => v (nativeCommRightDerivativeReindex p r (Fin.castAdd (r+1) i))) =
        (fun i : Fin p => v (Fin.castAdd r i).succ) := by
    funext i
    exact congrArg v (nativeCommRightDerivativeReindex_left p r i)
  simpa only [hv,ContinuousMultilinearMap.add_apply,nativeTensorReindex_apply,
    nativeScalarAdjointTensorProduct_apply,hl,hr,hlright,hrleft] using h

/-- One further derivative is allocated to exactly one original factor.
This uses NEW jet norms throughout the public statement and the SAME weight.
It is not a measurable-equivalence assertion for old coordinate arrays. -/
theorem nativeScalarAdjointTensorProduct_weightedJet_succ_norm_le {p r : ℕ}
    (a : Tensor (n := 4) (V := Bundle.Trivial (ASDGeometry.Complement G) ℝ) p)
    (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : SmoothTensor ℝ a) (hb : SmoothTensor AdjointModel b)
      (weight : ASDGeometry.Complement G → ℝ) (j : ℕ) (q : ASDGeometry.Complement G),
    ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      AdjointModel g Dref.val ASDDomains.coefficientBasis weight
      (nativeScalarAdjointTensorProduct E a b) (j+1) q‖ ≤
    ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      AdjointModel g Dref.val ASDDomains.coefficientBasis weight
      (nativeScalarAdjointTensorProduct E
        (nativeCovariantTensor ℝ g scalarConnection a ha) b) j q‖ +
    ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      AdjointModel g Dref.val ASDDomains.coefficientBasis weight
      (nativeScalarAdjointTensorProduct E a
        (nativeCovariantTensor AdjointModel g Dref.val b hb)) j q‖ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb weight j q
  let da := nativeCovariantTensor ℝ g scalarConnection a ha
  let db := nativeCovariantTensor AdjointModel g Dref.val b hb
  have hda : SmoothTensor ℝ da :=
    nativeCovariantTensor_smooth ℝ scalarBasis g scalarConnection
      (scalarConnection_contMDiff (n := 4)) a ha
  have hdb : SmoothTensor AdjointModel db :=
    nativeCovariantTensor_smooth AdjointModel ASDDomains.coefficientBasis g Dref.val
      Dref.property.1 b hb
  have hab := nativeScalarAdjointTensorProduct_smooth E J a b ha hb
  have hdab := nativeScalarAdjointTensorProduct_smooth E J da b hda hb
  have hadb := nativeScalarAdjointTensorProduct_smooth E J a db ha hdb
  let left := nativeTensorReindex (nativeCommLeftDerivativeReindex p r)
    (nativeScalarAdjointTensorProduct E da b)
  let right := nativeTensorReindex (nativeCommRightDerivativeReindex p r)
    (nativeScalarAdjointTensorProduct E a db)
  have hleft : SmoothTensor AdjointModel left :=
    nativeTensorReindex_smooth AdjointModel _ _ hdab
  have hright : SmoothTensor AdjointModel right :=
    nativeTensorReindex_smooth AdjointModel _ _ hadb
  rw [KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
      AdjointModel g Dref.val ASDDomains.coefficientBasis Dref.property.1
      weight (nativeScalarAdjointTensorProduct E a b) hab (j+1) q,
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
      AdjointModel g Dref.val ASDDomains.coefficientBasis Dref.property.1
      weight (nativeScalarAdjointTensorProduct E da b) hdab j q,
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
      AdjointModel g Dref.val ASDDomains.coefficientBasis Dref.property.1
      weight (nativeScalarAdjointTensorProduct E a db) hadb j q]
  rw [← nativeWeightedJet_nativeCovariantTensor_norm AdjointModel ASDDomains.coefficientBasis
    g Dref.val Dref.property.1 (nativeScalarAdjointTensorProduct E a b) hab weight j q]
  rw [nativeScalarAdjointTensorProduct_covariantTensor_eq_reindex E J g Aref Dref a b ha hb]
  change ‖KnotHolonomy.FullContracts20261013.CovariantSobolev.weightedJet
    AdjointModel g Dref.val ASDDomains.coefficientBasis weight
    (fun q => left q + right q) j q‖ ≤ _
  rw [weightedJet_add_of_smoothTensor AdjointModel g Dref.val ASDDomains.coefficientBasis
    weight Dref.property.1 left right hleft hright j]
  calc
    _ ≤ ‖KnotHolonomy.FullContracts20261013.CovariantSobolev.weightedJet
          AdjointModel g Dref.val ASDDomains.coefficientBasis weight left j q‖ +
        ‖KnotHolonomy.FullContracts20261013.CovariantSobolev.weightedJet
          AdjointModel g Dref.val ASDDomains.coefficientBasis weight right j q‖ :=
      norm_add_le _ _
    _ = _ := by
      simp only [left,right,nativeWeightedJet_reindex_norm,da,db]

#print axioms nativeScalarAdjointTensorProduct_covariantTensor_eq_reindex
#print axioms nativeScalarAdjointTensorProduct_weightedJet_succ_norm_le
end KnotHolonomy.ContractRevision20261021.ScalarAdjointTensorJetStep
