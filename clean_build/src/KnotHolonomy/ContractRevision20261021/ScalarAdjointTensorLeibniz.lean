import KnotHolonomy.ContractRevision20261021.ScalarNativeJets
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorDerivative
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorJetStep
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorBound
import KnotHolonomy.ContractRevision20261020.NativeGlobalTangentValues

/-!
SOURCE ONLY. The literal scalar-times-adjoint tensor on disjoint actual tangent
slots, with the original scalar connection and the same native adjoint Dref.
Its first native derivative is proved from Dref's actual scalar Leibniz rule
and the literal LC correction sums. No product-connection rule is postulated.

This is the physical first-step supplier for lambda tensor b. The existing
finite Leibniz convolution and slot reindex maps can iterate this equality;
the all-jet norm bound, NEW vector measurability/L2 multiplier, orbifold-core
admission, and completed operator are separate subsequent qualifications.
In particular this file does not assume or assert bounded multiplication by
the generally unbounded inverse weight itself.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ScalarAdjointTensorLeibniz
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeGlobalTangentValues
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ContractRevision20261021.ScalarNativeJets

section MixedProduct
variable {T W : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The SAME scalar value acts on the SAME vector value; no adjoint bracket
or abstract replacement of either coefficient fiber is used. -/
def actualScalarTensorProductSum {p r : ℕ}
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin p => T) ℝ)
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin r => T) W) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p ⊕ Fin r => T) W where
  toMultilinearMap := MultilinearMap.mk'
    (fun v => a (fun i => v (Sum.inl i)) • b (fun j => v (Sum.inr j)))
    (by
      intro v i X Y
      cases i with
      | inl i =>
          simp only [nativeSumFamily_update_inl,nativeSumFamily_update_inl_right,
            ContinuousMultilinearMap.map_update_add,add_smul]
      | inr i =>
          simp only [nativeSumFamily_update_inr,nativeSumFamily_update_inr_left,
            ContinuousMultilinearMap.map_update_add,smul_add])
    (by
      intro v i c X
      cases i with
      | inl i =>
          simp only [nativeSumFamily_update_inl,nativeSumFamily_update_inl_right,
            ContinuousMultilinearMap.map_update_smul,smul_smul,smul_eq_mul]
      | inr i =>
          simp only [nativeSumFamily_update_inr,nativeSumFamily_update_inr_left,
            ContinuousMultilinearMap.map_update_smul]
          exact smul_comm _ _ _)
  cont := (a.cont.comp (continuous_pi (fun i => continuous_apply (Sum.inl i)))).smul
    (b.cont.comp (continuous_pi (fun j => continuous_apply (Sum.inr j))))

def actualScalarTensorProduct {p r : ℕ}
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin p => T) ℝ)
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin r => T) W) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (p+r) => T) W :=
  ContinuousMultilinearMap.domDomCongr finSumFinEquiv (actualScalarTensorProductSum a b)

theorem actualScalarTensorProduct_apply {p r : ℕ}
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin p => T) ℝ)
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin r => T) W)
    (v : Fin (p+r) → T) :
    actualScalarTensorProduct a b v =
      a (fun i => v (Fin.castAdd r i)) • b (fun j => v (Fin.natAdd p j)) := rfl
end MixedProduct

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

def nativeScalarAdjointTensorProduct {p r : ℕ}
    (a : Tensor (n := 4) (V := Bundle.Trivial (ASDGeometry.Complement G) ℝ) p)
    (b : ASDAdjoint.CovariantTensor E r) : ASDAdjoint.CovariantTensor E (p+r) :=
  fun q => actualScalarTensorProduct (a q) (b q)

theorem nativeScalarAdjointTensorProduct_apply {p r : ℕ}
    (a : Tensor (n := 4) (V := Bundle.Trivial (ASDGeometry.Complement G) ℝ) p)
    (b : ASDAdjoint.CovariantTensor E r) (q : ASDGeometry.Complement G)
    (v : Fin (p+r) → TangentSpace (𝓡 4) q) :
    nativeScalarAdjointTensorProduct E a b q v =
      a q (fun i => v (Fin.castAdd r i)) • b q (fun j => v (Fin.natAdd p j)) := rfl

theorem nativeScalarAdjointTensorProduct_smooth {p r : ℕ}
    (a : Tensor (n := 4) (V := Bundle.Trivial (ASDGeometry.Complement G) ℝ) p)
    (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    SmoothTensor ℝ a → SmoothTensor ASDAdjoint.AdjointModel b →
      SmoothTensor ASDAdjoint.AdjointModel (nativeScalarAdjointTensorProduct E a b) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb q index
  have hscalar := ha q (fun i => index (Fin.castAdd r i))
  change ContDiffOn ℝ ∞
    (fun z => a ((extChartAt (𝓡 4) q).symm z)
      (fun i => chartFrame q z (index (Fin.castAdd r i))))
    ((extChartAt (𝓡 4) q).target ∩ (extChartAt (𝓡 4) q).symm ⁻¹' Set.univ) at hscalar
  have h := (hscalar.mono (by intro z hz; exact ⟨hz.1,Set.mem_univ _⟩)).smul
    (hb q (fun i => index (Fin.natAdd p i)))
  apply h.congr
  intro z hz
  exact ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).toPretrivialization.linear
    ℝ hz.2).map_smul
      (a ((extChartAt (𝓡 4) q).symm z)
        (fun i => chartFrame q z (index (Fin.castAdd r i))))
      (b ((extChartAt (𝓡 4) q).symm z)
        (fun i => chartFrame q z (index (Fin.natAdd p i))))

variable (g : ASDGeometry.Metric G)

/-- Every LC correction belongs to exactly one of the two original slot sets. -/
theorem nativeScalarAdjointTensorProduct_LCCorrection {p r : ℕ}
    (a : Tensor (n := 4) (V := Bundle.Trivial (ASDGeometry.Complement G) ℝ) p)
    (b : ASDAdjoint.CovariantTensor E r)
    (X : ASDConfiguration.VectorField (G := G))
    (Y : Fin (p+r) → ASDConfiguration.VectorField (G := G)) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    nativeTensorLCCorrection g (nativeScalarAdjointTensorProduct E a b) X Y q =
      nativeTensorLCCorrection g a X (fun i => Y (Fin.castAdd r i)) q •
        b q (fun j => Y (Fin.natAdd p j) q) +
      a q (fun i => Y (Fin.castAdd r i) q) •
        nativeTensorLCCorrection g b X (fun j => Y (Fin.natAdd p j)) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  classical
  unfold nativeTensorLCCorrection
  rw [Fin.sum_univ_add]
  simp only [nativeScalarAdjointTensorProduct_apply,nativeFinFamily_update_castAdd,
    nativeFinFamily_update_natAdd,nativeFinFamily_update_castAdd_right,
    nativeFinFamily_update_natAdd_left,Finset.sum_smul,Finset.smul_sum]

/-- Exact pointwise intrinsic Hilbert tensor norm of the mixed product.
Only scalar norm identities are read through the old representation; no old
vector measurability, eLpNorm, or MemLp is transported. -/
theorem nativeScalarAdjointTensorProduct_norm {p r : ℕ}
    (a : Tensor (n := 4) (V := Bundle.Trivial (ASDGeometry.Complement G) ℝ) p)
    (b : ASDAdjoint.CovariantTensor E r) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1)
      (nativeScalarAdjointTensorProduct E a b) q‖ =
    ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      ℝ g scalarBasis (fun _ => 1) a q‖ *
    ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1) b q‖ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hs :
      ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1)
        (nativeScalarAdjointTensorProduct E a b) q‖^2 =
      ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        ℝ g scalarBasis (fun _ => 1) a q‖^2 *
      ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1) b q‖^2 := by
    simp only [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original]
    rw [KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates.actualWeightedTensor_norm_sq,
      KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates.actualWeightedTensor_norm_sq,
      KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates.actualWeightedTensor_norm_sq]
    simp only [nativeScalarAdjointTensorProduct_apply,norm_smul,mul_pow]
    calc
      _ = ∑ pair : (Fin p → Fin 4) × (Fin r → Fin 4),
          ‖a q (fun i => metricFrame g q (pair.1 i))‖^2 *
          ‖b q (fun j => metricFrame g q (pair.2 j))‖^2 := by
        apply Fintype.sum_equiv (nativeTensorSlotSplit p r 4)
        intro index
        rfl
      _ = _ := by
        simp only [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]
  rw [← mul_pow] at hs
  apply le_antisymm
  · exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hs.le
  · exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp hs.symm.le

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The scalar action is differentiated by the actual connection's own
Leibniz law, on the SAME smooth contracted fields. -/
theorem nativeScalarAdjointTensorProduct_covariantStep_on_fields {p r : ℕ}
    (a : Tensor (n := 4) (V := Bundle.Trivial (ASDGeometry.Complement G) ℝ) p)
    (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    SmoothTensor ℝ a → SmoothTensor ASDAdjoint.AdjointModel b →
      ∀ (W : Fin (p+r+1) → ASDConfiguration.VectorField (G := G)),
        (∀ i, ASDConfiguration.SmoothVectorField (W i)) → ∀ q : ASDGeometry.Complement G,
    covariantStep ASDAdjoint.AdjointModel g Dref.val (p+r)
      (fun Y x => nativeScalarAdjointTensorProduct E a b x (fun i => Y i x)) W q =
      covariantStep ℝ g scalarConnection p (fun Y x => a x (fun i => Y i x))
        (Fin.cons (W 0) (fun i => W (Fin.castAdd r i).succ)) q •
          b q (fun j => W (Fin.natAdd p j).succ q) +
      a q (fun i => W (Fin.castAdd r i).succ q) •
        covariantStep ASDAdjoint.AdjointModel g Dref.val r (fun Y x => b x (fun j => Y j x))
          (Fin.cons (W 0) (fun j => W (Fin.natAdd p j).succ)) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb W hW q
  let c := fun x => a x (fun i => W (Fin.castAdd r i).succ x)
  let B : ASDAdjoint.Section E := fun x => b x (fun j => W (Fin.natAdd p j).succ x)
  have hc : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ c :=
    (contMDiff_trivial_section_iff (𝓡 4) ℝ c).mp
      (smoothTensor_contraction_contMDiff ℝ a ha
        (fun i => W (Fin.castAdd r i).succ) (fun i => hW (Fin.castAdd r i).succ))
  have hB := smoothTensor_contraction_contMDiffAt ASDAdjoint.AdjointModel b hb q
    (fun j => W (Fin.natAdd p j).succ) (fun j => hW (Fin.natAdd p j).succ q)
  have hD : Dref.val (fun x => c x • B x) q (W 0 q) =
      c q • Dref.val B q (W 0 q) + scalarConnection c q (W 0 q) • B q := by
    have h := Dref.val.isCovariantDerivativeOnUniv.leibniz
      (hB.mdifferentiableAt (by simp)) ((hc q).mdifferentiableAt (by simp))
    convert congrArg
      (fun L : TangentSpace (𝓡 4) q →L[ℝ] ASDAdjoint.Fiber E q => L (W 0 q)) h using 1 <;> rfl
  have hLC := nativeScalarAdjointTensorProduct_LCCorrection E g a b
    (W 0) (fun i => W i.succ) q
  simp only [nativeCovariantStep_eq_action,nativeTensorStepAction,Fin.cons_zero,Fin.cons_succ]
  change Dref.val (fun x => c x • B x) q (W 0 q) -
      nativeTensorLCCorrection g (nativeScalarAdjointTensorProduct E a b)
        (W 0) (fun i => W i.succ) q =
    (scalarConnection c q (W 0 q) -
      nativeTensorLCCorrection g a (W 0) (fun i => W (Fin.castAdd r i).succ) q) • B q +
    c q • (Dref.val B q (W 0 q) -
      nativeTensorLCCorrection g b (W 0) (fun j => W (Fin.natAdd p j).succ) q)
  rw [hD,hLC]
  simp only [sub_smul,smul_sub]
  module

/-- Pointwise first native jet of the SAME actual scalar/adjoint product,
on arbitrary tangent values, retaining both genuine connection terms. -/
theorem nativeScalarAdjointTensorProduct_covariantTensor_apply {p r : ℕ}
    (a : Tensor (n := 4) (V := Bundle.Trivial (ASDGeometry.Complement G) ℝ) p)
    (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : SmoothTensor ℝ a) (hb : SmoothTensor ASDAdjoint.AdjointModel b)
      (q : ASDGeometry.Complement G) (X : TangentSpace (𝓡 4) q)
      (v : Fin (p+r) → TangentSpace (𝓡 4) q),
    nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val
      (nativeScalarAdjointTensorProduct E a b)
      (nativeScalarAdjointTensorProduct_smooth E J a b ha hb) q (Fin.cons X v) =
      nativeCovariantTensor ℝ g scalarConnection a ha q
        (Fin.cons X (fun i => v (Fin.castAdd r i))) • b q (fun j => v (Fin.natAdd p j)) +
      a q (fun i => v (Fin.castAdd r i)) •
        nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val b hb q
          (Fin.cons X (fun j => v (Fin.natAdd p j))) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb q X v
  obtain ⟨W,hW,hWq⟩ := exists_globalSmoothTangentValues q
    (Fin.cons X v : Fin (p+r+1) → TangentSpace (𝓡 4) q)
  have hfields := nativeScalarAdjointTensorProduct_covariantStep_on_fields
    E J g Aref Dref a b ha hb W hW q
  have hprod := nativeCovariantTensor_on_differentiable_fields ASDAdjoint.AdjointModel g Dref.val
    (nativeScalarAdjointTensorProduct E a b)
    (nativeScalarAdjointTensorProduct_smooth E J a b ha hb) W q
    (fun i => (hW i q).mdifferentiableAt (by simp))
  have hleft := nativeCovariantTensor_on_differentiable_fields ℝ g scalarConnection a ha
    (Fin.cons (W 0) (fun i => W (Fin.castAdd r i).succ)) q (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (hW 0 q).mdifferentiableAt (by simp)
      · exact (hW (Fin.castAdd r j).succ q).mdifferentiableAt (by simp))
  have hright := nativeCovariantTensor_on_differentiable_fields ASDAdjoint.AdjointModel g Dref.val b hb
    (Fin.cons (W 0) (fun j => W (Fin.natAdd p j).succ)) q (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (hW 0 q).mdifferentiableAt (by simp)
      · exact (hW (Fin.natAdd p j).succ q).mdifferentiableAt (by simp))
  rw [← hprod,← hleft,← hright] at hfields
  have hw : (fun i => W i q) = Fin.cons X v := funext hWq
  have hwl : (fun i =>
      (Fin.cons (W 0) (fun j => W (Fin.castAdd r j).succ) :
        Fin (p+1) → ASDConfiguration.VectorField (G := G)) i q) =
      Fin.cons X (fun j => v (Fin.castAdd r j)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero,Fin.cons_succ,hWq]
  have hwr : (fun i =>
      (Fin.cons (W 0) (fun j => W (Fin.natAdd p j).succ) :
        Fin (r+1) → ASDConfiguration.VectorField (G := G)) i q) =
      Fin.cons X (fun j => v (Fin.natAdd p j)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero,Fin.cons_succ,hWq]
  simpa only [hw,hwl,hwr,hWq,Fin.cons_succ] using hfields

#print axioms actualScalarTensorProduct_apply
#print axioms nativeScalarAdjointTensorProduct_apply
#print axioms nativeScalarAdjointTensorProduct_smooth
#print axioms nativeScalarAdjointTensorProduct_LCCorrection
#print axioms nativeScalarAdjointTensorProduct_norm
#print axioms nativeScalarAdjointTensorProduct_covariantStep_on_fields
#print axioms nativeScalarAdjointTensorProduct_covariantTensor_apply
end KnotHolonomy.ContractRevision20261021.ScalarAdjointTensorLeibniz
