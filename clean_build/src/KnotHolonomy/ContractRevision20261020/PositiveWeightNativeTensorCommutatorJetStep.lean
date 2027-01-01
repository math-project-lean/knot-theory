import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorDerivative
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorReindex
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeJetShift
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeJetLinearity

/-!
The actual first bracket derivative is the sum of two actual bracket tensors.
The explicit slot equivalences retain every derivative and old argument on
the same tensor. Taking any further original jets therefore gives a recursive
norm estimate with the exact total derivative budget.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev

def nativeCommLeftDerivativeReindex (p r : ℕ) :
    Fin ((p+1)+r) ≃ Fin ((p+r)+1) := finCongr (by omega)

@[simp] theorem nativeCommLeftDerivativeReindex_zero (p r : ℕ) :
    nativeCommLeftDerivativeReindex p r (Fin.castAdd r (0 : Fin (p+1))) = 0 :=
  Fin.ext rfl

@[simp] theorem nativeCommLeftDerivativeReindex_succ (p r : ℕ) (i : Fin p) :
    nativeCommLeftDerivativeReindex p r (Fin.castAdd r i.succ) =
      (Fin.castAdd r i).succ := Fin.ext rfl

@[simp] theorem nativeCommLeftDerivativeReindex_right (p r : ℕ) (i : Fin r) :
    nativeCommLeftDerivativeReindex p r (Fin.natAdd (p+1) i) =
      (Fin.natAdd p i).succ := by
  apply Fin.ext
  change (p+1)+i.val = (p+i.val)+1
  omega

def nativeCommRightDerivativeReindex (p r : ℕ) :
    Fin (p+(r+1)) ≃ Fin ((p+r)+1) where
  toFun := Fin.addCases (fun i => (Fin.castAdd r i).succ)
    (Fin.cases 0 (fun i => (Fin.natAdd p i).succ))
  invFun := Fin.cases (Fin.natAdd p (0 : Fin (r+1)))
    (Fin.addCases (fun i => Fin.castAdd (r+1) i) (fun i => Fin.natAdd p i.succ))
  left_inv := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp
    · refine Fin.cases ?_ (fun k => ?_) j <;> simp
  right_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp

@[simp] theorem nativeCommRightDerivativeReindex_left (p r : ℕ) (i : Fin p) :
    nativeCommRightDerivativeReindex p r (Fin.castAdd (r+1) i) =
      (Fin.castAdd r i).succ := by
  simp [nativeCommRightDerivativeReindex]

@[simp] theorem nativeCommRightDerivativeReindex_zero (p r : ℕ) :
    nativeCommRightDerivativeReindex p r (Fin.natAdd p (0 : Fin (r+1))) = 0 := by
  simp [nativeCommRightDerivativeReindex]

@[simp] theorem nativeCommRightDerivativeReindex_succ (p r : ℕ) (i : Fin r) :
    nativeCommRightDerivativeReindex p r (Fin.natAdd p i.succ) =
      (Fin.natAdd p i).succ := by
  simp [nativeCommRightDerivativeReindex]

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- Equality of actual continuous multilinear tensor fields; the two terms
are the two factors differentiated with precisely the same original Dref. -/
theorem nativeTensorCommutator_covariantTensor_eq_reindex {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : SmoothTensor AdjointModel a) (hb : SmoothTensor AdjointModel b),
    nativeCovariantTensor AdjointModel g Dref.val (nativeTensorCommutator E a b)
      (nativeTensorCommutator_smooth E J a b ha hb) =
    fun q =>
      nativeTensorReindex (nativeCommLeftDerivativeReindex p r)
        (nativeTensorCommutator E (nativeCovariantTensor AdjointModel g Dref.val a ha) b) q +
      nativeTensorReindex (nativeCommRightDerivativeReindex p r)
        (nativeTensorCommutator E a (nativeCovariantTensor AdjointModel g Dref.val b hb)) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  have h := nativeTensorCommutator_covariantTensor_apply E J g Aref Dref a b ha hb q
    (v 0) (fun i => v i.succ)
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
    nativeTensorCommutator_apply,hl,hr,hlright,hrleft] using h

/-- Every further original jet of the bracket derivative splits into exactly
one further derivative on one factor. No higher order than j+1 appears. -/
theorem nativeTensorCommutator_weightedJet_succ_norm_le {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : SmoothTensor AdjointModel a) (hb : SmoothTensor AdjointModel b)
      (weight : ASDGeometry.Complement G → ℝ) (j : ℕ) (q : ASDGeometry.Complement G),
    ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis weight
      (nativeTensorCommutator E a b) (j+1) q‖ ≤
    ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis weight
      (nativeTensorCommutator E (nativeCovariantTensor AdjointModel g Dref.val a ha) b) j q‖ +
    ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis weight
      (nativeTensorCommutator E a (nativeCovariantTensor AdjointModel g Dref.val b hb)) j q‖ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb weight j q
  let da := nativeCovariantTensor AdjointModel g Dref.val a ha
  let db := nativeCovariantTensor AdjointModel g Dref.val b hb
  have hda : SmoothTensor AdjointModel da :=
    nativeCovariantTensor_smooth AdjointModel ASDDomains.coefficientBasis g Dref.val
      Dref.property.1 a ha
  have hdb : SmoothTensor AdjointModel db :=
    nativeCovariantTensor_smooth AdjointModel ASDDomains.coefficientBasis g Dref.val
      Dref.property.1 b hb
  let left := nativeTensorReindex (nativeCommLeftDerivativeReindex p r)
    (nativeTensorCommutator E da b)
  let right := nativeTensorReindex (nativeCommRightDerivativeReindex p r)
    (nativeTensorCommutator E a db)
  have hleft : SmoothTensor AdjointModel left :=
    nativeTensorReindex_smooth AdjointModel _ _
      (nativeTensorCommutator_smooth E J da b hda hb)
  have hright : SmoothTensor AdjointModel right :=
    nativeTensorReindex_smooth AdjointModel _ _
      (nativeTensorCommutator_smooth E J a db ha hdb)
  rw [← nativeWeightedJet_nativeCovariantTensor_norm AdjointModel ASDDomains.coefficientBasis
    g Dref.val Dref.property.1 (nativeTensorCommutator E a b)
    (nativeTensorCommutator_smooth E J a b ha hb) weight j q]
  rw [nativeTensorCommutator_covariantTensor_eq_reindex E J g Aref Dref a b ha hb]
  change ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis weight
    (fun q => left q + right q) j q‖ ≤ _
  rw [weightedJet_add_of_smoothTensor AdjointModel g Dref.val ASDDomains.coefficientBasis
    weight Dref.property.1 left right hleft hright j]
  calc
    _ ≤ ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis weight left j q‖ +
        ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis weight right j q‖ :=
      norm_add_le _ _
    _ = _ := by
      simp only [left,right,nativeWeightedJet_reindex_norm,da,db]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
