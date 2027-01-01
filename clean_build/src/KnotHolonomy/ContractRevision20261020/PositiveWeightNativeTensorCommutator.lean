import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeAdjointProductRule
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorNorms
import KnotHolonomy.ContractRevision20261020.NativeSharpCommutatorBound
import Mathlib.Logic.Equiv.Fin.Basic

/-!
The actual adjoint tensor product is the literal commutator on two disjoint
sets of original tangent slots. Its genuine smoothness comes from the given
unitary trivializations. No norm is assigned to a tangent fiber in constructing
this continuous multilinear map; the later estimate uses the original metric.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

section TensorProduct
variable {T W : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem nativeSumFamily_update_inl {p r : ℕ}
    (v : Fin p ⊕ Fin r → T) (i : Fin p) (X : T) :
    (fun j => Function.update v (Sum.inl i) X (Sum.inl j)) =
      Function.update (fun j => v (Sum.inl j)) i X := by
  classical
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [Function.update_of_ne hj, Function.update_of_ne (fun h => hj (Sum.inl.inj h))]

theorem nativeSumFamily_update_inr {p r : ℕ}
    (v : Fin p ⊕ Fin r → T) (i : Fin r) (X : T) :
    (fun j => Function.update v (Sum.inr i) X (Sum.inr j)) =
      Function.update (fun j => v (Sum.inr j)) i X := by
  classical
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [Function.update_of_ne hj, Function.update_of_ne (fun h => hj (Sum.inr.inj h))]

theorem nativeSumFamily_update_inl_right {p r : ℕ}
    (v : Fin p ⊕ Fin r → T) (i : Fin p) (X : T) :
    (fun j => Function.update v (Sum.inl i) X (Sum.inr j)) =
      (fun j => v (Sum.inr j)) := by
  funext j
  have hn : (Sum.inr j : Fin p ⊕ Fin r) ≠ Sum.inl i := by intro h; cases h
  exact Function.update_of_ne hn X v

theorem nativeSumFamily_update_inr_left {p r : ℕ}
    (v : Fin p ⊕ Fin r → T) (i : Fin r) (X : T) :
    (fun j => Function.update v (Sum.inr i) X (Sum.inl j)) =
      (fun j => v (Sum.inl j)) := by
  funext j
  have hn : (Sum.inl j : Fin p ⊕ Fin r) ≠ Sum.inr i := by intro h; cases h
  exact Function.update_of_ne hn X v

/-- Bilinear combination of actual tensors on disjoint tangent slots. -/
def actualBilinearTensorProductSum {p r : ℕ}
    (B : W →L[ℝ] W →L[ℝ] W)
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin p => T) W)
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin r => T) W) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p ⊕ Fin r => T) W where
  toMultilinearMap := MultilinearMap.mk'
    (fun v => B (a (fun i => v (Sum.inl i))) (b (fun j => v (Sum.inr j))))
    (by
      intro v i X Y
      cases i with
      | inl i =>
        simp only [nativeSumFamily_update_inl, nativeSumFamily_update_inl_right,
          ContinuousMultilinearMap.map_update_add, map_add, ContinuousLinearMap.add_apply]
      | inr i =>
        simp only [nativeSumFamily_update_inr, nativeSumFamily_update_inr_left,
          ContinuousMultilinearMap.map_update_add, map_add])
    (by
      intro v i c X
      cases i with
      | inl i =>
        simp only [nativeSumFamily_update_inl, nativeSumFamily_update_inl_right,
          ContinuousMultilinearMap.map_update_smul, map_smul, ContinuousLinearMap.smul_apply]
      | inr i =>
        simp only [nativeSumFamily_update_inr, nativeSumFamily_update_inr_left,
          ContinuousMultilinearMap.map_update_smul, map_smul])
  cont := (B.cont.comp (a.cont.comp (continuous_pi (fun i => continuous_apply (Sum.inl i))))).clm_apply
    (b.cont.comp (continuous_pi (fun j => continuous_apply (Sum.inr j))))

def actualBilinearTensorProduct {p r : ℕ}
    (B : W →L[ℝ] W →L[ℝ] W)
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin p => T) W)
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin r => T) W) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (p+r) => T) W :=
  ContinuousMultilinearMap.domDomCongr finSumFinEquiv (actualBilinearTensorProductSum B a b)

theorem actualBilinearTensorProduct_apply {p r : ℕ}
    (B : W →L[ℝ] W →L[ℝ] W)
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin p => T) W)
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin r => T) W)
    (v : Fin (p+r) → T) :
    actualBilinearTensorProduct B a b v =
      B (a (fun i => v (Fin.castAdd r i))) (b (fun j => v (Fin.natAdd p j))) := rfl

end TensorProduct

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev
open NativeWeakCurvatureConstruction NativeUniformCommutatorBound NativeMetricCoordinates
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- The literal adjoint bracket tensor of any two actual original tensors. -/
def nativeTensorCommutator {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r) :
    ASDAdjoint.CovariantTensor E (p+r) := fun q =>
  actualBilinearTensorProduct (commutatorContinuous (E.Fiber q)) (a q) (b q)

theorem nativeTensorCommutator_apply {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
    (q : ASDGeometry.Complement G) (v : Fin (p+r) → TangentSpace (𝓡 4) q) :
    nativeTensorCommutator E a b q v =
      actualCommutator (E.Fiber q)
        (a q (fun i => v (Fin.castAdd r i)))
        (b q (fun j => v (Fin.natAdd p j))) := rfl

theorem nativeTensorCommutator_smooth {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    SmoothTensor AdjointModel a → SmoothTensor AdjointModel b →
      SmoothTensor AdjointModel (nativeTensorCommutator E a b) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb q index
  have hac := ha q (fun i => index (Fin.castAdd r i))
  have hbc := hb q (fun j => index (Fin.natAdd p j))
  have hc := ((commutatorContinuous SU2Model).contDiff.comp_contDiffOn hac).clm_apply hbc
  apply hc.congr
  intro z hz
  exact chart_actualCommutator E J q ((extChartAt (𝓡 4) q).symm z) hz.2
    (a ((extChartAt (𝓡 4) q).symm z) (fun i => chartFrame q z (index (Fin.castAdd r i))))
    (b ((extChartAt (𝓡 4) q).symm z) (fun j => chartFrame q z (index (Fin.natAdd p j))))

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
