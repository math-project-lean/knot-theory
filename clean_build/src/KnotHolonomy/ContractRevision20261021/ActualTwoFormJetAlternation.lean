import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorReindex
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeJetLinearity
import KnotHolonomy.ContractRevision20261020.NativeSmoothTensorJet
import KnotHolonomy.ContractRevision20261020.NativeFixedChartHodge

set_option synthInstance.maxHeartbeats 300000

/-!
SOURCE ONLY. The last two original tensor slots remain alternating in every
actual native covariant jet of the SAME physical two-form. The existing
nativeJetReindex fixes each newly prepended derivative slot. We reuse only
its literal pointwise native-jet identity and actual smooth jet linearity;
no old weighted coefficient, measurability or Lp statement is transported.

This provides the alternating-slot input for the subsequent all-order Hodge
induction. It does not itself prove Hodge commutation, a norm estimate,
orbifold-core admission, or a completed-space theorem.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261021.ActualTwoFormJetAlternation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- Reindexing the two actual alternating arguments negates the same tensor.
This is a physical fiber identity before any differentiation or coordinates. -/
theorem actualTwoFormTensor_swap (F : ASDClosedGraph.TwoForm E) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    nativeTensorReindex (Equiv.swap (0 : Fin 2) 1)
        (fun q => (F q).toContinuousMultilinearMap) =
      fun q => (-1 : ℝ) • (F q).toContinuousMultilinearMap := by
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  change (F q) (v ∘ Equiv.swap (0 : Fin 2) 1) = (-1 : ℝ) • (F q) v
  simpa only [ContinuousAlternatingMap.coe_toAlternatingMap, neg_one_smul] using
    (F q).toAlternatingMap.map_swap (v := v) (i := 0) (j := 1) (by decide)

variable (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

/-- Only the two original slots are swapped. All derivative slots stay in
their original order, and every value is the same literal original jetAt. -/
theorem actualTwoForm_jetAt_swap (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hF : SmoothTensor ASDAdjoint.AdjointModel
        (fun q => (F q).toContinuousMultilinearMap)) (j : ℕ)
      (q : ASDGeometry.Complement G)
      (v : Fin (tensorRank 2 j) → TangentSpace (𝓡 4) q),
      jetAt ASDAdjoint.AdjointModel g Dref.val
        (fun x => (F x).toContinuousMultilinearMap) j q
        (fun i => v (nativeJetReindex (Equiv.swap (0 : Fin 2) 1) j i)) =
      -jetAt ASDAdjoint.AdjointModel g Dref.val
        (fun x => (F x).toContinuousMultilinearMap) j q v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hF j q v
  rw [← nativeJetAt_reindex ASDAdjoint.AdjointModel g Dref.val
    (Equiv.swap (0 : Fin 2) 1) (fun x => (F x).toContinuousMultilinearMap) j q v]
  rw [actualTwoFormTensor_swap E F]
  simpa only [neg_one_smul] using
    jetAt_const_smul_of_smoothTensor ASDAdjoint.AdjointModel g Dref.val Dref.property.1
      (fun x => (F x).toContinuousMultilinearMap) hF (-1 : ℝ) j q v

/-- The recursively determined smooth native jet has the same alternating
last-slot identity, with no separately chosen jet or derivative witness. -/
theorem actualTwoForm_nativeSmoothTensorJet_swap (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hF : SmoothTensor ASDAdjoint.AdjointModel
        (fun q => (F q).toContinuousMultilinearMap)) (j : ℕ)
      (q : ASDGeometry.Complement G)
      (v : Fin (tensorRank 2 j) → TangentSpace (𝓡 4) q),
      (nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
        (fun x => (F x).toContinuousMultilinearMap) hF j).val q
        (fun i => v (nativeJetReindex (Equiv.swap (0 : Fin 2) 1) j i)) =
      -(nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
        (fun x => (F x).toContinuousMultilinearMap) hF j).val q v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hF j q v
  rw [nativeSmoothTensorJet_eq_jetAt ASDAdjoint.AdjointModel b g Dref.val Dref.property.1,
    nativeSmoothTensorJet_eq_jetAt ASDAdjoint.AdjointModel b g Dref.val Dref.property.1]
  exact actualTwoForm_jetAt_swap E J g Aref Dref F hF j q v

#print axioms actualTwoFormTensor_swap
#print axioms actualTwoForm_jetAt_swap
#print axioms actualTwoForm_nativeSmoothTensorJet_swap
end KnotHolonomy.ContractRevision20261021.ActualTwoFormJetAlternation
