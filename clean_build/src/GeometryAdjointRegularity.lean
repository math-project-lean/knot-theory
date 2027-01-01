import GeometryAdjointSlots

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 40000
open Set Function
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
open NativeFiniteJets
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (g : NativeMetricData A)
  (C : LocalConnectionCoefficients A V)

include B in
theorem nativeAdjointFirstJet_apply_smooth (i : A.Chart)
    (t : A.Model → (A.Model →L[ℝ] (V i × NativeAlternating A.dimension 2 (V i))))
    (ht : ContDiffOn ℝ ∞ t (A.domain i)) :
    ContDiffOn ℝ ∞ (fun z => nativeAdjointFirstJet (V:=V) g i z (t z))
      (A.domain i) := by
  let K0 : (A.Model →L[ℝ] (V i × NativeAlternating A.dimension 2 (V i))) →L[ℝ]
      NativeOrdered A.dimension 1 (V i) := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => A.Model) (V i)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ A.Model _ _ (normalizedScalarLift (A:=A) (V:=V) i))
  let K2 : (A.Model →L[ℝ] (V i × NativeAlternating A.dimension 2 (V i))) →L[ℝ]
      NativeOrdered A.dimension 3 (V i) := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => A.Model) (V i)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ A.Model _ _ (normalizedFormLift (A:=A) (V:=V) i))
  change ContDiffOn ℝ ∞ (fun z => -(K0 (t z)) -
    nativeDivergenceContraction (V:=V) g i z (K2 (t z))) (A.domain i)
  have h0 : ContDiffOn ℝ ∞ (fun z => K0 (t z)) (A.domain i) := by
    exact K0.contDiff.comp_contDiffOn ht
  have h2 : ContDiffOn ℝ ∞ (fun z => K2 (t z)) (A.domain i) := by
    exact K2.contDiff.comp_contDiffOn ht
  have hd : ContDiffOn ℝ ∞
      (fun z => nativeDivergenceContraction (V:=V) g i z (K2 (t z))) (A.domain i) := by
    exact (nativeDivergenceContraction_smooth B g i).clm_apply h2
  exact h0.neg.sub hd

theorem nativeAdjointZeroJet_smooth (i : A.Chart)
    (hC : ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i)) :
    ContDiffOn ℝ ∞ (nativeAdjointZeroJet B g C i) (A.domain i) :=
  (clmComp_smooth (connectionCorrection_smooth B C 0 i hC hΓ) contDiffOn_const).neg.sub
    (clmComp_smooth (nativeDivergenceContraction_smooth B g i)
      (clmComp_smooth (connectionCorrection_smooth B C 2 i hC hΓ) contDiffOn_const))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
