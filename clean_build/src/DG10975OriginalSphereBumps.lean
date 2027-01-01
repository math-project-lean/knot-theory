import DG10975BumpParameterDerivative
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10975
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar
open DG08 DG08.NativeCut CurrentSphereGeometry
open DG09965
/-- Genuine smooth cutoffs on the ORIGINAL Sphere2, constructed from the
chosen finite closed plateaus/open patches. Their parameter derivative is
onto at every point covered by those plateaus. No bump/onto supplier input. -/
theorem originalSphere_finite_bumps (m:ℕ) (K U:Fin m→Set Sphere2)
    (hK:∀j,IsClosed (K j)) (hU:∀j,IsOpen (U j)) (hKU:∀j,K j⊆U j) :
    ∃b:Fin m→Sphere2→ℝ,
      (∀j,ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (b j)) ∧
      (∀j q,q∉U j→b j q=0) ∧ (∀j q,q∈K j→b j q=1) ∧
      (∀j q,b j q∈Icc (0:ℝ) 1) ∧
      ∀q∈⋃j,K j,Function.Surjective (parameterLinear (E:=Coord 4) (fun j=>b j q)) := by
  classical
  have hdis (j:Fin m) : Disjoint (U j)ᶜ (K j) :=
    disjoint_left.mpr (fun q hq hk => hq (hKU j hk))
  have all := fun j => exists_contMDiffMap_zero_one_of_isClosed (𝓡 2) (n:=⊤)
    (hU j).isClosed_compl (hK j) (hdis j)
  choose b hb0 hb1 hbr using all
  refine ⟨fun j q=>b j q,fun j=>(b j).contMDiff,?_,?_,hbr,?_⟩
  · intro j q hq
    exact hb0 j hq
  · intro j q hq
    exact hb1 j hq
  · intro q hq
    obtain ⟨j,hj⟩ := mem_iUnion.mp hq
    apply bumpParameter_onto (j:=j)
    change (b j) q ≠ 0
    rw [hb1 j hj]
    norm_num
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10975
