import DG10R990ActualWindows
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R991
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R990
open KnotHolonomy.Dots.SharedGeometry

theorem actual_labelled_core_window
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn))
 (a c p:Sphere2) (h:ℝ) (b:C(Sphere2,ℝ))
 (hunit:∀q∈closedBall p (2*h),b q=1)
 (K:Set (Sphere2×Sphere2)) (hK:IsCompact K)
 (hs:K⊆(chartAt (ModelProd DG10R990.E2 DG10R990.E2) (a,c)).source) :
 letI := capFilledChartedSpace x d n hn
 (∀z∈K,z.1∈ball p (2*h) ∧
   (f z.1).val∈(chartAt (EuclideanHalfSpace 4) (f p).val).source ∧
   (g z.2).val∈(chartAt (EuclideanHalfSpace 4) (f p).val).source) →
 ∃e:OpenPartialHomeomorph (Sphere2×Sphere2) E4,K⊆e.source ∧
 IsCompact (e '' K) ∧ e '' K⊆e.target ∧
 ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun z=>(e.symm z).1) e.target ∧
 ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun z=>(e.symm z).2) e.target ∧
 (∀z∈K,e.symm (e z)=z) ∧
 (∀z∈e.target,(e.symm z).1∈ball p (2*h) ∧ b (e.symm z).1=1 ∧
   (f (e.symm z).1).val∈(chartAt (EuclideanHalfSpace 4) (f p).val).source ∧
   (g (e.symm z).2).val∈(chartAt (EuclideanHalfSpace 4) (f p).val).source) := by
 classical
 letI := capFilledChartedSpace x d n hn
 intro hpoints
 let O:Set (Sphere2×Sphere2):={z | z.1∈ball p (2*h) ∧
   (f z.1).val∈(chartAt (EuclideanHalfSpace 4) (f p).val).source ∧
   (g z.2).val∈(chartAt (EuclideanHalfSpace 4) (f p).val).source}
 have ho:IsOpen O:=(isOpen_ball.preimage continuous_fst).inter
   (((chartAt (EuclideanHalfSpace 4) (f p).val).open_source.preimage
      (continuous_subtype_val.comp (f.continuous.comp continuous_fst))).inter
    ((chartAt (EuclideanHalfSpace 4) (f p).val).open_source.preimage
      (continuous_subtype_val.comp (g.continuous.comp continuous_snd))))
 obtain ⟨hc,hsub,hinv,hread⟩:=restricted_compact_source_coordinates a c O ho K hK hs hpoints
 refine ⟨restrictedSourcePairChart a c O ho,?_,hc,hsub,
   (restrictedSourcePairChart_inverse_smooth _ _ _ _).1,
   (restrictedSourcePairChart_inverse_smooth _ _ _ _).2,hread,?_⟩
 · rw [restrictedSourcePairChart_source,sourcePairChart_original_product_source]
   exact fun _ hz=>⟨hs hz,hpoints _ hz⟩
 · intro z hz
   have hh:=hinv z hz
   exact ⟨hh.1,hunit _ (ball_subset_closedBall hh.1),hh.2⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R991
