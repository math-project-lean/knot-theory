import DG11R1021SourceTransition
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1021
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R991
open KnotHolonomy.Dots.SharedGeometry

open DG10C993 DG10R992
open DG10R990
/-- SAME physical f/g and SAME old target Q, but the source parameter is now
exactly the original native product chart centered at the actual zero.
No equality with the existential old e or an orientation assumption is used. -/
theorem actual_pair_native_source_regular
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn)) :
 letI := capFilledChartedSpace x d n hn
 ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val) →
 ContMDiff (𝓡 2) IC ∞ (fun a=>(g a).val) →
 ActualPairRegular x d n hn f g →
 ∀z:Sphere2×Sphere2,(f z.1).val=(g z.2).val→
 let a:=sourcePairChart z.1 z.2
 z∈a.source ∧ ∃Q:CapFilledCarrier x d n,
 (f z.1).val∈(extChartAt IC Q).source ∧ (g z.2).val∈(extChartAt IC Q).source ∧
 Bijective (fderiv ℝ (fun y=>extChartAt IC Q (f (a.symm y).1).val-
   extChartAt IC Q (g (a.symm y).2).val) (a z)) := by
 letI := capFilledChartedSpace x d n hn
 intro hf hg hreg z hz
 obtain ⟨e,he,hα,hβ,Q,hqf,hqg,hbij⟩:=hreg z hz
 let a:=sourcePairChart z.1 z.2
 have ha:z∈a.source:=by
   rw [sourcePairChart_source]
   exact ⟨mem_chart_source DG10R990.E2 z.1,mem_chart_source DG10R990.E2 z.2⟩
 refine ⟨ha,Q,hqf,hqg,?_⟩
 let Hold:E4→E4:=fun y=>extChartAt IC Q (f (e.symm y).1).val-
   extChartAt IC Q (g (e.symm y).2).val
 let Hnew:E4→E4:=fun y=>extChartAt IC Q (f (a.symm y).1).val-
   extChartAt IC Q (g (a.symm y).2).val
 let φ:E4→E4:=fun y=>a (e.symm y)
 have hread:e.symm (e z)=z:=e.left_inv he
 have hn0:DifferentiableAt ℝ Hnew (a z):=
   (actual_normal_contDiffAt x d n hn f g z a ha
     (sourcePairChart_inverse_smooth z.1 z.2).1 (sourcePairChart_inverse_smooth z.1 z.2).2
     Q hqf hqg hf hg).differentiableAt (by simp)
 have hnew:DifferentiableAt ℝ Hnew (φ (e z)):=by simpa only [φ,hread] using hn0
 have hp:DifferentiableAt ℝ φ (e z):=
   (canonical_source_transition_contDiffAt z e he hα hβ).differentiableAt (by simp)
 have hc:ContinuousAt e.symm (e z):=e.symm.continuousOn.continuousAt
   (e.open_target.mem_nhds (e.map_source he))
 have hw:e.symm ⁻¹' a.source∈𝓝 (e z):=hc.preimage_mem_nhds (by
   rw [hread]
   exact a.open_source.mem_nhds ha)
 have heq:Hold=ᶠ[𝓝 (e z)] Hnew∘φ:=by
   filter_upwards [hw] with u hu
   have hback:a.symm (a (e.symm u))=e.symm u:=a.left_inv hu
   dsimp [Hold,Hnew,φ]
   rw [hback]
 have hout:=regular_from_source_factor Hold Hnew φ (e z) hnew hp heq hbij
 simpa only [φ,hread] using hout
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1021
