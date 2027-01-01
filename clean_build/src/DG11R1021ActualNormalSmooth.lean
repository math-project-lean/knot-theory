import DG11R1021FactorRegular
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
/-- Reusable actual full-cap chart regularity readback. -/
theorem actual_normal_contDiffAt
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn)) (z:Sphere2×Sphere2)
 (e:OpenPartialHomeomorph (Sphere2×Sphere2) E4) (he:z∈e.source)
 (hα:ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun y=>(e.symm y).1) e.target)
 (hβ:ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun y=>(e.symm y).2) e.target)
 (Q:CapFilledCarrier x d n) :
 letI := capFilledChartedSpace x d n hn
 (f z.1).val∈(extChartAt IC Q).source → (g z.2).val∈(extChartAt IC Q).source →
 ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val) →
 ContMDiff (𝓡 2) IC ∞ (fun a=>(g a).val) →
 ContDiffAt ℝ ∞ (fun y=>extChartAt IC Q (f (e.symm y).1).val-
   extChartAt IC Q (g (e.symm y).2).val) (e z) := by
 letI := capFilledChartedSpace x d n hn
 letI := capFilledIsManifold x d n hn
 intro hqf hqg hf hg
 have hread:e.symm (e z)=z:=e.left_inv he
 let α:E4→Sphere2:=fun y=>(e.symm y).1
 let β:E4→Sphere2:=fun y=>(e.symm y).2
 have hqf':(f (α (e z))).val∈(chartAt (EuclideanHalfSpace 4) Q).source:=by simpa [α,hread,extChartAt_source] using hqf
 have hqg':(g (β (e z))).val∈(chartAt (EuclideanHalfSpace 4) Q).source:=by simpa [β,hread,extChartAt_source] using hqg
 have ha:=hα.contMDiffAt (e.open_target.mem_nhds (e.map_source he))
 have hb:=hβ.contMDiffAt (e.open_target.mem_nhds (e.map_source he))
 have hfa:ContMDiffAt 𝓘(ℝ,E4) IC ∞ (fun y=>(f (α y)).val) (e z):=
   (hf (α (e z))).comp (f:=α) (g:=fun a=>(f a).val) (e z) ha
 have hgb:ContMDiffAt 𝓘(ℝ,E4) IC ∞ (fun y=>(g (β y)).val) (e z):=
   (hg (β (e z))).comp (f:=β) (g:=fun a=>(g a).val) (e z) hb
 have hcf:ContMDiffAt IC 𝓘(ℝ,E4) ∞ (extChartAt IC Q) (f (α (e z))).val:=
   (contMDiffOn_extChartAt («I»:=IC) (x:=Q)).contMDiffAt
     ((chartAt (EuclideanHalfSpace 4) Q).open_source.mem_nhds hqf')
 have hcg:ContMDiffAt IC 𝓘(ℝ,E4) ∞ (extChartAt IC Q) (g (β (e z))).val:=
   (contMDiffOn_extChartAt («I»:=IC) (x:=Q)).contMDiffAt
     ((chartAt (EuclideanHalfSpace 4) Q).open_source.mem_nhds hqg')
 have h₁:ContDiffAt ℝ ∞ (fun y=>extChartAt IC Q (f (α y)).val) (e z):=
   (hcf.comp (e z) hfa).contDiffAt
 have h₂:ContDiffAt ℝ ∞ (fun y=>extChartAt IC Q (g (β y)).val) (e z):=
   (hcg.comp (e z) hgb).contDiffAt
 exact h₁.sub h₂
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1021
