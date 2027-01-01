import DG11R1021ActualRechart
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R991
open KnotHolonomy.Dots.SharedGeometry

open DG10C993 DG10R992
open DG10R990 DG11R1021

/-- Rechart the unchanged actual DG10 pair in any genuine smooth source
chart. In particular the outward source chart is not an extra regularity premise. -/
theorem actual_pair_smooth_source_regular
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn))
 (z:Sphere2×Sphere2) (hz:(f z.1).val=(g z.2).val)
 (a:OpenPartialHomeomorph (Sphere2×Sphere2) E4) (ha:z∈a.source)
 (hfor:ContMDiffOn ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ,E4) ∞ a a.source)
 (hαa:ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun y=>(a.symm y).1) a.target)
 (hβa:ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun y=>(a.symm y).2) a.target) :
 letI := capFilledChartedSpace x d n hn
 ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val) →
 ContMDiff (𝓡 2) IC ∞ (fun a=>(g a).val) →
 ActualPairRegular x d n hn f g →
 ∃Q:CapFilledCarrier x d n,
 (f z.1).val∈(extChartAt IC Q).source ∧ (g z.2).val∈(extChartAt IC Q).source ∧
 Bijective (fderiv ℝ (fun y=>extChartAt IC Q (f (a.symm y).1).val-
   extChartAt IC Q (g (a.symm y).2).val) (a z)) := by
 letI := capFilledChartedSpace x d n hn
 intro hf hg hreg
 obtain ⟨e,he,hα,hβ,Q,hqf,hqg,hbij⟩:=hreg z hz
 refine ⟨Q,hqf,hqg,?_⟩
 let Hold:E4→E4:=fun y=>extChartAt IC Q (f (e.symm y).1).val-
   extChartAt IC Q (g (e.symm y).2).val
 let Hnew:E4→E4:=fun y=>extChartAt IC Q (f (a.symm y).1).val-
   extChartAt IC Q (g (a.symm y).2).val
 let φ:E4→E4:=fun y=>a (e.symm y)
 have hread:e.symm (e z)=z:=e.left_inv he
 have hn0:DifferentiableAt ℝ Hnew (a z):=
   (actual_normal_contDiffAt x d n hn f g z a ha hαa hβa
     Q hqf hqg hf hg).differentiableAt (by simp)
 have hnew:DifferentiableAt ℝ Hnew (φ (e z)):=by simpa only [φ,hread] using hn0
 have hc:ContinuousAt e.symm (e z):=e.symm.continuousOn.continuousAt
   (e.open_target.mem_nhds (e.map_source he))
 have hw:e.symm ⁻¹' a.source∈𝓝 (e z):=hc.preimage_mem_nhds (by
   rw [hread]
   exact a.open_source.mem_nhds ha)
 have hp:DifferentiableAt ℝ φ (e z):=by
   have hi := (hα.contMDiffAt (e.open_target.mem_nhds (e.map_source he))).prodMk
     (hβ.contMDiffAt (e.open_target.mem_nhds (e.map_source he)))
   have hh := hfor.contMDiffAt (a.open_source.mem_nhds ha)
   have hh' : ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ,E4) ∞ a (e.symm (e z)) := by
     rw [hread]
     exact hh
   exact (hh'.comp (e z) hi).contDiffAt.differentiableAt (by simp)
 have heq:Hold=ᶠ[𝓝 (e z)] Hnew∘φ:=by
   filter_upwards [hw] with u hu
   have hback:a.symm (a (e.symm u))=e.symm u:=a.left_inv hu
   dsimp [Hold,Hnew,φ]
   rw [hback]
 have hout:=regular_from_source_factor Hold Hnew φ (e z) hnew hp heq hbij
 simpa only [φ,hread] using hout

#print axioms actual_pair_smooth_source_regular
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
