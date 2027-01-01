import DG11R1021ActualNormalSmooth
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
/-- The actual old inverse is read in the literal native source chart product.
Its smoothness comes from the two proofs retained in ActualPairRegular. -/
theorem canonical_source_transition_contDiffAt
 (z:Sphere2×Sphere2) (e:OpenPartialHomeomorph (Sphere2×Sphere2) E4) (he:z∈e.source)
 (hα:ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun y=>(e.symm y).1) e.target)
 (hβ:ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun y=>(e.symm y).2) e.target) :
 ContDiffAt ℝ ∞ (fun y=>sourcePairChart z.1 z.2 (e.symm y)) (e z) := by
 have hread:e.symm (e z)=z:=e.left_inv he
 have ha:=hα.contMDiffAt (e.open_target.mem_nhds (e.map_source he))
 have hb:=hβ.contMDiffAt (e.open_target.mem_nhds (e.map_source he))
 have hf:ContMDiffAt (𝓡 2) 𝓘(ℝ,DG10R990.E2) ∞ (chartAt DG10R990.E2 z.1) (e.symm (e z)).1:=by
   rw [hread]
   exact (contMDiffOn_chart (I:=𝓡 2) (n:=∞) (x:=z.1)).contMDiffAt
     ((chartAt DG10R990.E2 z.1).open_source.mem_nhds (mem_chart_source DG10R990.E2 z.1))
 have hg:ContMDiffAt (𝓡 2) 𝓘(ℝ,DG10R990.E2) ∞ (chartAt DG10R990.E2 z.2) (e.symm (e z)).2:=by
   rw [hread]
   exact (contMDiffOn_chart (I:=𝓡 2) (n:=∞) (x:=z.2)).contMDiffAt
     ((chartAt DG10R990.E2 z.2).open_source.mem_nhds (mem_chart_source DG10R990.E2 z.2))
 have h1:ContDiffAt ℝ ∞ (fun y=>chartAt DG10R990.E2 z.1 (e.symm y).1) (e z):=
   (hf.comp (e z) ha).contDiffAt
 have h2:ContDiffAt ℝ ∞ (fun y=>chartAt DG10R990.E2 z.2 (e.symm y).2) (e z):=
   (hg.comp (e z) hb).contDiffAt
 exact sourcePairFrame.symm.contDiff.contDiffAt.comp (e z) (h1.prodMk h2)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1021
