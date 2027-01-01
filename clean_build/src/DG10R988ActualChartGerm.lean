import DG10R982BasedFamily
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R988
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open KnotHolonomy.Dots.SharedGeometry

theorem actual_other_chart_difference_germ
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn))
 (F:E4→C(Sphere2,ActualCapInterior x d n hn)) (hbase:F 0=f)
 (V:Set E4) (hV:IsOpen V) (h0:(0:E4)∈V)
 (α β:E4→Sphere2) (z:E4)
 (hα:ContMDiffAt 𝓘(ℝ,E4) (𝓡 2) ∞ α z)
 (hβ:ContMDiffAt 𝓘(ℝ,E4) (𝓡 2) ∞ β z)
 (Q:CapFilledCarrier x d n) :
 letI := capFilledChartedSpace x d n hn
 let IC:=modelWithCornersEuclideanHalfSpace 4
 ContMDiffOn ((𝓘(ℝ,E4)).prod (𝓡 2)) IC ∞ (fun t:E4×Sphere2=>(F t.1 t.2).val) (V×ˢuniv) →
 ContMDiff (𝓡 2) IC ∞ (fun a=>(g a).val) →
 (f (α z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source →
 (g (β z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source →
 ContDiffAt ℝ ∞ (fun t:E4×E4=>
   extChartAt IC Q (F t.1 (α t.2)).val-extChartAt IC Q (g (β t.2)).val) (0,z) := by
 letI := capFilledChartedSpace x d n hn
 letI := capFilledIsManifold x d n hn
 let IC:=modelWithCornersEuclideanHalfSpace 4
 dsimp only
 intro hF hg hqf hqg
 have hsnd : ContMDiffAt 𝓘(ℝ,E4×E4) 𝓘(ℝ,E4) ∞ (Prod.snd : E4×E4→E4) (0,z) := contDiffAt_snd.contMDiffAt
 have hfst : ContMDiffAt 𝓘(ℝ,E4×E4) 𝓘(ℝ,E4) ∞ (Prod.fst : E4×E4→E4) (0,z) := contDiffAt_fst.contMDiffAt
 have ha:ContMDiffAt 𝓘(ℝ,E4×E4) ((𝓘(ℝ,E4)).prod (𝓡 2)) ∞
     (fun t:E4×E4=>(t.1,α t.2)) (0,z) :=
   hfst.prodMk (hα.comp (0,z) hsnd)
 have hFa:ContMDiffAt 𝓘(ℝ,E4×E4) IC ∞ (fun t:E4×E4=>(F t.1 (α t.2)).val) (0,z) :=
   (hF.contMDiffAt ((hV.prod isOpen_univ).mem_nhds ⟨h0,mem_univ _⟩)).comp (0,z) ha
 have hb:ContMDiffAt 𝓘(ℝ,E4×E4) (𝓡 2) ∞ (fun t:E4×E4=>β t.2) (0,z) := hβ.comp (0,z) hsnd
 have hgb:ContMDiffAt 𝓘(ℝ,E4×E4) IC ∞ (fun t:E4×E4=>(g (β t.2)).val) (0,z) :=
   (hg (β z)).comp (f := fun t:E4×E4=>β t.2) (g := fun a:Sphere2=>(g a).val) (0,z) hb
 have hqF:(F 0 (α z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source := by simpa only [hbase] using hqf
 have hchartF : ContMDiffAt IC 𝓘(ℝ,E4) ∞ (extChartAt IC Q) (F 0 (α z)).val := (contMDiffOn_extChartAt («I» := IC) (x := Q)).contMDiffAt
   ((chartAt (EuclideanHalfSpace 4) Q).open_source.mem_nhds hqF)
 have hchartG : ContMDiffAt IC 𝓘(ℝ,E4) ∞ (extChartAt IC Q) (g (β z)).val := (contMDiffOn_extChartAt («I» := IC) (x := Q)).contMDiffAt
   ((chartAt (EuclideanHalfSpace 4) Q).open_source.mem_nhds hqg)
 exact ((hchartF.comp (0,z) hFa).contDiffAt).sub ((hchartG.comp (0,z) hgb).contDiffAt)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R988
