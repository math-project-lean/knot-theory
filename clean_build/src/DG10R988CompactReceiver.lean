import DG10R988ActualChartGerm
import DG10R988RegularGerm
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

theorem actual_cross_chart_compact_stability
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn))
 (F:E4→C(Sphere2,ActualCapInterior x d n hn)) (hbase:F 0=f)
 (V:Set E4) (hV:IsOpen V) (h0:(0:E4)∈V)
 (α β:E4→Sphere2) (W C:Set E4) (hW:IsOpen W) (hC:IsCompact C) (hCW:C⊆W)
 (hα:ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ α W)
 (hβ:ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ β W) :
 letI := capFilledChartedSpace x d n hn
 let IC:=modelWithCornersEuclideanHalfSpace 4
 ContMDiffOn ((𝓘(ℝ,E4)).prod (𝓡 2)) IC ∞ (fun t:E4×Sphere2=>(F t.1 t.2).val) (V×ˢuniv) →
 ContMDiff (𝓡 2) IC ∞ (fun a=>(g a).val) →
 (∀z∈C,(f (α z)).val=(g (β z)).val→∃Q:CapFilledCarrier x d n,
   (f (α z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
   (g (β z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
   (fderiv ℝ (fun y=>extChartAt IC Q (f (α y)).val-extChartAt IC Q (g (β y)).val) z).det≠0) →
 ∃η:ℝ,0<η ∧ ∀v,‖v‖<η→∀z∈C,(F v (α z)).val=(g (β z)).val→
 ∃Q:CapFilledCarrier x d n,
   (F v (α z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
   (g (β z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
   (fderiv ℝ (fun y=>extChartAt IC Q (F v (α y)).val-extChartAt IC Q (g (β y)).val) z).det≠0 := by
 classical
 letI := capFilledChartedSpace x d n hn
 letI := capFilledIsManifold x d n hn
 letI : T2Space (CapFilledCarrier x d n):=SourceCapFilledHausdorff.capFilled_t2Space x d n
 let IC:=modelWithCornersEuclideanHalfSpace 4
 dsimp only
 intro hF hg hreg
 let G:E4×E4→Prop:=fun t=>
   (F t.1 (α t.2)).val≠(g (β t.2)).val ∨
   ∃Q:CapFilledCarrier x d n,
     (F t.1 (α t.2)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
     (g (β t.2)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
     (fderiv ℝ (fun y=>extChartAt IC Q (F t.1 (α y)).val-extChartAt IC Q (g (β y)).val) t.2).det≠0
 have hgood:∀z∈C,∀ᶠt in 𝓝 ((0:E4),z),G t := by
   intro z hz
   have haz:=hα.contMDiffAt (hW.mem_nhds (hCW hz))
   have hbz:=hβ.contMDiffAt (hW.mem_nhds (hCW hz))
   have hsnd:ContMDiffAt 𝓘(ℝ,E4×E4) 𝓘(ℝ,E4) ∞ (Prod.snd:E4×E4→E4) (0,z):=contDiffAt_snd.contMDiffAt
   have hfst:ContMDiffAt 𝓘(ℝ,E4×E4) 𝓘(ℝ,E4) ∞ (Prod.fst:E4×E4→E4) (0,z):=contDiffAt_fst.contMDiffAt
   have ha:ContMDiffAt 𝓘(ℝ,E4×E4) ((𝓘(ℝ,E4)).prod (𝓡 2)) ∞ (fun t:E4×E4=>(t.1,α t.2)) (0,z):=
     hfst.prodMk (haz.comp (0,z) hsnd)
   have hFa:ContMDiffAt 𝓘(ℝ,E4×E4) IC ∞ (fun t:E4×E4=>(F t.1 (α t.2)).val) (0,z):=
     (hF.contMDiffAt ((hV.prod isOpen_univ).mem_nhds ⟨h0,mem_univ _⟩)).comp (0,z) ha
   have hb:ContMDiffAt 𝓘(ℝ,E4×E4) (𝓡 2) ∞ (fun t:E4×E4=>β t.2) (0,z):=hbz.comp (0,z) hsnd
   have hgb:ContMDiffAt 𝓘(ℝ,E4×E4) IC ∞ (fun t:E4×E4=>(g (β t.2)).val) (0,z):=
     (hg (β z)).comp (f:=fun t:E4×E4=>β t.2) (g:=fun a:Sphere2=>(g a).val) (0,z) hb
   by_cases he:(f (α z)).val=(g (β z)).val
   · obtain ⟨Q,hqf,hqg,hqr⟩:=hreg z hz he
     have hqF:(F 0 (α z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source:=by simpa only [hbase] using hqf
     have hsF:=hFa.continuousAt.preimage_mem_nhds ((chartAt (EuclideanHalfSpace 4) Q).open_source.mem_nhds hqF)
     have hsG:=hgb.continuousAt.preimage_mem_nhds ((chartAt (EuclideanHalfSpace 4) Q).open_source.mem_nhds hqg)
     let H:E4×E4→E4:=fun t=>extChartAt IC Q (F t.1 (α t.2)).val-extChartAt IC Q (g (β t.2)).val
     have hh:ContDiffAt ℝ 1 H (0,z):=
       (actual_other_chart_difference_germ x d n hn f g F hbase V hV h0 α β z haz hbz Q hF hg hqf hqg).of_le (by simp)
     have hd0:(fderiv ℝ (fun y=>H (0,y)) z).det≠0:=by simpa only [H,hbase] using hqr
     have hdet:=regular_slice_germ H z hh hd0
     filter_upwards [hsF,hsG,hdet] with t htF htG htD
     exact Or.inr ⟨Q,htF,htG,htD⟩
   · have he0:(F 0 (α z)).val≠(g (β z)).val:=by simpa only [hbase] using he
     have hopen:IsOpen {a:CapFilledCarrier x d n×CapFilledCarrier x d n | a.1≠a.2}:=
       (isClosed_eq continuous_fst continuous_snd).isOpen_compl
     have hne:∀ᶠt in 𝓝 ((0:E4),z),(F t.1 (α t.2)).val≠(g (β t.2)).val :=
       (hFa.continuousAt.prodMk hgb.continuousAt).preimage_mem_nhds (hopen.mem_nhds he0)
     filter_upwards [hne] with t ht
     exact Or.inl ht
 obtain ⟨η,hη,htube⟩:=compact_germ_parameter_tube C hC G hgood
 refine ⟨η,hη,?_⟩
 intro v hv z hz he
 exact (htube v hv z hz).resolve_left (fun hne=>hne he)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R988
