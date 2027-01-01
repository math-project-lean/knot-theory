import DG10R988FiniteReceiver
import DG10R989CompactOpen
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R989
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open KnotHolonomy.Dots.SharedGeometry
open DG10R982 DG10R983

theorem actual_finite_future_margins
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn))
 (F:E4→C(Sphere2,ActualCapInterior x d n hn)) (hbase:F 0=f)
 (V:Set E4) (hV:IsOpen V) (h0:(0:E4)∈V)
 (m:ℕ) (C:Fin m→Set Sphere2) (hC:∀k,IsCompact (C k))
 (O:Fin m→Set (CapFilledCarrier x d n)) (hO:∀k,IsOpen (O k))
 (hf:∀k a,a∈C k→(f a).val∈O k) :
 letI := capFilledChartedSpace x d n hn
 ContMDiffOn ((𝓘(ℝ,E4)).prod (𝓡 2)) (modelWithCornersEuclideanHalfSpace 4) ∞
   (fun z:E4×Sphere2=>(F z.1 z.2).val) (V×ˢ univ) →
 ∃η:ℝ,0<η ∧ ∀v,‖v‖<η→∀k a,a∈C k→(F v a).val∈O k := by
 letI := capFilledChartedSpace x d n hn
 intro hjoint
 exact finite_compact_image_open_parameter_tube
   (fun z:E4×Sphere2=>(F z.1 z.2).val) V hV h0 hjoint.continuousOn
   m C hC O hO (by simpa only [hbase] using hf)

theorem actual_compact_complement_stability
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn))
 (F:E4→C(Sphere2,ActualCapInterior x d n hn)) (hbase:F 0=f)
 (V:Set E4) (hV:IsOpen V) (h0:(0:E4)∈V)
 (C:Set (Sphere2×Sphere2)) (hC:IsCompact C)
 (hne:∀z∈C,(f z.1).val≠(g z.2).val) :
 letI := capFilledChartedSpace x d n hn
 ContMDiffOn ((𝓘(ℝ,E4)).prod (𝓡 2)) (modelWithCornersEuclideanHalfSpace 4) ∞
   (fun z:E4×Sphere2=>(F z.1 z.2).val) (V×ˢ univ) →
 ∃η:ℝ,0<η ∧ ∀v,‖v‖<η→∀z∈C,(F v z.1).val≠(g z.2).val := by
 letI := capFilledChartedSpace x d n hn
 letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
 intro hjoint
 apply compact_metric_germ_parameter_tube C hC (fun t=>(F t.1 t.2.1).val≠(g t.2.2).val)
 intro z hz
 have hc:ContinuousAt (fun t:E4×Sphere2=>(F t.1 t.2).val) (0,z.1):=
   hjoint.continuousOn.continuousAt ((hV.prod isOpen_univ).mem_nhds ⟨h0,mem_univ _⟩)
 have hleft:ContinuousAt (fun t:E4×(Sphere2×Sphere2)=>(F t.1 t.2.1).val) (0,z):=
   hc.comp (g := fun t:E4×Sphere2=>(F t.1 t.2).val)
     (f := fun t:E4×(Sphere2×Sphere2)=>(t.1,t.2.1))
     (continuous_fst.continuousAt.prodMk (continuous_fst.comp continuous_snd).continuousAt)
 have hright:ContinuousAt (fun t:E4×(Sphere2×Sphere2)=>(g t.2.2).val) (0,z):=
   (continuous_subtype_val.comp (g.continuous.comp (continuous_snd.comp continuous_snd))).continuousAt
 have hop:IsOpen {t:(CapFilledCarrier x d n)×(CapFilledCarrier x d n) | t.1≠t.2}:=
   (isClosed_eq continuous_fst continuous_snd).isOpen_compl
 exact (hleft.prodMk hright).preimage_mem_nhds
   (hop.mem_nhds (by change (F 0 z.1).val≠(g z.2).val; rw [hbase]; exact hne z hz))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R989
