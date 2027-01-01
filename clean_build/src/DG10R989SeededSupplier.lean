import DG10R988FiniteReceiver
import DG10R989ActualMargins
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
open DG10R982 DG10R983 DG10R988

theorem actual_seeded_invariant_supplier
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn)) (m:ℕ)
 (g:Fin m→C(Sphere2,ActualCapInterior x d n hn)) (P:CapFilledCarrier x d n)
 (U K:Set Sphere2) (hU:IsOpen U) (hK:IsClosed K) (hKU:K⊆U)
 (b:C(Sphere2,ℝ)) (hb:∀a,0≤b a ∧ b a≤1) (hzero:∀a,a∉K→b a=0)
 (hbs:ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ b) (r:ℝ) (hr:0<r)
 (α β:Fin m→E4→Sphere2) (W C:Fin m→Set E4)
 (hW:∀k,IsOpen (W k)) (hC:∀k,IsCompact (C k)) (hCW:∀k,C k⊆W k)
 (hα:∀k,ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (α k) (W k))
 (s:ℕ) (Kfuture:Fin s→Set Sphere2) (hcFuture:∀k,IsCompact (Kfuture k))
 (Ofuture:Fin s→Set (CapFilledCarrier x d n)) (hoFuture:∀k,IsOpen (Ofuture k))
 (hfuture:∀k a,a∈Kfuture k→(f a).val∈Ofuture k)
 (gSep:C(Sphere2,ActualCapInterior x d n hn))
 (Ksep:Set (Sphere2×Sphere2)) (hcSep:IsCompact Ksep)
 (hsep:∀z∈Ksep,(f z.1).val≠(gSep z.2).val)
 (hβ:∀k,ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (β k) (W k)) :
 letI := capFilledChartedSpace x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 let e := extChartAt IC P
 ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val) →
 (∀k,ContMDiff (𝓡 2) IC ∞ (fun a=>(g k a).val)) →
 (∀a∈U,(f a).val∈e.source ∧ e (f a).val∈ball (e P) (r/2)) →
 closedBall (e P) r⊆e.target →
 (∀z∈closedBall (e P) r,e.symm z∉actualBoundary x d n hn) →
 (∀k z,z∈C k→(f (α k z)).val=(g k (β k z)).val→∃Q:CapFilledCarrier x d n,
   (f (α k z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
   (g k (β k z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
   (fderiv ℝ (fun y=>extChartAt IC Q (f (α k y)).val-extChartAt IC Q (g k (β k y)).val) z).det≠0) →
 ∃F:E4→C(Sphere2,ActualCapInterior x d n hn),F 0=f ∧
 (∀v,‖v‖<r/2→∃Q:f.Homotopy (F v),IsCompact (range Q) ∧
   (∀t:I,∀a∈U,(Q (t,a)).val=e.symm (e (f a).val+(t.val*b a)•v)) ∧
   (∀t:I,∀a,a∉K→Q (t,a)=f a)) ∧
 (∀v,‖v‖<r/2→∀a∈U,e (F v a).val=e (f a).val+b a•v) ∧
 ∃η:ℝ,0<η ∧ η≤r/2 ∧ ∀v,‖v‖<η→
 (∀k a,a∈Kfuture k→(F v a).val∈Ofuture k) ∧
 (∀z∈Ksep,(F v z.1).val≠(gSep z.2).val) ∧
 ∀k z,z∈C k→(F v (α k z)).val=(g k (β k z)).val→
 ∃Q:CapFilledCarrier x d n,
   (F v (α k z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
   (g k (β k z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
   (fderiv ℝ (fun y=>extChartAt IC Q (F v (α k y)).val-extChartAt IC Q (g k (β k y)).val) z).det≠0 := by
 classical
 letI := capFilledChartedSpace x d n hn
 dsimp only
 intro hfs hgs hf htar hint hreg
 obtain ⟨F,hbase,hjoint,HQ,hcoord,_⟩:=actual_based_joint_parameter_family x d n hn f P U K hU hK hKU b hb hzero hbs r hfs hf htar hint
 obtain ⟨η,hη,hs⟩:=actual_finite_cross_chart_stability x d n hn f m g F (hbase hr)
   (ball (0:E4) (r/2)) isOpen_ball (mem_ball_self (half_pos hr)) α β W C hW hC hCW hα hβ
   hjoint hgs hreg
 obtain ⟨ηf,hηf,hsf⟩:=actual_finite_future_margins x d n hn f F (hbase hr)
   (ball (0:E4) (r/2)) isOpen_ball (mem_ball_self (half_pos hr))
   s Kfuture hcFuture Ofuture hoFuture hfuture hjoint
 obtain ⟨ηs,hηs,hss⟩:=actual_compact_complement_stability x d n hn f gSep F (hbase hr)
   (ball (0:E4) (r/2)) isOpen_ball (mem_ball_self (half_pos hr)) Ksep hcSep hsep hjoint
 refine ⟨F,hbase hr,HQ,hcoord,min (min η ηf) (min ηs (r/2)),
   lt_min (lt_min hη hηf) (lt_min hηs (half_pos hr)),
   (min_le_right _ _).trans (min_le_right _ _),?_⟩
 intro v hv
 have h1:=hv.trans_le (min_le_left (min η ηf) (min ηs (r/2)))
 have h2:=hv.trans_le (min_le_right (min η ηf) (min ηs (r/2)))
 exact ⟨hsf v (h1.trans_le (min_le_right _ _)),
   hss v (h2.trans_le (min_le_left _ _)),hs v (h1.trans_le (min_le_left _ _))⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R989
