import DG11R996LocalWindow
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R996
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R991
open KnotHolonomy.Dots.SharedGeometry

open DG10C993 DG10R992
def ActualZeroHomotopyAt
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn)) (z:Sphere2×Sphere2) : Prop :=
 letI := capFilledChartedSpace x d n hn
 ∃e:OpenPartialHomeomorph (Sphere2×Sphere2) E4,z∈e.source ∧
 ∃Q:CapFilledCarrier x d n,
 (f z.1).val∈(extChartAt IC Q).source ∧ (g z.2).val∈(extChartAt IC Q).source ∧
 let H:E4→E4:=fun y=>extChartAt IC Q (g (e.symm y).2).val-extChartAt IC Q (f (e.symm y).1).val
 ∃L:E4≃L[ℝ]E4,HasFDerivAt H (L:E4→L[ℝ]E4) (e z) ∧
 ∃r:ℝ,0<r ∧ ball (e z) r⊆e.target ∧
 (∀u∈ball (e z) r,(f (e.symm u).1).val∈(extChartAt IC Q).source ∧
   (g (e.symm u).2).val∈(extChartAt IC Q).source) ∧
 ∀u:E4,u∈ball (e z) r→u≠e z→∀t:ℝ,t∈Icc (0:ℝ) 1→
 L (u-e z)+t • (H u-L (u-e z))≠0

/-- Same actual transverse pair, with the original second-minus-first normal
map. This is a genuine sphere specialization of the source-neutral local lemma. -/
theorem actual_pair_normal_zero_homotopy
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn))
 (z:Sphere2×Sphere2) (heq:(f z.1).val=(g z.2).val) :
 letI := capFilledChartedSpace x d n hn
 ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val) →
 ContMDiff (𝓡 2) IC ∞ (fun a=>(g a).val) →
 ActualPairRegular x d n hn f g →
 ActualZeroHomotopyAt x d n hn f g z := by
 letI := capFilledChartedSpace x d n hn
 letI := capFilledIsManifold x d n hn
 intro hf hg hreg
 obtain ⟨e,he,hα,hβ,Q,hqf,hqg,hbij⟩:=hreg z heq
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
 let Hpos:E4→E4:=fun y=>extChartAt IC Q (f (α y)).val-extChartAt IC Q (g (β y)).val
 let H:E4→E4:=fun y=>extChartAt IC Q (g (β y)).val-extChartAt IC Q (f (α y)).val
 let A:E4→L[ℝ]E4:=fderiv ℝ Hpos (e z)
 have hd:HasFDerivAt Hpos A (e z):=((h₁.sub h₂).differentiableAt (by simp)).hasFDerivAt
 have hneg:Bijective (-A) := by
   constructor
   · intro u v huv
     apply hbij.1
     exact neg_injective huv
   · intro y
     obtain ⟨u,hu⟩:=hbij.2 (-y)
     exact ⟨u,by change -(A u)=y; change A u=-y at hu; rw [hu,neg_neg]⟩
 let L:E4≃L[ℝ]E4:=ContinuousLinearEquiv.ofBijective (-A)
   (LinearMap.ker_eq_bot.mpr hneg.1) (LinearMap.range_eq_top.mpr hneg.2)
 have hdH:HasFDerivAt H (L:E4→L[ℝ]E4) (e z) := by
   convert hd.neg using 1
   · funext y
     simp [H,Hpos]
   · rfl
 have hzero:H (e z)=0 := by
   dsimp [H,α,β]
   rw [hread,heq,sub_self]
 have hWF: {u:E4 | (f (α u)).val∈(chartAt (EuclideanHalfSpace 4) Q).source}∈𝓝 (e z) :=
   hfa.continuousAt.preimage_mem_nhds ((chartAt (EuclideanHalfSpace 4) Q).open_source.mem_nhds hqf')
 have hWG: {u:E4 | (g (β u)).val∈(chartAt (EuclideanHalfSpace 4) Q).source}∈𝓝 (e z) :=
   hgb.continuousAt.preimage_mem_nhds ((chartAt (EuclideanHalfSpace 4) Q).open_source.mem_nhds hqg')
 have hwindow:{u:E4 | u∈e.target ∧ (f (α u)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
   (g (β u)).val∈(chartAt (EuclideanHalfSpace 4) Q).source}∈𝓝 (e z) :=
   inter_mem (e.open_target.mem_nhds (e.map_source he)) (inter_mem hWF hWG)
 obtain ⟨s,hs,hbs⟩:=Metric.mem_nhds_iff.mp hwindow
 obtain ⟨r,hr,hrU,ht⟩:=regular_zero_same_window_homotopy H (e z) (ball (e z) s) isOpen_ball (mem_ball_self hs) L hzero hdH
 refine ⟨e,he,Q,hqf,hqg,L,hdH,r,hr,fun u hu=>(hbs (hrU hu)).1,?_,ht⟩
 intro u hu
 simpa only [extChartAt_source] using (hbs (hrU hu)).2
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R996
