import DG10R992ActualSpecialization
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R992
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R991
open KnotHolonomy.Dots.SharedGeometry

variable (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
variable [Fact (0<n)]
local instance dataChart : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
 capFilledChartedSpace x d n (Fact.out : 0<n)

theorem actual_schedule_data
 (f g:C(Sphere2,ActualCapInterior x d n hn))
 (hf:ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val))
 (hg:ContMDiff (𝓡 2) IC ∞ (fun a=>(g a).val)) :
 ∃N:ℕ,∃D:Schedule x d n hn f g N,
 ∀z:Sphere2×Sphere2,z∉D.Sep→∃i:Fin N,z∈(D.e i).source ∧ D.e i z∈D.C i := by
 classical
 obtain ⟨r,h,T,δ,b,hδ,hpos,hcover,hunit,hone,hsmooth,hrange,hzero,hKU,hrob,honto,label,A,ρ,hρ,hcov,hcores,hsupport,hwin⟩:=
   actual_labelled_window_schedule x d n hn f g
 have all:=fun t:A=>hwin t.val t.property
 choose e hsrc hc hCW hα hβ hread hpoints using all
 let N:=Fintype.card A
 let idx:Fin N≃A:=(Fintype.equivFin A).symm
 let lab:Fin N→T:=fun i=>label (idx i).val
 let O:Set (Sphere2×Sphere2):=⋃t∈A,ball t.val (ρ t)
 have hO:IsOpen O:=isOpen_iUnion (fun _=>isOpen_iUnion (fun _=>isOpen_ball))
 let D:Schedule x d n hn f g N:={
   P:=fun i=>(f (lab i)).val
   U:=fun i=>ball (lab i).val (7*h (lab i).val/2)
   K:=fun i=>closedBall (lab i).val (3*h (lab i).val)
   A:=fun i=>closedBall (lab i).val (7*h (lab i).val/2)
   b:=fun i=>b (lab i)
   r:=fun i=>r (lab i)
   hr:=fun i=>(hpos (lab i)).1
   hU:=fun _=>isOpen_ball
   hK:=fun _=>isClosed_closedBall
   hKU:=fun i=>(hsupport (lab i)).2.1
   hA:=fun i=>(hsupport (lab i)).1
   hUA:=fun _=>ball_subset_closedBall
   hb:=fun i a=>hrange (lab i) a
   hzero:=fun i=>hzero (lab i)
   hbs:=fun i=>hsmooth (lab i)
   htar:=fun i=>(hrob (lab i)).1
   hint:=fun i=>(hrob (lab i)).2.1
   e:=fun i=>e (idx i)
   C:=fun i=>e (idx i) '' closedBall (idx i).val.val (2*ρ (idx i).val)
   hC:=fun i=>hc (idx i)
   hCW:=fun i=>hCW (idx i)
   hα:=fun i=>hα (idx i)
   hβ:=fun i=>hβ (idx i)
   hplate:=by
     intro i z hz
     have hp:=hpoints (idx i) z hz
     refine ⟨?_,hp.2.1⟩
     exact mem_ball.mpr ((mem_ball.mp hp.1).trans (by dsimp [lab]; linarith [(hpos (lab i)).2]))
   hgc:=by
     intro i z hz
     simpa only [extChartAt_source] using (hpoints (idx i) z hz).2.2.2
   Sep:=Oᶜ
   hSep:=hO.isClosed_compl.isCompact
   hf0:=hf
   hg:=hg
   initialMargin:=fun i=>(hsupport (lab i)).2.2
   initialSep:=by intro z hz he; exact hz (hcov he)
 }
 refine ⟨N,D,?_⟩
 intro z hz
 have hzO:z∈O:=by simpa only [D,mem_compl_iff,not_not] using hz
 obtain ⟨t,ht,hzt⟩:=mem_iUnion₂.mp hzO
 let i:Fin N:=idx.symm ⟨t,ht⟩
 have hid:idx i=⟨t,ht⟩:=idx.apply_symm_apply _
 have hzC:z∈closedBall t.val (2*ρ t):=mem_closedBall.mpr
   ((mem_ball.mp hzt).le.trans (by linarith [hρ t]))
 refine ⟨i,?_,?_⟩
 · change z∈(e (idx i)).source
   rw [hid]
   exact hsrc ⟨t,ht⟩ hzC
 · change e (idx i) z∈e (idx i) '' closedBall (idx i).val.val (2*ρ (idx i).val)
   rw [hid]
   exact mem_image_of_mem _ hzC
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R992
