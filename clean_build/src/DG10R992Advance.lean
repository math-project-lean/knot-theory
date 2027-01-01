import DG10R992ActualSpecialization
import DG10R992Determinant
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
local instance stepChart : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
 capFilledChartedSpace x d n (Fact.out : 0<n)

theorem advance_state {f0 g:C(Sphere2,ActualCapInterior x d n hn)} {N k:ℕ}
 (D:Schedule x d n hn f0 g N) (s:State x d n hn D k) (hk:k<N) :
 Nonempty (State x d n hn D (k+1)) := by
 classical
 let j:Fin N:=⟨k,hk⟩
 let α:Fin N→E4→Sphere2:=fun i z=>((D.e i).symm z).1
 let β:Fin N→E4→Sphere2:=fun i z=>((D.e i).symm z).2
 let Cold:Fin N→Set E4:=fun i=>if i.val<k then D.C i else ∅
 have hCold:∀i,IsCompact (Cold i) := by
   intro i; by_cases hi:i.val<k <;> simp [Cold,hi,D.hC i]
 have hColdW:∀i,Cold i⊆(D.e i).target := by
   intro i; by_cases hi:i.val<k
   · simpa [Cold,hi] using D.hCW i
   · simp [Cold,hi]
 have hregOld:∀i z,z∈Cold i→(s.f (α i z)).val=(g (β i z)).val→
   ∃Q:CapFilledCarrier x d n,
   (s.f (α i z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
   (g (β i z)).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
   (fderiv ℝ (fun y=>extChartAt IC Q (s.f (α i y)).val-extChartAt IC Q (g (β i y)).val) z).det≠0 := by
   intro i z hz he
   by_cases hi:i.val<k
   · simpa only [extChartAt_source] using s.regular i hi z (by simpa [Cold,hi] using hz) he
   · simp [Cold,hi] at hz
 obtain ⟨v,_,_,f,hfs,⟨Q,_,_⟩,_,hnew,hmargin,hsep,hold⟩:=
   DG10R989.actual_seeded_one_step x d n hn s.f (D.P j) (D.U j) (D.K j)
   (D.hU j) (D.hK j) (D.hKU j) (D.b j) (D.hb j) (D.hzero j) (D.hbs j) (D.r j) (D.hr j)
   1 (fun _=>g) (fun _=>α j) (fun _=>β j) (fun _=>(D.e j).target)
   (fun _=>(D.e j).open_target) (fun _=>D.hα j) (fun _=>D.hβ j)
   N (fun _=>g) α β (fun i=>(D.e i).target) Cold (fun i=>(D.e i).open_target) hCold hColdW D.hα
   N D.A D.hA (fun i=>chartMargin x d n hn (D.P i) (D.r i))
   (fun i=>chartMargin_open x d n hn (D.P i) (D.r i)) s.margin
   g D.Sep D.hSep s.sep D.hβ
   s.smooth (fun _=>D.hg) (fun a ha=>s.margin j a (D.hUA j ha)) (D.htar j) (D.hint j)
   (fun _=>D.hplate j) (fun _=>D.hgc j) (fun _=>D.hg) hregOld 1 (by norm_num)
 obtain ⟨Q0⟩:=s.homotopy
 refine ⟨⟨f,hfs,⟨Q0.trans Q⟩,hmargin,hsep,?_⟩⟩
 intro i hi
 by_cases holdi:i.val<k
 · intro z hz he
   simpa only [extChartAt_source] using hold i z (by simpa [Cold,holdi] using hz) he
 · have hij:i=j:=Fin.ext (by dsimp [j]; omega)
   subst i
   intro z hz he
   have hw:=D.hCW j hz
   have ha:α j z∈D.A j:=D.hUA j (D.hplate j z hw).1
   refine ⟨D.P j,?_,?_,?_⟩
   · simpa only [extChartAt_source] using (hmargin j (α j z) ha).1
   · simpa only [extChartAt_source] using D.hgc j z hw
   · apply bijective_det_ne_zero
     apply hnew 0 z hw
     exact sub_eq_zero.mpr (congrArg (extChartAt IC (D.P j)) he)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R992
