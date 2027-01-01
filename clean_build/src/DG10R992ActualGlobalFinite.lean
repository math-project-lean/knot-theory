import DG10R992ChartwiseFinite
import DG10R986ActualCompact
import DG10R992Determinant
import DG10R989SeededOneStep
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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

theorem actual_full_chartwise_collision_finite
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn)) :
 letI := capFilledChartedSpace x d n hn
 let IC:=modelWithCornersEuclideanHalfSpace 4
 ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val) →
 ContMDiff (𝓡 2) IC ∞ (fun a=>(g a).val) →
 (∀z:Sphere2×Sphere2,(f z.1).val=(g z.2).val→
  ∃e:OpenPartialHomeomorph (Sphere2×Sphere2) E4,z∈e.source ∧
  ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun y=>(e.symm y).1) e.target ∧
  ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun y=>(e.symm y).2) e.target ∧
  ∃Q:CapFilledCarrier x d n,
    (f z.1).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
    (g z.2).val∈(chartAt (EuclideanHalfSpace 4) Q).source ∧
    (fderiv ℝ (fun y=>extChartAt IC Q (f (e.symm y).1).val-
      extChartAt IC Q (g (e.symm y).2).val) (e z)).det≠0) →
 {z:Sphere2×Sphere2 | (f z.1).val=(g z.2).val}.Finite := by
 letI := capFilledChartedSpace x d n hn
 letI := capFilledIsManifold x d n hn
 let IC:=modelWithCornersEuclideanHalfSpace 4
 dsimp only
 intro hf hg hreg
 apply compact_chartwise_regular_fiber_finite _ (actual_full_collision_compact x d n hn f g)
 intro z hz
 obtain ⟨e,he,hα,hβ,Q,hqf,hqg,hdet⟩:=hreg z hz
 have hread:e.symm (e z)=z:=e.left_inv he
 let α:E4→Sphere2:=fun y=>(e.symm y).1
 let β:E4→Sphere2:=fun y=>(e.symm y).2
 have hqf':(f (α (e z))).val∈(chartAt (EuclideanHalfSpace 4) Q).source:=by simpa [α,hread] using hqf
 have hqg':(g (β (e z))).val∈(chartAt (EuclideanHalfSpace 4) Q).source:=by simpa [β,hread] using hqg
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
 refine ⟨e,he,_,(h₁.sub h₂).of_le (by simp),det_ne_zero_bijective _ hdet,?_⟩
 intro y hy hey
 dsimp [α,β]
 rw [e.left_inv hey,hread]
 rw [hy,hz]
 simp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R992
