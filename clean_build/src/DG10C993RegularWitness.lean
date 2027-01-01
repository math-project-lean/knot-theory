import DG10R992PairFinite
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10C993
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R991
open KnotHolonomy.Dots.SharedGeometry

open DG10R992
def SpherePairRegular {X M:Type*} [TopologicalSpace M]
 (inc:M→X) (T:X→PartialEquiv X E4) (f g:C(Sphere2,M)) : Prop :=
 ∀z:Sphere2×Sphere2,inc (f z.1)=inc (g z.2)→
 ∃e:OpenPartialHomeomorph (Sphere2×Sphere2) E4,z∈e.source ∧
 ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun y=>(e.symm y).1) e.target ∧
 ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun y=>(e.symm y).2) e.target ∧
 ∃Q:X,inc (f z.1)∈(T Q).source ∧ inc (g z.2)∈(T Q).source ∧
 Function.Bijective (fderiv ℝ (fun y=>T Q (inc (f (e.symm y).1))-T Q (inc (g (e.symm y).2))) (e z))

abbrev ActualPairRegular
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn)) : Prop :=
 letI := capFilledChartedSpace x d n hn
 SpherePairRegular (fun a:ActualCapInterior x d n hn=>a.val) (extChartAt IC) f g

theorem terminal_state_actual_regular
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 {f0 g:C(Sphere2,ActualCapInterior x d n hn)} {N:ℕ}
 (D:Schedule x d n hn f0 g N) (s:State x d n hn D N)
 (hcover:∀z:Sphere2×Sphere2,z∉D.Sep→∃i:Fin N,z∈(D.e i).source ∧ D.e i z∈D.C i) :
 ActualPairRegular x d n hn s.f g := by
 intro z hz
 obtain ⟨i,he,hC⟩:=hcover z (fun h=>s.sep z h hz)
 have hread:(D.e i).symm (D.e i z)=z:=(D.e i).left_inv he
 obtain ⟨Q,hqf,hqg,hdet⟩:=s.regular i i.isLt (D.e i z) hC (by simpa only [hread] using hz)
 refine ⟨D.e i,he,D.hα i,D.hβ i,Q,?_,?_,det_ne_zero_bijective _ hdet⟩
 · simpa only [hread] using hqf
 · simpa only [hread] using hqg

theorem actual_pair_regular_finite
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn)) :
 letI := capFilledChartedSpace x d n hn
 ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val) →
 ContMDiff (𝓡 2) IC ∞ (fun a=>(g a).val) →
 ∃F:C(Sphere2,ActualCapInterior x d n hn),
 ContMDiff (𝓡 2) IC ∞ (fun a=>(F a).val) ∧ Nonempty (f.Homotopy F) ∧
 ActualPairRegular x d n hn F g ∧
 {z:Sphere2×Sphere2 | (F z.1).val=(g z.2).val}.Finite := by
 letI := capFilledChartedSpace x d n hn
 letI : Fact (0<n):=⟨hn⟩
 intro hf hg
 obtain ⟨N,D,⟨s⟩,hcover⟩:=actual_finite_edit_induction x d n hn f g hf hg
 exact ⟨s.f,s.smooth,s.homotopy,terminal_state_actual_regular x d n hn D s hcover,
   terminal_state_actual_finite x d n hn D s hcover⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10C993
