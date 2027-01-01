import DG10R985PositivePlateau
import DG10R985FiniteZeros
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R985
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open KnotHolonomy.Dots.SharedGeometry
open DG10R982 DG10R979
open DG08961 MP01Port MP01Physical
open CategoryTheory
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open CurrentSphereCycle
/-- One genuine cap-valued perturbation regularizes a finite collection of
actual chart differences on a common unit plateau. Source parameterizations
and their chart/plateau domains are explicit; no global finite-cover claim. -/
theorem actual_positive_plateau_compact_fibers
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (p:ℕ)
 (f:C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))) (P:CapFilledCarrier x d (p+1))
 (U K:Set Sphere2) (hU:IsOpen U) (hK:IsClosed K) (hKU:K⊆U)
 (b:C(Sphere2,ℝ)) (hb:∀a,0≤b a ∧ b a≤1) (hzero:∀a,a∉K→b a=0)
 (hbs:ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ b) (r:ℝ) (hr:0<r)
 (m:ℕ) (g:Fin m→C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)))
 (α β:Fin m→E4→Sphere2) (W:Fin m→Set E4) (hW:∀k,IsOpen (W k))
 (hα:∀k,ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (α k) (W k))
 (hβ:∀k,ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (β k) (W k)) :
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 let IC := modelWithCornersEuclideanHalfSpace 4
 let e := extChartAt IC P
 ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val) →
 (∀k,ContMDiff (𝓡 2) IC ∞ (fun a=>(g k a).val)) →
 (∀a∈U,(f a).val∈e.source ∧ e (f a).val∈ball (e P) (r/2)) →
 closedBall (e P) r⊆e.target →
 (∀z∈closedBall (e P) r,e.symm z∉actualBoundary x d (p+1) (Nat.zero_lt_succ p)) →
 (∀k z,z∈W k→α k z∈U ∧ b (α k z)=1) →
 (∀k z,z∈W k→(g k (β k z)).val∈e.source) →
 ∀ε:ℝ,0<ε→∃v:E4,‖v‖<ε ∧ ‖v‖<r/2 ∧
 ∃F:C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)),
 ContMDiff (𝓡 2) IC ∞ (fun a=>(F a).val) ∧
 smoothPhysicalClass x d p F=smoothPhysicalClass x d p f ∧
 (∃Q:f.Homotopy F,IsCompact (range Q) ∧ (∀t:I,∀a,a∉K→Q (t,a)=f a) ∧
   let c := ((chainComplexQ Sphere2).iCycles 2).hom positiveRationalSphereCycle
   ((chainComplexQ (ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))).d 3 2).hom (positiveSpherePrism Q) =
     ((chainMap F).f 2).hom c - ((chainMap f).f 2).hom c) ∧
 (∀k z,z∈W k→e (F (α k z)).val=e (f (α k z)).val+v) ∧
 (∀k z,z∈W k→e (F (α k z)).val-e (g k (β k z)).val=0→
 Function.Bijective (fderiv ℝ (fun z=>e (F (α k z)).val-e (g k (β k z)).val) z)) ∧
 ∀k (Z:Set E4),IsCompact Z→Z⊆W k→
 (∀z∈Z,e (F (α k z)).val=e (g k (β k z)).val)→Z.Finite := by
 classical
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 letI := capFilledIsManifold x d (p+1) (Nat.zero_lt_succ p)
 let IC:=modelWithCornersEuclideanHalfSpace 4
 let e:=extChartAt IC P
 dsimp only
 intro hfs hgs hf htar hint hplate hgc ε hε
 obtain ⟨v,hv,hvr,F,hFs,hclass,hQ,hcoord,hreg⟩ :=
   actual_positive_finite_plateau_regular x d p
     f P U K hU hK hKU b hb hzero hbs r hr m g α β W hW hα hβ
     hfs hgs hf htar hint hplate hgc ε hε
 refine ⟨v,hv,hvr,F,hFs,hclass,hQ,hcoord,hreg,?_⟩
 intro k Z hZ hZW hz
 let H:E4→E4:=fun z=>e (F (α k z)).val-e (g k (β k z)).val
 have hH:ContDiffOn ℝ 1 H (W k) := by
   have h₁:ContDiffOn ℝ ∞ (fun z=>e (f (α k z)).val) (W k) :=
     ((contMDiffOn_extChartAt («I» := IC) (x := P)).comp (hfs.comp_contMDiffOn (hα k))
       (fun z hz=>by simpa only [extChartAt_source, mem_preimage, Function.comp_apply] using
         (hf (α k z) (hplate k z hz).1).1)).contDiffOn
   have h₂:ContDiffOn ℝ ∞ (fun z=>e (g k (β k z)).val) (W k) :=
     ((contMDiffOn_extChartAt («I» := IC) (x := P)).comp ((hgs k).comp_contMDiffOn (hβ k))
       (fun z hz=>by simpa only [extChartAt_source,mem_preimage,Function.comp_apply] using hgc k z hz)).contDiffOn
   apply ((h₁.add contDiffOn_const).sub h₂).of_le (by simp) |>.congr
   intro z hz
   exact congrArg (fun a=>a-e (g k (β k z)).val) (hcoord k z hz)
 exact compact_regular_fiber_finite H (W k) Z (hW k) hZ hZW 0
   (fun z hz'=>sub_eq_zero.mpr (hz z hz')) hH
   (fun z hz'=>hreg k z (hZW hz') (sub_eq_zero.mpr (hz z hz')))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R985
