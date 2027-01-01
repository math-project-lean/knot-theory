import DG10R984Plateau
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R984
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open KnotHolonomy.Dots.SharedGeometry
open DG10R982
open DG08961 MP01Port MP01Physical
def FinitePlateauControl
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn)) (m:ℕ)
 (g:Fin m→C(Sphere2,ActualCapInterior x d n hn)) : Prop :=
 ∀ (P:CapFilledCarrier x d n)
 (U K:Set Sphere2) (_hU:IsOpen U) (_hK:IsClosed K) (_hKU:K⊆U)
 (b:C(Sphere2,ℝ)) (_hb:∀a,0≤b a ∧ b a≤1) (_hzero:∀a,a∉K→b a=0)
 (_hbs:ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ b) (r:ℝ) (_hr:0<r)
 (α β:Fin m→E4→Sphere2) (W:Fin m→Set E4) (_hW:∀k,IsOpen (W k))
 (_hα:∀k,ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (α k) (W k))
 (_hβ:∀k,ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (β k) (W k)),
 letI := capFilledChartedSpace x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 let e := extChartAt IC P
 (∀a∈U,(f a).val∈e.source ∧ e (f a).val∈ball (e P) (r/2)) →
 closedBall (e P) r⊆e.target →
 (∀z∈closedBall (e P) r,e.symm z∉actualBoundary x d n hn) →
 (∀k z,z∈W k→α k z∈U ∧ b (α k z)=1) →
 (∀k z,z∈W k→(g k (β k z)).val∈e.source) →
 ∀ε:ℝ,0<ε→∃v:E4,‖v‖<ε ∧ ‖v‖<r/2 ∧
 ∃F:C(Sphere2,ActualCapInterior x d n hn),
 (∃Q:f.Homotopy F,IsCompact (range Q) ∧ ∀t:I,∀a,a∉K→Q (t,a)=f a) ∧
 (∀k z,z∈W k→e (F (α k z)).val=e (f (α k z)).val+v) ∧
 ∀k z,z∈W k→e (F (α k z)).val-e (g k (β k z)).val=0→
 Function.Bijective (fderiv ℝ (fun z=>e (F (α k z)).val-e (g k (β k z)).val) z)

theorem actual_original_family_plateau_controls
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (p:ℕ)
 (w:ℝ) (hw:0<w) (h:w<capCollarWidth x d) :
 ∃g:Fin (p+1)→Fin 2→C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)),
 (∀j i,smoothPhysicalClass x d p (g j i)=actualAdjacentMembrane x d p j i) ∧
 ∀j i (m:ℕ) (J:Fin m→Fin (p+1)) (Jside:Fin m→Fin 2),
 FinitePlateauControl x d (p+1) (Nat.zero_lt_succ p) (g j i) m (fun k=>g (J k) (Jside k)) := by
 classical
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 have all := fun j i=>DG08.actual.originalSmooth x d p w hw h j i
 choose g Q hg hcomp hfix hclass using all
 refine ⟨g,hclass,?_⟩
 intro j i m J Jside P U K hU hK hKU b hb hzero hbs r hr α β W hW hα hβ
 exact actual_finite_plateau_regular x d (p+1) (Nat.zero_lt_succ p)
   (g j i) P U K hU hK hKU b hb hzero hbs r hr m (fun k=>g (J k) (Jside k))
   α β W hW hα hβ (hg j i) (fun k=>hg (J k) (Jside k))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R984
