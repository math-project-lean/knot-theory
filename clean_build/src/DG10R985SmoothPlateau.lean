import DG10R982BasedFamily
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
/-- One genuine cap-valued perturbation regularizes a finite collection of
actual chart differences on a common unit plateau. Source parameterizations
and their chart/plateau domains are explicit; no global finite-cover claim. -/
theorem actual_smooth_finite_plateau_regular
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn)) (P:CapFilledCarrier x d n)
 (U K:Set Sphere2) (hU:IsOpen U) (hK:IsClosed K) (hKU:K⊆U)
 (b:C(Sphere2,ℝ)) (hb:∀a,0≤b a ∧ b a≤1) (hzero:∀a,a∉K→b a=0)
 (hbs:ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ b) (r:ℝ) (hr:0<r)
 (m:ℕ) (g:Fin m→C(Sphere2,ActualCapInterior x d n hn))
 (α β:Fin m→E4→Sphere2) (W:Fin m→Set E4) (hW:∀k,IsOpen (W k))
 (hα:∀k,ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (α k) (W k))
 (hβ:∀k,ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (β k) (W k)) :
 letI := capFilledChartedSpace x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 let e := extChartAt IC P
 ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val) →
 (∀k,ContMDiff (𝓡 2) IC ∞ (fun a=>(g k a).val)) →
 (∀a∈U,(f a).val∈e.source ∧ e (f a).val∈ball (e P) (r/2)) →
 closedBall (e P) r⊆e.target →
 (∀z∈closedBall (e P) r,e.symm z∉actualBoundary x d n hn) →
 (∀k z,z∈W k→α k z∈U ∧ b (α k z)=1) →
 (∀k z,z∈W k→(g k (β k z)).val∈e.source) →
 ∀ε:ℝ,0<ε→∃v:E4,‖v‖<ε ∧ ‖v‖<r/2 ∧
 ∃F:C(Sphere2,ActualCapInterior x d n hn),
 ContMDiff (𝓡 2) IC ∞ (fun a=>(F a).val) ∧
 (∃Q:f.Homotopy F,IsCompact (range Q) ∧ ∀t:I,∀a,a∉K→Q (t,a)=f a) ∧
 (∀k z,z∈W k→e (F (α k z)).val=e (f (α k z)).val+v) ∧
 ∀k z,z∈W k→e (F (α k z)).val-e (g k (β k z)).val=0→
 Function.Bijective (fderiv ℝ (fun z=>e (F (α k z)).val-e (g k (β k z)).val) z) := by
 classical
 letI := capFilledChartedSpace x d n hn
 letI := capFilledIsManifold x d n hn
 let IC:=modelWithCornersEuclideanHalfSpace 4
 let e:=extChartAt IC P
 dsimp only
 intro hfs hgs hf htar hint hplate hgc ε hε
 let H:Fin m→E4→E4:=fun k z=>e (f (α k z)).val-e (g k (β k z)).val
 have hH:∀k,ContDiffOn ℝ 1 (H k) (W k) := by
   intro k
   have h₁:=(contMDiffOn_extChartAt («I» := IC) (x := P)).comp (hfs.comp_contMDiffOn (hα k))
     (fun z hz=>by simpa only [extChartAt_source, mem_preimage, Function.comp_apply] using (hf (α k z) (hplate k z hz).1).1)
   have h₂:=(contMDiffOn_extChartAt («I» := IC) (x := P)).comp ((hgs k).comp_contMDiffOn (hβ k)) (fun z hz=>by simpa only [extChartAt_source, mem_preimage, Function.comp_apply] using hgc k z hz)
   exact (h₁.contDiffOn.sub h₂.contDiffOn).of_le (by simp)
 obtain ⟨y,hy,hreg⟩:=DG09.actual.regular4 m H W hW hH 0 (min ε (r/2)) (lt_min hε (half_pos hr))
 have hyv:‖-y‖<r/2 := by simpa only [norm_neg] using (mem_ball_zero_iff.mp hy).trans_le (min_le_right _ _)
 obtain ⟨F,_,_,HQ,hcoord,_⟩:=actual_based_joint_parameter_family x d n hn f P U K hU hK hKU b hb hzero hbs r hfs hf htar hint
 obtain ⟨Q,hQ,hread,hfix⟩:=HQ (-y) hyv
 have hFs := actual_translation_endpoint_smooth x d n hn f (F (-y)) P U K hU hK hKU
   b hb hbs r (-y) hyv hfs hf htar
   (fun a ha=>by simpa using hread 1 a ha) (fun a ha=>by simpa using hfix 1 a ha)
 have hc:∀k z,z∈W k→e (F (-y) (α k z)).val=e (f (α k z)).val-y := by
   intro k z hz
   simpa only [(hplate k z hz).2,one_smul,sub_eq_add_neg] using hcoord (-y) hyv (α k z) (hplate k z hz).1
 refine ⟨-y,?_,hyv,F (-y),hFs,⟨Q,hQ,hfix⟩,?_,?_⟩
 · simpa only [norm_neg] using (mem_ball_zero_iff.mp hy).trans_le (min_le_left _ _)
 · intro k z hz; simpa only [sub_eq_add_neg] using hc k z hz
 · intro k z hz he
   have hyz:H k z=y := by
     rw [hc k z hz] at he
     dsimp [H]
     apply sub_eq_zero.mp
     convert he using 1; abel
   have hd:(fderiv ℝ (fun z=>e (F (-y) (α k z)).val-e (g k (β k z)).val) z)=fderiv ℝ (H k) z := by
     have hdiff:HasFDerivAt (H k) (fderiv ℝ (H k) z) z :=
       ((hH k).contDiffAt ((hW k).mem_nhds hz)).differentiableAt (by norm_num) |>.hasFDerivAt
     have heq: (fun z=>e (F (-y) (α k z)).val-e (g k (β k z)).val) =ᶠ[𝓝 z] (fun z=>H k z-y) := by
       filter_upwards [(hW k).mem_nhds hz] with z hz
       rw [hc k z hz]
       dsimp [H]
       abel
     exact ((hdiff.sub_const y).congr_of_eventuallyEq heq).fderiv
   rw [hd]
   exact hreg k z hz hyz
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R985
