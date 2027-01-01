import DG10R979FiniteCover
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R979
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01

theorem actualSphere_translation_cylinder
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn)) (P:CapFilledCarrier x d n)
 (U K:Set Sphere2) (hU:IsOpen U) (hK:IsClosed K) (hKU:K⊆U)
 (b:C(Sphere2,ℝ)) (hb:∀a,0≤b a ∧ b a≤1) (hzero:∀a,a∉K→b a=0)
 (r:ℝ) (v:KnotHolonomy.Dots.SharedGeometry.E4) (hv:‖v‖<r/2) :
 letI := capFilledChartedSpace x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 let e := extChartAt IC P
 (∀a∈U,(f a).val∈e.source ∧ e (f a).val∈ball (e P) (r/2)) →
 closedBall (e P) r ⊆ e.target →
 (∀z∈closedBall (e P) r,e.symm z∉actualBoundary x d n hn) →
 ∃F:C(Sphere2,ActualCapInterior x d n hn),∃Q:f.Homotopy F,
   IsCompact (range Q) ∧
   (∀t:I,∀a∈U,(Q (t,a)).val=e.symm (e (f a).val+(t.val*b a)•v)) ∧
   (∀t:I,∀a,a∉K→Q (t,a)=f a) := by
 letI := capFilledChartedSpace x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 let e := extChartAt IC P
 dsimp only
 intro hf htar hint
 let q:C(U,KnotHolonomy.Dots.SharedGeometry.E4) := ⟨fun a=>e (f a).val,
   (continuousOn_extChartAt («I» := IC) (x := P)).comp_continuous
     (continuous_subtype_val.comp (f.continuous.comp continuous_subtype_val)) (fun a=>(hf a a.property).1)⟩
 let scalar:C(I×U,ℝ) := ⟨fun z=>z.1.val*b z.2.val,
   (continuous_subtype_val.comp continuous_fst).mul (b.continuous.comp (continuous_subtype_val.comp continuous_snd))⟩
 let H:C(I×U,KnotHolonomy.Dots.SharedGeometry.E4) :=
   ⟨fun z=>q z.2+scalar z•v,(q.continuous.comp continuous_snd).add (scalar.continuous.smul continuous_const)⟩
 have hbnd (z:I×U) : 0≤scalar z ∧ scalar z≤1 := by
   exact ⟨mul_nonneg z.1.property.1 (hb z.2).1,
     (mul_le_mul_of_nonneg_right z.1.property.2 (hb z.2).1).trans (by simpa using (hb z.2).2)⟩
 have hball (z:I×U) : H z∈closedBall (e P) r := by
   have hs:‖scalar z•v‖≤‖v‖ := by
     rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hbnd z).1]
     exact mul_le_of_le_one_left (norm_nonneg _) (hbnd z).2
   have hq:dist (q z.2) (e P)<r/2 := (hf z.2 z.2.property).2
   have he:dist (H z) (q z.2)≤‖v‖ := by
     change dist (q z.2+scalar z•v) (q z.2)≤‖v‖
     simpa only [dist_eq_norm,add_sub_cancel_left] using hs
   exact mem_closedBall.mpr ((dist_triangle (H z) (q z.2) (e P)).trans
     (by linarith))
 let L:C(I×U,ActualCapInterior x d n hn) :=
   ⟨fun z=>⟨e.symm (H z),hint _ (hball z)⟩,
     (((continuousOn_extChartAt_symm («I» := IC) P).comp_continuous H.continuous (fun z=>htar (hball z))).subtype_mk _)⟩
 have hL:∀z:I×U,z.2.val∉K→L z=f z.2.val := by
   intro z hz
   apply Subtype.ext
   change e.symm (e (f z.2.val).val+(z.1.val*b z.2.val)•v)=(f z.2.val).val
   rw [hzero _ hz,mul_zero,zero_smul,add_zero,e.left_inv (hf _ z.2.property).1]
 have hc:=patchEdit_continuous hU hK hKU f L hL
 let F:C(Sphere2,ActualCapInterior x d n hn) :=
   ⟨fun a=>patchEdit f L (1,a),hc.comp (continuous_const.prodMk continuous_id)⟩
 let Q:f.Homotopy F :=
   { toFun:=patchEdit f L
     continuous_toFun:=hc
     map_zero_left:=by
       intro a
       by_cases ha:a∈U
       · rw [patchEdit_mem f L 0 ha]
         apply Subtype.ext
         change e.symm (e (f a).val+((0:ℝ)*b a)•v)=(f a).val
         simp only [zero_mul,zero_smul,add_zero]
         exact e.left_inv (hf a ha).1
       · exact patchEdit_outside f L hL 0 (fun hk=>ha (hKU hk))
     map_one_left:=fun _=>rfl }
 refine ⟨F,Q,isCompact_range Q.continuous,?_,?_⟩
 · intro t a ha
   change (patchEdit f L (t,a)).val=_
   rw [patchEdit_mem f L t ha]
   rfl
 · intro t a ha
   exact patchEdit_outside f L hL t ha
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R979
