import DG10R983RegularZeros
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R988
open KnotHolonomy.Dots.SharedGeometry
open DG08

theorem regular_slice_germ
 (H:E4×E4→E4) (z:E4) (hH:ContDiffAt ℝ 1 H (0,z))
 (hreg:(fderiv ℝ (fun y=>H (0,y)) z).det≠0) :
 ∀ᶠt:E4×E4 in 𝓝 (0,z), (fderiv ℝ (fun y=>H (t.1,y)) t.2).det≠0 := by
 let D:E4×E4→E4→L[ℝ]E4:=fun t=>(fderiv ℝ H t).comp (ContinuousLinearMap.inr ℝ E4 E4)
 have heq (t:E4×E4) (ht:DifferentiableAt ℝ H t) :
   fderiv ℝ (fun y=>H (t.1,y)) t.2=D t := by
   have hi := (hasFDerivAt_const (𝕜 := ℝ) t.1 t.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) t.2)
   exact (ht.hasFDerivAt.comp t.2 hi).fderiv
 have hd:ContinuousAt D (0,z):=(hH.continuousAt_fderiv (by norm_num)).clm_comp continuousAt_const
 have hdet:ContinuousAt (fun t=>(D t).det) (0,z):=ContinuousLinearMap.continuous_det.continuousAt.comp hd
 have hne:(D (0,z)).det≠0 := by rw [←heq (0,z) (hH.differentiableAt (by norm_num))]; exact hreg
 have hev:∀ᶠt in 𝓝 (0,z),(D t).det≠0 := hdet.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne)
 filter_upwards [hH.eventually (by norm_num),hev] with t ht hdet'
 rw [heq t (ht.differentiableAt (by norm_num))]
 exact hdet'

theorem compact_germ_parameter_tube
 (C:Set E4) (hC:IsCompact C) (G:E4×E4→Prop)
 (hG:∀z∈C,∀ᶠt in 𝓝 ((0:E4),z),G t) :
 ∃η:ℝ,0<η ∧ ∀p,‖p‖<η→∀z∈C,G (p,z) := by
 classical
 have hlocal (z:C):∃r:ℝ,0<r ∧ ball ((0:E4),z.val) r⊆{t | G t} :=
   Metric.mem_nhds_iff.mp (hG z z.property)
 choose r hr hball using hlocal
 obtain ⟨T,hcover⟩:=hC.elim_finite_subcover (fun z:C=>ball z.val (r z/2)) (fun _=>isOpen_ball)
   (fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos (hr ⟨z,hz⟩))⟩)
 obtain ⟨η,hη,hηr⟩:=finitePatch_common_buffer T (fun z=>r z/2) (fun z=>half_pos (hr z))
 refine ⟨η,hη,?_⟩
 intro p hp z hz
 obtain ⟨q,hq,hzq⟩:=mem_iUnion₂.mp (hcover hz)
 apply hball q
 have hpq:‖p‖<r q := (hp.trans_le (hηr q hq)).trans (by linarith [hr q])
 have hzq':dist z q.val<r q := (mem_ball.mp hzq).trans (by linarith [hr q])
 simpa only [mem_ball,Prod.dist_eq,dist_zero_right,max_lt_iff] using And.intro hpq hzq'
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R988
