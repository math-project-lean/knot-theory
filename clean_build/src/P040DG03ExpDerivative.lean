-- Retained source derivative argument, exposed as a new P040 helper.
import P040DG03NativePair
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
open GC02 GC03 GC04 GC05 GC06 GC07
variable {m : ℕ} {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] [FiniteDimensional ℝ E] [CompactSpace Y] [T2Space Y]
    {G : FibreTensor (M:=Y) I} {F M collar : Set Y} {height : Y → ℝ}
    {Z : GC07Data I m G F M collar height} (P : DG02Data Z)
theorem actual_exp_normal_derivative
    (sm : ChartSmoothTensorOn I G univ) (sym : ∀ q u v, G q u v = G q v u) (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    (p : F) : ∃ e : OrdinaryChart (M:=Y) I m, p.val ∈ e.chart.source ∧
      HasFDerivAt (fun z : Phase m => (e.chart.prod e.chart) (P.exp ((intrinsicTangentChart e).symm z)))
        (diagonalLinear m).toContinuousLinearMap (e.chart p.val,0) := by
  obtain ⟨e,D,B,src,law⟩ := everyBall_log_domain Z sm sym pos p
  let x := e.chart p.val
  have psrc := src (Z.contains_center p)
  have px : x ∈ e.chart.target := e.chart.map_source psrc
  have hz : (x,0) ∈ B.chart.source := by
    rw [B.source_eq]
    exact Metric.self_subset_thickening B.positive _ ⟨x,mem_singleton _,rfl⟩
  have eq0 := exp_zero_on_source B Subset.rfl x hz
  have H : HasFDerivAt (B.chart : Phase m → Phase m) (diagonalLinear m).toContinuousLinearMap (x,0) := by
    rw [B.forward]
    exact (hasFDerivAt_fst (𝕜:=ℝ)).prodMk (joint_zero_derivative D Subset.rfl x (mem_singleton _)
      (native_matrix_smooth I G sm e.chart e.inverse x px)
      (native_matrix_positive I G sym pos e.chart e.inverse e.smooth x px).det_pos.ne' _ (half_pos D.time_pos) (half_lt_self D.time_pos))
  refine ⟨e,psrc,H.congr_of_eventuallyEq ?_⟩
  let C := e.chart.prod e.chart
  let f := fun z : Phase m => C.symm (B.chart z)
  have xc : (x,x) ∈ C.target := ⟨px,px⟩
  have ec : C.symm (x,x) = (p.val,p.val) := Prod.ext (e.chart.left_inv psrc) (e.chart.left_inv psrc)
  have cF : ContinuousAt f (x,0) := (C.symm.continuousAt (eq0 ▸ xc)).comp (B.chart.continuousAt hz)
  have f0 : f (x,0) = (p.val,p.val) := (congrArg C.symm eq0).trans ec
  let U := (Subtype.val : diagonalWindow Z → Y × Y) '' P.W
  have ou : IsOpen U := (diagonalWindow_open Z).isOpenEmbedding_subtypeVal.isOpenMap _ P.openW
  have dU : (p.val,p.val) ∈ U := ⟨diagSection Z p,P.diagonal ⟨p,rfl⟩,rfl⟩
  have hN : U ∩ (Z.ball p ×ˢ Z.ball p) ∈ 𝓝 (f (x,0)) := by
    rw [f0]; exact (ou.inter ((Z.open_ball p).prod (Z.open_ball p))).mem_nhds ⟨dU,Z.contains_center p,Z.contains_center p⟩
  have ct : C.target ∈ 𝓝 (B.chart (x,0)) := by rw [eq0]; exact C.open_target.mem_nhds xc
  filter_upwards [B.chart.open_source.mem_nhds hz,cF.preimage_mem_nhds hN,(B.chart.continuousAt hz).preimage_mem_nhds ct] with z zs zf zt
  obtain ⟨a,aw,ea⟩ := zf.1
  let q : P.W := ⟨a,aw⟩
  have qa : q.val.val = f z := ea
  have qb : q.val.val ∈ Z.ball p ×ˢ Z.ball p := qa ▸ zf.2
  have coord : (e.chart q.val.val.1,e.chart q.val.val.2) = B.chart z := (congrArg C qa).trans (C.right_inv zt)
  have inv : B.chart.symm (e.chart q.val.val.1,e.chart q.val.val.2) = z := coord ▸ B.chart.left_inv zs
  have v := (law q.val qb.1 qb.2).2
  rw [inv] at v
  have base : e.chart q.val.val.1 = z.1 := (congrArg Prod.fst coord).trans (by rw [B.forward]; rfl)
  rw [base] at v
  have eq : (P.pair q).val = (intrinsicTangentChart e).symm z := by
    rw [P.native_log]
    apply Bundle.TotalSpace.ext (x := chosenWindowPhase Z q.val) (y := (intrinsicTangentChart e).symm z)
    · exact ((e.chart.left_inv (src qb.1)).symm.trans (congrArg e.chart.symm base))
    · exact heq_of_eq v
  rw [←eq,P.exp_eq,P.pair.symm_apply_apply]; exact coord
#print axioms actual_exp_normal_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
