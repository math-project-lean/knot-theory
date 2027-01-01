import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02SmoothExponentialLocalGerms
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
open GC02 GC03 GC04 GC05 GC06 GC07
variable {m : ℕ} {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] [FiniteDimensional ℝ E] [CompactSpace Y] [T2Space Y]
    {G : FibreTensor (M:=Y) I} {F M collar : Set Y} {height : Y → ℝ}
variable (Z : GC07Data I m G F M collar height)
    (sm : ChartSmoothTensorOn I G univ) (sym : ∀ q u v, G q u v = G q v u) (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
include sm sym pos in
theorem smooth_global_pair_extensions {W : Set (diagonalWindow Z)} {V : Set (TangentBundle I Y)}
    (ow : IsOpen W) (ov : IsOpen V) (H : W ≃ₜ V) (hH : ∀ q : W, (H q).val = chosenWindowPhase Z q.val) :
    ∃ (log : Y × Y → TangentBundle I Y) (exp : TangentBundle I Y → Y × Y),
      ContMDiffOn (I.prod I) I.tangent ∞ log (Subtype.val '' W) ∧ ContMDiffOn I.tangent (I.prod I) ∞ exp V ∧
      (∀ q : W, log q.val.val = (H q).val) ∧ ∀ v : V, exp v.val = (H.symm v).val.val := by
  classical
  let log := fun q : Y × Y => if h : q ∈ diagonalWindow Z then chosenWindowPhase Z ⟨q,h⟩ else ⟨q.1,0⟩
  let exp := fun v : TangentBundle I Y => if h : v ∈ V then ((H.symm ⟨v,h⟩).val.val) else (v.proj,v.proj)
  have lv (q : W) : log q.val.val = (H q).val := by simpa [log,q.val.property] using (hH q).symm
  have ev (v : V) : exp v.val = (H.symm v).val.val := by simp [exp,v.property]
  have imgOpen : IsOpen ((Subtype.val : diagonalWindow Z → Y × Y) '' W) :=
    (diagonalWindow_open Z).isOpenEmbedding_subtypeVal.isOpenMap _ ow
  have cexp : ContinuousOn exp V := by
    rw [continuousOn_iff_continuous_restrict]
    exact ((continuous_subtype_val.comp continuous_subtype_val).comp H.symm.continuous).congr (fun v => (ev v).symm)
  refine ⟨log,exp,?_,?_,lv,ev⟩
  · rintro p ⟨q,qW,rfl⟩
    obtain ⟨i,hh⟩ := mem_iUnion.mp q.property
    obtain ⟨_,hm⟩ := mem_iUnion.mp hh
    obtain ⟨L,lf,_,law⟩ := chosen_phase_local_smooth_chart Z sm sym pos i
    have hp := law q hm.1 hm.2
    apply ContMDiffAt.contMDiffWithinAt
    apply (lf.contMDiffAt (L.open_source.mem_nhds hp.1)).congr_of_eventuallyEq
    filter_upwards [((Z.open_ball i).prod (Z.open_ball i)).mem_nhds hm,(diagonalWindow_open Z).mem_nhds q.property] with b hb hd
    exact (show log b = chosenWindowPhase Z ⟨b,hd⟩ by simp [log,hd]).trans (law ⟨b,hd⟩ hb.1 hb.2).2.symm
  · intro v hv
    let q := H.symm ⟨v,hv⟩
    obtain ⟨i,hh⟩ := mem_iUnion.mp q.val.property
    obtain ⟨_,hm⟩ := mem_iUnion.mp hh
    obtain ⟨L,_,li,law⟩ := chosen_phase_local_smooth_chart Z sm sym pos i
    have eq (b : V) (hb : exp b.val ∈ Z.ball i ×ˢ Z.ball i) : L (exp b.val) = b.val := by
      rw [ev b] at hb ⊢
      exact (law (H.symm b).val hb.1 hb.2).2.trans ((hH _).symm.trans (congrArg Subtype.val (H.apply_symm_apply b)))
    have p : exp v ∈ Z.ball i ×ˢ Z.ball i := by rw [ev ⟨v,hv⟩]; exact hm
    have hSource (b) (hb : b ∈ V) (hbi : exp b ∈ Z.ball i ×ˢ Z.ball i) : exp b ∈ L.source := by
      have E : exp b = (H.symm ⟨b,hb⟩).val.val := ev ⟨b,hb⟩
      rw [E] at hbi ⊢; exact (law (H.symm ⟨b,hb⟩).val hbi.1 hbi.2).1
    have ht := L.map_source (hSource v hv p)
    have E : L (exp v)=v := eq ⟨v,hv⟩ p
    rw [E] at ht
    apply ContMDiffAt.contMDiffWithinAt
    apply (li.contMDiffAt (L.open_target.mem_nhds ht)).congr_of_eventuallyEq
    filter_upwards [ov.mem_nhds hv,(cexp.continuousAt (ov.mem_nhds hv)).preimage_mem_nhds (((Z.open_ball i).prod (Z.open_ball i)).mem_nhds p)] with b hb hbi
    have hsrc := hSource b hb hbi
    exact (L.left_inv hsrc).symm.trans (congrArg L.symm (eq ⟨b,hb⟩ hbi))
#print axioms smooth_global_pair_extensions
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
