import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02CompactBaseProjectedShrink
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02LocalPhaseInjectivity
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
def diagSection (p : F) : diagonalWindow Z := ⟨(p.val,p.val),diagonalWindow_contains Z p.property⟩
include sm sym pos in
theorem actual_compact_phase_shrink (hF : IsCompact F) :
    ∃ U : Set (diagonalWindow Z), IsOpen U ∧ range (diagSection Z) ⊆ U ∧ InjOn (chosenWindowPhase Z) U := by
  letI : CompactSpace F := isCompact_iff_compactSpace.mp hF
  have cd : Continuous (diagSection Z) := (continuous_subtype_val.prodMk continuous_subtype_val).subtype_mk _
  apply compact_base_projected_shrink (isCompact_range cd) _ (fun z : TangentBundle I Y => z.proj)
  · rintro a ⟨u,rfl⟩ b ⟨v,rfl⟩ eq
    exact congrArg (diagSection Z) (Subtype.ext eq)
  · exact fun q _ => continuous_fst.continuousAt.comp continuous_subtype_val.continuousAt
  · rintro _ ⟨p,rfl⟩
    obtain ⟨i,hh⟩ := mem_iUnion.mp (Z.cover_F p.property)
    obtain ⟨_,hm⟩ := mem_iUnion.mp hh
    let U := Subtype.val ⁻¹' (Z.ball i ×ˢ Z.ball i) ∩ (univ : Set (diagonalWindow Z))
    have op : IsOpen U := (((Z.open_ball i).prod (Z.open_ball i)).preimage continuous_subtype_val).inter isOpen_univ
    exact ⟨U,op.mem_nhds ⟨⟨hm,hm⟩,trivial⟩,(chosenPhase_inj_on_ball Z sm sym pos i).mono (fun _ hu => hu.1)⟩
include sm sym pos in
theorem actual_center_log_zero (p : F) :
    chosenWindowLog Z (diagSection Z p) = 0 := by
  obtain ⟨e,D,B,_,law⟩ := everyBall_log_domain Z sm sym pos p
  obtain ⟨hw,eq⟩ := law (diagSection Z p) (Z.contains_center p) (Z.contains_center p)
  let w := (e.chart p.val,e.chart p.val)
  have hi := B.chart.right_inv hw
  have hz := (DG03.zero_iff_diagonal B (Subset.rfl) (B.chart.map_target hw)).mpr (by rw [hi]; rfl)
  exact eq.trans ((congrArg (mfderiv 𝓘(ℝ,Coord m) I e.chart.symm (e.chart p.val)) hz).trans (map_zero _))
#print axioms actual_compact_phase_shrink
#print axioms actual_center_log_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
