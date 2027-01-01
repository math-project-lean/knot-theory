import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02ContinuousActualTangentScaling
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
theorem global_star_exp_pair (hF : IsCompact F) :
    ∃ (W : Set (diagonalWindow Z)) (V : Set (TangentBundle I Y)), IsOpen W ∧ IsOpen V ∧
      range (diagSection Z) ⊆ W ∧ (∀ p : F, (⟨p.val,0⟩ : TangentBundle I Y) ∈ V) ∧
      (∀ z ∈ V, ∀ t ∈ Icc (0:ℝ) 1, fiberScale (t,z) ∈ V) ∧
      ∃ L : W ≃ₜ V, ∀ q : W, (L q).val = chosenWindowPhase Z q.val := by
  obtain ⟨U,ou,du,emb⟩ := global_open_phase_embedding Z sm sym pos hF
  let f := chosenWindowPhase Z
  let A := range (fun q : U => f q.val)
  let V := allScales fiberScale A
  have ov : IsOpen V := allScales_open continuous_fiberScale emb.isOpen_range
  have sub (z : TangentBundle I Y) (hz : z ∈ V) : z ∈ A := by
    have h := hz 1 (show (1:ℝ) ∈ Icc 0 1 by norm_num)
    simpa [fiberScale] using h
  let W := U ∩ f ⁻¹' V
  obtain ⟨cf,ofn⟩ := chosen_phase_open_continuous Z sm sym pos
  have ow : IsOpen W := ou.inter (ov.preimage cf)
  have zero (p : F) : (⟨p.val,0⟩ : TangentBundle I Y) ∈ V := by
    intro s _
    use ⟨diagSection Z p,du ⟨p,rfl⟩⟩
    change (⟨p.val,chosenWindowLog Z (diagSection Z p)⟩ : TangentBundle I Y) = ⟨p.val,s • (0:TangentSpace I p.val)⟩
    rw [actual_center_log_zero Z sm sym pos p,smul_zero]; rfl
  have zW : range (diagSection Z) ⊆ W := by
    rintro _ ⟨p,rfl⟩
    refine ⟨du ⟨p,rfl⟩,?_⟩
    change (⟨p.val, chosenWindowLog Z (diagSection Z p)⟩ : TangentBundle I Y) ∈ V
    rw [actual_center_log_zero Z sm sym pos]; exact zero p
  have star (z) (hz : z ∈ V) (t) (ht : t ∈ Icc (0:ℝ) 1) : fiberScale (t,z) ∈ V :=
    allScales_stable (r:=fiberScale) (fun s t z => by simp [fiberScale,mul_smul]; rfl) hz ht
  let j : W → TangentBundle I Y := fun q => f q.val
  have ji : Function.Injective j := by
    intro a b eq
    have E := emb.injective (a₁:=⟨a.val,a.property.1⟩) (a₂:=⟨b.val,b.property.1⟩) eq
    exact Subtype.ext (congrArg (fun u : U => u.val) E)
  have je : Topology.IsOpenEmbedding j := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (cf.comp continuous_subtype_val) ji (ofn.comp ow.isOpenEmbedding_subtypeVal.isOpenMap)
  have rangeEq : range j = V := by
    ext z
    constructor
    · rintro ⟨q,rfl⟩; exact q.property.2
    · intro hz
      obtain ⟨q,rfl⟩ := sub z hz
      exact ⟨⟨q.val,q.property,hz⟩,rfl⟩
  exact ⟨W,V,ow,ov,zW,zero,star,je.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr rangeEq),fun _ => rfl⟩
#print axioms global_star_exp_pair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
