import I13OriginalGlobalTransport
import P043N01CompactJetBounds

/-! Consequences of an actual native BaseWeight. Continuity is proved from
its genuine open native chart projections. Compact global min/max and every
finite chart jet bound follow; no noncompact reciprocal bound is asserted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01
open NativePositiveWeights
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M] (A : NativeAtlasData M) (w : BaseWeight A)

theorem native_weight_continuous : Continuous w.val := by
  rw [continuous_def]
  intro U hU
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  obtain ⟨i,z,hz,rfl⟩ := A.covers p
  let V := A.domain i ∩ (fun y => w.val (A.projection i y)) ⁻¹' U
  have hVo : IsOpen V :=
    (w.smooth i).continuousOn.isOpen_inter_preimage (A.domain_open i) hU
  refine ⟨A.projection i '' V,?_,A.projection_open i V hVo inter_subset_left,
    ⟨z,⟨hz,hp⟩,rfl⟩⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hy.2

theorem native_weight_compact_minmax [CompactSpace M] :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ p, a≤w.val p ∧ w.val p≤b := by
  obtain ⟨a,b,ha,hb,hlo,hhi⟩ := compact_positive_bounds isCompact_univ
    (native_weight_continuous A w).continuousOn (fun p _ => w.pos p)
  exact ⟨a,b,ha,hb,fun p => ⟨hlo p (mem_univ p),hhi p (mem_univ p)⟩⟩

theorem native_weight_compact_reciprocal [CompactSpace M] :
    ∃ C : ℝ, 0<C ∧ ∀ p, ‖(w.val p)⁻¹‖≤C := by
  obtain ⟨C,hC,hbound⟩ := compact_reciprocal_bounds isCompact_univ
    (native_weight_continuous A w).continuousOn (fun p _ => w.pos p)
  exact ⟨C,hC,fun p => hbound p (mem_univ p)⟩

theorem native_weight_finite_compact_jets (i : A.Chart)
    (K : Set (NativeE A.dimension)) (hK : IsCompact K) (hKi : K⊆A.domain i) (k : ℕ) :
    (∃ C : ℝ, 0≤C ∧ ∀ m≤k, ∀ z∈K,
      ‖iteratedFDeriv ℝ m (fun y => w.val (A.projection i y)) z‖≤C) ∧
    (∃ D : ℝ, 0≤D ∧ ∀ m≤k, ∀ z∈K,
      ‖iteratedFDeriv ℝ m (fun y => (w.val (A.projection i y))⁻¹) z‖≤D) :=
  (compact_native_weight_and_reciprocal_jets (A.domain_open i) hK hKi
    (w.smooth i) (fun z _ => w.pos _) k).2

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01
