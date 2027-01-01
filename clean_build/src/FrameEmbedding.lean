import CoreBilateral
import TimeFamily
noncomputable section
namespace Knot036.Chart
open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {H K σ α : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [AddCommGroup σ] [Module ℝ σ]

theorem isometry_from_core (u : σ →ₗ[ℝ] H) (a : σ →ₗ[ℝ] K)
    (hu : DenseRange u) (ha : ∀ s, ‖a s‖ = ‖u s‖) :
    ∃ e : H →ₗᵢ[ℝ] K, ∀ s, e (u s) = a s := by
  let Z := (LinearMap.range a).topologicalClosure
  letI : CompleteSpace Z := (LinearMap.range a).isClosed_topologicalClosure.isComplete.completeSpace_coe
  let b := a.codRestrict Z (fun s => (LinearMap.range a).le_topologicalClosure
    (LinearMap.mem_range_self _ _))
  have h : DenseRange b := by
    intro x
    have hh : x.val ∈ closure (Set.range a) := x.property
    rw [closure_subtype]
    apply closure_mono _ hh
    rintro _ ⟨s,rfl⟩
    exact ⟨_,⟨s,rfl⟩,rfl⟩
  have hnorm (s) : ‖b s‖ = ‖u s‖ := ha s
  obtain ⟨U,hU⟩ := Excision.core_bilateral u b hu h
    (fun s t c => ⟨s+c•t,by simp,by simp⟩) 1 1
    (by intro s; rw [one_mul,hnorm]) (by intro s; rw [one_mul,hnorm])
  let g : H →L[ℝ] K := Z.subtypeL.comp U.toContinuousLinearMap
  have hg (s) : g (u s) = a s := by
    change (U (u s)).val = _
    rw [hU]; rfl
  have hi (x : H) : ‖g x‖ = ‖x‖ := by
    have hr : range u ⊆ {y | ‖g y‖ = ‖y‖} := by
      rintro _ ⟨s,rfl⟩
      exact (congrArg norm (hg s)).trans (ha s)
    exact closure_minimal hr (isClosed_eq g.continuous.norm continuous_id.norm) (hu x)
  exact ⟨⟨g.toLinearMap,hi⟩,hg⟩

theorem frame_embedding (μ : Measure α) (u : σ →ₗ[ℝ] H) (hu : DenseRange u)
    (f : σ → α → ℝ)
    (hf : ∀ s, MemLp (f s) 2 μ)
    (hlin : ∀ s t : σ, ∀ c : ℝ, ∀ p, f (s + c • t) p = f s p + c * f t p)
    (hsq : ∀ s, (∫ p, ‖f s p‖ ^ 2 ∂μ) = ‖u s‖ ^ 2) :
    ∃ e : H →ₗᵢ[ℝ] Lp ℝ 2 μ, ∀ s, (fun p => (e (u s)) p) =ᵐ[μ] f s := by
  let A := fun s => (hf s).toLp _
  have hr (s) : (fun p => (A s) p) =ᵐ[μ] f s := (hf s).coeFn_toLp
  have hzero (p : α) : f 0 p = 0 := by
    have h := hlin 0 0 1 p
    simp only [one_smul,zero_add,one_mul] at h
    linarith
  let a : σ →ₗ[ℝ] Lp ℝ 2 μ := {
    toFun := A
    map_add' := by
      intro s t
      apply Lp.ext
      filter_upwards [hr (s+t),hr s,hr t,Lp.coeFn_add (A s) (A t)] with p hp hs ht hh
      change (A (s+t)) p = (A s + A t) p
      rw [hp,hh]
      simpa only [Pi.add_apply,hs,ht,one_smul,one_mul] using hlin s t 1 p
    map_smul' := by
      intro c t
      change A (c • t) = c • A t
      apply Lp.ext
      filter_upwards [hr (c • t),hr t,Lp.coeFn_smul c (A t)] with p hp ht hh
      rw [hp,hh]
      simpa only [Pi.smul_apply, ht, zero_add, hzero, smul_eq_mul] using hlin 0 t c p }
  have hn (s) : ‖a s‖ ^ 2 = ‖u s‖ ^ 2 := by
    change ‖A s‖ ^ 2 = _
    rw [← hsq, ← real_inner_self_eq_norm_sq (A s), L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr s] with p hp
    rw [hp,real_inner_self_eq_norm_sq]
  obtain ⟨e,he⟩ := isometry_from_core u a hu (fun s => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hn s))
  refine ⟨e,fun s => ?_⟩
  rw [he]
  exact hr s

#print axioms isometry_from_core
#print axioms frame_embedding
end Knot036.Chart
end
