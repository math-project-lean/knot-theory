import DG10975Joint
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10975
variable {X Y:Type*} [TopologicalSpace X] [MetricSpace Y]
/-- A compact set of off-diagonal pairs has a positive uniform separation. -/
theorem compact_offDiagonal_margin (K:Set X) (hK:IsCompact K) (f g:X→Y)
    (hf:ContinuousOn f K) (hg:ContinuousOn g K) (hne:∀x∈K,f x≠g x) :
    ∃δ:ℝ,0<δ ∧ ∀x∈K,3*δ≤dist (f x) (g x) := by
  rcases K.eq_empty_or_nonempty with rfl | hnon
  · exact ⟨1,by norm_num,by simp⟩
  have hd : ContinuousOn (fun x=>dist (f x) (g x)) K := by
    intro x hx
    exact continuous_dist.continuousAt.comp_continuousWithinAt ((hf x hx).prodMk (hg x hx))
  obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn hnon hd
  have hp:0<dist (f a) (g a) := dist_pos.mpr (hne a ha)
  refine ⟨dist (f a) (g a)/3,by positivity,?_⟩
  intro x hx
  have hm := hmin hx
  dsimp at hm
  linarith
/-- Any two small perturbations remain off-diagonal on the SAME compact
set. This is actual uniform openness, not an assumption of transversality. -/
theorem compact_offDiagonal_open (K:Set X) (hK:IsCompact K) (f g:X→Y)
    (hf:ContinuousOn f K) (hg:ContinuousOn g K) (hne:∀x∈K,f x≠g x) :
    ∃δ:ℝ,0<δ ∧ ∀f' g':X→Y,
      (∀x∈K,dist (f' x) (f x)<δ) → (∀x∈K,dist (g' x) (g x)<δ) →
      ∀x∈K,f' x≠g' x := by
  obtain ⟨δ,hδ,hm⟩ := compact_offDiagonal_margin K hK f g hf hg hne
  refine ⟨δ,hδ,?_⟩
  intro f' g' ha hb x hx he
  have ht := dist_triangle (f x) (f' x) (g x)
  have hax := ha x hx
  have hbx := hb x hx
  rw [dist_comm (f' x) (f x)] at hax
  rw [he] at ht hax
  have hc := hm x hx
  linarith
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10975
