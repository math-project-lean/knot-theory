import GrowthFloor036
import SlabConvex036
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 10500
set_option maxHeartbeats 2400000
open Set Filter Topology
namespace Knot036.Tail

variable {ι κ : Type*} [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
  (P : ℝ → Excision.Piece ι κ)
  {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  (C : ∀ t, U →ₗ[ℝ] (P t).Y)
  {H : ℝ → Type*} [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  (A : ∀ t, ℕ → (P t).X →ₗ[ℝ] H t)

theorem floor_at {b : ℝ} (hb : 0 < b) (hf : (P b).D.IsFredholm) :
    ∃ e ∈ Ioc 0 b, ∀ (x : (P b).X) (u : U), (P b).D x = C b u →
      x ∈ growth (A b) e → ∀ r : ℝ, 1 < r → ∃ K : ℝ, ∀ n, ‖A b n x‖ ≤ K * r ^ n := by
  let S := (LinearMap.range (C b)).comap (P b).D.toLinearMap
  have hS : FiniteDimensional ℝ S :=
    finiteDimensional_comap (P b).D.toLinearMap (LinearMap.range (C b)) hf.finite_ker inferInstance
  have hfin : FiniteDimensional ℝ ↥(S ⊓ growth (A b) b) :=
    FiniteDimensional.of_injective (Submodule.inclusion (inf_le_left : S ⊓ growth (A b) b ≤ S))
      (Submodule.inclusion_injective _)
  obtain ⟨e,he,h⟩ := exists_growth_floor (A b) S hb hfin
  exact ⟨e,he,fun x u hx => h x ⟨u,hx.symm⟩⟩

theorem force_floor
    (hg : ∀ t, 0 < t → ∀ x, x ∈ growth (A t) t)
    (hm : ∀ a b, 0 < a → a ≤ b → ∀ x u, (P a).D x = C a u →
      ∃ y, (P b).D y = C b u ∧ ∀ n, ‖A b n y‖ = ‖A a n x‖) :
    ∃ e : ℝ, 0 < e ∧ ∀ a, 0 < a → a < e → (P a).D.IsFredholm →
      ∀ x u, (P a).D x = C a u →
        ∀ r : ℝ, 1 < r → ∃ K : ℝ, ∀ n, ‖A a n x‖ ≤ K * r ^ n := by
  by_cases h : ∃ b : ℝ, 0 < b ∧ (P b).D.IsFredholm
  · obtain ⟨b,hb,hf⟩ := h
    obtain ⟨e,he,hs⟩ := floor_at P C A hb hf
    refine ⟨e,he.1,?_⟩
    intro a ha hl _ x u hx r hr
    obtain ⟨y,hy,hn⟩ := hm a b ha (hl.le.trans he.2) x u hx
    obtain ⟨L,hL⟩ := mem_growth.mp (growth_mono (A a) hl.le (hg a ha x))
    obtain ⟨K,hK⟩ := hs y u hy (mem_growth.mpr ⟨L,fun n => by rw [hn]; exact hL n⟩) r hr
    exact ⟨K,fun n => (hn n).symm.trans_le (hK n)⟩
  · exact ⟨1,one_pos,fun a ha _ hf => (h ⟨a,ha,hf⟩).elim⟩

theorem force_bounded
    (hg : ∀ t, 0 < t → ∀ x, x ∈ growth (A t) t)
    (hm : ∀ a b, 0 < a → a ≤ b → ∀ x u, (P a).D x = C a u →
      ∃ y, (P b).D y = C b u ∧ ∀ n, ‖A b n y‖ = ‖A a n x‖)
    (hs : ∀ a, 0 < a → ∀ x u, (P a).D x = C a u →
        ∀ i j : ℕ, inner ℝ (A a (2*i) x) (A a (2*j) x) = ‖A a (i+j) x‖^2 ∧
        inner ℝ (A a (2*i+1) x) (A a (2*j+1) x) = ‖A a (i+j+1) x‖^2) :
    ∃ e : ℝ, 0 < e ∧ ∀ a, 0 < a → a < e → (P a).D.IsFredholm →
      ∀ x u, (P a).D x = C a u → ∀ n, ‖A a n x‖ ≤ ‖A a 0 x‖ := by
  obtain ⟨e,he,h⟩ := force_floor P C A hg hm
  refine ⟨e,he,?_⟩
  intro a ha hae hf x u hx
  have hh := hs a ha x u hx
  exact slabNormLeZero (a := fun n => A a n x)
    (fun i j => (hh i j).1) (fun i j => (hh i j).2) (h a ha hae hf x u hx)

#print axioms floor_at
#print axioms force_floor
#print axioms force_bounded
end Knot036.Tail
end
