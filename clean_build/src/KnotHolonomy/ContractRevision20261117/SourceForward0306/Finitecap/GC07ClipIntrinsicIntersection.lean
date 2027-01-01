import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07NativeBallLaws
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07SignedDomainCriterion
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC02
variable {m : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
theorem clip_intrinsic_intersection (G : FibreTensor (M := M) I) (U F N : Set M)
    (law : GeodesicBallLaws (m:=m) I G U) (h : M → ℝ)
    (domain : ∀ q ∈ U, (q ∈ F ↔ 0 ≤ h q) ∧ (q ∈ N ↔ 0 < h q))
    (aff : ∀ a : ℝ → M, NativeGeo (m:=m) I G a → MapsTo a (Icc 0 1) U →
      ∀ t ∈ Icc (0:ℝ) 1, h (a t) = (1-t)*h (a 0) + t*h (a 1)) :
    GeodesicBallLaws (m:=m) I G (U ∩ F) ∧ GeodesicBallLaws (m:=m) I G (U ∩ N) := by
  have clip (P : Set M) (keep : ∀ a : ℝ → M, NativeGeo (m:=m) I G a → MapsTo a (Icc 0 1) U →
      a 0 ∈ P → a 1 ∈ P → MapsTo a (Icc 0 1) P) : GeodesicBallLaws (m:=m) I G (U ∩ P) := by
    constructor
    · intro x hx y hy
      obtain ⟨a,a0,a1,ag,am⟩ := law.1 x hx.1 y hy.1
      have ap := keep a ag am (a0.symm ▸ hx.2) (a1.symm ▸ hy.2)
      exact ⟨a,a0,a1,ag,fun t ht => ⟨am ht,ap ht⟩⟩
    · exact fun a b ag bg e0 e1 am bm => law.2 a b ag bg e0 e1 (fun _ ht => (am ht).1) (fun _ ht => (bm ht).1)
  constructor
  · apply clip
    intro a ag am a0 a1 t ht
    apply (domain _ (am ht)).1.mpr
    rw [aff a ag am t ht]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ((domain _ (am (by norm_num : (0:ℝ) ∈ Icc 0 1))).1.mp a0))
      (mul_nonneg ht.1 ((domain _ (am (by norm_num : (1:ℝ) ∈ Icc 0 1))).1.mp a1))
  · apply clip
    intro a ag am a0 a1 t ht
    apply (domain _ (am ht)).2.mpr
    have p0 := (domain _ (am (by norm_num : (0:ℝ) ∈ Icc 0 1))).2.mp a0
    have p1 := (domain _ (am (by norm_num : (1:ℝ) ∈ Icc 0 1))).2.mp a1
    rw [aff a ag am t ht]
    by_cases z : t = 0
    · simpa [z] using p0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) p0.le) (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm z)) p1)
#print axioms clip_intrinsic_intersection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
