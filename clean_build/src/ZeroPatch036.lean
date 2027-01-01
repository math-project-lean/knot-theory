import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

set_option autoImplicit false
set_option debug.skipKernelTC false

open Set Filter
open scoped Topology unitInterval

namespace Knot036.Two

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem zero_patch {X : Type} [TopologicalSpace X] [T1Space X]
    (e : OpenPartialHomeomorph X E2) (p : X) (hp : p ∈ e.source)
    (Z : Set X) (hZ : Z.Finite) (hz : p ∈ Z) :
    ∃ (i : C(E2, X)) (r : ℝ), 0 < r ∧ i 0 = p ∧
      (∀ v, i v ∈ Z ↔ v = 0) ∧ (∀ v, i v ∈ e.source) ∧
      (∀ v (s : unitInterval),
        (1 - (s : ℝ)) • e (i v) + (s : ℝ) • e p ∈ e.target) ∧
      (∀ᶠ v in 𝓝 (0 : E2), e (i v) = e p + r • v) := by
  have hp' : e p ∈ e.target := e.map_source hp
  have hclosed : IsClosed (Z \ {p}) := (hZ.subset sdiff_subset).isClosed
  have havoids : (Z \ {p})ᶜ ∈ 𝓝 (e.symm (e p)) :=
    hclosed.isOpen_compl.mem_nhds (by rw [e.left_inv hp]; simp)
  have hpre : e.symm ⁻¹' (Z \ {p})ᶜ ∈ 𝓝 (e p) :=
    (e.symm.continuousAt hp').preimage_mem_nhds havoids
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (e.open_target.mem_nhds hp') hpre)
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let f : E2 → ℝ := fun v => max 1 ‖v‖
  have hf (v : E2) : 0 < f v := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hfc : Continuous f := continuous_const.max continuous_norm
  let a : E2 → E2 := fun v => (f v)⁻¹ • v
  have ha : Continuous a := (hfc.inv₀ (fun v => (hf v).ne')).smul continuous_id
  have hab (v : E2) : ‖a v‖ ≤ 1 := by
    change ‖(f v)⁻¹ • v‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hf v)), ← div_eq_inv_mul]
    exact (div_le_iff₀ (hf v)).mpr (by simpa only [one_mul] using le_max_right (1 : ℝ) ‖v‖)
  have haz (v : E2) : a v = 0 ↔ v = 0 := by
    change (f v)⁻¹ • v = 0 ↔ v = 0
    rw [smul_eq_zero, or_iff_right (inv_ne_zero (hf v).ne')]
  let q : E2 → E2 := fun v => e p + r • a v
  have hqc : Continuous q := continuous_const.add (ha.const_smul r)
  have hsub (v : E2) : q v - e p = r • a v := by
    change e p + r • a v - e p = r • a v
    abel
  have hq (v : E2) : q v ∈ Metric.ball (e p) ε := by
    rw [Metric.mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    calc
      r * ‖a v‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (hab v) hr.le
      _ < ε := by dsimp [r]; linarith
  have htarget (v : E2) : q v ∈ e.target := (hball (hq v)).1
  let i : C(E2, X) :=
    ⟨e.symm ∘ q, e.symm.continuousOn.comp_continuous hqc htarget⟩
  have hread (v : E2) : e (i v) = q v := e.right_inv (htarget v)
  have hi₀ : i 0 = p := by
    change e.symm (e p + r • a 0) = p
    rw [(haz 0).mpr rfl, smul_zero, add_zero, e.left_inv hp]
  refine ⟨i, r, hr, hi₀, ?_, ?_, ?_, ?_⟩
  · intro v
    constructor
    · intro hv
      have hn : i v ∉ Z \ {p} := (hball (hq v)).2
      have hvp : i v = p := by
        by_contra he
        exact hn ⟨hv, fun hpv => he (Set.mem_singleton_iff.mp hpv)⟩
      have hvq : q v = e p := (hread v).symm.trans (congrArg (fun y => e y) hvp)
      have hs : r • a v = 0 := (hsub v).symm.trans (sub_eq_zero.mpr hvq)
      exact (haz v).mp ((smul_eq_zero.mp hs).resolve_left hr.ne')
    · rintro rfl
      simpa only [hi₀] using hz
  · intro v
    exact e.symm.map_source (htarget v)
  · intro v s
    rw [hread v]
    apply fun _ h => (hball h).1
    exact convex_ball (e p) ε (hq v) (Metric.mem_ball_self hε)
      (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel 1 (s : ℝ))
  · have hnear : ∀ᶠ v in 𝓝 (0 : E2), v ∈ Metric.ball (0 : E2) 1 :=
      Metric.ball_mem_nhds _ zero_lt_one
    filter_upwards [hnear] with v hv
    have hsmall : ‖v‖ ≤ 1 := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hv)
    simp only [hread, q, a, f, max_eq_left hsmall, inv_one, one_smul]

#print axioms zero_patch

end Knot036.Two

end
