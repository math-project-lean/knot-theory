import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08LocalEditGluing

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Metric Filter
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08

variable {M F : Type*} [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extend coordinates to a globally defined function for the vector-valued
approximation theorem. The extension takes values in the same convex ball,
and equals the actual coordinates on the smaller source patch. -/
theorem extend_coordinates_in_ball
    {D K U : Set M} (hD : IsOpen D) (hK : IsClosed K) (hKD : K ⊆ D)
    (hUD : U ⊆ D) (k : C(D,F)) (c : F) (r : ℝ) (hr : 0 < r)
    (hk : ∀ a, k a ∈ ball c r) (b : C(M,ℝ)) (hb : ∀ a, b a ∈ Icc (0:ℝ) 1)
    (h0 : ∀ a ∉ K, b a = 0) (h1 : ∀ a ∈ U, b a = 1) :
    ∃ q : C(M,F), (∀ a, q a ∈ ball c r) ∧
      ∀ a (ha : a∈U), q a = k ⟨a,hUD ha⟩ := by
  let c₀ : C(M,F) := ContinuousMap.const M c
  let B : C(I×D,ℝ) := b.comp ⟨fun a => a.2.val, continuous_subtype_val.comp continuous_snd⟩
  let M₀ : C(I×D,F) := ⟨fun z => (1-B z) • c + B z • k z.2,
    ((continuous_const.sub B.continuous).smul continuous_const).add
      (B.continuous.smul (k.continuous.comp continuous_snd))⟩
  have hM (z : I×D) (hz : z.2.val∉K) : M₀ z = c₀ z.2.val := by
    change (1-b z.2.val) • c + b z.2.val • k z.2 = c
    simp [h0 _ hz]
  let q : C(M,F) := ⟨fun a => patchEdit c₀ M₀ (0,a),
    (patchEdit_continuous hD hK hKD c₀ M₀ hM).comp (continuous_const.prodMk continuous_id)⟩
  have hc : c ∈ ball c r := mem_ball_self hr
  refine ⟨q,?_,?_⟩
  · intro a
    change patchEdit c₀ M₀ (0,a) ∈ ball c r
    by_cases ha : a ∈ D
    · rw [patchEdit_mem c₀ M₀ 0 ha]
      change (1-b a) • c + b a • k ⟨a,ha⟩ ∈ ball c r
      exact (convex_ball c r) hc (hk ⟨a,ha⟩) (sub_nonneg.mpr (hb a).2) (hb a).1 (sub_add_cancel 1 _)
    · rw [patchEdit_outside c₀ M₀ hM 0 (fun hz => ha (hKD hz))]
      exact hc
  · intro a ha
    change patchEdit c₀ M₀ (0,a) = _
    rw [patchEdit_mem c₀ M₀ 0 (hUD ha)]
    change (1-b a) • c + b a • k ⟨a,hUD ha⟩ = _
    simp [h1 a ha]

#print axioms extend_coordinates_in_ball
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
