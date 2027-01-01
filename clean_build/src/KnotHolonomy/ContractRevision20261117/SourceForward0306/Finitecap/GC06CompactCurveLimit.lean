import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06StrongBalls
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ}
theorem compact_curve_limit {P E : Type*} [MetricSpace P] [MetricSpace E]
    (C : Set P) (cp : IsCompact C) (X : P → ℝ → E)
    (joint : ContinuousOn (fun w : P × ℝ => X w.1 w.2) (C ×ˢ Icc (0:ℝ) 1))
    (f : P → ℝ) (cost : ContinuousOn f C)
    (p : ℕ → P) (hp : ∀ n, p n ∈ C) (l : ℝ) (hl : Tendsto (f ∘ p) atTop (𝓝 l)) :
    (∀ ε > 0, ∃ δ > 0, ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1,
      dist s t < δ → dist (X (p n) s) (X (p n) t) < ε) ∧
    ∃ x ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧ f x = l ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1, dist (X (p (φ n)) t) (X x t) < ε := by
  have uniform := (cp.prod isCompact_Icc).uniformContinuousOn_of_continuous joint
  have mod (ε : ℝ) (he : 0 < ε) := Metric.uniformContinuousOn_iff.mp uniform ε he
  constructor
  · intro ε he
    obtain ⟨δ,hd,h⟩ := mod ε he
    exact ⟨δ,hd,fun n t ht s hs d => h (p n,s) ⟨hp n,hs⟩ (p n,t) ⟨hp n,ht⟩ (by simpa [Prod.dist_eq,hd] using d)⟩
  · obtain ⟨x,hx,φ,hφ,conv⟩ := cp.tendsto_subseq hp
    have val := (cost x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨conv,Eventually.of_forall (fun n => hp (φ n))⟩)
    have eq := tendsto_nhds_unique val (hl.comp hφ.tendsto_atTop)
    refine ⟨x,hx,φ,hφ,eq,?_⟩
    intro ε he
    obtain ⟨δ,hd,h⟩ := mod ε he
    filter_upwards [(Metric.tendsto_nhds.mp conv) δ hd] with n dn
    intro t ht
    exact h (p (φ n),t) ⟨hp (φ n),ht⟩ (x,t) ⟨hx,ht⟩ (by simpa [Prod.dist_eq,hd] using dn)
#print axioms compact_curve_limit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
