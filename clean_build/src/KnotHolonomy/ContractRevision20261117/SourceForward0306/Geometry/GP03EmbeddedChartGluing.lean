import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03OriginalRetainedInDivisor
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
variable {V W X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace X] [ChartedSpace W X] [TopologicalSpace Y]
structure EmbeddedChartLaw (j : Y → X) (c : OpenPartialHomeomorph Y V) : Prop where
  param : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ (j ∘ c.symm) c.target
  readback : ∀ (O : TopologicalSpace.Opens V) (s : O → Y), Continuous s →
    (∀ o, s o ∈ c.source) → ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ (j ∘ s) → ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (c ∘ s)
theorem embeddedChartLaw_transition {j : Y → X} {a b : OpenPartialHomeomorph Y V}
    (ha : EmbeddedChartLaw (W:=W) j a) (hb : EmbeddedChartLaw (W:=W) j b) :
    ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source := by
  apply contMDiffOn_iff_contDiffOn.mp
  let O : TopologicalSpace.Opens V := ⟨_,(a.symm.trans b).open_source⟩
  let s : O → Y := fun z => a.symm z.val
  have hmem (z : O) : z.val ∈ a.target ∧ s z ∈ b.source := z.property
  have hs : Continuous s := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (a.continuousOn_symm.continuousAt (a.open_target.mem_nhds (hmem z).1)).comp continuous_subtype_val.continuousAt
  have hj : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ (j ∘ s) := by
    intro z
    exact (ha.param.contMDiffAt (a.open_target.mem_nhds (hmem z).1)).comp z (contMDiff_subtype_val z)
  have h := hb.readback O s hs (fun z => (hmem z).2) hj
  intro z hz
  have h₁ : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fun u : O => a.symm.trans b u.val) (⟨z,hz⟩ : O) := h _
  exact (contMDiffAt_subtype_iff.mp h₁).contMDiffWithinAt
variable {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
theorem liftedEmbeddedChartLaw {j : Y → X} {f : N → Y} (hf : IsOpenEmbedding f) (p : N)
    (sm : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ (j ∘ f))
    (recog : ∀ (O : TopologicalSpace.Opens V) (h : O → N), Continuous h →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ (j ∘ f ∘ h) → ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ h) :
    EmbeddedChartLaw (W:=W) j ((chartAt V p).lift_openEmbedding hf) := by
  let c := chartAt V p
  constructor
  · rw [OpenPartialHomeomorph.lift_openEmbedding_symm,OpenPartialHomeomorph.lift_openEmbedding_target]
    exact sm.comp_contMDiffOn contMDiffOn_chart_symm
  · intro O s hs hdom hj
    have ex (o : O) : ∃ u ∈ c.source, f u = s o := by
      have h := hdom o
      rwa [OpenPartialHomeomorph.lift_openEmbedding_source] at h
    let h : O → N := fun o => (ex o).choose
    have hsrc (o : O) : h o ∈ c.source := (ex o).choose_spec.1
    have he (o : O) : f (h o) = s o := (ex o).choose_spec.2
    have hc : Continuous h := hf.isEmbedding.isInducing.continuous_iff.mpr (by
      have eq : f ∘ h = s := funext he
      rw [eq]; exact hs)
    have hh : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ h := recog O h hc (hj.congr (fun o => congrArg j (he o)))
    intro o
    have hval : (c.lift_openEmbedding hf) ∘ s = c ∘ h := by
      funext i
      change c.lift_openEmbedding hf (s i) = c (h i)
      rw [←he,OpenPartialHomeomorph.lift_openEmbedding_apply]
    change ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ ((c.lift_openEmbedding hf) ∘ s) o
    rw [hval]
    exact (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (hsrc o))).comp o (hh o)
#print axioms embeddedChartLaw_transition
#print axioms liftedEmbeddedChartLaw
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
