import KnotHolonomy.ContractRevision20261020.NativeEndPhysicalInverse
import KnotHolonomy.ContractRevision20261020.NativeParameterGramGerm

/-! The actual outward translation preserves the metric Gram of every
genuine local parametrization on the unchanged t>1 end. In particular,
the parametrization may be an original normal covering map rather than
an injective chart. No lift of the translation to the chosen atlas is
asserted or used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped Topology ContDiff Manifold Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeEndParameterMetricTranslation
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeEndPhysicalInverse NativeEndTranslationGeometry NativeEndTranslationMeasure
open NativeRiemannianParameterGram NativeParameterGramGerm

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem nativePhysicalEndTranslation_contMDiffAt (side : Bool)
    (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (nativePhysicalEndTranslation G side anchor c hc) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hs : q ∈ (nativePhysicalEndTranslation G side anchor c hc).source := by
    rw [nativePhysicalEndTranslation_source]
    exact (nativeEndBaseChart_target_iff G side anchor q).mpr hq
  exact ((nativePhysicalEndTranslation_contMDiffOn G side anchor c hc) q hs).contMDiffAt
    ((nativePhysicalEndTranslation G side anchor c hc).open_source.mem_nhds hs)

/-- This equality is for the derivative of the literal composed map and
the SAME original metric, with no injectivity or chart hypothesis on f. -/
theorem nativePhysicalEndTranslation_parameterGram_eq
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (side : Bool) (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (f : Model 4 → ASDGeometry.Complement G) (z : Model 4)
    (hf : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) f z)
    (hend : (f z).val ∈ actualEndOpen G side)
    (ht : 1 < actualAttachedTime d (f z).val) :
    actualParameterGram G D.metric (nativePhysicalEndTranslation G side anchor c hc ∘ f) z =
      actualParameterGram G D.metric f z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let p := (nativeEndBaseChart G side anchor).symm ∘ f
  have hp : MDifferentiableAt 𝓘(ℝ,Model 4) Completion.ambientEndModel p z :=
    ((nativeEndBaseChart_symm_contMDiffAt G side anchor (f z) hend).mdifferentiableAt (by simp)).comp z hf
  have hpt : 1 < (p z).val.2.val := by
    change 1 < ((nativeEndBaseChart G side anchor).symm (f z)).val.2.val
    rw [nativeEndBaseChart_symm_eq_parameter G side anchor (f z) hend]
    change 1 < (endParameter G side (nativeEndPhysicalAnchor G side anchor) (f z)).2.val
    rw [endParameter_time G side (nativeEndPhysicalAnchor G side anchor) (f z) hend]
    exact ht
  have hb : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4)
      (endSourcePoint (G := G) side ∘ p) z :=
    (((endSourcePoint_contMDiff (G := G) side) (p z)).mdifferentiableAt (by simp)).comp z hp
  have heq : endSourcePoint (G := G) side ∘ p =ᶠ[𝓝 z] f := by
    have htarg : ∀ᶠ y in 𝓝 z, f y ∈ (nativeEndBaseChart G side anchor).target :=
      hf.continuousAt.eventually ((nativeEndBaseChart G side anchor).open_target.mem_nhds
        ((nativeEndBaseChart_target_iff G side anchor (f z)).mpr hend))
    filter_upwards [htarg] with y hy
    exact (nativeEndBaseChart G side anchor).right_inv hy
  have hgram := nativeEndPhysicalCoordinateGram_eq G nu D hD side c hc p z hp hpt
  exact hgram.trans (nativeActualParameterGram_germ_congr G D.metric
    (endSourcePoint (G := G) side ∘ p) f z hb hf heq)

end KnotHolonomy.ContractRevision20261020.NativeEndParameterMetricTranslation
