import Axis708PhysicalLengthStability
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace W]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
theorem smoothParameterVelocity_continuous
    (f : P → M) (V : Set P)
    (hi : ContMDiffOn 𝓘(ℝ,P) I 1 f V)
    (ud : UniqueMDiffOn 𝓘(ℝ,P) V)
    (c : W → ℝ → P)
    (sc : ∀ w,ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,P) 1 (c w))
    (maps : ∀ w t,c w t∈V)
    (cc : Continuous (uncurry c))
    (cv : Continuous (fun z : W × ℝ=>mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,P) (c z.1) z.2 1)) :
    Continuous (fun z : W × ℝ=>ambientVelocity I (fun t=>f (c z.1 t)) z.2) := by
  let η : W × ℝ → TangentBundle 𝓘(ℝ,P) P :=
    fun z=>(tangentBundleModelSpaceHomeomorph 𝓘(ℝ,P)).symm (c z.1 z.2,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,P) (c z.1) z.2 1)
  have ce : Continuous η := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,P)).symm.continuous.comp (cc.prodMk cv)
  have ct := hi.continuousOn_tangentMapWithin (by simp : (1:ℕ∞ω)≤1) ud
  have co : Continuous (fun z=>tangentMapWithin 𝓘(ℝ,P) I f V (η z)) :=
    ct.comp_continuous ce (fun z=>maps z.1 z.2)
  apply co.congr
  intro z
  have hc := mfderivWithin_comp z.2 ((hi _ (maps z.1 z.2)).mdifferentiableWithinAt (by simp))
    (((sc z.1 z.2).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
    (show univ⊆(c z.1) ⁻¹' V from fun t _=>maps z.1 t) (uniqueMDiffWithinAt_univ 𝓘(ℝ,ℝ))
  rw [mfderivWithin_univ,mfderivWithin_univ] at hc
  have val := congrArg (fun L=>L 1) hc
  change mfderiv 𝓘(ℝ,ℝ) I (fun t=>f (c z.1 t)) z.2 1 =
    mfderivWithin 𝓘(ℝ,P) I f V (c z.1 z.2)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,P) (c z.1) z.2 1) at val
  change (⟨f (c z.1 z.2),
    mfderivWithin 𝓘(ℝ,P) I f V (c z.1 z.2)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,P) (c z.1) z.2 1)⟩ : TangentBundle I M) =
    ⟨f (c z.1 z.2),mfderiv 𝓘(ℝ,ℝ) I (fun t=>f (c z.1 t)) z.2 1⟩
  rw [val]
#print axioms smoothParameterVelocity_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
