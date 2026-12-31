import KnotHolonomy.ProofExecution20261113.OriginalTheActualComplementUsesTheUnbranchedAxisChartBasis

noncomputable section
open Set Filter Function Manifold
open scoped Classical _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open OriginalTheActualComplementUsesTheUnbranchedAxisChartBasis

namespace KnotHolonomy.ProofExecution20261113.OriginalOneConstantNearEachPointPreservesTheWholePhysicalDifferential

universe u v

theorem one_constant_near_each_point_preserves_the_whole_physical_differential :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      {ι : Type v} (O : ι → Set (Completion.Ambient disk)) (p : ι → P → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j (x : P), x.val ∈ O i → x.val ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    (∀ i (x : P), x.val ∈ O i →
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (p i) x ∧
        mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (p i) x = α x) →
    ∃ F : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F ∧
      ∀ x, mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F x = α x := by
  intro K disk ν omega S G P α ι O p ho hc hdiff hp
  obtain ⟨F, hF⟩ := the_actual_complement_uses_the_unbranched_axis_chart_basis
    S (ι := ι) O p ho hc hdiff
  have hpoint (x : P) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ F x ∧ mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F x = α x := by
    obtain ⟨i, hi⟩ := hc x.val
    obtain ⟨b, hb⟩ := hF i x hi
    obtain ⟨hs, hd⟩ := hp i x hi
    have hconst : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun _ : P => b) x := contMDiffAt_const
    have he : F =ᶠ[𝓝 x] (p i + fun _ : P => b) := hb
    refine ⟨(hs.add hconst).congr_of_eventuallyEq he, ?_⟩
    have he' := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
    rw [he', mfderiv_add (hs.mdifferentiableAt (by simp))
      (hconst.mdifferentiableAt (by simp)), mfderiv_const, add_zero]
    exact hd
  exact ⟨F, fun x => (hpoint x).1, fun x => (hpoint x).2⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      {ι : Type v} (O : ι → Set (Completion.Ambient disk)) (p : ι → P → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j (x : P), x.val ∈ O i → x.val ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    (∀ i (x : P), x.val ∈ O i →
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (p i) x ∧
        mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (p i) x = α x) →
    ∃ F : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F ∧
      ∀ x, mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F x = α x := one_constant_near_each_point_preserves_the_whole_physical_differential.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalOneConstantNearEachPointPreservesTheWholePhysicalDifferential
