import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalDifferentialAlreadyForcesEveryOverlapConstant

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
open OriginalThePhysicalDifferentialAlreadyForcesEveryOverlapConstant

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalPrimitivesCanBeChosenOneAmbientCenterAtATime

universe u

theorem physical_primitives_can_be_chosen_one_ambient_center_at_a_time :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ a : Completion.Ambient disk,
      ∃ (O : Set (Completion.Ambient disk)) (u : P → ℝ),
        IsOpen O ∧ a ∈ O ∧ ∀ q : P, q.val ∈ O →
          ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u q ∧
            mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u q = α q) →
    ∃ F : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F ∧
      ∀ x, mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F x = α x := by
  intro K disk ν omega S G P α h
  choose O p hO using h
  exact the_physical_differential_already_forces_every_overlap_constant
    S α (ι := Completion.Ambient disk) O p (fun a => (hO a).1)
      (fun a => ⟨a, (hO a).2.1⟩) (fun a => (hO a).2.2)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ a : Completion.Ambient disk,
      ∃ (O : Set (Completion.Ambient disk)) (u : P → ℝ),
        IsOpen O ∧ a ∈ O ∧ ∀ q : P, q.val ∈ O →
          ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u q ∧
            mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u q = α q) →
    ∃ F : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F ∧
      ∀ x, mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F x = α x := physical_primitives_can_be_chosen_one_ambient_center_at_a_time.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalPrimitivesCanBeChosenOneAmbientCenterAtATime
