import Posted906LocalSmooth
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG01 GG13CoverNative GP01 GG13
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.Development.ImmersedCobordism Completion

open KnotHolonomy.Dots.Development.SphereIntegration
local notation "V4" => EuclideanSpace ℝ (Fin 4)
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local instance : Fact (Module.finrank ℝ V4 = 3+1) := ⟨by simp⟩

/-- Local reparametrization on the original collar, with the genuine
source-to-parameter map k. No inverse or new chart witness for k is assumed.
This lemma transports an already supplied all-frame comparison; it does
not assert any geometric sign by itself. -/
theorem posted906_all_slots_chain
    {M P : Type*} [TopologicalSpace M] [TopologicalSpace P]
    [ChartedSpace (ModelProd V3 ℝ) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P]
    [IsManifold ambientEndModel ∞ M] [IsManifold (𝓡 4) ∞ P]
    (A : V4 [⋀^Fin 4]→L[ℝ] ℝ) (B : ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 4]→L[ℝ] ℝ)
    (a:M→V4) (b:M→P) (k:V4→M) (z:V4)
    (ha : ContMDiffAt ambientEndModel 𝓘(ℝ,V4) ∞ a (k z))
    (hb : ContMDiffAt ambientEndModel (𝓡 4) ∞ b (k z))
    (hk : ContMDiffAt 𝓘(ℝ,V4) ambientEndModel ∞ k z)
    (old : ∃ c : ℝ, 0 < c ∧ ∀ w : Fin 4 → V3 × ℝ,
      A (fun i => mvfderiv ambientEndModel a (k z) (w i)) =
      c * B (b (k z)) (fun i => mfderiv ambientEndModel (𝓡 4) b (k z) (w i))) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : Fin 4 → V4,
      A (fun i => mvfderiv 𝓘(ℝ,V4) (a ∘ k) z (w i)) =
      c * B ((b ∘ k) z) (fun i => mfderiv 𝓘(ℝ,V4) (𝓡 4) (b ∘ k) z (w i)) := by
  obtain ⟨c,hc,h⟩:=old
  refine ⟨c,hc,fun w=>?_⟩
  rw [mvfderiv_comp z (ha.mdifferentiableAt (by simp)) (hk.mdifferentiableAt (by simp)),
    mfderiv_comp z (hb.mdifferentiableAt (by simp)) (hk.mdifferentiableAt (by simp))]
  exact h (fun i=>mfderiv 𝓘(ℝ,V4) ambientEndModel k z (w i))
#print axioms posted906_all_slots_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
