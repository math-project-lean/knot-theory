import GP031043SameCompletionConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local instance : Fact (Module.finrank ℝ V4 = 3+1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
/-- Reparametrizing by a genuine smooth diffeomorphism transports the
same all-frame orientation to the whole geometric domain. -/
theorem orientation_reparametrize
    {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [ChartedSpace (ModelProd V3 ℝ) M] [ChartedSpace V4 N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P]
    [IsManifold ambientEndModel ∞ M] [IsManifold 𝓘(ℝ,V4) ∞ N]
    [IsManifold (𝓡 4) ∞ P]
    (e : Diffeomorph ambientEndModel 𝓘(ℝ,V4) M N ∞)
    (A : V4 [⋀^Fin 4]→L[ℝ] ℝ) (B : ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 4]→L[ℝ] ℝ)
    (a : M → V4) (b : M → P)
    (ha : ContMDiff ambientEndModel 𝓘(ℝ,V4) ∞ a)
    (hb : ContMDiff ambientEndModel (𝓡 4) ∞ b)
    (h : ∀ p : M, ∃ c : ℝ, 0 < c ∧ ∀ w : Fin 4 → V3 × ℝ,
      A (fun i => mvfderiv ambientEndModel a p (w i)) =
      c * B (b p) (fun i => mfderiv ambientEndModel (𝓡 4) b p (w i)))
    (q : N) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : Fin 4 → V4,
      A (fun i => mvfderiv 𝓘(ℝ,V4) (a ∘ e.symm) q (w i)) =
      c * B ((b ∘ e.symm) q) (fun i => mfderiv 𝓘(ℝ,V4) (𝓡 4) (b ∘ e.symm) q (w i)) := by
  obtain ⟨c,hc,hcb⟩ := h (e.symm q)
  refine ⟨c,hc,fun w => ?_⟩
  rw [mvfderiv_comp q ((ha _).mdifferentiableAt (by simp))
    ((e.symm.contMDiff _).mdifferentiableAt (by simp)),
    mfderiv_comp q ((hb _).mdifferentiableAt (by simp))
    ((e.symm.contMDiff _).mdifferentiableAt (by simp))]
  exact hcb (fun i => mfderiv 𝓘(ℝ,V4) ambientEndModel e.symm q (w i))

#print axioms orientation_reparametrize
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044
