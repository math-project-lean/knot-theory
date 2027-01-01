import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01NativeUniformGermUnique
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CompactUniformGerm
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Two genuinely constructed native local flow families agree for ONE
uniform positive time on a specified compact original boundary overlap.
The overlap identity and uniform time are outputs, never source inputs. -/
theorem actualNative_compact_boundary_overlap (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ (S : Set (CapFilledCarrier x d n)), IsCompact S → S ⊆ actualBoundary x d n hn →
      ∀ (γ η : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) (a : ℝ), 0 < a →
      ContinuousOn γ (S ×ˢ Set.Ico 0 a) → ContinuousOn η (S ×ˢ Set.Ico 0 a) →
      (∀ b ∈ S, γ (b,0) = b) → (∀ b ∈ S, η (b,0) = b) →
      (∀ b ∈ S, ∀ t ∈ Set.Ico 0 a, HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I
        (fun s => γ (b,s)) (Set.Ico 0 a) t
        (ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn (γ (b,t))))) →
      (∀ b ∈ S, ∀ t ∈ Set.Ico 0 a, HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I
        (fun s => η (b,s)) (Set.Ico 0 a) t
        (ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn (η (b,t))))) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ ∀ b ∈ S,
        Set.EqOn (fun t => γ (b,t)) (fun t => η (b,t)) (Set.Ico 0 δ) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro S hS hSB γ η a ha hγ hη hγ0 hη0 hdγ hdη
  have hloc : ∀ p ∈ S, ∃ N : Set (CapFilledCarrier x d n), N ∈ nhdsWithin p S ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ N ∩ S, ∀ t ∈ Set.Ico 0 δ, γ (b,t) = η (b,t) := by
    intro p hpS
    obtain ⟨N,hN,δ,hδ,hδa,heq⟩ :=
      actualNativeBoundary_parametric_germ_unique x d n hn p (hSB hpS) S p hpS
        γ η a ha hγ hη (hγ0 p hpS)
        (fun b hb => (hγ0 b hb).trans (hη0 b hb).symm) hdγ hdη
    exact ⟨N,hN,δ,hδ,fun b hb t ht => heq b hb ht⟩
  obtain ⟨δ,hδ,heq⟩ := compact_uniform_positive_germ S hS
    (fun b t => γ (b,t) = η (b,t)) hloc
  refine ⟨min δ a,lt_min hδ ha,min_le_right _ _,?_⟩
  intro b hb t ht
  exact heq b hb t ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩

#print axioms actualNative_compact_boundary_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
