import P026NativeRoute2SmoothApproximation
import P026NativeRoute2ExceptionalOriginalEnds

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDReference
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2
universe u

/-- Every continuous nowhere-zero section of the supplied original bundle
admits a global smooth nowhere-zero approximation in that same bundle. -/
theorem exists_smooth_global_nonzero_of_continuous
    {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    (B : NativeSU2Bundle.{u} M) (σ : (x : M) → B.Fiber x)
    (hσ : Continuous (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model B.Fiber)))
    (hσnz : ∀ x, σ x ≠ 0) :
    ∃ s : (x : M) → B.Fiber x,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, s x⟩ : TotalSpace SU2Model B.Fiber)) ∧
      (∀ x, ‖s x - σ x‖ < ‖σ x‖ / 2) ∧ ∀ x, s x ≠ 0 := by
  obtain ⟨s, hs, ha, hnz⟩ := exists_smooth_nonzero_on_closed_of_continuous
    B univ isClosed_univ (fun q => σ q.val) (hσ.comp continuous_subtype_val)
    (fun q => hσnz q.val)
  exact ⟨s, hs, (fun x => ha ⟨x, mem_univ x⟩), fun x => hnz x (mem_univ x)⟩

/-- Literal original `FramedSU2Bundle`/`Completion.Geometry` binding. The
continuous input and smooth output both use the supplied original ambient
bundle topology and supplied original ambient smooth atlas. -/
theorem exists_smoothAmbientSection_nonzero_of_continuous
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (σ : (x : Completion.Ambient d) → E.AmbientFiber x),
    Continuous (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.bundle.Fiber)) →
    (∀ x, σ x ≠ 0) →
    ∃ s : (x : Completion.Ambient d) → E.AmbientFiber x,
      SmoothAmbientSection E s ∧
      (∀ x, ‖s x - σ x‖ < ‖σ x‖ / 2) ∧ ∀ x, s x ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : LocallyCompactSpace (Completion.Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) _
  intro σ hσ hσnz
  exact exists_smooth_global_nonzero_of_continuous E.bundle σ hσ hσnz

#print axioms exists_smoothAmbientSection_nonzero_of_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2
end
