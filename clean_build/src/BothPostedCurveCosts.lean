import AtomicPostingHomeomorphReceiver
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
variable {C R P Q : Type*} [TopologicalSpace C] [ChartedSpace (Model 4) C]
  [TopologicalSpace R] [ChartedSpace (Model 4) R] [TopologicalSpace P] [TopologicalSpace Q]
def BothPostedCurveCosts
    (GC : C → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (GR : R → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (E : P ≃ₜ Q) (cap : P → C) (ret : Q → R) : Prop :=
    (∀ η : ℝ → P, postedC1 (cap ∘ η) →
      postedC1 (ret ∘ E ∘ η) ∧
      (∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) GC (cap ∘ η) t)=
        ∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) GR (ret ∘ E ∘ η) t) ∧
    (∀ ζ : ℝ → Q, postedC1 (ret ∘ ζ) →
      postedC1 (cap ∘ E.symm ∘ ζ) ∧
      (∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) GR (ret ∘ ζ) t)=
        ∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) GC (cap ∘ E.symm ∘ ζ) t)

theorem bothPostedCurveCosts_finitePieces
    (GC : C → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (GR : R → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (E : P ≃ₜ Q) (cap : P → C) (ret : Q → R)
    (h : BothPostedCurveCosts GC GR E cap ret) (m : ℕ) :
    (∀ η : Fin m → ℝ → P, (∀ i,postedC1 (cap ∘ η i)) →
      (∀ i,postedC1 (ret ∘ E ∘ η i)) ∧
      (∑ i,∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) GC (cap ∘ η i) t)=
        ∑ i,∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) GR (ret ∘ E ∘ η i) t) ∧
    (∀ ζ : Fin m → ℝ → Q, (∀ i,postedC1 (ret ∘ ζ i)) →
      (∀ i,postedC1 (cap ∘ E.symm ∘ ζ i)) ∧
      (∑ i,∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) GR (ret ∘ ζ i) t)=
        ∑ i,∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) GC (cap ∘ E.symm ∘ ζ i) t) := by
  constructor
  · intro η reg
    exact ⟨fun i => (h.1 (η i) (reg i)).1, Finset.sum_congr rfl (fun i _ => (h.1 (η i) (reg i)).2)⟩
  · intro ζ reg
    exact ⟨fun i => (h.2 (ζ i) (reg i)).1, Finset.sum_congr rfl (fun i _ => (h.2 (ζ i) (reg i)).2)⟩
#print axioms bothPostedCurveCosts_finitePieces
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
