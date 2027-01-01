import OriginalPostedCurveTransfer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
variable {C R X P Q : Type*} [TopologicalSpace C] [ChartedSpace (Model 4) C]
  [TopologicalSpace R] [ChartedSpace (Model 4) R]
  [TopologicalSpace X] [ChartedSpace (Model 4) X] [TopologicalSpace P] [TopologicalSpace Q]
def postedC1 (c : ℝ → C) : Prop := ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 c t

theorem atomicPostingHomeomorph_curve_receiver
    (eC : PartialDiffeomorph (𝓡 4) (𝓡 4) C X ∞)
    (eR : PartialDiffeomorph (𝓡 4) (𝓡 4) R X ∞)
    (cs : ∀ q,q∈eC.source) (rs : ∀ q,q∈eR.source)
    (GC : C → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (GR : R → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (GX : X → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (cpull : ∀ q u v,GX (eC q) (mfderiv (𝓡 4) (𝓡 4) eC q u) (mfderiv (𝓡 4) (𝓡 4) eC q v)=GC q u v)
    (rpull : ∀ q u v,GX (eR q) (mfderiv (𝓡 4) (𝓡 4) eR q u) (mfderiv (𝓡 4) (𝓡 4) eR q v)=GR q u v)
    (E : P ≃ₜ Q) (cap : P → C) (ret : Q → R)
    (post : ∀ p,eC (cap p)=eR (ret (E p))) :
    (∀ η : ℝ → P, postedC1 (cap ∘ η) →
      postedC1 (ret ∘ E ∘ η) ∧
      (∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) GC (cap ∘ η) t)=
        ∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) GR (ret ∘ E ∘ η) t) ∧
    (∀ ζ : ℝ → Q, postedC1 (ret ∘ ζ) →
      postedC1 (cap ∘ E.symm ∘ ζ) ∧
      (∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) GR (ret ∘ ζ) t)=
        ∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) GC (cap ∘ E.symm ∘ ζ) t) := by
  constructor
  · intro η reg
    exact originalPostedCurve_sameLength eC eR cs rs GC GR GX cpull rpull
      (cap ∘ η) (ret ∘ E ∘ η) (fun t=>post (η t)) reg
  · intro ζ reg
    apply originalPostedCurve_sameLength eR eC rs cs GR GC GX rpull cpull
      (ret ∘ ζ) (cap ∘ E.symm ∘ ζ) _ reg
    intro t
    have h := post (E.symm (ζ t))
    rw [E.apply_symm_apply] at h
    exact h.symm

/-- Atomic coordinate regularity is explicit; no unqualified GG01 producer is imported. -/
theorem atomicPosting_coordinate_inverse_regularity
    (eC : PartialDiffeomorph (𝓡 4) (𝓡 4) C X ∞)
    (eR : PartialDiffeomorph (𝓡 4) (𝓡 4) R X ∞)
    (cs : ∀ q,q∈eC.source) (rs : ∀ q,q∈eR.source)
    (E : P ≃ₜ Q) (cap : P → C) (ret : Q → R)
    (post : ∀ p,eC (cap p)=eR (ret (E p)))
    (coord : P → Model 4)
    (coordinateC1 : ∀ η : ℝ → P,
      (∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 (coord ∘ η) t) ↔ postedC1 (cap ∘ η)) :
    ∀ ζ : ℝ → Q, postedC1 (ret ∘ ζ) →
      ∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 (coord ∘ E.symm ∘ ζ) t := by
  intro ζ reg
  apply (coordinateC1 (E.symm ∘ ζ)).mpr
  intro t ht
  apply originalPostedCurve_regularity eR eC rs cs (ret ∘ ζ) (cap ∘ E.symm ∘ ζ) _ t (reg t ht)
  intro s
  have h := post (E.symm (ζ s))
  rw [E.apply_symm_apply] at h
  exact h.symm
#print axioms atomicPostingHomeomorph_curve_receiver
#print axioms atomicPosting_coordinate_inverse_regularity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
