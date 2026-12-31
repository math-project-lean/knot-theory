import KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothSectionOperations

/-! Point-local native connection calculus for actual moving-frame contractions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Native one-form contraction is genuinely smooth when the native field is smooth at the point. -/
theorem coneOneFormApplied_contMDiffAt (K : Representative) (α : ConeSmoothOneForm K V)
    (X : (q : Complement K) → TangentSpace (𝓡 3) q) (p : Complement K)
    (hX : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) (Complement K))) p) :
    ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, V)) ∞
      (fun q => (⟨q, α q (X q)⟩ : TotalSpace V (Bundle.Trivial (Complement K) V))) p := by
  have h := (nativeSmoothOneForm_evaluation_contMDiff α).contMDiffAt.comp p hX
  exact h

/-- Literal native Leibniz rule on actual differentiable sections, evaluated on a genuine tangent vector. -/
theorem coneCovariant_smul_apply (K : Representative)
    (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (f : Complement K → ℝ) (σ : Complement K → V) (p : Complement K)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f p)
    (hσ : MDifferentiableAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, V))
      (fun q => (⟨q, σ q⟩ : TotalSpace V (Bundle.Trivial (Complement K) V))) p)
    (u : TangentSpace (𝓡 3) p) :
    cov (fun q => f q • σ q) p u = f p • cov σ p u + mvfderiv (𝓡 3) f p u • σ p := by
  have h := cov.isCovariantDerivativeOnUniv.leibniz hσ hf
  exact congrArg (fun L : TangentSpace (𝓡 3) p →L[ℝ] V => L u) h

/-- Three-term native additivity uses actual pointwise section differentiability. -/
theorem coneCovariant_sum_three (K : Representative)
    (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (σ : Fin 3 → Complement K → V) (p : Complement K)
    (hσ : ∀ i, ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, V)) ∞
      (fun q => (⟨q, σ i q⟩ : TotalSpace V (Bundle.Trivial (Complement K) V))) p)
    (u : TangentSpace (𝓡 3) p) :
    cov (fun q => ∑ i : Fin 3, σ i q) p u = ∑ i : Fin 3, cov (σ i) p u := by
  have h01 := cov.isCovariantDerivativeOnUniv.add
    ((hσ 0).mdifferentiableAt (by simp)) ((hσ 1).mdifferentiableAt (by simp))
  have h012 := cov.isCovariantDerivativeOnUniv.add
    (((hσ 0).add_section (hσ 1)).mdifferentiableAt (by simp)) ((hσ 2).mdifferentiableAt (by simp))
  have h := congrArg (fun L : TangentSpace (𝓡 3) p →L[ℝ] V => L u) h012
  rw [h01] at h
  have hs : (fun q => ∑ i : Fin 3, σ i q) = σ 0 + σ 1 + σ 2 := by
    funext q
    simp only [Fin.sum_univ_three, Pi.add_apply]
  rw [hs, Fin.sum_univ_three]
  exact h

end KnotHolonomy.Dots.Development.SphereIntegration
