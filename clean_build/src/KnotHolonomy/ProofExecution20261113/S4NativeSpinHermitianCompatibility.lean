import KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantDerivative

noncomputable section
open Set Function Bundle Manifold Topology Filter Module
open scoped Manifold Matrix ComplexConjugate ContDiff Matrix.Norms.Elementwise InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.S4NativeSpinHermitianCompatibility
open S4NativeSpinCovariantDerivative

#eval IO.eprintln "B140_SOURCE_BEGIN"
private theorem act_inner_adjoint (A : S4GrassmannConnection.M) (x y : H4) :
    inner ℂ (S4GrassmannConnection.act A x) y =
      inner ℂ x (S4GrassmannConnection.act Aᴴ y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, S4GrassmannConnection.act,
    WithLp.ofLp_toLp, Matrix.star_mulVec]
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]


private theorem mvfderiv_inner_ambient (ψ φ : S4 → H4) (p : S4)
    (u : TangentSpace (𝓡 4) p)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) ψ p)
    (hφ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) φ p) :
    mvfderiv (𝓡 4) (fun q => inner ℂ (ψ q) (φ q)) p u =
      inner ℂ (ψ p) (mvfderiv (𝓡 4) φ p u) +
        inner ℂ (mvfderiv (𝓡 4) ψ p u) (φ p) := by
  let dψ : TangentSpace (𝓡 4) p →L[ℝ] H4 :=
    (NormedSpace.fromTangentSpace (ψ p)).toContinuousLinearMap ∘L
      mfderiv (𝓡 4) 𝓘(ℝ, H4) ψ p
  let dφ : TangentSpace (𝓡 4) p →L[ℝ] H4 :=
    (NormedSpace.fromTangentSpace (φ p)).toContinuousLinearMap ∘L
      mfderiv (𝓡 4) 𝓘(ℝ, H4) φ p
  have hψF := hψ.hasMFDerivAt
  have hφF := hφ.hasMFDerivAt
  have hp : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) (fun q => inner ℂ (ψ q) (φ q)) p
      ((NormedSpace.fromTangentSpace (inner ℂ (ψ p) (φ p))).symm.toContinuousLinearMap ∘L
        ((fderivInnerCLM ℂ (ψ p, φ p)).comp (dψ.prod dφ))) := by
    exact ⟨hψF.1.inner hφF.1, by simpa [dψ, dφ] using! hψF.2.inner ℂ hφF.2⟩
  have he := congrArg (fun d => NormedSpace.fromTangentSpace (inner ℂ (ψ p) (φ p)) (d u)) hp.mfderiv
  simpa [mvfderiv, dψ, dφ] using he

private theorem act_neg_matrix (a : S4GrassmannConnection.M) (z : H4) :
    S4GrassmannConnection.act (-a) z = -S4GrassmannConnection.act a z := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.neg_mulVec]

private theorem covariant_inner_metric (ψ φ : S4 → H4) (p : S4)
    (u : TangentSpace (𝓡 4) p)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) ψ p)
    (hφ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) φ p) :
    mvfderiv (𝓡 4) (fun q => inner ℂ (ψ q) (φ q)) p u =
      inner ℂ (S4GrassmannConnection.covariant p u ψ) (φ p) +
        inner ℂ (ψ p) (S4GrassmannConnection.covariant p u φ) := by
  have hz : inner ℂ (S4GrassmannConnection.act (S4GrassmannConnection.connectionForm p u) (ψ p)) (φ p) +
      inner ℂ (ψ p) (S4GrassmannConnection.act (S4GrassmannConnection.connectionForm p u) (φ p)) = 0 := by
    rw [act_inner_adjoint, S4GrassmannConnection.connectionForm_skew, act_neg_matrix]
    simp
  rw [mvfderiv_inner_ambient ψ φ p u hψ hφ]
  simp only [S4GrassmannConnection.covariant, inner_add_left, inner_add_right]
  change _ = inner ℂ (mvfderiv (𝓡 4) ψ p u) (φ p) + _ +
    (inner ℂ (ψ p) (mvfderiv (𝓡 4) φ p u) + _)
  linear_combination -hz


private theorem ambient_mdiff_Plus (σ : (q : S4) → NativePlus q) (p : S4)
    (hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ,H4) (fun q : S4 => (σ q : H4)) p := by
  have he : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H4))
      ((S4NativeSpinBundles.nativeEmbedding S4AmbientClifford.Pplus) ∘ (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q))) p := by
    exact (S4NativeSpinBundles.nativePlus_embedding_smooth.mdifferentiableAt (x := Bundle.TotalSpace.mk' H2 p (σ p)) (by simp)).comp_of_eq p hσ rfl
  simpa only [S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using he.snd

private theorem ambient_mdiff_Minus (σ : (q : S4) → NativeMinus q) (p : S4)
    (hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ,H4) (fun q : S4 => (σ q : H4)) p := by
  have he : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H4))
      ((S4NativeSpinBundles.nativeEmbedding S4AmbientClifford.Pminus) ∘ (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q))) p := by
    exact (S4NativeSpinBundles.nativeMinus_embedding_smooth.mdifferentiableAt (x := Bundle.TotalSpace.mk' H2 p (σ p)) (by simp)).comp_of_eq p hσ rfl
  simpa only [S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using he.snd

theorem native_spin_local_metric :
(∀ (σ τ : (q : S4) → NativePlus q) (p : S4),
 MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p →
 MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q : S4 => Bundle.TotalSpace.mk' H2 q (τ q)) p →
 ∀ (u : TangentSpace (𝓡 4) p),
 mvfderiv (𝓡 4) (fun q : S4 => inner ℂ (σ q : H4) (τ q : H4)) p u =
 inner ℂ (spinConnectionPlus σ p u : H4) (τ p : H4) +
 inner ℂ (σ p : H4) (spinConnectionPlus τ p u : H4)) ∧
(∀ (σ τ : (q : S4) → NativeMinus q) (p : S4),
 MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p →
 MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q : S4 => Bundle.TotalSpace.mk' H2 q (τ q)) p →
 ∀ (u : TangentSpace (𝓡 4) p),
 mvfderiv (𝓡 4) (fun q : S4 => inner ℂ (σ q : H4) (τ q : H4)) p u =
 inner ℂ (spinConnectionMinus σ p u : H4) (τ p : H4) +
 inner ℂ (σ p : H4) (spinConnectionMinus τ p u : H4)) := by
  constructor
  · intro σ τ p hσ hτ u
    rw [native_spin_local_agreement.1 σ p hσ u, native_spin_local_agreement.1 τ p hτ u]
    exact covariant_inner_metric (fun q => (σ q : H4)) (fun q => (τ q : H4)) p u
      (ambient_mdiff_Plus σ p hσ) (ambient_mdiff_Plus τ p hτ)
  · intro σ τ p hσ hτ u
    rw [native_spin_local_agreement.2 σ p hσ u, native_spin_local_agreement.2 τ p hτ u]
    exact covariant_inner_metric (fun q => (σ q : H4)) (fun q => (τ q : H4)) p u
      (ambient_mdiff_Minus σ p hσ) (ambient_mdiff_Minus τ p hτ)

-- The global smooth-section statement is a specialization of the local theorem.
private theorem native_spin_smooth_metric :
  (∀ (σ τ : S4NativeSpinConnection.SecPlus) (p : S4) (u : TangentSpace (𝓡 4) p),
    mvfderiv (𝓡 4) (fun q : S4 => inner ℂ (σ q : H4) (τ q : H4)) p u =
      inner ℂ (spinConnectionPlus (fun q => σ q) p u : H4) (τ p : H4) +
      inner ℂ (σ p : H4) (spinConnectionPlus (fun q => τ q) p u : H4)) ∧
  (∀ (σ τ : S4NativeSpinConnection.SecMinus) (p : S4) (u : TangentSpace (𝓡 4) p),
    mvfderiv (𝓡 4) (fun q : S4 => inner ℂ (σ q : H4) (τ q : H4)) p u =
      inner ℂ (spinConnectionMinus (fun q => σ q) p u : H4) (τ p : H4) +
      inner ℂ (σ p : H4) (spinConnectionMinus (fun q => τ q) p u : H4)) := by
  constructor
  · intro σ τ p u
    exact native_spin_local_metric.1 (fun q => σ q) (fun q => τ q) p
      (σ.contMDiff.mdifferentiableAt (x := p) (by simp))
      (τ.contMDiff.mdifferentiableAt (x := p) (by simp)) u
  · intro σ τ p u
    exact native_spin_local_metric.2 (fun q => σ q) (fun q => τ q) p
      (σ.contMDiff.mdifferentiableAt (x := p) (by simp))
      (τ.contMDiff.mdifferentiableAt (x := p) (by simp)) u

#eval IO.eprintln "B140_SOURCE_EOF"
end KnotHolonomy.ProofExecution20261113.S4NativeSpinHermitianCompatibility
