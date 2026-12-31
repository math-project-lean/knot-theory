import KnotHolonomy.ProofExecution20261113.S4NativeSpinConnection
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
open Set Function Bundle Manifold Topology Filter Module
open scoped Manifold Matrix ComplexConjugate ContDiff Matrix.Norms.Elementwise InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantDerivative
abbrev E4 := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.E4
abbrev S4 := KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.S4
abbrev H2 := KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.H2
abbrev H4 := KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.H4
abbrev NativePlus := KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.NativePlus
abbrev NativeMinus := KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.NativeMinus


#eval IO.eprintln "B137_SOURCE_BEGIN"

private def gammaLinearLocal : S4GrassmannConnection.E5 →ₗ[ℝ] S4GrassmannConnection.M where
  toFun := S4AmbientClifford.G
  map_add' x y := by
    simp [S4AmbientClifford.G, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [S4AmbientClifford.G, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ext j k
    simp [Complex.real_smul, Complex.ofReal_mul]

-- Use gammaLinearLocal.map_add/map_smul after unfolding ambientColumn,
-- nativeClifford, connectionForm; fromTangentSpace and mfderiv are real-linear.

private theorem covariant_add_ambient (ψ φ : S4 → H4) (p : S4)
    (u : TangentSpace (𝓡 4) p)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) ψ p)
    (hφ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) φ p) :
    S4GrassmannConnection.covariant p u (ψ + φ) =
      S4GrassmannConnection.covariant p u ψ + S4GrassmannConnection.covariant p u φ := by
  have h := congrArg (fun D => D u) (mvfderiv_add hψ hφ)
  simp only [mvfderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_coe] at h
  simp only [Pi.add_apply] at h
  simp only [S4GrassmannConnection.covariant, Pi.add_apply, h]
  simp [S4GrassmannConnection.act, Matrix.mulVec_add, add_assoc, add_left_comm, add_comm]
  exact h

private theorem ambientColumn_add (p : S4) (u v : TangentSpace (𝓡 4) p) :
    S4OutwardNativeOrientation.ambientColumn p (u + v) =
      S4OutwardNativeOrientation.ambientColumn p u + S4OutwardNativeOrientation.ambientColumn p v := by
  simp [S4OutwardNativeOrientation.ambientColumn]

private theorem ambientColumn_smul (p : S4) (u : TangentSpace (𝓡 4) p) (r : ℝ) :
    S4OutwardNativeOrientation.ambientColumn p (r • u) =
      r • S4OutwardNativeOrientation.ambientColumn p u := by
  simp [S4OutwardNativeOrientation.ambientColumn]

private theorem connectionForm_add (p : S4) (u v : TangentSpace (𝓡 4) p) :
    S4GrassmannConnection.connectionForm p (u + v) =
      S4GrassmannConnection.connectionForm p u + S4GrassmannConnection.connectionForm p v := by
  have hg := gammaLinearLocal.map_add (S4OutwardNativeOrientation.ambientColumn p u)
    (S4OutwardNativeOrientation.ambientColumn p v)
  change S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u + S4OutwardNativeOrientation.ambientColumn p v) =
    S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u) +
    S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p v) at hg
  simp [S4GrassmannConnection.connectionForm, S4NativeClifford.nativeClifford,
    ambientColumn_add, hg, Matrix.mul_add, smul_add]


private theorem connectionForm_smul (p : S4) (u : TangentSpace (𝓡 4) p) (r : ℝ) :
    S4GrassmannConnection.connectionForm p (r • u) =
      r • S4GrassmannConnection.connectionForm p u := by
  have hg : S4AmbientClifford.G (r • S4OutwardNativeOrientation.ambientColumn p u) =
      r • S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u) :=
    gammaLinearLocal.map_smul r _
  simp only [S4GrassmannConnection.connectionForm, S4NativeClifford.nativeClifford,
    ambientColumn_smul, hg, Matrix.mul_smul]
  exact smul_comm _ _ _

private theorem act_add_matrix (a b : S4GrassmannConnection.M) (z : H4) :
    S4GrassmannConnection.act (a + b) z =
      S4GrassmannConnection.act a z + S4GrassmannConnection.act b z := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.add_mulVec]

private theorem act_smul_real (a : S4GrassmannConnection.M) (z : H4) (r : ℝ) :
    S4GrassmannConnection.act (r • a) z = r • S4GrassmannConnection.act a z := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.smul_mulVec]

private theorem covariant_tangent_add (ψ : S4 → H4) (p : S4)
    (u v : TangentSpace (𝓡 4) p) :
    S4GrassmannConnection.covariant p (u + v) ψ =
      S4GrassmannConnection.covariant p u ψ + S4GrassmannConnection.covariant p v ψ := by
  simp only [S4GrassmannConnection.covariant, map_add, connectionForm_add, act_add_matrix]
  abel

private theorem covariant_tangent_smul (ψ : S4 → H4) (p : S4)
    (u : TangentSpace (𝓡 4) p) (r : ℝ) :
    S4GrassmannConnection.covariant p (r • u) ψ =
      r • S4GrassmannConnection.covariant p u ψ := by
  simp only [S4GrassmannConnection.covariant, map_smul, connectionForm_smul, act_smul_real, smul_add]


-- Mixed ℝ-base / ℂ-scalar derivative candidate; diagnostic required.
private theorem mvfderiv_complex_smul (f : S4 → ℂ) (ψ : S4 → H4) (p : S4)
    (u : TangentSpace (𝓡 4) p)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) ψ p) :
    mvfderiv (𝓡 4) (fun q => f q • ψ q) p u =
      f p • mvfderiv (𝓡 4) ψ p u + (mvfderiv (𝓡 4) f p u) • ψ p := by
  let df : TangentSpace (𝓡 4) p →L[ℝ] ℂ :=
    (NormedSpace.fromTangentSpace (f p)).toContinuousLinearMap ∘L
      mfderiv (𝓡 4) 𝓘(ℝ, ℂ) f p
  let dψ : TangentSpace (𝓡 4) p →L[ℝ] H4 :=
    (NormedSpace.fromTangentSpace (ψ p)).toContinuousLinearMap ∘L
      mfderiv (𝓡 4) 𝓘(ℝ, H4) ψ p
  have hF := hf.hasMFDerivAt
  have hψF := hψ.hasMFDerivAt
  have hp : HasMFDerivAt (𝓡 4) 𝓘(ℝ, H4) (fun q => f q • ψ q) p
      ((NormedSpace.fromTangentSpace (f p • ψ p)).symm.toContinuousLinearMap ∘L
        (f p • dψ + df.smulRight (ψ p))) := by
    exact ⟨hF.1.smul hψF.1, by simpa [df, dψ] using! hF.2.smul hψF.2⟩
  have he := congrArg (fun d => NormedSpace.fromTangentSpace (f p • ψ p) (d u)) hp.mfderiv
  simpa [mvfderiv, df, dψ] using he

private theorem act_smul_complex (a : S4GrassmannConnection.M) (z : H4) (c : ℂ) :
    S4GrassmannConnection.act a (c • z) = c • S4GrassmannConnection.act a z := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.mulVec_smul]

private theorem covariant_complex_smul (f : S4 → ℂ) (ψ : S4 → H4) (p : S4)
    (u : TangentSpace (𝓡 4) p)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) ψ p) :
    S4GrassmannConnection.covariant p u (fun q => f q • ψ q) =
      (mvfderiv (𝓡 4) f p u) • ψ p + f p • S4GrassmannConnection.covariant p u ψ := by
  change mvfderiv (𝓡 4) (fun q => f q • ψ q) p u +
    S4GrassmannConnection.act (S4GrassmannConnection.connectionForm p u) (f p • ψ p) = _
  rw [mvfderiv_complex_smul f ψ p u hf hψ, act_smul_complex]
  change (f p • mvfderiv (𝓡 4) ψ p u + (mvfderiv (𝓡 4) f p u) • ψ p) +
      f p • S4GrassmannConnection.act (S4GrassmannConnection.connectionForm p u) (ψ p) =
    (mvfderiv (𝓡 4) f p u) • ψ p + f p • (mvfderiv (𝓡 4) ψ p u +
      S4GrassmannConnection.act (S4GrassmannConnection.connectionForm p u) (ψ p))
  simp only [smul_add]
  abel


private theorem covariant_real_smul (f : S4 → ℝ) (ψ : S4 → H4) (p : S4)
    (u : TangentSpace (𝓡 4) p)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f p)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) ψ p) :
    S4GrassmannConnection.covariant p u (f • ψ) =
      f p • S4GrassmannConnection.covariant p u ψ + (mvfderiv (𝓡 4) f p u) • ψ p := by
  have h := congrArg (fun D => D u) (mvfderiv_smul hf hψ)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply] at h
  change mvfderiv (𝓡 4) (f • ψ) p u + S4GrassmannConnection.act (S4GrassmannConnection.connectionForm p u) (f p • ψ p) = _
  rw [h]
  have ha : S4GrassmannConnection.act (S4GrassmannConnection.connectionForm p u) (f p • ψ p) = f p • S4GrassmannConnection.act (S4GrassmannConnection.connectionForm p u) (ψ p) := by
    ext i
    simp [S4GrassmannConnection.act, Matrix.mulVec_smul]
  rw [ha]
  change f p • mvfderiv (𝓡 4) ψ p u + (mvfderiv (𝓡 4) f p u) • ψ p + f p • S4GrassmannConnection.act (S4GrassmannConnection.connectionForm p u) (ψ p) = f p • (mvfderiv (𝓡 4) ψ p u + S4GrassmannConnection.act (S4GrassmannConnection.connectionForm p u) (ψ p)) + (mvfderiv (𝓡 4) f p u) • ψ p
  simp only [smul_add]
  abel

private theorem act_add_vector (a : S4GrassmannConnection.M) (x y : H4) :
    S4GrassmannConnection.act a (x + y) = S4GrassmannConnection.act a x + S4GrassmannConnection.act a y := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.mulVec_add]

private theorem act_smul_real_vector (a : S4GrassmannConnection.M) (x : H4) (r : ℝ) :
    S4GrassmannConnection.act a (r • x) = r • S4GrassmannConnection.act a x := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.mulVec_smul]

private def nativeDerivativeLinearPlus (σ : (q : S4) → NativePlus q) (p : S4) : TangentSpace (𝓡 4) p →ₗ[ℝ] NativePlus p where
  toFun u := ⟨S4GrassmannConnection.act (S4AmbientClifford.Pplus p) (S4GrassmannConnection.covariant p u (fun q => (σ q : H4))), by
    change S4ProjectorFrames.pact (S4AmbientClifford.Pplus p) (S4GrassmannConnection.act (S4AmbientClifford.Pplus p) (S4GrassmannConnection.covariant p u (fun q => (σ q : H4)))) = _
    simp only [S4ProjectorFrames.pact, S4GrassmannConnection.act, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, (S4AmbientClifford.chirality_projectors p).1]⟩
  map_add' u v := by
    apply Subtype.ext
    simp [covariant_tangent_add, S4GrassmannConnection.act, Matrix.mulVec_add]
  map_smul' r u := by
    apply Subtype.ext
    simp [covariant_tangent_smul, S4GrassmannConnection.act, Matrix.mulVec_smul]

private theorem ambient_mdiff_Plus (σ : (q : S4) → NativePlus q) (p : S4)
    (hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ,H4) (fun q : S4 => (σ q : H4)) p := by
  have he : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H4))
      ((S4NativeSpinBundles.nativeEmbedding S4AmbientClifford.Pplus) ∘ (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q))) p := by
    exact (S4NativeSpinBundles.nativePlus_embedding_smooth.mdifferentiableAt (x := Bundle.TotalSpace.mk' H2 p (σ p)) (by simp)).comp_of_eq p hσ rfl
  simpa only [S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using he.snd

private theorem native_isCovariantDerivativeOnPlus :
  IsCovariantDerivativeOn H2 (fun (σ : (q : S4) → NativePlus q) (p : S4) => (nativeDerivativeLinearPlus σ p).toContinuousLinearMap) Set.univ := by
  constructor
  · intro σ τ p hσ hτ hp
    apply ContinuousLinearMap.ext
    intro u
    apply Subtype.ext
    change S4GrassmannConnection.act (S4AmbientClifford.Pplus p) (S4GrassmannConnection.covariant p u ((fun q => (σ q : H4)) + (fun q => (τ q : H4)))) = _
    rw [covariant_add_ambient _ _ p u (ambient_mdiff_Plus σ p hσ) (ambient_mdiff_Plus τ p hτ)]
    change S4GrassmannConnection.act (S4AmbientClifford.Pplus p) (_ + _) = S4GrassmannConnection.act (S4AmbientClifford.Pplus p) _ + S4GrassmannConnection.act (S4AmbientClifford.Pplus p) _
    exact act_add_vector _ _ _
  · intro σ f p hσ hf hp
    apply ContinuousLinearMap.ext
    intro u
    apply Subtype.ext
    change S4GrassmannConnection.act (S4AmbientClifford.Pplus p) (S4GrassmannConnection.covariant p u (f • (fun q => (σ q : H4)))) = _
    rw [covariant_real_smul f _ p u hf (ambient_mdiff_Plus σ p hσ)]
    change S4GrassmannConnection.act (S4AmbientClifford.Pplus p) (f p • S4GrassmannConnection.covariant p u (fun q => (σ q : H4)) + (mvfderiv (𝓡 4) f p u) • (σ p : H4)) = f p • S4GrassmannConnection.act (S4AmbientClifford.Pplus p) (S4GrassmannConnection.covariant p u (fun q => (σ q : H4))) + (mvfderiv (𝓡 4) f p u) • (σ p : H4)
    rw [act_add_vector, act_smul_real_vector, act_smul_real_vector]
    rw [show S4GrassmannConnection.act (S4AmbientClifford.Pplus p) (σ p : H4) = (σ p : H4) from (σ p).property]



private def nativeDerivativeLinearMinus (σ : (q : S4) → NativeMinus q) (p : S4) : TangentSpace (𝓡 4) p →ₗ[ℝ] NativeMinus p where
  toFun u := ⟨S4GrassmannConnection.act (S4AmbientClifford.Pminus p) (S4GrassmannConnection.covariant p u (fun q => (σ q : H4))), by
    change S4ProjectorFrames.pact (S4AmbientClifford.Pminus p) (S4GrassmannConnection.act (S4AmbientClifford.Pminus p) (S4GrassmannConnection.covariant p u (fun q => (σ q : H4)))) = _
    simp only [S4ProjectorFrames.pact, S4GrassmannConnection.act, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, (S4AmbientClifford.chirality_projectors p).2.1]⟩
  map_add' u v := by
    apply Subtype.ext
    simp [covariant_tangent_add, S4GrassmannConnection.act, Matrix.mulVec_add]
  map_smul' r u := by
    apply Subtype.ext
    simp [covariant_tangent_smul, S4GrassmannConnection.act, Matrix.mulVec_smul]

private theorem ambient_mdiff_Minus (σ : (q : S4) → NativeMinus q) (p : S4)
    (hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ,H4) (fun q : S4 => (σ q : H4)) p := by
  have he : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H4))
      ((S4NativeSpinBundles.nativeEmbedding S4AmbientClifford.Pminus) ∘ (fun q : S4 => Bundle.TotalSpace.mk' H2 q (σ q))) p := by
    exact (S4NativeSpinBundles.nativeMinus_embedding_smooth.mdifferentiableAt (x := Bundle.TotalSpace.mk' H2 p (σ p)) (by simp)).comp_of_eq p hσ rfl
  simpa only [S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using he.snd

private theorem native_isCovariantDerivativeOnMinus :
  IsCovariantDerivativeOn H2 (fun (σ : (q : S4) → NativeMinus q) (p : S4) => (nativeDerivativeLinearMinus σ p).toContinuousLinearMap) Set.univ := by
  constructor
  · intro σ τ p hσ hτ hp
    apply ContinuousLinearMap.ext
    intro u
    apply Subtype.ext
    change S4GrassmannConnection.act (S4AmbientClifford.Pminus p) (S4GrassmannConnection.covariant p u ((fun q => (σ q : H4)) + (fun q => (τ q : H4)))) = _
    rw [covariant_add_ambient _ _ p u (ambient_mdiff_Minus σ p hσ) (ambient_mdiff_Minus τ p hτ)]
    change S4GrassmannConnection.act (S4AmbientClifford.Pminus p) (_ + _) = S4GrassmannConnection.act (S4AmbientClifford.Pminus p) _ + S4GrassmannConnection.act (S4AmbientClifford.Pminus p) _
    exact act_add_vector _ _ _
  · intro σ f p hσ hf hp
    apply ContinuousLinearMap.ext
    intro u
    apply Subtype.ext
    change S4GrassmannConnection.act (S4AmbientClifford.Pminus p) (S4GrassmannConnection.covariant p u (f • (fun q => (σ q : H4)))) = _
    rw [covariant_real_smul f _ p u hf (ambient_mdiff_Minus σ p hσ)]
    change S4GrassmannConnection.act (S4AmbientClifford.Pminus p) (f p • S4GrassmannConnection.covariant p u (fun q => (σ q : H4)) + (mvfderiv (𝓡 4) f p u) • (σ p : H4)) = f p • S4GrassmannConnection.act (S4AmbientClifford.Pminus p) (S4GrassmannConnection.covariant p u (fun q => (σ q : H4))) + (mvfderiv (𝓡 4) f p u) • (σ p : H4)
    rw [act_add_vector, act_smul_real_vector, act_smul_real_vector]
    rw [show S4GrassmannConnection.act (S4AmbientClifford.Pminus p) (σ p : H4) = (σ p : H4) from (σ p).property]


def spinConnectionPlus : CovariantDerivative (𝓡 4) H2 NativePlus :=
 { toFun := fun σ p => (nativeDerivativeLinearPlus σ p).toContinuousLinearMap, isCovariantDerivativeOnUniv := native_isCovariantDerivativeOnPlus }

private theorem spinConnectionPlus_constructor_value :
 spinConnectionPlus = ({ toFun := fun σ p => (nativeDerivativeLinearPlus σ p).toContinuousLinearMap, isCovariantDerivativeOnUniv := native_isCovariantDerivativeOnPlus } : CovariantDerivative (𝓡 4) H2 NativePlus) := by
 rfl

def spinConnectionMinus : CovariantDerivative (𝓡 4) H2 NativeMinus :=
 { toFun := fun σ p => (nativeDerivativeLinearMinus σ p).toContinuousLinearMap, isCovariantDerivativeOnUniv := native_isCovariantDerivativeOnMinus }

private theorem spinConnectionMinus_constructor_value :
 spinConnectionMinus = ({ toFun := fun σ p => (nativeDerivativeLinearMinus σ p).toContinuousLinearMap, isCovariantDerivativeOnUniv := native_isCovariantDerivativeOnMinus } : CovariantDerivative (𝓡 4) H2 NativeMinus) := by
 rfl

theorem native_spin_data_values :
((fun (σ : (p : S4) → NativePlus p) (p : S4) (u : TangentSpace (𝓡 4) p) => (spinConnectionPlus σ p u : H4)) =
 (fun (σ : (p : S4) → NativePlus p) (p : S4) (u : TangentSpace (𝓡 4) p) => KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.act (KnotHolonomy.ProofExecution20261113.S4AmbientClifford.Pplus p) (KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.covariant p u (fun q : S4 => (σ q : H4))))) ∧
((fun (σ : (p : S4) → NativeMinus p) (p : S4) (u : TangentSpace (𝓡 4) p) => (spinConnectionMinus σ p u : H4)) =
 (fun (σ : (p : S4) → NativeMinus p) (p : S4) (u : TangentSpace (𝓡 4) p) => KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.act (KnotHolonomy.ProofExecution20261113.S4AmbientClifford.Pminus p) (KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.covariant p u (fun q : S4 => (σ q : H4))))) := by
  exact ⟨rfl, rfl⟩

theorem native_spin_local_agreement :
(∀ (σ : (q:S4) → NativePlus q) (p:S4), MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q:S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p → ∀ (u:TangentSpace (𝓡 4) p),
 (spinConnectionPlus σ p u : H4) = KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.covariant p u (fun q:S4 => (σ q:H4))) ∧
(∀ (σ : (q:S4) → NativeMinus q) (p:S4), MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q:S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p → ∀ (u:TangentSpace (𝓡 4) p),
 (spinConnectionMinus σ p u : H4) = KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.covariant p u (fun q:S4 => (σ q:H4))) := by
  constructor
  · intro σ p hσ u
    exact (S4GrassmannConnection.projector_preservation p u (fun q => (σ q : H4)) (ambient_mdiff_Plus σ p hσ)).1 (fun q => (σ q).property)
  · intro σ p hσ u
    exact (S4GrassmannConnection.projector_preservation p u (fun q => (σ q : H4)) (ambient_mdiff_Minus σ p hσ)).2 (fun q => (σ q).property)

theorem native_spin_B120_agreement :
(∀ (s : KnotHolonomy.ProofExecution20261113.S4NativeSpinConnection.SecPlus) (p:S4) (u:TangentSpace (𝓡 4) p),
 spinConnectionPlus (fun q:S4 => s q) p u = KnotHolonomy.ProofExecution20261113.S4NativeSpinConnection.nativeCovariantPlus s p u) ∧
(∀ (s : KnotHolonomy.ProofExecution20261113.S4NativeSpinConnection.SecMinus) (p:S4) (u:TangentSpace (𝓡 4) p),
 spinConnectionMinus (fun q:S4 => s q) p u = KnotHolonomy.ProofExecution20261113.S4NativeSpinConnection.nativeCovariantMinus s p u) := by
  constructor
  · intro s p u
    apply Subtype.ext
    change S4GrassmannConnection.act (S4AmbientClifford.Pplus p) (S4GrassmannConnection.covariant p u (fun q => (s q : H4))) = _
    exact (S4GrassmannConnection.projector_preservation p u (fun q => (s q : H4)) ((S4NativeSpinConnection.native_ambient_smooth.1 s).mdifferentiableAt (x := p) (by simp))).1 (fun q => (s q).property)
  · intro s p u
    apply Subtype.ext
    change S4GrassmannConnection.act (S4AmbientClifford.Pminus p) (S4GrassmannConnection.covariant p u (fun q => (s q : H4))) = _
    exact (S4GrassmannConnection.projector_preservation p u (fun q => (s q : H4)) ((S4NativeSpinConnection.native_ambient_smooth.2 s).mdifferentiableAt (x := p) (by simp))).2 (fun q => (s q).property)

theorem native_spin_local_add :
(∀ (σ τ : (q:S4) → NativePlus q) (p:S4), MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q:S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p → MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q:S4 => Bundle.TotalSpace.mk' H2 q (τ q)) p →
 spinConnectionPlus (σ+τ) p = spinConnectionPlus σ p + spinConnectionPlus τ p) ∧
(∀ (σ τ : (q:S4) → NativeMinus q) (p:S4), MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q:S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p → MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q:S4 => Bundle.TotalSpace.mk' H2 q (τ q)) p →
 spinConnectionMinus (σ+τ) p = spinConnectionMinus σ p + spinConnectionMinus τ p) := by
  constructor
  · intro σ τ p hσ hτ
    exact spinConnectionPlus.isCovariantDerivativeOnUniv.add hσ hτ
  · intro σ τ p hσ hτ
    exact spinConnectionMinus.isCovariantDerivativeOnUniv.add hσ hτ

theorem native_spin_local_real_leibniz :
(∀ (σ : (q:S4) → NativePlus q) (f:S4→ℝ) (p:S4), MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q:S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p → MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) f p →
 spinConnectionPlus (f • σ) p = f p • spinConnectionPlus σ p + (mvfderiv (𝓡 4) f p).smulRight (σ p)) ∧
(∀ (σ : (q:S4) → NativeMinus q) (f:S4→ℝ) (p:S4), MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q:S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p → MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) f p →
 spinConnectionMinus (f • σ) p = f p • spinConnectionMinus σ p + (mvfderiv (𝓡 4) f p).smulRight (σ p)) := by
  constructor
  · intro σ f p hσ hf
    exact spinConnectionPlus.isCovariantDerivativeOnUniv.leibniz hσ hf
  · intro σ f p hσ hf
    exact spinConnectionMinus.isCovariantDerivativeOnUniv.leibniz hσ hf

theorem native_spin_local_complex_constant :
(∀ (σ : (q:S4) → NativePlus q) (p:S4), MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q:S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p → ∀ (c:ℂ) (u:TangentSpace (𝓡 4) p),
 spinConnectionPlus (c • σ) p u = c • spinConnectionPlus σ p u) ∧
(∀ (σ : (q:S4) → NativeMinus q) (p:S4), MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) (fun q:S4 => Bundle.TotalSpace.mk' H2 q (σ q)) p → ∀ (c:ℂ) (u:TangentSpace (𝓡 4) p),
 spinConnectionMinus (c • σ) p u = c • spinConnectionMinus σ p u) := by
  constructor
  · intro σ p hσ c u
    apply Subtype.ext
    change S4GrassmannConnection.act (S4AmbientClifford.Pplus p) (S4GrassmannConnection.covariant p u (fun q => c • (σ q : H4))) = _
    have h := covariant_complex_smul (fun _ : S4 => c) (fun q => (σ q : H4)) p u (mdifferentiableAt_const) (ambient_mdiff_Plus σ p hσ)
    simp only [mvfderiv_const, ContinuousLinearMap.zero_apply, zero_smul, zero_add] at h
    rw [h, act_smul_complex]
    rfl
  · intro σ p hσ c u
    apply Subtype.ext
    change S4GrassmannConnection.act (S4AmbientClifford.Pminus p) (S4GrassmannConnection.covariant p u (fun q => c • (σ q : H4))) = _
    have h := covariant_complex_smul (fun _ : S4 => c) (fun q => (σ q : H4)) p u (mdifferentiableAt_const) (ambient_mdiff_Minus σ p hσ)
    simp only [mvfderiv_const, ContinuousLinearMap.zero_apply, zero_smul, zero_add] at h
    rw [h, act_smul_complex]
    rfl

end KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantDerivative

#eval IO.eprintln "B137_SOURCE_EOF"
