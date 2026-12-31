import KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
import KnotHolonomy.ProofExecution20261113.S4GrassmannConnection
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open Set Function Bundle Manifold Topology Filter Module
open scoped Manifold Matrix ComplexConjugate ContDiff Matrix.Norms.Elementwise InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4NativeSpinConnection

abbrev S4 := KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.S4
abbrev H2 := KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.H2
abbrev H4 := KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.H4
abbrev NativePlus := KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.NativePlus
abbrev NativeMinus := KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.NativeMinus
abbrev SecPlus := ContMDiffSection (𝓡 4) H2 ∞ NativePlus
abbrev SecMinus := ContMDiffSection (𝓡 4) H2 ∞ NativeMinus

def nativeCovariantPlus : SecPlus → (p : S4) → TangentSpace (𝓡 4) p → NativePlus p :=
fun (s : SecPlus) (p : S4) (u : TangentSpace (𝓡 4) p) =>
  (⟨KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.covariant p u (fun (q : S4) => (s q : H4)), by
    have hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) (fun (q : S4) => (s q : H4)) p := by
      simpa only [KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using
        (((KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.nativePlus_embedding_smooth.comp s.contMDiff).snd).mdifferentiableAt (x := p) (by simp))
    exact (KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.projector_preservation p u
      (fun (q : S4) => (s q : H4)) hψ).1 (fun (q : S4) => (s q).property)⟩ : NativePlus p)

def nativeCovariantMinus : SecMinus → (p : S4) → TangentSpace (𝓡 4) p → NativeMinus p :=
fun (s : SecMinus) (p : S4) (u : TangentSpace (𝓡 4) p) =>
  (⟨KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.covariant p u (fun (q : S4) => (s q : H4)), by
    have hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) (fun (q : S4) => (s q : H4)) p := by
      simpa only [KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using
        (((KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.nativeMinus_embedding_smooth.comp s.contMDiff).snd).mdifferentiableAt (x := p) (by simp))
    exact (KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.projector_preservation p u
      (fun (q : S4) => (s q : H4)) hψ).2 (fun (q : S4) => (s q).property)⟩ : NativeMinus p)

theorem native_ambient_smooth :
(∀ (s : SecPlus), ContMDiff (𝓡 4) 𝓘(ℝ, H4) ∞ (fun (q : S4) => (s q : H4))) ∧
(∀ (s : SecMinus), ContMDiff (𝓡 4) 𝓘(ℝ, H4) ∞ (fun (q : S4) => (s q : H4)))  := by
  constructor
  · intro s
    simpa only [KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using
      ((KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.nativePlus_embedding_smooth.comp s.contMDiff).snd)
  · intro s
    simpa only [KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using
      ((KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.nativeMinus_embedding_smooth.comp s.contMDiff).snd)

theorem native_covariant_values :
((fun (s : SecPlus) (p : S4) (u : TangentSpace (𝓡 4) p) => (nativeCovariantPlus s p u : H4)) =
 (fun (s : SecPlus) (p : S4) (u : TangentSpace (𝓡 4) p) =>
   KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.covariant p u (fun (q : S4) => (s q : H4)))) ∧
((fun (s : SecMinus) (p : S4) (u : TangentSpace (𝓡 4) p) => (nativeCovariantMinus s p u : H4)) =
 (fun (s : SecMinus) (p : S4) (u : TangentSpace (𝓡 4) p) =>
   KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.covariant p u (fun (q : S4) => (s q : H4)))) := by
  exact ⟨rfl, rfl⟩

-- Local adjoint identity for the actual ambient action.
private theorem act_inner_adjoint (A : S4GrassmannConnection.M) (x y : H4) :
    inner ℂ (S4GrassmannConnection.act A x) y =
      inner ℂ x (S4GrassmannConnection.act Aᴴ y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, S4GrassmannConnection.act,
    WithLp.ofLp_toLp, Matrix.star_mulVec]
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]


-- Local real-linear realization of the actual ambient gamma map.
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

-- Hermitian derivative candidate; diagnostic required.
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

-- Derived Leibniz candidate for the fixed actual ambient connection.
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

-- Metric compatibility candidate for the fixed actual ambient connection.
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

theorem native_connection_linear :
(∀ (s t : SecPlus) (p : S4) (u v : TangentSpace (𝓡 4) p) (r : ℝ),
 nativeCovariantPlus (s + t) p u = nativeCovariantPlus s p u + nativeCovariantPlus t p u ∧
 nativeCovariantPlus s p (u + v) = nativeCovariantPlus s p u + nativeCovariantPlus s p v ∧
 nativeCovariantPlus s p (r • u) = r • nativeCovariantPlus s p u) ∧
(∀ (s t : SecMinus) (p : S4) (u v : TangentSpace (𝓡 4) p) (r : ℝ),
 nativeCovariantMinus (s + t) p u = nativeCovariantMinus s p u + nativeCovariantMinus t p u ∧
 nativeCovariantMinus s p (u + v) = nativeCovariantMinus s p u + nativeCovariantMinus s p v ∧
 nativeCovariantMinus s p (r • u) = r • nativeCovariantMinus s p u) := by
  constructor
  · intro s t p u v r
    have hs := ((native_ambient_smooth.1 s).mdifferentiableAt (x := p) (by simp))
    have ht := ((native_ambient_smooth.1 t).mdifferentiableAt (x := p) (by simp))
    refine ⟨?_, ?_, ?_⟩
    · apply Subtype.ext
      change S4GrassmannConnection.covariant p u ((fun q => (s q : H4)) + (fun q => (t q : H4))) =
        S4GrassmannConnection.covariant p u (fun q => (s q : H4)) +
          S4GrassmannConnection.covariant p u (fun q => (t q : H4))
      exact covariant_add_ambient (fun q => (s q : H4)) (fun q => (t q : H4)) p u hs ht
    · apply Subtype.ext
      exact covariant_tangent_add (fun q => (s q : H4)) p u v
    · apply Subtype.ext
      exact covariant_tangent_smul (fun q => (s q : H4)) p u r
  · intro s t p u v r
    have hs := ((native_ambient_smooth.2 s).mdifferentiableAt (x := p) (by simp))
    have ht := ((native_ambient_smooth.2 t).mdifferentiableAt (x := p) (by simp))
    refine ⟨?_, ?_, ?_⟩
    · apply Subtype.ext
      change S4GrassmannConnection.covariant p u ((fun q => (s q : H4)) + (fun q => (t q : H4))) =
        S4GrassmannConnection.covariant p u (fun q => (s q : H4)) +
          S4GrassmannConnection.covariant p u (fun q => (t q : H4))
      exact covariant_add_ambient (fun q => (s q : H4)) (fun q => (t q : H4)) p u hs ht
    · apply Subtype.ext
      exact covariant_tangent_add (fun q => (s q : H4)) p u v
    · apply Subtype.ext
      exact covariant_tangent_smul (fun q => (s q : H4)) p u r

private def complexSmulPlus (f : S4 → ℂ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f) (s : SecPlus) : SecPlus := by
  refine ⟨fun q => f q • s q, ?_⟩
  intro x
  rw [← contMDiffWithinAt_univ]
  have hs := (s.contMDiff x).contMDiffWithinAt (s := Set.univ)
  rw [Bundle.contMDiffWithinAt_section] at hs ⊢
  set e := trivializationAt H2 NativePlus x
  have hscale := (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := H2) (n := ∞)).comp_contMDiffWithinAt
    ((hf x).contMDiffWithinAt.prodMk_space hs)
  refine hscale.congr_of_eventuallyEq ?_ ?_
  · apply eventually_of_mem (U := e.baseSet)
    · exact mem_nhdsWithin_of_mem_nhds
        (e.open_baseSet.mem_nhds <| mem_baseSet_trivializationAt H2 NativePlus x)
    · intro y hy
      apply (e.linear ℂ hy).2
  · apply (e.linear ℂ (FiberBundle.mem_baseSet_trivializationAt' x)).2

private def complexSmulMinus (f : S4 → ℂ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f) (s : SecMinus) : SecMinus := by
  refine ⟨fun q => f q • s q, ?_⟩
  intro x
  rw [← contMDiffWithinAt_univ]
  have hs := (s.contMDiff x).contMDiffWithinAt (s := Set.univ)
  rw [Bundle.contMDiffWithinAt_section] at hs ⊢
  set e := trivializationAt H2 NativeMinus x
  have hscale := (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := H2) (n := ∞)).comp_contMDiffWithinAt
    ((hf x).contMDiffWithinAt.prodMk_space hs)
  refine hscale.congr_of_eventuallyEq ?_ ?_
  · apply eventually_of_mem (U := e.baseSet)
    · exact mem_nhdsWithin_of_mem_nhds
        (e.open_baseSet.mem_nhds <| mem_baseSet_trivializationAt H2 NativeMinus x)
    · intro y hy
      apply (e.linear ℂ hy).2
  · apply (e.linear ℂ (FiberBundle.mem_baseSet_trivializationAt' x)).2

theorem native_connection_leibniz :
(∀ (f : S4 → ℂ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f) (s : SecPlus),
 ∃ (t : SecPlus),
   (∀ (q : S4), t q = f q • s q) ∧
   (∀ (p : S4) (u : TangentSpace (𝓡 4) p),
     nativeCovariantPlus t p u =
       (mvfderiv (𝓡 4) f p u) • s p + f p • nativeCovariantPlus s p u)) ∧
(∀ (f : S4 → ℂ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f) (s : SecMinus),
 ∃ (t : SecMinus),
   (∀ (q : S4), t q = f q • s q) ∧
   (∀ (p : S4) (u : TangentSpace (𝓡 4) p),
     nativeCovariantMinus t p u =
       (mvfderiv (𝓡 4) f p u) • s p + f p • nativeCovariantMinus s p u)) := by
  constructor
  · intro f hf s
    refine ⟨complexSmulPlus f hf s, (fun q => rfl), ?_⟩
    intro p u
    have hs := ((native_ambient_smooth.1 s).mdifferentiableAt (x := p) (by simp))
    have hfp := hf.mdifferentiableAt (x := p) (by simp)
    apply Subtype.ext
    change S4GrassmannConnection.covariant p u (fun q => f q • (s q : H4)) =
      (mvfderiv (𝓡 4) f p u) • (s p : H4) +
        f p • S4GrassmannConnection.covariant p u (fun q => (s q : H4))
    exact covariant_complex_smul f (fun q => (s q : H4)) p u hfp hs
  · intro f hf s
    refine ⟨complexSmulMinus f hf s, (fun q => rfl), ?_⟩
    intro p u
    have hs := ((native_ambient_smooth.2 s).mdifferentiableAt (x := p) (by simp))
    have hfp := hf.mdifferentiableAt (x := p) (by simp)
    apply Subtype.ext
    change S4GrassmannConnection.covariant p u (fun q => f q • (s q : H4)) =
      (mvfderiv (𝓡 4) f p u) • (s p : H4) +
        f p • S4GrassmannConnection.covariant p u (fun q => (s q : H4))
    exact covariant_complex_smul f (fun q => (s q : H4)) p u hfp hs

theorem native_connection_metric :
(∀ (s t : SecPlus) (p : S4) (u : TangentSpace (𝓡 4) p),
 mvfderiv (𝓡 4) (fun (q : S4) => inner ℂ (s q : H4) (t q : H4)) p u =
   inner ℂ (nativeCovariantPlus s p u : H4) (t p : H4) +
   inner ℂ (s p : H4) (nativeCovariantPlus t p u : H4)) ∧
(∀ (s t : SecMinus) (p : S4) (u : TangentSpace (𝓡 4) p),
 mvfderiv (𝓡 4) (fun (q : S4) => inner ℂ (s q : H4) (t q : H4)) p u =
   inner ℂ (nativeCovariantMinus s p u : H4) (t p : H4) +
   inner ℂ (s p : H4) (nativeCovariantMinus t p u : H4)) := by
  constructor
  · intro s t p u
    have hs := ((native_ambient_smooth.1 s).mdifferentiableAt (x := p) (by simp))
    have ht := ((native_ambient_smooth.1 t).mdifferentiableAt (x := p) (by simp))
    exact covariant_inner_metric (fun q => (s q : H4)) (fun q => (t q : H4)) p u hs ht
  · intro s t p u
    have hs := ((native_ambient_smooth.2 s).mdifferentiableAt (x := p) (by simp))
    have ht := ((native_ambient_smooth.2 t).mdifferentiableAt (x := p) (by simp))
    exact covariant_inner_metric (fun q => (s q : H4)) (fun q => (t q : H4)) p u hs ht

end KnotHolonomy.ProofExecution20261113.S4NativeSpinConnection
