import KnotHolonomy.ProofExecution20261113.S4NativeClifford
import Mathlib.Analysis.Matrix.Normed

/-! B112 R1 draft. The first R0 run failed; this representation revision has not been Lean-checked. -/
noncomputable section
open scoped BigOperators InnerProductSpace Manifold ContDiff Matrix ComplexConjugate Matrix.Norms.Elementwise
open Module
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4GrassmannConnection

abbrev E5 := S4StereographicMetric.E5
abbrev S4 := S4StereographicMetric.S4
abbrev I4 := Fin 2 ⊕ Fin 2
abbrev M := Matrix I4 I4 ℂ
abbrev H4 := EuclideanSpace ℂ I4

local instance : ChartedSpace M M := chartedSpaceSelf M

run_cmd do let err ← IO.getStderr; err.putStrLn "B112:DATA:NOT_PASS"; err.flush

def act (m : M) (z : H4) : H4 := WithLp.toLp 2 (m *ᵥ WithLp.ofLp z)

def connectionForm (p : S4) (u : TangentSpace (𝓡 4) p) : M :=
  (1 / 2 : ℂ) • S4NativeClifford.nativeClifford p u

def covariant (p : S4) (u : TangentSpace (𝓡 4) p) (ψ : S4 → H4) : H4 :=
  NormedSpace.fromTangentSpace (ψ p) ((mfderiv (𝓡 4) 𝓘(ℝ, H4) ψ p) u) + act (connectionForm p u) (ψ p)

theorem data_full_values :
    act = (fun (m : M) (z : H4) => WithLp.toLp 2 (m *ᵥ WithLp.ofLp z)) ∧
    connectionForm = (fun (p : S4) (u : TangentSpace (𝓡 4) p) =>
      (1 / 2 : ℂ) • S4NativeClifford.nativeClifford p u) ∧
    covariant = (fun (p : S4) (u : TangentSpace (𝓡 4) p) (ψ : S4 → H4) =>
      NormedSpace.fromTangentSpace (ψ p) ((mfderiv (𝓡 4) 𝓘(ℝ, H4) ψ p) u) + act (connectionForm p u) (ψ p)) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Real-linear ambient gamma map, with exactly the B92 matrix value. -/
private def gammaLinear : E5 →ₗ[ℝ] M where
  toFun := S4AmbientClifford.G
  map_add' x y := by
    simp [S4AmbientClifford.G, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [S4AmbientClifford.G, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ext j k
    simp [Complex.real_smul, Complex.ofReal_mul]

private def gammaCLM : E5 →L[ℝ] M := gammaLinear.toContinuousLinearMap

private theorem gammaCLM_apply (x : E5) : gammaCLM x = S4AmbientClifford.G x := rfl

/-- Differentiation of the actual ambient gamma map along the actual sphere. -/
theorem gamma_sphere_derivative (p : S4) (u : TangentSpace (𝓡 4) p) :
    NormedSpace.fromTangentSpace (S4AmbientClifford.G (p : E5))
      ((mfderiv (𝓡 4) 𝓘(ℝ, M)
        (fun q : S4 => S4AmbientClifford.G (q : E5)) p) u) =
      S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u) := by
  have hco := (contMDiff_coe_sphere (E := E5) (n := 4) (m := ∞)).mdifferentiableAt
    (x := p) (by simp)
  have hG : MDifferentiableAt 𝓘(ℝ, E5) 𝓘(ℝ, M) gammaCLM (p : E5) :=
    (gammaCLM.contDiff.contMDiff : ContMDiff 𝓘(ℝ, E5) 𝓘(ℝ, M) ∞ gammaCLM).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply (I' := 𝓡 4) (I := 𝓘(ℝ, E5)) p hG hco u
  simpa [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
    gammaCLM_apply, S4OutwardNativeOrientation.ambientColumn, Function.comp_def] using h

run_cmd do let err ← IO.getStderr; err.putStrLn "B112:GAMMA:NOT_PASS"; err.flush
/-- The actual C⁴ matrix action as real continuous linear maps. -/
private def actLinear (m : M) : H4 →ₗ[ℝ] H4 where
  toFun := act m
  map_add' x y := by
    ext i
    simp [act, Matrix.mulVec_add]
  map_smul' r x := by
    ext i
    simp [act, Matrix.mulVec_smul, smul_eq_mul, mul_comm]

private def actCLM (m : M) : H4 →L[ℝ] H4 := (actLinear m).toContinuousLinearMap

private def actionLinear : M →ₗ[ℝ] (H4 →L[ℝ] H4) where
  toFun := actCLM
  map_add' m n := by
    ext z i
    simp [actCLM, actLinear, act, Matrix.add_mulVec]
  map_smul' r m := by
    ext z i
    simp [actCLM, actLinear, act, Matrix.smul_mulVec, smul_eq_mul, mul_comm]

private def actionCLM : M →L[ℝ] (H4 →L[ℝ] H4) := actionLinear.toContinuousLinearMap

private theorem actionCLM_apply (m : M) (z : H4) : actionCLM m z = act m z := rfl

/-- Actual matrix-vector differentiation, not a supplied section hypothesis. -/
private theorem act_derivative (F : S4 → M) (ψ : S4 → H4) (p : S4)
    (u : TangentSpace (𝓡 4) p)
    (hF : MDifferentiableAt (𝓡 4) 𝓘(ℝ, M) F p)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) ψ p) :
    NormedSpace.fromTangentSpace (act (F p) (ψ p))
      ((mfderiv (𝓡 4) 𝓘(ℝ, H4) (fun q => act (F q) (ψ q)) p) u) =
      act (NormedSpace.fromTangentSpace (F p) ((mfderiv (𝓡 4) 𝓘(ℝ, M) F p) u)) (ψ p) +
        act (F p) (NormedSpace.fromTangentSpace (ψ p) ((mfderiv (𝓡 4) 𝓘(ℝ, H4) ψ p) u)) := by
  have hA : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4 →L[ℝ] H4)
      (fun q => actionCLM (F q)) p :=
    ((actionCLM.contDiff.contMDiff : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, H4 →L[ℝ] H4) ∞ actionCLM).mdifferentiableAt (by simp)).comp p hF
  have hD := hA.hasMFDerivAt
  have hψD := hψ.hasMFDerivAt
  let dA : TangentSpace (𝓡 4) p →L[ℝ] (H4 →L[ℝ] H4) :=
    (NormedSpace.fromTangentSpace (actionCLM (F p))).toContinuousLinearMap ∘L
      (mfderiv (𝓡 4) 𝓘(ℝ, H4 →L[ℝ] H4) (fun q => actionCLM (F q)) p)
  let dψ : TangentSpace (𝓡 4) p →L[ℝ] H4 :=
    (NormedSpace.fromTangentSpace (ψ p)).toContinuousLinearMap ∘L
      (mfderiv (𝓡 4) 𝓘(ℝ, H4) ψ p)
  have hp : HasMFDerivAt (𝓡 4) 𝓘(ℝ, H4)
      (fun q => actionCLM (F q) (ψ q)) p
      ((NormedSpace.fromTangentSpace (actionCLM (F p) (ψ p))).symm.toContinuousLinearMap ∘L
        ((actionCLM (F p)).comp dψ + (ContinuousLinearMap.apply ℝ H4 (ψ p)).comp dA)) := by
    exact ⟨hD.1.clm_apply hψD.1, by simpa [dA, dψ] using! hD.2.clm_apply hψD.2⟩
  have hc := mvfderiv_comp_apply (I' := 𝓡 4) (I := 𝓘(ℝ, M)) p
    ((actionCLM.contDiff.contMDiff : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, H4 →L[ℝ] H4) ∞ actionCLM).mdifferentiableAt (by simp)) hF u
  have hc' : dA u = actionCLM (NormedSpace.fromTangentSpace (F p)
      ((mfderiv (𝓡 4) 𝓘(ℝ, M) F p) u)) := by
    simpa [dA, mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, Function.comp_def] using hc
  have hval := congrArg (fun d => NormedSpace.fromTangentSpace (actionCLM (F p) (ψ p)) (d u)) hp.mfderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.coe_coe, map_add, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.apply_apply] at hval
  simpa [actionCLM_apply, dψ, hc', add_comm] using hval

/-- Pointwise skew-Hermiticity of the actual connection matrix. -/
theorem connectionForm_skew (p : S4) (u : TangentSpace (𝓡 4) p) :
    (connectionForm p u)ᴴ = -connectionForm p u := by
  have h := (S4NativeClifford.native_clifford_contract.2.1 p u u).2.1
  simp [connectionForm, Matrix.conjTranspose_smul, h]

/-- The pointwise grading parallelism identity, before differentiating G. -/
theorem connectionForm_grading (p : S4) (u : TangentSpace (𝓡 4) p) :
    S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u) +
      (connectionForm p u * S4AmbientClifford.G (p : E5) -
       S4AmbientClifford.G (p : E5) * connectionForm p u) = 0 := by
  let a := S4AmbientClifford.G (p : E5)
  let b := S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u)
  have hs : a * a = 1 := (S4AmbientClifford.ambient_clifford.2.2 p).1
  have hg : a * (a * b) = -((a * b) * a) := by
    simpa [a, b, S4NativeClifford.nativeClifford] using
      (S4NativeClifford.native_clifford_contract.2.1 p u u).2.2.1
  have hg' : (a * b) * a = -b := by
    have h : a * (a * b) = b := by rw [← mul_assoc, hs, one_mul]
    rw [h] at hg
    have hn := congrArg Neg.neg hg
    simpa using hn.symm
  change b + ((1 / 2 : ℂ) • (a * b) * a - a * ((1 / 2 : ℂ) • (a * b))) = 0
  simp only [smul_mul_assoc, mul_smul_comm, hg', ← mul_assoc, hs, one_mul]
  first | module
private theorem gamma_sphere_mdifferentiable (p : S4) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, M) (fun q : S4 => S4AmbientClifford.G (q : E5)) p := by
  have hc := (contMDiff_coe_sphere (E := E5) (n := 4) (m := ∞)).mdifferentiableAt
    (x := p) (by simp)
  exact ((gammaCLM.contDiff.contMDiff : ContMDiff 𝓘(ℝ, E5) 𝓘(ℝ, M) ∞ gammaCLM).mdifferentiableAt (by simp)).comp p hc

private theorem projector_mdifferentiable (p : S4) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, M) S4AmbientClifford.Pplus p ∧
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, M) S4AmbientClifford.Pminus p := by
  have h := gamma_sphere_mdifferentiable p
  constructor
  · convert ((mdifferentiableAt_const.add h).const_smul (1 / 2 : ℝ)) using 1 <;> try rfl
    funext q; ext i j
    simp [S4AmbientClifford.Pplus, Complex.real_smul] <;> ring
  · convert ((mdifferentiableAt_const.sub h).const_smul (1 / 2 : ℝ)) using 1 <;> try rfl
    funext q; ext i j
    simp [S4AmbientClifford.Pminus, Complex.real_smul] <;> ring

private theorem projector_plus_affine :
    S4AmbientClifford.Pplus = (1 / 2 : ℝ) •
      ((fun _ : S4 => (1 : M)) + (fun q : S4 => S4AmbientClifford.G (q : E5))) := by
  funext q; ext i j
  simp [S4AmbientClifford.Pplus, Complex.real_smul] <;> ring

private theorem projector_minus_affine :
    S4AmbientClifford.Pminus = (1 / 2 : ℝ) •
      ((fun _ : S4 => (1 : M)) - (fun q : S4 => S4AmbientClifford.G (q : E5))) := by
  funext q; ext i j
  simp [S4AmbientClifford.Pminus, Complex.real_smul] <;> ring

private theorem affine_plus_generic (f : S4 → M) (p : S4) (u : TangentSpace (𝓡 4) p)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, M) f p) :
    NormedSpace.fromTangentSpace (((1 / 2 : ℝ) • ((fun _ : S4 => (1 : M)) + f)) p)
      ((mfderiv (𝓡 4) 𝓘(ℝ, M) ((1 / 2 : ℝ) • ((fun _ : S4 => (1 : M)) + f)) p) u) =
    (1 / 2 : ℝ) • NormedSpace.fromTangentSpace (f p) ((mfderiv (𝓡 4) 𝓘(ℝ, M) f p) u) := by
  rw [const_smul_mfderiv (mdifferentiableAt_const.add hf), mfderiv_add mdifferentiableAt_const hf]
  simp only [mfderiv_const, zero_add, ContinuousLinearMap.smul_apply, map_smul]
  all_goals rfl

private theorem real_half_complex_half (m : M) : (1 / 2 : ℝ) • m = (1 / 2 : ℂ) • m := by
  ext i j
  simp [Complex.real_smul]

private theorem affine_minus_generic (f : S4 → M) (p : S4) (u : TangentSpace (𝓡 4) p)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, M) f p) :
    NormedSpace.fromTangentSpace (((1 / 2 : ℝ) • ((fun _ : S4 => (1 : M)) - f)) p)
      ((mfderiv (𝓡 4) 𝓘(ℝ, M) ((1 / 2 : ℝ) • ((fun _ : S4 => (1 : M)) - f)) p) u) =
    -((1 / 2 : ℝ) • NormedSpace.fromTangentSpace (f p) ((mfderiv (𝓡 4) 𝓘(ℝ, M) f p) u)) := by
  rw [const_smul_mfderiv (mdifferentiableAt_const.sub hf), mfderiv_sub mdifferentiableAt_const hf]
  simp only [mfderiv_const, zero_sub, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply, map_smul, map_neg, smul_neg]
  all_goals rfl

private theorem projector_plus_transport (p : S4) (u : TangentSpace (𝓡 4) p) :
    NormedSpace.fromTangentSpace (S4AmbientClifford.Pplus p)
      ((mfderiv (𝓡 4) 𝓘(ℝ, M) S4AmbientClifford.Pplus p) u) =
    NormedSpace.fromTangentSpace ((((1 / 2 : ℝ) • ((fun _ : S4 => (1 : M)) + (fun q : S4 => S4AmbientClifford.G (q : E5))))) p) ((mfderiv (𝓡 4) 𝓘(ℝ, M) ((1 / 2 : ℝ) • ((fun _ : S4 => (1 : M)) + (fun q : S4 => S4AmbientClifford.G (q : E5)))) p) u) := by
  rw [projector_plus_affine]

private theorem projector_plus_affine_derivative (p : S4) (u : TangentSpace (𝓡 4) p) :
    NormedSpace.fromTangentSpace ((((1 / 2 : ℝ) • ((fun _ : S4 => (1 : M)) + (fun q : S4 => S4AmbientClifford.G (q : E5))))) p) ((mfderiv (𝓡 4) 𝓘(ℝ, M) ((1 / 2 : ℝ) • ((fun _ : S4 => (1 : M)) + (fun q : S4 => S4AmbientClifford.G (q : E5)))) p) u) = (1 / 2 : ℂ) • S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u) := by
  rw [affine_plus_generic _ p u (gamma_sphere_mdifferentiable p),
    gamma_sphere_derivative p u, real_half_complex_half]

private theorem projector_plus_derivative (p : S4) (u : TangentSpace (𝓡 4) p) :
    NormedSpace.fromTangentSpace (S4AmbientClifford.Pplus p)
      ((mfderiv (𝓡 4) 𝓘(ℝ, M) S4AmbientClifford.Pplus p) u) =
      (1 / 2 : ℂ) • S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u) :=
  (projector_plus_transport p u).trans (projector_plus_affine_derivative p u)

private theorem projector_minus_transport (p : S4) (u : TangentSpace (𝓡 4) p) :
    NormedSpace.fromTangentSpace (S4AmbientClifford.Pminus p)
      ((mfderiv (𝓡 4) 𝓘(ℝ, M) S4AmbientClifford.Pminus p) u) =
    NormedSpace.fromTangentSpace ((((1 / 2 : ℝ) • ((fun _ : S4 => (1 : M)) - (fun q : S4 => S4AmbientClifford.G (q : E5))))) p) ((mfderiv (𝓡 4) 𝓘(ℝ, M) ((1 / 2 : ℝ) • ((fun _ : S4 => (1 : M)) - (fun q : S4 => S4AmbientClifford.G (q : E5)))) p) u) := by
  rw [projector_minus_affine]

private theorem projector_minus_affine_derivative (p : S4) (u : TangentSpace (𝓡 4) p) :
    NormedSpace.fromTangentSpace ((((1 / 2 : ℝ) • ((fun _ : S4 => (1 : M)) - (fun q : S4 => S4AmbientClifford.G (q : E5))))) p) ((mfderiv (𝓡 4) 𝓘(ℝ, M) ((1 / 2 : ℝ) • ((fun _ : S4 => (1 : M)) - (fun q : S4 => S4AmbientClifford.G (q : E5)))) p) u) = -(1 / 2 : ℂ) • S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u) := by
  rw [affine_minus_generic _ p u (gamma_sphere_mdifferentiable p),
    gamma_sphere_derivative p u, real_half_complex_half]
  simp only [neg_smul]

private theorem projector_minus_derivative (p : S4) (u : TangentSpace (𝓡 4) p) :
    NormedSpace.fromTangentSpace (S4AmbientClifford.Pminus p)
      ((mfderiv (𝓡 4) 𝓘(ℝ, M) S4AmbientClifford.Pminus p) u) =
      -(1 / 2 : ℂ) • S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u) :=
  (projector_minus_transport p u).trans (projector_minus_affine_derivative p u)

/-- Both actual projectors have the derivatives fixed by the sphere inclusion. -/
theorem projector_derivative (p : S4) (u : TangentSpace (𝓡 4) p) :
    NormedSpace.fromTangentSpace (S4AmbientClifford.Pplus p)
      ((mfderiv (𝓡 4) 𝓘(ℝ, M) S4AmbientClifford.Pplus p) u) =
      (1 / 2 : ℂ) • S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u) ∧
    NormedSpace.fromTangentSpace (S4AmbientClifford.Pminus p)
      ((mfderiv (𝓡 4) 𝓘(ℝ, M) S4AmbientClifford.Pminus p) u) =
      -(1 / 2 : ℂ) • S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u) := by
  exact ⟨projector_plus_derivative p u, projector_minus_derivative p u⟩

private theorem act_add (m n : M) (z : H4) : act (m + n) z = act m z + act n z := by
  ext i
  simp [act, Matrix.add_mulVec]

private theorem act_mul (m n : M) (z : H4) : act (m * n) z = act m (act n z) := by
  ext i
  simp [act, Matrix.mulVec_mulVec]

private theorem act_zero (m : M) : act m 0 = 0 := by
  ext i
  simp [act]

private theorem act_one (z : H4) : act (1 : M) z = z := by
  ext i
  simp [act]

private theorem projector_connection_algebra (p : S4) (u : TangentSpace (𝓡 4) p) :
    S4AmbientClifford.Pplus p *
      ((1 / 2 : ℂ) • S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u)) +
    S4AmbientClifford.Pminus p *
      (-(1 / 2 : ℂ) • S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u)) =
    connectionForm p u := by
  simp [S4AmbientClifford.Pplus, S4AmbientClifford.Pminus, connectionForm,
    S4NativeClifford.nativeClifford, smul_mul_assoc, mul_smul_comm,
    add_mul, sub_mul, smul_smul]
  first | module
/-- Literal Grassmann splitting on the actual trivial C⁴ bundle. -/
theorem grassmann_splitting (p : S4) (u : TangentSpace (𝓡 4) p)
    (ψ : S4 → H4) (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) ψ p) :
    covariant p u ψ =
      act (S4AmbientClifford.Pplus p)
        (NormedSpace.fromTangentSpace (act (S4AmbientClifford.Pplus p) (ψ p))
          ((mfderiv (𝓡 4) 𝓘(ℝ, H4) (fun q => act (S4AmbientClifford.Pplus q) (ψ q)) p) u)) +
      act (S4AmbientClifford.Pminus p)
        (NormedSpace.fromTangentSpace (act (S4AmbientClifford.Pminus p) (ψ p))
          ((mfderiv (𝓡 4) 𝓘(ℝ, H4) (fun q => act (S4AmbientClifford.Pminus q) (ψ q)) p) u)) := by
  rw [act_derivative _ _ p u (projector_mdifferentiable p).1 hψ,
    act_derivative _ _ p u (projector_mdifferentiable p).2 hψ,
    (projector_derivative p u).1, (projector_derivative p u).2]
  have hv (m : M) (x y : H4) : act m (x + y) = act m x + act m y := by
    ext i; simp [act, Matrix.mulVec_add]
  simp only [covariant, hv, ← act_mul]
  have hP := S4AmbientClifford.chirality_projectors p
  rw [hP.1, hP.2.1]
  have htotal := projector_connection_algebra p u
  have hsum := hP.2.2.2.2.1
  have hact := congrArg (fun m : M => act m (ψ p)) htotal
  have hvec := congrArg (fun m : M => act m
    (NormedSpace.fromTangentSpace (ψ p) ((mfderiv (𝓡 4) 𝓘(ℝ, H4) ψ p) u))) hsum
  rw [act_add] at hact hvec
  rw [act_one] at hvec
  conv_lhs => rw [← hvec, ← hact]
  abel

/-- Global projector sections stay in the same actual projector range. -/
theorem projector_preservation (p : S4) (u : TangentSpace (𝓡 4) p)
    (ψ : S4 → H4) (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) ψ p) :
    ((∀ q : S4, act (S4AmbientClifford.Pplus q) (ψ q) = ψ q) →
      act (S4AmbientClifford.Pplus p) (covariant p u ψ) = covariant p u ψ) ∧
    ((∀ q : S4, act (S4AmbientClifford.Pminus q) (ψ q) = ψ q) →
      act (S4AmbientClifford.Pminus p) (covariant p u ψ) = covariant p u ψ) := by
  constructor
  · intro hs
    have hz : (fun q : S4 => act (S4AmbientClifford.Pminus q) (ψ q)) = 0 := by
      funext q
      have h := congrArg (act (S4AmbientClifford.Pminus q)) (hs q)
      have hp := S4AmbientClifford.chirality_projectors q
      simpa [← act_mul, hp.2.2.2.2.2.2.1, act] using h.symm
    have hzval : act (S4AmbientClifford.Pminus p) (ψ p) = 0 := congrFun hz p
    have hdz : NormedSpace.fromTangentSpace (act (S4AmbientClifford.Pminus p) (ψ p))
        ((mfderiv (𝓡 4) 𝓘(ℝ, H4) (fun q => act (S4AmbientClifford.Pminus q) (ψ q)) p) u) = 0 := by
      rw [hzval, hz]
      change (mfderiv (𝓡 4) 𝓘(ℝ, H4) (fun _ : S4 => (0 : H4)) p) u = 0
      rw [mfderiv_const]
      rfl
    rw [grassmann_splitting p u ψ hψ, hdz]
    have hp := (S4AmbientClifford.chirality_projectors p).1
    simp only [act_zero, add_zero, zero_add, ← act_mul, hp]
  · intro hs
    have hz : (fun q : S4 => act (S4AmbientClifford.Pplus q) (ψ q)) = 0 := by
      funext q
      have h := congrArg (act (S4AmbientClifford.Pplus q)) (hs q)
      have hp := S4AmbientClifford.chirality_projectors q
      simpa [← act_mul, hp.2.2.2.2.2.1, act] using h.symm
    have hzval : act (S4AmbientClifford.Pplus p) (ψ p) = 0 := congrFun hz p
    have hdz : NormedSpace.fromTangentSpace (act (S4AmbientClifford.Pplus p) (ψ p))
        ((mfderiv (𝓡 4) 𝓘(ℝ, H4) (fun q => act (S4AmbientClifford.Pplus q) (ψ q)) p) u) = 0 := by
      rw [hzval, hz]
      change (mfderiv (𝓡 4) 𝓘(ℝ, H4) (fun _ : S4 => (0 : H4)) p) u = 0
      rw [mfderiv_const]
      rfl
    rw [grassmann_splitting p u ψ hψ, hdz]
    have hp := (S4AmbientClifford.chirality_projectors p).2.1
    simp only [act_zero, add_zero, zero_add, ← act_mul, hp]
run_cmd do let err ← IO.getStderr; err.putStrLn "B112:SPLITTING:NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B112:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.S4GrassmannConnection







