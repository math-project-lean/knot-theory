import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! Draft: original coordinate values and the algebraic conformal density only.
The native sphere maps, inverses, derivatives, Gram determinant, and the actual
2-form/frame binding are not yet proved here. This file has not been elaborated. -/
noncomputable section
open scoped BigOperators InnerProductSpace Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4StereographicMetric

#eval IO.eprintln "NOT_PASS S4StereographicMetric BEGIN"

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev E5 := EuclideanSpace ℝ (Fin 5)
abbrev S4 := Metric.sphere (0 : E5) 1

instance : Fact (Module.finrank ℝ E5 = 4 + 1) :=
  ⟨by simpa [E5] using (@finrank_euclideanSpace_fin ℝ _ 5)⟩

def reflection (x : E4) : E4 :=
  WithLp.toLp 2 (fun i => if i = 0 then -x i else x i)

def denominator (x : E4) : ℝ := 1 + ‖x‖ ^ 2

def conformalFactor (x : E4) : ℝ := 2 / denominator x

def sigmaZero (x : E4) : E5 :=
  WithLp.toLp 2 (Fin.cases ((1 - ‖x‖ ^ 2) / denominator x)
    (fun i => 2 * x i / denominator x))

def sigmaInfinity (x : E4) : E5 :=
  WithLp.toLp 2 (Fin.cases ((‖x‖ ^ 2 - 1) / denominator x)
    (fun i => 2 * reflection x i / denominator x))

/-- Unbundled candidate values only; a continuous-linear map and the derivative
identity for every x still have to be constructed and proved. -/
def derivativeZeroCandidate (x v : E4) : E5 :=
  WithLp.toLp 2 (Fin.cases
    (-4 * ⟪x, v⟫_ℝ / denominator x ^ 2)
    (fun i => 2 * v i / denominator x -
      4 * ⟪x, v⟫_ℝ * x i / denominator x ^ 2))

def derivativeInfinityCandidate (x v : E4) : E5 :=
  WithLp.toLp 2 (Fin.cases
    (4 * ⟪x, v⟫_ℝ / denominator x ^ 2)
    (fun i => 2 * reflection v i / denominator x -
      4 * ⟪x, v⟫_ℝ * reflection x i / denominator x ^ 2))
def physicalFiberSquare (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  -Complex.re (Matrix.trace (A * A)) / 2

def physicalSixPair (F : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, if i < j then physicalFiberSquare (F i j) else 0

def conformalDensity (x : E4) : ℝ := conformalFactor x ^ 4

def candidateFrameNorm (x : E4)
    (F : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (conformalFactor x)⁻¹ ^ 4 * physicalSixPair F

#eval IO.eprintln "NOT_PASS S4StereographicMetric DEF"

theorem denominator_positive (x : E4) : 0 < denominator x := by
  unfold denominator
  positivity

theorem conformalFactor_positive (x : E4) : 0 < conformalFactor x := by
  unfold conformalFactor
  exact div_pos (by norm_num) (denominator_positive x)

/-- Algebraic cancellation only; the actual round frame/volume binding is open. -/
theorem candidate_density_cancellation (x : E4)
    (F : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    candidateFrameNorm x F * conformalDensity x = physicalSixPair F := by
  have h : conformalFactor x ≠ 0 := ne_of_gt (conformalFactor_positive x)
  unfold candidateFrameNorm conformalDensity
  field_simp

 theorem coordinate_values :
    (reflection = fun x : E4 => WithLp.toLp 2 (fun i => if i = 0 then -x i else x i)) ∧
    (sigmaZero = fun x : E4 => WithLp.toLp 2
      (Fin.cases ((1 - ‖x‖ ^ 2) / denominator x) (fun i => 2 * x i / denominator x))) ∧
    (sigmaInfinity = fun x : E4 => WithLp.toLp 2
      (Fin.cases ((‖x‖ ^ 2 - 1) / denominator x)
        (fun i => 2 * reflection x i / denominator x))) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Bilinearity for the explicitly scaled coordinate vectors. This does not
assert that these vectors have already been identified with native tangents. -/
theorem scaled_frame_coefficient
    (B : E4 →L[ℝ] E4 →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (x : E4) (i j : Fin 4) :
    B ((conformalFactor x)⁻¹ • EuclideanSpace.single i (1 : ℝ))
      ((conformalFactor x)⁻¹ • EuclideanSpace.single j (1 : ℝ)) =
      ((conformalFactor x)⁻¹ ^ 2) •
        B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_smul, pow_two]

/- The following is a pre-registration proof attempt, not a compiled result.
`false` selects the zero chart and `true` the infinity chart. -/
def sigma (c : Bool) : E4 → E5 := if c then sigmaInfinity else sigmaZero

def derivativeCandidate (c : Bool) (x v : E4) : E5 :=
  if c then derivativeInfinityCandidate x v else derivativeZeroCandidate x v

def ambientDerivative (c : Bool) (x : E4) : E4 →L[ℝ] E5 :=
  fderiv ℝ (sigma c) x

/-- The two original rational maps land in the actual Mathlib unit sphere. -/
theorem sigma_mem (c : Bool) (x : E4) : sigma c x ∈ S4 := by
  have hd : denominator x ≠ 0 := ne_of_gt (denominator_positive x)
  rw [Metric.mem_sphere, dist_zero_right]
  have hn : 0 ≤ ‖sigma c x‖ := norm_nonneg _
  have hs : ‖sigma c x‖ ^ 2 = 1 := by
    cases c <;>
      simp [sigma, sigmaZero, sigmaInfinity, reflection,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, denominator] <;>
      field_simp <;> ring
  nlinarith

def sphereMap (c : Bool) (x : E4) : S4 := ⟨sigma c x, sigma_mem c x⟩

theorem sphereMap_full_value :
    sphereMap = (fun (c : Bool) (x : E4) => (⟨sigma c x, sigma_mem c x⟩ : S4)) := by
  rfl

theorem sphereMap_values :
    (fun c x => ((sphereMap c x : S4) : E5)) = sigma ∧
    (fun x => sigma false x) = sigmaZero ∧
    (fun x => sigma true x) = sigmaInfinity := by
  exact ⟨rfl, rfl, rfl⟩

/-- Coordinatewise smoothness of the two original rational maps. -/
private theorem sigma_contDiff (c : Bool) (m : ℕ∞ω) : ContDiff ℝ m (sigma c) := by
  have hq : ContDiff ℝ m (fun z : E4 => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  have hd : ContDiff ℝ m denominator := by
    change ContDiff ℝ m (fun z : E4 => 1 + ‖z‖ ^ 2)
    exact contDiff_const.add hq
  have hne : ∀ z : E4, denominator z ≠ 0 := fun z => ne_of_gt (denominator_positive z)
  have hp (j : Fin 4) : ContDiff ℝ m (fun z : E4 => z j) :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) j : E4 →L[ℝ] ℝ).contDiff
  have hpos (j : Fin 4) : ContDiff ℝ m (fun z : E4 => 2 * z j / denominator z) :=
    (contDiff_const.mul (hp j)).div hd hne
  have hneg (j : Fin 4) : ContDiff ℝ m (fun z : E4 => 2 * (-z j) / denominator z) :=
    (contDiff_const.mul (hp j).neg).div hd hne
  apply (contDiff_piLp 2).2
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · cases c
    · change ContDiff ℝ m (fun z : E4 => (1 - ‖z‖ ^ 2) / denominator z)
      exact (contDiff_const.sub hq).div hd hne
    · change ContDiff ℝ m (fun z : E4 => (‖z‖ ^ 2 - 1) / denominator z)
      exact (hq.sub contDiff_const).div hd hne
  · cases c
    · change ContDiff ℝ m (fun z : E4 => 2 * z j / denominator z)
      exact hpos j
    · change ContDiff ℝ m (fun z : E4 => 2 * reflection z j / denominator z)
      by_cases hj : j = 0
      · have hfun : (fun z : E4 => 2 * reflection z j / denominator z) =
            (fun z : E4 => 2 * (-z j) / denominator z) := by
          funext z
          simp only [reflection, PiLp.toLp_apply, hj, ite_true]
        rw [hfun]
        exact hneg j
      · have hfun : (fun z : E4 => 2 * reflection z j / denominator z) =
            (fun z : E4 => 2 * z j / denominator z) := by
          funext z
          simp only [reflection, PiLp.toLp_apply, hj, ite_false]
        rw [hfun]
        exact hpos j

/-- Full Euclidean derivative value at every point, including both charts. -/
theorem ambient_derivative (c : Bool) (x : E4) :
    HasFDerivAt (sigma c) (ambientDerivative c x) x ∧
    (∀ v : E4, ambientDerivative c x v = derivativeCandidate c x v) := by
  let H : E4 →L[ℝ] ℝ := 2 • innerSL ℝ x
  have hQ : HasFDerivAt (fun z : E4 => ‖z‖ ^ 2) H x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hD : HasFDerivAt denominator H x := by
    change HasFDerivAt (fun z : E4 => 1 + ‖z‖ ^ 2) H x
    exact hQ.const_add (1 : ℝ)
  have hd : denominator x ≠ 0 := ne_of_gt (denominator_positive x)
  let I : E4 →L[ℝ] ℝ :=
    (ContinuousLinearMap.toSpanSingleton ℝ (-(denominator x ^ 2)⁻¹)).comp H
  have hInv : HasFDerivAt (fun z : E4 => (denominator z)⁻¹) I x := by
    simpa [I, Function.comp_def] using (hasFDerivAt_inv hd).comp x hD
  have hP (i : Fin 4) : HasFDerivAt (fun z : E4 => z i)
      (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i) x :=
    PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i
  let N (j : Fin 5) (z : E4) : ℝ := Fin.cases
    (if c then ‖z‖ ^ 2 - 1 else 1 - ‖z‖ ^ 2)
    (fun i => 2 * (if c then reflection z i else z i)) j
  let NP (j : Fin 5) : E4 →L[ℝ] ℝ := Fin.cases
    (if c then H else -H)
    (fun i => (2 : ℝ) • (if c then
      (if i = 0 then -(PiLp.proj 2 (fun _ : Fin 4 => ℝ) i)
        else PiLp.proj 2 (fun _ : Fin 4 => ℝ) i)
      else PiLp.proj 2 (fun _ : Fin 4 => ℝ) i)) j
  have hN (j : Fin 5) : HasFDerivAt (N j) (NP j) x := by
    refine Fin.cases ?_ (fun i => ?_) j
    · change HasFDerivAt
        (fun z : E4 => if c then ‖z‖ ^ 2 - 1 else 1 - ‖z‖ ^ 2)
        (if c then H else -H) x
      cases c
      · exact hQ.const_sub (1 : ℝ)
      · exact hQ.sub_const (1 : ℝ)
    · change HasFDerivAt
        (fun z : E4 => 2 * (if c then reflection z i else z i))
        ((2 : ℝ) • (if c then
          (if i = 0 then -(PiLp.proj 2 (fun _ : Fin 4 => ℝ) i)
            else PiLp.proj 2 (fun _ : Fin 4 => ℝ) i)
          else PiLp.proj 2 (fun _ : Fin 4 => ℝ) i)) x
      cases c
      · exact (hP i).const_mul (2 : ℝ)
      · change HasFDerivAt (fun z : E4 => 2 * reflection z i)
          ((2 : ℝ) • (if i = 0 then -(PiLp.proj 2 (fun _ : Fin 4 => ℝ) i)
            else PiLp.proj 2 (fun _ : Fin 4 => ℝ) i)) x
        by_cases hi : i = 0
        · subst i
          simp only [reflection, PiLp.toLp_apply, ite_true]
          exact ((hP 0).neg).const_mul (2 : ℝ)
        · simp only [reflection, PiLp.toLp_apply, hi, ite_false]
          exact (hP i).const_mul (2 : ℝ)
  let L (j : Fin 5) : E4 →L[ℝ] ℝ := N j x • I + (denominator x)⁻¹ • NP j
  have hCoord (j : Fin 5) : HasFDerivAt
      (fun z => N j z * (denominator z)⁻¹) (L j) x := by
    change HasFDerivAt (N j * fun z : E4 => (denominator z)⁻¹)
      (N j x • I + (denominator x)⁻¹ • NP j) x
    exact (hN j).mul hInv
  have hPi : HasFDerivAt (fun z j => N j z * (denominator z)⁻¹)
      (ContinuousLinearMap.pi L) x := hasFDerivAt_pi.mpr hCoord
  let A : E4 →L[ℝ] E5 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi L)
  have hSigma : HasFDerivAt (sigma c) A x := by
    convert (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2
      (fun j => N j x * (denominator x)⁻¹)).comp x hPi using 1
    ext z j
    refine Fin.cases ?_ (fun i => ?_) j
    · cases c <;> simp only [Function.comp_apply, sigma, sigmaZero, sigmaInfinity, N,
        PiLp.toLp_apply, Fin.cases_zero, Bool.false_eq_true, ↓reduceIte, div_eq_mul_inv]
    · cases c <;> simp only [Function.comp_apply, sigma, sigmaZero, sigmaInfinity, N,
        PiLp.toLp_apply, Fin.cases_succ, Bool.false_eq_true, ↓reduceIte, div_eq_mul_inv]
  have hFull : ∀ v : E4, A v = derivativeCandidate c x v := by
    intro v
    ext j
    change L j v = derivativeCandidate c x v j
    have hd' : 1 + ‖x‖ ^ 2 ≠ 0 := by simpa only [denominator] using hd
    refine Fin.cases ?_ (fun i => ?_) j
    · cases c <;> simp [L, I, H, N, NP, derivativeCandidate,
        derivativeZeroCandidate, derivativeInfinityCandidate, denominator,
        Fin.cases_zero, div_eq_mul_inv] <;> field_simp [hd'] <;> ring
    · simp only [L, N, NP, derivativeCandidate, derivativeZeroCandidate,
        derivativeInfinityCandidate, PiLp.toLp_apply, Fin.cases_succ]
      cases c
      · simp [I, H, denominator, innerSL_apply_apply, div_eq_mul_inv] <;>
          field_simp [hd'] <;> ring
      · by_cases hi : i = 0
        · have hcase1 (a : ℝ) (f : Fin 4 → ℝ) : Fin.cases a f (1 : Fin 5) = f 0 := rfl
          simp [I, H, reflection, hi, denominator, innerSL_apply_apply,
            div_eq_mul_inv, hcase1] <;> field_simp [hd'] <;> ring
        · simp [I, H, reflection, hi, denominator, innerSL_apply_apply,
            div_eq_mul_inv] <;> field_simp [hd'] <;> ring
  refine ⟨?_, ?_⟩
  · simpa [ambientDerivative, hSigma.fderiv] using hSigma
  · intro v
    rw [ambientDerivative, hSigma.fderiv]
    exact hFull v

/-- Smoothness is for the actual native sphere map, for every smoothness order. -/
theorem sphereMap_smooth (c : Bool) (m : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, E4) (𝓡 4) m (sphereMap c) := by
  exact (sigma_contDiff c m).contMDiff.codRestrict_sphere (sigma_mem c)

/-- Round inner product is the Euclidean metric pulled back along the actual
native sphere inclusion; it is not defined as a conformal scalar. -/
def roundInner (p : S4) (v w : TangentSpace (𝓡 4) p) : ℝ :=
  ⟪NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E5)
      (mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) p v),
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E5)
      (mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) p w)⟫_ℝ

def nativeTangent (c : Bool) (x v : E4) : TangentSpace (𝓡 4) (sphereMap c x) :=
  mfderiv 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)

def basis (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

def gram (c : Bool) (x : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => roundInner (sphereMap c x) (nativeTangent c x (basis i))
    (nativeTangent c x (basis j))

 #eval IO.eprintln "NOT_PASS S4StereographicMetric WHOLE"

/-- Chain rule into the actual embedded sphere, tangency, and metric pullback. -/

theorem native_metric (c : Bool) (x v w : E4) :
    mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) (sphereMap c x)
      (nativeTangent c x v) = ambientDerivative c x v ∧
    ⟪sigma c x, ambientDerivative c x v⟫_ℝ = 0 ∧
    roundInner (sphereMap c x) (nativeTangent c x v) (nativeTangent c x w) =
      conformalFactor x ^ 2 * ⟪v, w⟫_ℝ := by
  have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs] <;> ring
  have hc : ∀ u : E4, mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) (sphereMap c x)
      (nativeTangent c x u) = ambientDerivative c x u := by
    intro u
    have hcoe : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) (sphereMap c x) :=
      (contMDiff_coe_sphere (m := 1) (n := 4) (E := E5)).mdifferentiableAt (by norm_num)
    have hmap : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) x :=
      (sphereMap_smooth c 1).mdifferentiableAt (by norm_num)
    have hchain := mfderiv_comp x hcoe hmap
    change mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E5) (sigma c) x = _ at hchain
    rw [mfderiv_eq_fderiv] at hchain
    have hvalue := congrArg
      (fun T => T ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) hchain
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (sigma c x)).symm
      ((fderiv ℝ (sigma c) x) u) =
      (mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) (sphereMap c x))
        ((mfderiv 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) x)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) at hvalue
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) (sigma c x)
      (mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) (sphereMap c x)
        (nativeTangent c x u)) = ambientDerivative c x u
    simpa only [nativeTangent, ambientDerivative, ContinuousLinearEquiv.apply_symm_apply] using
      congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (sigma c x)) hvalue.symm
  refine ⟨hc v, ?_, ?_⟩
  · rw [(ambient_derivative c x).2 v]
    cases c <;>
      simp [sigma, sigmaZero, sigmaInfinity, derivativeCandidate,
        derivativeZeroCandidate, derivativeInfinityCandidate, reflection,
        PiLp.inner_apply, Fin.sum_univ_succ, denominator, hnorm] <;>
      field_simp <;> ring
  · unfold roundInner
    rw [hc v]
    rw [hc w]
    change ⟪ambientDerivative c x v, ambientDerivative c x w⟫_ℝ = _
    rw [(ambient_derivative c x).2 v, (ambient_derivative c x).2 w]
    cases c <;>
      simp [derivativeCandidate, derivativeZeroCandidate, derivativeInfinityCandidate,
        reflection, conformalFactor, denominator, PiLp.inner_apply, Fin.sum_univ_succ, hnorm,
        NormedSpace.fromTangentSpace, tangentSpaceCastModel] <;>
      field_simp <;> ring

/-- Actual coordinate Gram, positivity, determinant, and square-root density. -/
theorem gram_volume (c : Bool) (x v : E4) :
    (∀ i j, gram c x i j = if i = j then conformalFactor x ^ 2 else 0) ∧
    (v ≠ 0 → 0 < roundInner (sphereMap c x)
      (nativeTangent c x v) (nativeTangent c x v)) ∧
    Matrix.det (gram c x) = conformalFactor x ^ 8 ∧
    Real.sqrt (Matrix.det (gram c x)) = conformalFactor x ^ 4 := by
  have hp := conformalFactor_positive x
  have hgval : ∀ i j, gram c x i j = if i = j then conformalFactor x ^ 2 else 0 := by
    intro i j
    rw [gram, (native_metric c x (basis i) (basis j)).2.2]
    simp [basis, EuclideanSpace.inner_single_left]
  refine ⟨hgval, ?_, ?_, ?_⟩
  · intro hv
    rw [(native_metric c x v v).2.2, real_inner_self_eq_norm_sq]
    exact mul_pos (sq_pos_of_pos hp) (sq_pos_of_pos (norm_pos_iff.mpr hv))
  · have hg : gram c x = (conformalFactor x ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j
      rw [hgval i j]
      simp [Matrix.one_apply]
    rw [hg, Matrix.det_smul]
    simp
    ring
  · rw [show Matrix.det (gram c x) = conformalFactor x ^ 8 by
        have hg : gram c x = (conformalFactor x ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
          ext i j
          rw [hgval i j]
          simp [Matrix.one_apply]
        rw [hg, Matrix.det_smul]
        simp
        ring]
    rw [show conformalFactor x ^ 8 = (conformalFactor x ^ 4) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)

def nativeFrame (c : Bool) (x : E4) (i : Fin 4) :
    TangentSpace (𝓡 4) (sphereMap c x) :=
  (conformalFactor x)⁻¹ • nativeTangent c x (basis i)

abbrev TangentBilinear (p : S4) :=
  TangentSpace (𝓡 4) p →L[ℝ]
    TangentSpace (𝓡 4) p →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ

def coordinateCoefficients (c : Bool) (x : E4)
    (B : TangentBilinear (sphereMap c x)) : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => B (nativeTangent c x (basis i)) (nativeTangent c x (basis j))

def physicalFrameNorm (c : Bool) (x : E4)
    (B : TangentBilinear (sphereMap c x)) : ℝ :=
  physicalSixPair (fun i j => B (nativeFrame c x i) (nativeFrame c x j))

/-- Frame orthonormality, actual bilinear coefficients, and six-pair energy
cancellation. No global measure or extracted-field identification is asserted. -/
theorem physical_frame_energy (c : Bool) (x : E4)
    (B : TangentBilinear (sphereMap c x)) :
    (∀ i j, roundInner (sphereMap c x) (nativeFrame c x i) (nativeFrame c x j) =
      if i = j then 1 else 0) ∧
    (∀ i j, B (nativeFrame c x i) (nativeFrame c x j) =
      (conformalFactor x)⁻¹ ^ 2 • coordinateCoefficients c x B i j) ∧
    physicalFrameNorm c x B = (conformalFactor x)⁻¹ ^ 4 *
      physicalSixPair (coordinateCoefficients c x B) ∧
    physicalFrameNorm c x B * Real.sqrt (Matrix.det (gram c x)) =
      physicalSixPair (coordinateCoefficients c x B) := by
  have hne : conformalFactor x ≠ 0 := ne_of_gt (conformalFactor_positive x)
  constructor
  · intro i j
    unfold nativeFrame roundInner
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    change (conformalFactor x)⁻¹ * ((conformalFactor x)⁻¹ * gram c x i j) = _
    rw [(gram_volume c x 0).1 i j]
    split_ifs <;> field_simp <;> simp
  constructor
  · intro i j
    simp [nativeFrame, coordinateCoefficients, map_smul, smul_smul, pow_two]
  have hnorm : physicalFrameNorm c x B = (conformalFactor x)⁻¹ ^ 4 *
      physicalSixPair (coordinateCoefficients c x B) := by
    unfold physicalFrameNorm physicalSixPair physicalFiberSquare
    simp [nativeFrame, coordinateCoefficients, Matrix.mul_apply, Matrix.trace,
      Fin.sum_univ_succ, smul_smul, pow_succ] <;> ring
  constructor
  · exact hnorm
  · rw [hnorm, (gram_volume c x 0).2.2.2]
    field_simp

/-- Actual continuous alternating two-form on the native tangent space. -/
abbrev NativeTwoForm (p : S4) :=
  TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ

def altCoordinateCoefficients (c : Bool) (x : E4)
    (A : NativeTwoForm (sphereMap c x)) : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => A ![nativeTangent c x (basis i), nativeTangent c x (basis j)]

def altFrameCoefficients (c : Bool) (x : E4)
    (A : NativeTwoForm (sphereMap c x)) : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => A ![nativeFrame c x i, nativeFrame c x j]

/-- Same native alternating 2-form, six unordered pairs, and pointwise
coordinate volume density. The actual geometric field and measure remain open. -/
theorem alternating_form_energy (c : Bool) (x : E4)
    (A : NativeTwoForm (sphereMap c x)) :
    (∀ i j, altFrameCoefficients c x A i j =
      (conformalFactor x)⁻¹ ^ 2 • altCoordinateCoefficients c x A i j) ∧
    physicalSixPair (altFrameCoefficients c x A) =
      (conformalFactor x)⁻¹ ^ 4 * physicalSixPair (altCoordinateCoefficients c x A) ∧
    physicalSixPair (altFrameCoefficients c x A) * Real.sqrt (Matrix.det (gram c x)) =
      physicalSixPair (altCoordinateCoefficients c x A) := by
  have hscale : ∀ i j, altFrameCoefficients c x A i j =
      (conformalFactor x)⁻¹ ^ 2 • altCoordinateCoefficients c x A i j := by
    intro i j
    unfold altFrameCoefficients altCoordinateCoefficients nativeFrame
    have hv : (fun k : Fin 2 => (conformalFactor x)⁻¹ •
        (![nativeTangent c x (basis i), nativeTangent c x (basis j)] :
          Fin 2 → TangentSpace (𝓡 4) (sphereMap c x)) k) =
        ![(conformalFactor x)⁻¹ • nativeTangent c x (basis i),
          (conformalFactor x)⁻¹ • nativeTangent c x (basis j)] := by
      funext k
      fin_cases k <;> rfl
    rw [← hv]
    simpa [Fin.prod_univ_succ, pow_two] using
      A.toAlternatingMap.map_smul_univ (fun _ : Fin 2 => (conformalFactor x)⁻¹)
        ![nativeTangent c x (basis i), nativeTangent c x (basis j)]
  refine ⟨hscale, ?_, ?_⟩
  · unfold physicalSixPair physicalFiberSquare
    simp [hscale, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_succ,
      smul_smul, pow_succ] <;> ring
  · rw [(gram_volume c x 0).2.2.2]
    have hne : conformalFactor x ≠ 0 := ne_of_gt (conformalFactor_positive x)
    unfold physicalSixPair physicalFiberSquare
    simp [hscale, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_succ,
      smul_smul, pow_succ] <;> field_simp <;> ring

/-- Full function values for the actual definitions, before any kernel check. -/
theorem data_full_values :
    ambientDerivative = (fun c x => fderiv ℝ (sigma c) x) ∧
    conformalFactor = (fun x => 2 / (1 + ‖x‖ ^ 2)) ∧
    conformalDensity = (fun x => (2 / (1 + ‖x‖ ^ 2)) ^ 4) ∧
    physicalSixPair = (fun F => ∑ i : Fin 4, ∑ j : Fin 4,
      if i < j then -Complex.re (Matrix.trace (F i j * F i j)) / 2 else 0) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#eval IO.eprintln "NOT_PASS S4StereographicMetric SOURCE_EOF"
end KnotHolonomy.ProofExecution20261113.S4StereographicMetric





