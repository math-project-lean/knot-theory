import KnotHolonomy.ProofExecution20261113.S4SameNormalCenterIdentityHeatTrace
import KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisNormalTubeAndGaussianPhase

noncomputable section
open Set Function Manifold Module KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 3400000

namespace KnotHolonomy.ProofExecution20261113.S4ActualNormalChartsMatchTheFixedAxisTube

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B734:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_555e10fa7ac7_B734_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B734" then
    IO.FS.withFile "B734_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev W := ℝ × ℝ
private abbrev n₁ : E5 := EuclideanSpace.single 3 (1 : ℝ)
private abbrev n₂ : E5 := EuclideanSpace.single 4 (1 : ℝ)

private def rad (z : W) : ℝ := Real.sqrt (z.1^2 + z.2^2)
private def normal (z : W) : E5 := z.1 • n₁ + z.2 • n₂
private def arg (z : W) : E4 := !₂[0,0,z.1,z.2]
private def turn (θ : ℝ) (z : W) : W :=
  (Real.cos θ * z.1 - Real.sin θ * z.2, Real.sin θ * z.1 + Real.cos θ * z.2)

private theorem axisCoordinates (c : Bool) (y : E4)
    (h3 : sigma c y 3 = 0) (h4 : sigma c y 4 = 0) :
    y 2 = 0 ∧ y 3 = 0 := by
  have hden : denominator y ≠ 0 := (denominator_positive y).ne'
  have h (i : Fin 4) (hi : i ≠ 0) : sigma c y i.succ = 2 * y i / denominator y := by
    cases c <;> simp [sigma, sigmaZero, sigmaInfinity, reflection, hi]
  have h2 : 2 * y 2 / denominator y = 0 := (h 2 (by decide)).symm.trans h3
  have h3' : 2 * y 3 / denominator y = 0 := (h 3 (by decide)).symm.trans h4
  exact ⟨by linarith [(div_eq_zero_iff.mp h2).resolve_right hden],
    by linarith [(div_eq_zero_iff.mp h3').resolve_right hden]⟩

private theorem arg_norm (z : W) : ‖arg z‖ = rad z := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (by positivity : 0 ≤ z.1^2 + z.2^2)]
  simp [arg, Fin.sum_univ_succ]

private theorem arg_basis_two : arg (1,0) = basis 2 := by
  ext i
  fin_cases i <;> simp [arg, basis]

private theorem arg_basis_three : arg (0,1) = basis 3 := by
  ext i
  fin_cases i <;> simp [arg, basis]

private def reflected (c : Bool) (v : E4) : E4 := if c then reflection v else v

private theorem candidate_head (c : Bool) (y v : E4) :
    derivativeCandidate c y v 0 =
      (if c then 4 * inner ℝ y v / denominator y ^ 2
       else -4 * inner ℝ y v / denominator y ^ 2) := by
  cases c <;> rfl

private theorem candidate_tail (c : Bool) (y v : E4) (i : Fin 4) :
    (derivativeCandidate c y v) i.succ = 2 * (reflected c v) i / denominator y -
      4 * inner ℝ y v * (reflected c y) i / denominator y ^ 2 := by
  cases c <;> rfl

private theorem reflected_away_first (c : Bool) (v : E4) (i : Fin 4) (hi : i ≠ 0) :
    reflected c v i = v i := by
  cases c <;> simp [reflected, reflection, hi]

private theorem normal_coords (c : Bool) (y v : E4) (h2 : y 2 = 0) (h3 : y 3 = 0)
    (D : E4 →L[ℝ] E5) (hD : ∀ v, D v = derivativeCandidate c y v) :
    (D v) 3 = conformalFactor y * v 2 ∧ (D v) 4 = conformalFactor y * v 3 := by
  have ht (i : Fin 4) (hi : i ≠ 0) (hz : y i = 0) :
      (D v) i.succ = conformalFactor y * v i := by
    rw [hD v, candidate_tail, reflected_away_first c v i hi, reflected_away_first c y i hi, hz]
    simp [conformalFactor, div_eq_mul_inv]
    ring
  exact ⟨ht 2 (by decide) h2, ht 3 (by decide) h3⟩

private theorem normal_derivative (c : Bool) (y : E4) (h2 : y 2 = 0) (h3 : y 3 = 0)
    (D : E4 →L[ℝ] E5) (hD : ∀ v, D v = derivativeCandidate c y v) (z : W) :
    (conformalFactor y)⁻¹ • D (arg z) = normal z := by
  have hi : inner ℝ y (arg z) = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_succ, arg, h2, h3]
  have hRef i : reflected c (arg z) i = arg z i := by
    cases c <;> fin_cases i <;> simp [reflected, reflection, arg]
  have hTail (i : Fin 4) : normal z i.succ = arg z i := by
    fin_cases i <;> simp [normal, arg, n₁, n₂]
  have hh : D (arg z) = conformalFactor y • normal z := by
    rw [hD (arg z)]
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · change derivativeCandidate c y (arg z) 0 = conformalFactor y * normal z 0
      rw [candidate_head, hi]
      cases c <;> simp [normal, n₁, n₂]
    · change derivativeCandidate c y (arg z) i.succ = conformalFactor y * normal z i.succ
      rw [candidate_tail, hi, hRef i, hTail i]
      simp [conformalFactor, div_eq_mul_inv]
      ring
  rw [hh, smul_smul, inv_mul_cancel₀ (conformalFactor_positive y).ne', one_smul]

private theorem turn_rad (θ : ℝ) (z : W) : rad (turn θ z) = rad z := by
  unfold rad
  apply congrArg Real.sqrt
  change (Real.cos θ * z.1 - Real.sin θ * z.2)^2 +
    (Real.sin θ * z.1 + Real.cos θ * z.2)^2 = z.1^2 + z.2^2
  calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (z.1^2 + z.2^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

private theorem rotation_fixed_vector (θ : ℝ) (q : E5) (h3 : q 3 = 0) (h4 : q 4 = 0) :
    RoundS4CyclicGeometry.ambientRotate θ q = q := by
  ext i
  fin_cases i <;> simp [RoundS4CyclicGeometry.ambientRotate, h3, h4]

private theorem rotation_normal (θ : ℝ) (z : W) :
    RoundS4CyclicGeometry.ambientRotate θ (normal z) = normal (turn θ z) := by
  ext i
  fin_cases i <;>
    simp [RoundS4CyclicGeometry.ambientRotate, normal, turn, n₁, n₂]

private theorem rotation_first (θ : ℝ) :
    RoundS4CyclicGeometry.ambientRotate θ n₁ = Real.cos θ • n₁ + Real.sin θ • n₂ := by
  simpa [normal, turn] using rotation_normal θ (1,0)

private theorem rotation_second (θ : ℝ) :
    RoundS4CyclicGeometry.ambientRotate θ n₂ = (-Real.sin θ) • n₁ + Real.cos θ • n₂ := by
  simpa [normal, turn] using rotation_normal θ (0,1)

private theorem basis_normal_zero (i : Fin 4) (hi : i < 2) :
    basis i 2 = 0 ∧ basis i 3 = 0 := by
  fin_cases i <;> simp [basis] at hi ⊢

run_cmd recordBoundary "LITERAL_TWO_STEREOGRAPHIC_DERIVATIVES_AND_ROTATION_COORDINATES"

theorem the_same_actual_local_normal_chart_matches_the_fixed_axis_tube :
let Z := E4 × E4;
let Axis := ↥RoundS4CyclicGeometry.axis;
let W := ℝ × ℝ;
let rad := fun z : W => Real.sqrt (z.1^2 + z.2^2);
let n₁ := (EuclideanSpace.single 3 (1 : ℝ) : E5);
let n₂ := (EuclideanSpace.single 4 (1 : ℝ) : E5);
let normal := fun z : W => z.1 • n₁ + z.2 • n₂;
let normalArg := fun z : W => (!₂[0,0,z.1,z.2] : E4);
let rotateArg := fun (θ : ℝ) (z : W) =>
  (Real.cos θ * z.1 - Real.sin θ * z.2, Real.sin θ * z.1 + Real.cos θ * z.2);
let b₀ := S4StereographicMetric.basis;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (a : S4) (c : Bool) (y : E4) (N : Z → S4),
  (∀ z : Z, (N z : E5) =
    Real.cos ‖z.1‖ • (S4StereographicMetric.sphereMap c z.2 : E5) +
      Real.sinc ‖z.1‖ • ((S4StereographicMetric.conformalFactor z.2)⁻¹ •
        S4StereographicMetric.ambientDerivative c z.2 z.1)) →
  S4StereographicMetric.sphereMap c y ∈ RoundS4CyclicGeometry.axis →
  let p := N (0,y);
  let nD := fun (i : Fin 4) (z : Z) => fderiv ℝ (fun x : E4 => (N (x,z.2) : E5)) z.1 (b₀ i);
  let tN := fun (i : Fin 4) (z : Z) => S4NativeProjectedConnection.tangentProjection (N z) (nD i z);
  p = S4StereographicMetric.sphereMap c y ∧ y 2 = 0 ∧ y 3 = 0 ∧
  ∃ (hp : p ∈ RoundS4CyclicGeometry.axis)
      (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
    (∀ i : Fin 4, b i = tN i (0,y)) ∧
    b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
    (∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) ∧
    let col := fun i : Fin 4 => S4OutwardNativeOrientation.ambientColumn p (b i);
    (∀ i : Fin 4, i < 2 → (col i) 3 = 0 ∧ (col i) 4 = 0) ∧
    col 2 = n₁ ∧ col 3 = n₂ ∧
    (∀ θ : ℝ, RoundS4CyclicGeometry.sphereRotate θ p = p ∧
      (∀ i : Fin 4, i < 2 → RoundS4CyclicGeometry.rotationIsometry θ (col i) = col i) ∧
      RoundS4CyclicGeometry.rotationIsometry θ (col 2) =
        Real.cos θ • col 2 + Real.sin θ • col 3 ∧
      RoundS4CyclicGeometry.rotationIsometry θ (col 3) =
        (-Real.sin θ) • col 2 + Real.cos θ • col 3) ∧
    (∀ z : W, ‖normalArg z‖ = rad z ∧
      (S4StereographicMetric.conformalFactor y)⁻¹ •
        S4StereographicMetric.ambientDerivative c y (normalArg z) = normal z) ∧
    ∀ (F : Axis × W → S4),
      (∀ (q : Axis) (z : W), (F (q,z) : E5) =
        Real.cos (rad z) • ((q : S4) : E5) + Real.sinc (rad z) • normal z) →
      ∀ (θ : ℝ) (z : W),
        N (normalArg z,y) = F (⟨p,hp⟩,z) ∧
        N (normalArg (rotateArg θ z),y) = F (⟨p,hp⟩,rotateArg θ z) ∧
        (RoundS4CyclicGeometry.sphereRotate θ) (F (⟨p,hp⟩,z)) =
          F (⟨p,hp⟩,rotateArg θ z) := by
  intro Z Axis' W' rad' nOne nTwo normal' normalArg rotateArg b₀ E A a c y N hN hAxis p nD tN
  have center := S4SameNormalCenterIdentityHeatTrace.same_normal_center_has_its_original_identity_heat_trace
    E A a c y N hN
  have hp : p = sphereMap c y := center.1
  have hd (i : Fin 4) : nD i (0,y) = (conformalFactor y)⁻¹ • ambientDerivative c y (b₀ i) :=
    center.2.1 i
  obtain ⟨B, hBasis, hOrientation, hRound⟩ := center.2.2.1
  have hpAxis : p ∈ RoundS4CyclicGeometry.axis := by rw [hp]; exact hAxis
  have hy3 : sigma c y 3 = 0 := hAxis.1
  have hy4 : sigma c y 4 = 0 := hAxis.2
  obtain ⟨h2, h3⟩ := axisCoordinates c y hy3 hy4
  run_tac do liftM (recordBoundary "SAME_B732_ORIENTED_TANGENT_BASIS_AT_THE_AXIS_CENTER")
  refine ⟨hp, h2, h3, hpAxis, B, hBasis, hOrientation, hRound, ?_⟩
  intro col
  have hf (i : Fin 4) : col i = (conformalFactor y)⁻¹ • ambientDerivative c y (b₀ i) := by
    change S4OutwardNativeOrientation.ambientColumn p (B i) = _
    rw [hBasis i]
    change S4OutwardNativeOrientation.ambientColumn p
      (S4NativeProjectedConnection.tangentProjection p (nD i (0,y))) = _
    have hProj : S4OutwardNativeOrientation.ambientColumn p
        (S4NativeProjectedConnection.tangentProjection p (nD i (0,y))) =
        nD i (0,y) - (inner ℝ (p : E5) (nD i (0,y))) • (p : E5) :=
      S4NativeProjectedConnection.projection_values.1 p (nD i (0,y))
    have ht : inner ℝ (p : E5) ((conformalFactor y)⁻¹ • ambientDerivative c y (b₀ i)) = 0 := by
      rw [hp, real_inner_smul_right]
      have he : inner ℝ (sphereMap c y : E5) (ambientDerivative c y (b₀ i)) = 0 :=
        (native_metric c y (b₀ i) (b₀ i)).2.1
      rw [he, mul_zero]
    calc
      _ = nD i (0,y) - (inner ℝ (p : E5) (nD i (0,y))) • (p : E5) := hProj
      _ = _ := by rw [hd i, ht, zero_smul, sub_zero]
  have hAxisCol (i : Fin 4) (hi : i < 2) : col i 3 = 0 ∧ col i 4 = 0 := by
    obtain ⟨h3', h4'⟩ := normal_coords c y (b₀ i) h2 h3 (ambientDerivative c y) (ambient_derivative c y).2
    obtain ⟨hv2, hv3⟩ := basis_normal_zero i hi
    rw [hf i]
    change (conformalFactor y)⁻¹ * (ambientDerivative c y (b₀ i)) 3 = 0 ∧
      (conformalFactor y)⁻¹ * (ambientDerivative c y (b₀ i)) 4 = 0
    rw [h3', h4']
    change (conformalFactor y)⁻¹ * (conformalFactor y * basis i 2) = 0 ∧
      (conformalFactor y)⁻¹ * (conformalFactor y * basis i 3) = 0
    simp [hv2, hv3]
  have hNArg (z : W) : (conformalFactor y)⁻¹ • ambientDerivative c y (arg z) = normal z :=
    normal_derivative c y h2 h3 (ambientDerivative c y) (ambient_derivative c y).2 z
  have hCol2 : col 2 = n₁ := by
    rw [hf 2]
    change (conformalFactor y)⁻¹ • ambientDerivative c y (basis 2) = n₁
    rw [← arg_basis_two, hNArg]
    simp [normal]
  have hCol3 : col 3 = n₂ := by
    rw [hf 3]
    change (conformalFactor y)⁻¹ • ambientDerivative c y (basis 3) = n₂
    rw [← arg_basis_three, hNArg]
    simp [normal]
  run_tac do liftM (recordBoundary "SAME_POSITIVE_ORDERED_NORMAL_COLUMNS_IN_BOTH_CHARTS")
  have hpRotation (θ : ℝ) : RoundS4CyclicGeometry.sphereRotate θ p = p :=
    RoundS4CyclicGeometry.axis_fixed θ p hpAxis
  have hpVector (θ : ℝ) :
      RoundS4CyclicGeometry.rotationIsometry θ (p : E5) = (p : E5) :=
    congrArg Subtype.val (hpRotation θ)
  have hRot (θ : ℝ) : RoundS4CyclicGeometry.sphereRotate θ p = p ∧
      (∀ i : Fin 4, i < 2 → RoundS4CyclicGeometry.rotationIsometry θ (col i) = col i) ∧
      RoundS4CyclicGeometry.rotationIsometry θ (col 2) =
        Real.cos θ • col 2 + Real.sin θ • col 3 ∧
      RoundS4CyclicGeometry.rotationIsometry θ (col 3) =
        (-Real.sin θ) • col 2 + Real.cos θ • col 3 := by
    refine ⟨hpRotation θ, fun i hi => rotation_fixed_vector θ (col i) (hAxisCol i hi).1 (hAxisCol i hi).2,
      ?_, ?_⟩
    · rw [hCol2, hCol3]
      exact rotation_first θ
    · rw [hCol2, hCol3]
      exact rotation_second θ
  refine ⟨hAxisCol, hCol2, hCol3, hRot, fun z => ⟨arg_norm z, hNArg z⟩, ?_⟩
  intro F hF θ z
  let q : Axis' := ⟨p, hpAxis⟩
  have hSame (w : W) : N (arg w,y) = F (q,w) := by
    apply Subtype.ext
    rw [hN (arg w,y), hF q w]
    change Real.cos ‖arg w‖ • (sphereMap c y : E5) +
      Real.sinc ‖arg w‖ • ((conformalFactor y)⁻¹ • ambientDerivative c y (arg w)) =
      Real.cos (rad w) • (p : E5) + Real.sinc (rad w) • normal w
    rw [arg_norm, hNArg, hp]
  refine ⟨hSame z, hSame (turn θ z), ?_⟩
  apply Subtype.ext
  change RoundS4CyclicGeometry.rotationIsometry θ (F (q,z) : E5) =
    (F (q,turn θ z) : E5)
  rw [hF q z, hF q (turn θ z)]
  change RoundS4CyclicGeometry.rotationIsometry θ
      (Real.cos (rad z) • (p : E5) + Real.sinc (rad z) • normal z) =
    Real.cos (rad (turn θ z)) • (p : E5) + Real.sinc (rad (turn θ z)) • normal (turn θ z)
  rw [map_add, map_smul, map_smul, hpVector, turn_rad]
  rw [show RoundS4CyclicGeometry.rotationIsometry θ (normal z) = normal (turn θ z)
    from rotation_normal θ z]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualNormalChartsMatchTheFixedAxisTube
