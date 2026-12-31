import KnotHolonomy.ProofExecution20261113.S4ActualFixedNormalTriangleSpinCancellation

open Set Function Filter KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Module Manifold
open scoped BigOperators Pointwise ContDiff InnerProductSpace _root_.Topology Interval Manifold Matrix ComplexConjugate Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4ActualLeadingTwistedHeatTraceVanishesInItsFrame

private abbrev SpinMatrix := S4AmbientClifford.M
private abbrev clifford := S4AmbientClifford.G
private noncomputable abbrev spin := S4AmbientClifford.U

private def logBoundary (stage : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B745:{stage}:NOT_PASS {← IO.monoMsNow}"
  err.flush

run_cmd logBoundary "BEGIN"

private noncomputable def shortTransport (p q : S4) : SpinMatrix :=
  (Real.sqrt (2 * (1 + inner ℝ (p : E5) (q : E5))))⁻¹ •
    (1 + clifford (q : E5) * clifford (p : E5))

private theorem clifford_polar (p q : S4) :
    clifford (p : E5) * clifford (q : E5) + clifford (q : E5) * clifford (p : E5) =
      (2 * inner ℝ (p : E5) (q : E5)) • (1 : SpinMatrix) := by
  have h := S4AmbientClifford.ambient_clifford.1 (p : E5) (q : E5)
  have hComplex : clifford (p : E5) * clifford (q : E5) +
      clifford (q : E5) * clifford (p : E5) =
      ((2 : ℂ) * (inner ℝ (p : E5) (q : E5) : ℂ)) • (1 : SpinMatrix) := by
    simpa [PiLp.inner_apply, Real.inner_apply, map_sum, mul_comm] using h
  have hCast : (2 : ℂ) * (inner ℝ (p : E5) (q : E5) : ℂ) =
      ((2 * inner ℝ (p : E5) (q : E5) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hCast] at hComplex
  exact hComplex

private theorem reverse_transport_mul (p q : S4)
    (h : 0 < inner ℝ (p : E5) (q : E5)) :
    shortTransport q p * shortTransport p q = (1 : SpinMatrix) := by
  let P := clifford (p : E5)
  let Q := clifford (q : E5)
  let s : ℝ := 2 * (1 + inner ℝ (p : E5) (q : E5))
  let r := Real.sqrt s
  have hP : P * P = 1 := (S4AmbientClifford.ambient_clifford.2.2 p).1
  have hQ : Q * Q = 1 := (S4AmbientClifford.ambient_clifford.2.2 q).1
  have hpq : (P * Q) * (Q * P) = 1 := by
    calc
      _ = P * (Q * Q) * P := by noncomm_ring
      _ = 1 := by rw [hQ, mul_one, hP]
  have hNum : (1 + P * Q) * (1 + Q * P) = s • (1 : SpinMatrix) := by
    calc
      _ = (1 : SpinMatrix) + 1 + (P * Q + Q * P) := by
        simp only [add_mul, mul_add, one_mul, mul_one, hpq]
        abel
      _ = _ := by
        have hPol : P * Q + Q * P = (2 * inner ℝ (p : E5) (q : E5)) •
            (1 : SpinMatrix) := clifford_polar p q
        rw [hPol, ← two_smul ℝ (1 : SpinMatrix), ← add_smul]
        congr 1
        dsimp only [s]
        ring
  have hs : 0 < s := by dsimp only [s]; linarith
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hr2 : r * r = s := Real.mul_self_sqrt hs.le
  have hsScale : (r⁻¹ * r⁻¹) * s = 1 := by
    rw [← hr2]
    field_simp
  have hComm : inner ℝ (q : E5) (p : E5) = inner ℝ (p : E5) (q : E5) :=
    real_inner_comm _ _
  unfold shortTransport
  rw [hComm]
  change (r⁻¹ • (1 + P * Q)) * (r⁻¹ • (1 + Q * P)) = _
  rw [smul_mul_assoc, mul_smul_comm, hNum, smul_smul, smul_smul, hsScale, one_smul]

private theorem transport_intertwines_grade (p q : S4) :
    clifford (q : E5) * shortTransport p q = shortTransport p q * clifford (p : E5) := by
  let P := clifford (p : E5)
  let Q := clifford (q : E5)
  have hP : P * P = 1 := (S4AmbientClifford.ambient_clifford.2.2 p).1
  have hQ : Q * Q = 1 := (S4AmbientClifford.ambient_clifford.2.2 q).1
  have hNum : Q * (1 + Q * P) = (1 + Q * P) * P := by
    calc
      _ = Q + (Q * Q) * P := by noncomm_ring
      _ = P + Q * (P * P) := by rw [hQ, hP, one_mul, mul_one, add_comm]
      _ = _ := by noncomm_ring
  unfold shortTransport
  rw [mul_smul_comm, smul_mul_assoc, hNum]

run_cmd logBoundary "NORMALIZED_SPIN_TRANSPORT_INVERSE_AND_GRADING"

private theorem clifford_rotation_intertwiner (θ : ℝ) (p : S4) :
    clifford (RoundS4CyclicGeometry.sphereRotate θ p : E5) * spin θ =
      spin θ * clifford (p : E5) := by
  have hSpin : spin θ * clifford (p : E5) * spin (-θ) =
      clifford (RoundS4CyclicGeometry.sphereRotate θ p : E5) :=
    S4AmbientClifford.spin_rotation.2.2.2.2.2.1 θ (p : E5)
  have hInv : spin (-θ) * spin θ = 1 := by
    simpa only [neg_neg] using S4AmbientClifford.spin_rotation.2.2.1 (-θ)
  rw [← hSpin, mul_assoc (spin θ * clifford (p : E5)), hInv, mul_one]

private theorem transport_intertwines_rotation (p x : S4)
    (hp : p ∈ RoundS4CyclicGeometry.axis) (θ : ℝ) :
    shortTransport x p * spin θ =
      spin θ * shortTransport (RoundS4CyclicGeometry.sphereRotate (-θ) x) p := by
  let x' := RoundS4CyclicGeometry.sphereRotate (-θ) x
  have hFixed : RoundS4CyclicGeometry.sphereRotate θ p = p :=
    RoundS4CyclicGeometry.axis_fixed θ p hp
  have hRotate : RoundS4CyclicGeometry.sphereRotate θ x' = x := by
    unfold x'
    rw [RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel, RoundS4CyclicGeometry.sphereRotate_zero]
  have hNorm : inner ℝ (x : E5) (p : E5) = inner ℝ (x' : E5) (p : E5) := by
    calc
      _ = inner ℝ (RoundS4CyclicGeometry.sphereRotate θ x' : E5)
          (RoundS4CyclicGeometry.sphereRotate θ p : E5) := by rw [hRotate, hFixed]
      _ = _ := RoundS4CyclicGeometry.rotation_inner θ (x' : E5) (p : E5)
  have hCliffP := clifford_rotation_intertwiner θ p
  rw [hFixed] at hCliffP
  have hCliffX := clifford_rotation_intertwiner θ x'
  rw [hRotate] at hCliffX
  have hNum :
      (1 + clifford (p : E5) * clifford (x : E5)) * spin θ =
        spin θ * (1 + clifford (p : E5) * clifford (x' : E5)) := by
    rw [add_mul, mul_add, one_mul, mul_one, mul_assoc, hCliffX, ← mul_assoc,
      hCliffP, mul_assoc]
  change shortTransport x p * spin θ = spin θ * shortTransport x' p
  unfold shortTransport
  rw [hNorm, smul_mul_assoc, mul_smul_comm, hNum]

private theorem kronecker_product (A B : SpinMatrix) (C D : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.kronecker A C * Matrix.kronecker B D = Matrix.kronecker (A * B) (C * D) :=
  (Matrix.mul_kronecker_mul A B C D).symm

private theorem trace_move_grade {ι : Type} [Fintype ι] [DecidableEq ι]
    (R S Gx Gp W : Matrix ι ι ℂ) (hInv : R * S = 1)
    (hGrade : Gx * R = R * Gp) :
    Matrix.trace (Gx * W) = Matrix.trace (Gp * (S * W * R)) := by
  calc
    _ = Matrix.trace (Gx * (R * S) * W) := by rw [hInv, mul_one]
    _ = Matrix.trace ((Gx * R) * (S * W)) := by simp only [mul_assoc]
    _ = Matrix.trace (R * (Gp * (S * W))) := by rw [hGrade, mul_assoc]
    _ = Matrix.trace ((Gp * (S * W)) * R) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [mul_assoc]

run_cmd logBoundary "FIXED_AXIS_SPIN_ROTATION_AND_TRACE_CYCLICITY"

theorem the_actual_leading_heat_coefficient_has_zero_twisted_trace_in_its_two_point_frame :
let M := S4AmbientClifford.M;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := S4AmbientClifford.G;
let U := S4AmbientClifford.U;
let transport := fun (p q : S4) =>
  (Real.sqrt (2 * (1 + inner ℝ (p : E5) (q : E5))))⁻¹ •
    ((1 : M) + G (q : E5) * G (p : E5));
∀ (p : S4) (e : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
  p ∈ RoundS4CyclicGeometry.axis →
  e.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p →
  S4OutwardNativeOrientation.ambientColumn p (e 2) = EuclideanSpace.single 3 (1 : ℝ) →
  S4OutwardNativeOrientation.ambientColumn p (e 3) = EuclideanSpace.single 4 (1 : ℝ) →
  (∀ i j, S4StereographicMetric.roundInner p (e i) (e j) = if i = j then 1 else 0) →
∀ (ρ φ θ : ℝ), 0 ≤ ρ → ρ < Real.pi / 4 →
let n := Real.cos φ • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
  Real.sin φ • (EuclideanSpace.single 4 (1 : ℝ) : E5);
∀ (x : S4), (x : E5) = Real.cos ρ • (p : E5) + Real.sin ρ • n →
let x' := RoundS4CyclicGeometry.sphereRotate (-θ) x;
let H := transport x' p * transport x x' * transport p x;
let grade := fun q : S4 => Matrix.kronecker (G (q : E5)) (1 : K);
  transport x p * transport p x = (1 : M) ∧
  transport p x * transport x p = (1 : M) ∧
  G (x : E5) * transport p x = transport p x * G (p : E5) ∧
  transport x p * U θ = U θ * transport x' p ∧
  ∀ (L B : K) (a : ℝ),
    let twisted := Matrix.kronecker (U θ) L;
    let coefficient := a • Matrix.kronecker (transport x x') B;
    Matrix.trace (grade x * twisted * coefficient) =
      a • Matrix.trace (grade p * Matrix.kronecker (U θ * H) (L * B)) ∧
    Matrix.trace (grade x * twisted * coefficient) = 0
:= by

  intro M K G U transport p e hp heo he2 he3 he ρ φ θ hρ hρhi n x hx x' H grade
  obtain ⟨hpx, _, _, _, _, hFixedTrace⟩ :=
    S4ActualFixedNormalTriangleSpinCancellation.the_actual_short_normal_triangle_gives_zero_twisted_u0_supertrace.2.2
      p e hp he2 he3 he ρ φ θ hρ hρhi x hx
  have hxp : 0 < inner ℝ (x : E5) (p : E5) := by
    rw [real_inner_comm]
    exact hpx
  have hInv : transport x p * transport p x = (1 : M) :=
    reverse_transport_mul p x hpx
  have hInv' : transport p x * transport x p = (1 : M) :=
    reverse_transport_mul x p hxp
  have hGrade : G (x : E5) * transport p x = transport p x * G (p : E5) :=
    transport_intertwines_grade p x
  have hRotate : transport x p * U θ = U θ * transport x' p :=
    transport_intertwines_rotation p x hp θ
  refine ⟨hInv, hInv', hGrade, hRotate, ?_⟩
  intro L B a twisted coefficient
  let R := Matrix.kronecker (transport p x) (1 : K)
  let S := Matrix.kronecker (transport x p) (1 : K)
  let W := twisted * Matrix.kronecker (transport x x') B
  have hKronInv : R * S = 1 := by
    dsimp only [R, S]
    rw [kronecker_product, hInv', mul_one]
    exact Matrix.one_kronecker_one
  have hKronGrade : grade x * R = R * grade p := by
    dsimp only [grade, R]
    rw [kronecker_product, kronecker_product, hGrade]
  have hSpinMoved : transport x p * (U θ * transport x x') * transport p x = U θ * H := by
    rw [← mul_assoc (transport x p) (U θ), hRotate]
    simp only [H, mul_assoc]
  have hMoved : S * W * R = Matrix.kronecker (U θ * H) (L * B) := by
    simp only [S, W, twisted, R, kronecker_product, one_mul, mul_one, hSpinMoved]
  have hScale :
      Matrix.trace (grade x * twisted * coefficient) = a • Matrix.trace (grade x * W) := by
    change Matrix.trace (grade x * twisted * (a • Matrix.kronecker (transport x x') B)) = _
    rw [mul_smul_comm, Matrix.trace_smul, mul_assoc]
  have hTrace : Matrix.trace (grade x * twisted * coefficient) =
      a • Matrix.trace (grade p * Matrix.kronecker (U θ * H) (L * B)) := by
    rw [hScale, trace_move_grade R S (grade x) (grade p) W hKronInv hKronGrade, hMoved]
  have hOutward := S4NativeClifford.OutwardVolume.native_outward_volume p e heo he
  have hBase : Matrix.trace (grade p * Matrix.kronecker (U θ * H) (L * B)) = 0 := by
    simpa only [grade, hOutward] using hFixedTrace (L * B)
  exact ⟨hTrace, by rw [hTrace, hBase, smul_zero]⟩

run_cmd logBoundary "EXACT_ORIGINAL_B720_TRACE_IN_SOURCE_FRAME"
run_cmd logBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualLeadingTwistedHeatTraceVanishesInItsFrame
