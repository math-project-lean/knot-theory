import KnotHolonomy.ProofExecution20261113.S4ProjectedCoordinateCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4ChiralCurvatureSelector

noncomputable section

open scoped BigOperators InnerProductSpace Manifold Matrix
open Bundle Manifold Module

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4ProjectedFiniteSpinCurvatureContraction

open KnotHolonomy.ProofExecution20261113

private abbrev S4 := S4StereographicMetric.S4
private abbrev E5 := S4StereographicMetric.E5
private abbrev M := S4ChiralCurvatureSelector.M

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B194:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5cf31a31a2a6_B194_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B194" then
    IO.FS.withFile "B194_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def ambientBasis (i : Fin 5) : E5 := EuclideanSpace.single i (1 : ℝ)

private def projectedFrame (p : S4) (i : Fin 5) : TangentSpace (𝓡 4) p :=
  S4NativeProjectedConnection.tangentProjection p (ambientBasis i)

private def ambientGammaLinear : E5 →ₗ[ℝ] M where
  toFun := S4AmbientClifford.G
  map_add' x y := by
    simp [S4AmbientClifford.G, Finset.sum_add_distrib, add_smul]
  map_smul' r x := by
    simp only [S4AmbientClifford.G, PiLp.smul_apply, Complex.ofReal_mul, Finset.smul_sum,
      ← smul_assoc, Complex.real_smul, smul_eq_mul, RingHom.id_apply]

private def ambientColumnLinear (p : S4) : TangentSpace (𝓡 4) p →L[ℝ] E5 :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E5)).toContinuousLinearMap ∘L
    mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) p

private def nativeCliffordLinear (p : S4) : TangentSpace (𝓡 4) p →ₗ[ℝ] M where
  toFun := S4NativeClifford.nativeClifford p
  map_add' u v := by
    change S4AmbientClifford.G (p : E5) * ambientGammaLinear (ambientColumnLinear p (u + v)) =
      S4AmbientClifford.G (p : E5) * ambientGammaLinear (ambientColumnLinear p u) +
        S4AmbientClifford.G (p : E5) * ambientGammaLinear (ambientColumnLinear p v)
    rw [map_add, map_add, mul_add]
  map_smul' r v := by
    change S4AmbientClifford.G (p : E5) * ambientGammaLinear (ambientColumnLinear p (r • v)) =
      r • (S4AmbientClifford.G (p : E5) * ambientGammaLinear (ambientColumnLinear p v))
    rw [map_smul, map_smul, mul_smul_comm]

private theorem projected_clifford_resolution (p : S4) (v : TangentSpace (𝓡 4) p) :
    (∑ i : Fin 5, (S4StereographicMetric.roundInner p (projectedFrame p i) v : ℂ) •
      S4NativeClifford.nativeClifford p (projectedFrame p i)) = S4NativeClifford.nativeClifford p v := by
  have h : (∑ i : Fin 5, S4StereographicMetric.roundInner p (projectedFrame p i) v •
      projectedFrame p i) = v :=
    (S4ProjectedCoordinateCovariantDerivative.projectedCoordinates_radial_and_parseval p).2 v
  change (∑ i : Fin 5, (S4StereographicMetric.roundInner p (projectedFrame p i) v : ℂ) •
      nativeCliffordLinear p (projectedFrame p i)) = nativeCliffordLinear p v
  calc
    _ = ∑ i : Fin 5, S4StereographicMetric.roundInner p (projectedFrame p i) v •
        nativeCliffordLinear p (projectedFrame p i) := by
      apply Finset.sum_congr rfl
      intro i _
      ext k l
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    _ = _ := by
      simp_rw [← map_smul]
      rw [← map_sum, h]

run_cmd recordBoundary "PROJECTED_CLIFFORD_RESOLUTION_END"

private theorem projected_gram_diagonal (p : S4) (i : Fin 5) :
    S4StereographicMetric.roundInner p (projectedFrame p i) (projectedFrame p i) =
      1 - (inner ℝ (p : E5) (ambientBasis i)) ^ 2 := by
  let x := S4OutwardNativeOrientation.ambientColumn p (projectedFrame p i)
  let e := ambientBasis i
  let α := inner ℝ (p : E5) e
  have hx : x = e - α • (p : E5) := S4NativeProjectedConnection.projection_values.1 p e
  have hperp : inner ℝ (p : E5) x = 0 :=
    S4NativeClifford.native_clifford_contract.1 p (projectedFrame p i)
  have he : inner ℝ e e = 1 := by
    simp [e, ambientBasis, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]
  have hα : inner ℝ e (p : E5) = α := real_inner_comm _ _
  change inner ℝ x x = 1 - α ^ 2
  calc
    inner ℝ x x = inner ℝ (e - α • (p : E5)) x :=
      congrArg (fun w : E5 => inner ℝ w x) hx
    _ = inner ℝ e x := by
      rw [inner_sub_left, real_inner_smul_left, hperp, mul_zero, sub_zero]
    _ = _ := by rw [hx, inner_sub_right, real_inner_smul_right, he, hα, pow_two]

private theorem projection_gram_trace (p : S4) :
    (∑ i : Fin 5, S4StereographicMetric.roundInner p (projectedFrame p i) (projectedFrame p i)) = 4 := by
  let α (i : Fin 5) := inner ℝ (p : E5) (ambientBasis i)
  have hBasis : (∑ i : Fin 5, α i • ambientBasis i) = (p : E5) := by
    simpa only [α, ambientBasis, EuclideanSpace.basisFun_apply, real_inner_comm] using
      (EuclideanSpace.basisFun (Fin 5) ℝ).sum_repr' (p : E5)
  have hUnit : (∑ i : Fin 5, (α i) ^ 2) = 1 := by
    calc
      _ = inner ℝ (∑ i : Fin 5, α i • ambientBasis i) (p : E5) := by
        rw [sum_inner]
        apply Finset.sum_congr rfl
        intro i _
        have hi : inner ℝ (ambientBasis i) (p : E5) = α i := real_inner_comm _ _
        rw [real_inner_smul_left, hi, pow_two]
      _ = 1 := by
        rw [hBasis, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p]
        norm_num
  simp_rw [projected_gram_diagonal]
  change (∑ i : Fin 5, (1 - (α i) ^ 2)) = 4
  rw [Finset.sum_sub_distrib, hUnit]
  norm_num

run_cmd recordBoundary "PROJECTED_GRAM_TRACE_END"

private theorem clifford_square (p : S4) (v : TangentSpace (𝓡 4) p) :
    S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p v =
      -(S4StereographicMetric.roundInner p v v : ℂ) • (1 : M) := by
  let C := S4NativeClifford.nativeClifford p v
  have h := (S4NativeClifford.native_clifford_contract.2.1 p v v).1
  change C * C + C * C = _ at h
  change C * C = _
  calc
    C * C = (1 / 2 : ℂ) • (C * C + C * C) := by module
    _ = _ := by
      rw [h, smul_smul]
      congr 1 <;> ring

private theorem clifford_curvature_term (A B : M) (a b g : ℂ)
    (hAA : A * A = (-a) • (1 : M)) (hBB : B * B = (-b) • (1 : M))
    (hAB : A * B + B * A = ((-2 : ℂ) * g) • (1 : M)) :
    (A * B) * ((-(1 / 4 : ℂ)) • (A * B - B * A)) =
      (1 / 2 : ℂ) • ((a * b) • (1 : M) + g • (A * B)) := by
  have hBA : B * A = ((-2 : ℂ) * g) • (1 : M) - A * B :=
    eq_sub_of_add_eq ((add_comm (B * A) (A * B)).trans hAB)
  have hBlock : (A * A) * (B * B) = (a * b) • (1 : M) := by
    rw [hAA, hBB]
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
    congr 1 <;> ring
  have hABBA : (A * B) * (B * A) = (a * b) • (1 : M) := by
    calc
      _ = A * (B * B) * A := by noncomm_ring
      _ = _ := by
        rw [hBB]
        simp only [mul_smul_comm, smul_mul_assoc, mul_one, hAA, smul_smul]
        congr 1 <;> ring
  have hABAB : (A * B) * (A * B) = ((-2 : ℂ) * g) • (A * B) - (a * b) • (1 : M) := by
    calc
      _ = A * (B * A) * B := by noncomm_ring
      _ = _ := by
        rw [hBA, mul_sub, sub_mul, show A * (A * B) * B = (A * A) * (B * B) by noncomm_ring, hBlock]
        simp only [mul_smul_comm, smul_mul_assoc, mul_one]
  rw [mul_smul_comm, mul_sub, hABAB, hABBA]
  first | module

run_cmd recordBoundary "CLIFFORD_CURVATURE_ALGEBRA_END"

theorem projected_finite_spin_curvature_contraction :
∀ (p : S4StereographicMetric.S4),
let X := fun j : Fin 5 =>
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single j (1 : ℝ));
let c := fun j : Fin 5 => S4NativeClifford.nativeClifford p (X j);
(1 / 2 : ℂ) • (∑ i : Fin 5, ∑ j : Fin 5,
  (c i * c j) * S4ChiralCurvatureSelector.finiteCurvature p (X i) (X j)) =
  (3 : ℂ) • (1 : S4ChiralCurvatureSelector.M) := by
  intro p
  dsimp only
  let X := projectedFrame p
  let c := fun i : Fin 5 => S4NativeClifford.nativeClifford p (X i)
  let g : Fin 5 → Fin 5 → ℂ := fun i j => (S4StereographicMetric.roundInner p (X i) (X j) : ℂ)
  let a := fun i : Fin 5 => g i i
  have hTrace : (∑ i : Fin 5, a i) = (4 : ℂ) := by
    have h := congrArg Complex.ofReal (projection_gram_trace p)
    simpa only [Complex.ofReal_sum, Complex.ofReal_ofNat, a, g, X] using h
  have hSquare (i : Fin 5) : c i * c i = (-a i) • (1 : M) := clifford_square p (X i)
  have hResolve (j : Fin 5) : (∑ i : Fin 5, g i j • c i) = c j :=
    projected_clifford_resolution p (X j)
  have hDiagonal :
      (∑ i : Fin 5, ∑ j : Fin 5, (a i * a j) • (1 : M)) = (16 : ℂ) • (1 : M) := by
    calc
      _ = (∑ i : Fin 5, ∑ j : Fin 5, a i * a j) • (1 : M) := by
        simp only [Finset.sum_smul]
      _ = _ := by rw [← Finset.sum_mul_sum, hTrace]; norm_num
  have hGram :
      (∑ i : Fin 5, ∑ j : Fin 5, g i j • (c i * c j)) = (-4 : ℂ) • (1 : M) := by
    calc
      _ = ∑ j : Fin 5, ∑ i : Fin 5, g i j • (c i * c j) := Finset.sum_comm
      _ = ∑ j : Fin 5, (∑ i : Fin 5, g i j • c i) * c j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        simp only [smul_mul_assoc]
      _ = ∑ j : Fin 5, (-a j) • (1 : M) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hResolve j, hSquare j]
      _ = _ := by rw [← Finset.sum_smul, Finset.sum_neg_distrib, hTrace]
  have hTerm (i j : Fin 5) :
      (c i * c j) * S4ChiralCurvatureSelector.finiteCurvature p (X i) (X j) =
        (1 / 2 : ℂ) • ((a i * a j) • (1 : M) + g i j • (c i * c j)) := by
    rw [S4ChiralCurvatureSelector.finiteCurvature_native]
    exact clifford_curvature_term (c i) (c j) (a i) (a j) (g i j) (hSquare i) (hSquare j)
      (S4NativeClifford.native_clifford_contract.2.1 p (X i) (X j)).1
  change (1 / 2 : ℂ) • (∑ i : Fin 5, ∑ j : Fin 5,
    (c i * c j) * S4ChiralCurvatureSelector.finiteCurvature p (X i) (X j)) = _
  have hSum :
      (∑ i : Fin 5, ∑ j : Fin 5,
        (c i * c j) * S4ChiralCurvatureSelector.finiteCurvature p (X i) (X j)) =
      (1 / 2 : ℂ) •
        ((∑ i : Fin 5, ∑ j : Fin 5, (a i * a j) • (1 : M)) +
          (∑ i : Fin 5, ∑ j : Fin 5, g i j • (c i * c j))) := by
    simp only [hTerm, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  rw [hSum, hDiagonal, hGram]
  first | module

run_cmd recordBoundary "PROJECTED_FINITE_CONTRACTION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ProjectedFiniteSpinCurvatureContraction
