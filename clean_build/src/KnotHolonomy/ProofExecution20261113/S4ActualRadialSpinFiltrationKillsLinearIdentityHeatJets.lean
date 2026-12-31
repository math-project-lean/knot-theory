import KnotHolonomy.ProofExecution20261113.S4OriginalSpinRotationCovariant
import KnotHolonomy.ProofExecution20261113.S4SameNormalProjectedConnectionTrace
import KnotHolonomy.ProofExecution20261113.S4IdentityFilteredHeatCoefficient
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Normed

noncomputable section
open Set Function Filter KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Module Manifold
open scoped BigOperators Pointwise ContDiff InnerProductSpace _root_.Topology Interval Manifold Matrix ComplexConjugate Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4ActualRadialSpinFiltrationKillsLinearIdentityHeatJets


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B722:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_414f12fb4c52_B722_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

set_option backward.isDefEq.respectTransparency false

private abbrev Spin := S4AmbientClifford.M
private abbrev Gauge := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Full := Matrix ((Fin 2 ⊕ Fin 2) × Fin 2) ((Fin 2 ⊕ Fin 2) × Fin 2) ℂ
private abbrev gam := S4AmbientClifford.gam
private abbrev G := S4AmbientClifford.G
private abbrev kron : Spin → Gauge → Full := Matrix.kronecker
private abbrev bN := S4StereographicMetric.basis

private def gammaLinear : E5 →ₗ[ℝ] Spin where
  toFun := G
  map_add' x y := by
    simp [G, S4AmbientClifford.G, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [G, S4AmbientClifford.G, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro i _
    ext j k
    simp [Complex.real_smul, Complex.ofReal_mul]

private def gammaCLM : E5 →L[ℝ] Spin := gammaLinear.toContinuousLinearMap

private theorem polar_clifford (x y : E5) :
    G x * G y + G y * G x = ((2 : ℂ) * (inner ℝ x y : ℂ)) • (1 : Spin) := by
  have h := S4AmbientClifford.ambient_clifford.1 x y
  simpa [PiLp.inner_apply, Real.inner_apply, map_sum, mul_comm] using h

private theorem anti_clifford (x y : E5) (h : inner ℝ x y = 0) :
    G x * G y = -(G y * G x) := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [polar_clifford, h]
  simp

private theorem trace_zero_by_involution (J T : Spin) (hJ : J * J = 1)
    (hAnti : J * T = -(T * J)) : Matrix.trace T = 0 := by
  have hConj : (J * T) * J = -T := by
    rw [hAnti, neg_mul, mul_assoc, hJ, mul_one]
  have hCyc : Matrix.trace ((J * T) * J) = Matrix.trace T := by
    rw [Matrix.trace_mul_comm (J * T) J, ← mul_assoc, hJ, one_mul]
  rw [hConj, Matrix.trace_neg] at hCyc
  exact CharZero.eq_neg_self_iff.mp hCyc.symm

private theorem gamma_single (i : Fin 5) : G (EuclideanSpace.single i (1 : ℝ)) = gam i := by
  classical
  change (∑ a : Fin 5, ((EuclideanSpace.single i (1 : ℝ)) a : ℂ) • gam a) = gam i
  simp [EuclideanSpace.single]

private theorem gamma_basis_square_trace (i : Fin 5) :
    gam i * gam i = (1 : Spin) ∧ Matrix.trace (gam i) = 0 := by
  let p : S4 := ⟨EuclideanSpace.single i (1 : ℝ),
    mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have h := S4AmbientClifford.ambient_clifford.2.2 p
  change G (EuclideanSpace.single i (1 : ℝ)) * G (EuclideanSpace.single i (1 : ℝ)) = 1 ∧
    Matrix.trace (G (EuclideanSpace.single i (1 : ℝ))) = 0 at h
  simpa only [gamma_single] using h

private theorem basis_anticommutes (i j : Fin 5) (h : i ≠ j) :
    gam i * gam j = -(gam j * gam i) := by
  have hInner : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single, h]
  simpa only [gamma_single] using anti_clifford _ _ hInner

private theorem triple_gamma_trace (i j k : Fin 5) :
    Matrix.trace (gam i * gam j * gam k) = 0 := by
  classical
  have hCard : ({i, j, k} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
    have hLe : ({i, j, k} : Finset (Fin 5)).card ≤ 3 := Finset.card_le_three
    simpa using hLe.trans_lt (by decide : 3 < 5)
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard
  have hi : t ≠ i := fun h => ht (by simp [h])
  have hj : t ≠ j := fun h => ht (by simp [h])
  have hk : t ≠ k := fun h => ht (by simp [h])
  apply trace_zero_by_involution (gam t) _ (gamma_basis_square_trace t).1
  calc
    _ = (gam t * gam i) * gam j * gam k := by noncomm_ring
    _ = -(gam i * (gam t * gam j) * gam k) := by
      rw [basis_anticommutes t i hi]
      noncomm_ring
    _ = gam i * gam j * (gam t * gam k) := by
      rw [basis_anticommutes t j hj]
      noncomm_ring
    _ = _ := by
      rw [basis_anticommutes t k hk]
      noncomm_ring

private theorem cliff_trace (x : E5) : Matrix.trace (G x) = 0 := by
  change Matrix.trace (∑ i : Fin 5, (x i : ℂ) • gam i) = 0
  simp only [Matrix.trace_sum, Matrix.trace_smul,
    fun i => (gamma_basis_square_trace i).2, smul_zero, Finset.sum_const_zero]

private theorem cliff_triple_trace (x y z : E5) : Matrix.trace (G x * G y * G z) = 0 := by
  change Matrix.trace
    ((∑ i : Fin 5, (x i : ℂ) • gam i) * (∑ j : Fin 5, (y j : ℂ) • gam j) *
      (∑ k : Fin 5, (z k : ℂ) • gam k)) = 0
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_sum, Matrix.trace_smul, triple_gamma_trace, smul_zero, Finset.sum_const_zero]

run_cmd recordBoundary "ACTUAL_SINGLE_AND_TRIPLE_AMBIENT_CLIFFORD_TRACES"

private def complexTrace (P : Full) : Full →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap ((Fin 2 ⊕ Fin 2) × Fin 2) ℂ (α := ℂ)).comp (LinearMap.mulLeft ℂ P)

private def trCLM (P : Full) : Full →L[ℝ] ℂ :=
  ((complexTrace P).restrictScalars ℝ).toContinuousLinearMap

private theorem kron_mul (A B : Spin) (X Y : Gauge) :
    kron A X * kron B Y = kron (A * B) (X * Y) :=
  (Matrix.mul_kronecker_mul A B X Y).symm

private theorem kron_one : kron (1 : Spin) (1 : Gauge) = (1 : Full) :=
  Matrix.one_kronecker_one

private theorem trace_kron (A : Spin) (X : Gauge) :
    Matrix.trace (kron A X) = Matrix.trace A * Matrix.trace X :=
  Matrix.trace_kronecker A X

private abbrev fslot {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (i : Fin 4) (f : E4 → X) (x : E4) : X := fderiv ℝ f x (bN i)

private theorem zero_linear_derivative {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (f : E4 → X) {O : Set E4} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (hT : ∀ x ∈ O, T (f x) = 0) (i : Fin 4) (x : E4) (hx : x ∈ O) :
    T (fslot i f x) = 0 := by
  have hF : DifferentiableAt ℝ f x := (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have heq : (fun y : E4 => T (f y)) =ᶠ[𝓝 x] (fun _ => (0 : Y)) := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact hT y hy
  have hD : fderiv ℝ (fun y => T (f y)) x (bN i) = T (fslot i f x) :=
    DFunLike.congr_fun (T.hasFDerivAt.comp x hF.hasFDerivAt).fderiv (bN i)
  rw [← hD, heq.fderiv_eq]
  simp

private theorem trace_kronecker_left (P X : Spin) (Y : Gauge) :
    Matrix.trace (kron P (1 : Gauge) * kron X Y) = Matrix.trace (P * X) * Matrix.trace Y := by
  rw [kron_mul, one_mul, trace_kron]

private theorem trace_transport_grade {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q R Ri J : Matrix ι ι ℂ) (hR : R * Ri = 1) (hInter : Q * R = R * P) :
    Matrix.trace (P * (Ri * J * R)) = Matrix.trace (Q * J) := by
  calc
    _ = Matrix.trace ((P * Ri * J) * R) := by congr 1; noncomm_ring
    _ = Matrix.trace (R * (P * Ri * J)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((R * P * Ri) * J) := by congr 1; noncomm_ring
    _ = _ := by rw [← hInter, mul_assoc Q R Ri, hR, mul_one]

private def kronCLM : Spin →L[ℝ] Gauge →L[ℝ] Full :=
  let L : Spin →ₗ[ℝ] Gauge →ₗ[ℝ] Full := Matrix.kroneckerBilinear (R := ℝ)
  let intoContinuous : (Gauge →ₗ[ℝ] Full) →ₗ[ℝ] Gauge →L[ℝ] Full :=
    (LinearMap.toContinuousLinearMap :
      (Gauge →ₗ[ℝ] Full) ≃ₗ[ℝ] (Gauge →L[ℝ] Full)).toLinearMap
  (intoContinuous.comp L).toContinuousLinearMap

private theorem kron_derivative {S : E4 → Spin} {B : E4 → Gauge} {x : E4}
    (hS : DifferentiableAt ℝ S x) (hB : DifferentiableAt ℝ B x) (i : Fin 4) :
    fslot i (fun y => kron (S y) (B y)) x =
      kron (S x) (fslot i B x) + kron (fslot i S x) (B x) := by
  have hLeft : HasFDerivAt (fun y => kronCLM (S y))
      (kronCLM.comp (fderiv ℝ S x)) x := kronCLM.hasFDerivAt.comp x hS.hasFDerivAt
  exact DFunLike.congr_fun (hLeft.clm_apply hB.hasFDerivAt).fderiv (bN i)

private def spinRead (p : S4) : E5 →L[ℝ] Spin :=
  ((LinearMap.mulRight ℝ (G (p : E5))).comp gammaLinear).toContinuousLinearMap

private def spinCoefficient (p : S4) (a : E4 → ℝ) (v : E4 → E5) (x : E4) : Spin :=
  a x • (1 : Spin) + G (v x) * G (p : E5)

private theorem spin_derivative (p : S4) (a : E4 → ℝ) (v : E4 → E5) {x : E4}
    (ha : DifferentiableAt ℝ a x) (hv : DifferentiableAt ℝ v x) :
    HasFDerivAt (spinCoefficient p a v)
      ((ContinuousLinearMap.toSpanSingleton ℝ (1 : Spin)).comp (fderiv ℝ a x) +
        (spinRead p).comp (fderiv ℝ v x)) x :=
  (((ContinuousLinearMap.toSpanSingleton ℝ (1 : Spin)).hasFDerivAt.comp x ha.hasFDerivAt).add
    ((spinRead p).hasFDerivAt.comp x hv.hasFDerivAt))

private theorem trace_spin_derivative (p : S4) (a : E4 → ℝ) (v : E4 → E5)
    {O : Set E4} (hO : IsOpen O) (ha : ContDiffOn ℝ ∞ a O) (hv : ContDiffOn ℝ ∞ v O)
    (horth : ∀ x ∈ O, inner ℝ (p : E5) (v x) = 0) (i : Fin 4) (x : E4) (hx : x ∈ O) :
    Matrix.trace (G (p : E5) * ((spinCoefficient p a v x)ᴴ * fslot i (spinCoefficient p a v) x)) = 0 := by
  let P := G (p : E5)
  let X := G (v x)
  let Y := G (fslot i v x)
  have hP : P * P = 1 := (S4AmbientClifford.ambient_clifford.2.2 p).1
  have hPX : P * X = -(X * P) := anti_clifford _ _ (horth x hx)
  have hdy : inner ℝ (p : E5) (fslot i v x) = 0 :=
    zero_linear_derivative (innerSL ℝ (p : E5)) v hO hv horth i x hx
  have hPY : P * Y = -(Y * P) := anti_clifford _ _ hdy
  have hPXP : P * (X * P) = -X := by
    rw [← mul_assoc, hPX, neg_mul, mul_assoc, hP, mul_one]
  have hPYP : P * (Y * P) = -Y := by
    rw [← mul_assoc, hPY, neg_mul, mul_assoc, hP, mul_one]
  have hCross : (X * P) * (Y * P) = -(X * Y) := by
    rw [mul_assoc, hPYP, mul_neg]
  have hAdj : (spinCoefficient p a v x)ᴴ = a x • (1 : Spin) - X * P := by
    change (a x • (1 : Spin) + G (v x) * G (p : E5))ᴴ = a x • (1 : Spin) - X * P
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, S4AmbientClifford.ambient_clifford.2.1, star_trivial]
    change a x • (1 : Spin) + P * X = a x • (1 : Spin) - X * P
    rw [hPX, sub_eq_add_neg]
  have hd : fslot i (spinCoefficient p a v) x = (fslot i a x) • (1 : Spin) + Y * P := by
    have h := spin_derivative p a v
      ((ha.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
      ((hv.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
    exact DFunLike.congr_fun h.fderiv (bN i)
  have hTraceP : Matrix.trace P = 0 := cliff_trace _
  have hTraceX : Matrix.trace X = 0 := cliff_trace _
  have hTraceY : Matrix.trace Y = 0 := cliff_trace _
  have hTraceProd : Matrix.trace (P * (X * Y)) = 0 := by
    rw [← mul_assoc]
    exact cliff_triple_trace _ _ _
  change Matrix.trace (P * ((spinCoefficient p a v x)ᴴ * fslot i (spinCoefficient p a v) x)) = 0
  rw [hAdj, hd]
  simp only [sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, hCross, hPXP, hPYP, mul_neg, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_neg, hTraceP, hTraceX, hTraceY, hTraceProd, smul_zero,
    neg_zero, add_zero, sub_zero]

run_cmd recordBoundary "ACTUAL_SPIN_DERIVATIVE_AND_GRADE_TRACE"

private theorem trace_radial_connection (P : Spin) (S ds C : Spin)
    (B Bi db A : Gauge) (hS : Sᴴ * S = 1) (hB : Bi * B = 1)
    (hP : Matrix.trace P = 0)
    (hd : Matrix.trace (P * (Sᴴ * ds)) = 0)
    (hC : Matrix.trace (P * (Sᴴ * C * S)) = 0) :
    Matrix.trace (kron P (1 : Gauge) *
      (kron Sᴴ Bi * ((kron S db + kron ds B) +
        (kron C (1 : Gauge) + kron (1 : Spin) A) * kron S B))) = 0 := by
  have hSplit :
      kron Sᴴ Bi * ((kron S db + kron ds B) +
        (kron C (1 : Gauge) + kron (1 : Spin) A) * kron S B) =
      (kron (1 : Spin) (Bi * db) + kron (Sᴴ * ds) (1 : Gauge)) +
        (kron (Sᴴ * C * S) (1 : Gauge) + kron (1 : Spin) (Bi * A * B)) := by
    simp only [mul_add, add_mul, kron_mul,
      hS, hB, one_mul, mul_assoc]
  rw [hSplit]
  simp only [mul_add, Matrix.trace_add, trace_kronecker_left, mul_one, hP, hd, hC,
    zero_mul, add_zero]

private theorem projected_native_clifford (p : S4) (u : E5) (hu : inner ℝ (p : E5) u = 0) :
    S4NativeClifford.nativeClifford p (S4NativeProjectedConnection.tangentProjection p u) =
      G (p : E5) * G u := by
  change G (p : E5) * G (S4OutwardNativeOrientation.ambientColumn p
    (S4NativeProjectedConnection.tangentProjection p u)) = _
  rw [S4NativeProjectedConnection.projection_values.1, hu, zero_smul, sub_zero]

private theorem trace_spin_pair (p : S4) (u v : E5) (hu : inner ℝ (p : E5) u = 0) :
    Matrix.trace (G (p : E5) * ((G (p : E5) * G u) * (G (p : E5) * G v))) = 0 := by
  let P := G (p : E5)
  let X := G u
  let Y := G v
  have hP : P * P = 1 := (S4AmbientClifford.ambient_clifford.2.2 p).1
  have hPX : P * X = -(X * P) := anti_clifford _ _ hu
  have hProd : (P * X) * (P * Y) = -(X * Y) := by
    calc
      _ = (P * X * P) * Y := by noncomm_ring
      _ = _ := by rw [hPX, neg_mul, mul_assoc X P P, hP, mul_one, neg_mul]
  change Matrix.trace (P * ((P * X) * (P * Y))) = 0
  rw [hProd, mul_neg, Matrix.trace_neg, ← mul_assoc]
  exact neg_eq_zero.mpr (cliff_triple_trace (p : E5) u v)

private theorem trace_actual_potential (p : S4) (U : Fin 4 → E5)
    (hu : ∀ i, inner ℝ (p : E5) (U i) = 0)
    (g : Fin 4 → Fin 4 → ℝ) (F : Fin 4 → Fin 4 → Gauge) :
    Matrix.trace (kron (G (p : E5)) (1 : Gauge) *
      ((3 : ℂ) • (1 : Full) + (1 / 2 : ℂ) •
        ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        (g i k * g j l) • kron ((G (p : E5) * G (U i)) * (G (p : E5) * G (U j))) (F k l))) = 0 := by
  let T := complexTrace (kron (G (p : E5)) (1 : Gauge))
  have hOne : T (1 : Full) = 0 := by
    change Matrix.trace (kron (G (p : E5)) (1 : Gauge) * 1) = 0
    rw [mul_one, trace_kron, cliff_trace, zero_mul]
  have hSummand (i j : Fin 4) (K : Gauge) :
      T (kron ((G (p : E5) * G (U i)) * (G (p : E5) * G (U j))) K) = 0 := by
    change Matrix.trace (kron (G (p : E5)) (1 : Gauge) *
      kron ((G (p : E5) * G (U i)) * (G (p : E5) * G (U j))) K) = 0
    rw [trace_kronecker_left, trace_spin_pair p _ _ (hu i), zero_mul]
  have hReal (s : ℝ) (X : Full) : T (s • X) = s • T X :=
    (T.restrictScalars ℝ).map_smul s X
  change T ((3 : ℂ) • (1 : Full) + (1 / 2 : ℂ) •
        ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        (g i k * g j l) • kron ((G (p : E5) * G (U i)) * (G (p : E5) * G (U j))) (F k l)) = 0
  simp only [map_add, map_smul, map_sum, hReal, hOne, hSummand, smul_zero,
    Finset.sum_const_zero, add_zero]

run_cmd recordBoundary "ACTUAL_KRONECKER_CONNECTION_AND_CURVATURE_LINEAR_TRACE"

theorem the_actual_radial_spin_gauge_linear_heat_jets_have_zero_supertrace :
  let M := S4AmbientClifford.M;
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  let I := (Fin 2 ⊕ Fin 2) × Fin 2;
  let W := Matrix I I ℂ;
  let G := S4AmbientClifford.G;
  ∀ (p : S4) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
    b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p →
    (∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) →
  let c₀ := fun i : Fin 4 => S4NativeClifford.nativeClifford p (b i);
  let grade := Matrix.kronecker (-(c₀ 0 * c₀ 1 * c₀ 2 * c₀ 3)) (1 : K);
  let str := fun (m : W) => Matrix.trace (grade * m);
  ∀ (O : Set E4), IsOpen O →
  ∀ (q : E4 → S4) (a : E4 → ℝ) (v : E4 → E5) (B Binv : E4 → K),
    ContDiffOn ℝ ∞ a O → ContDiffOn ℝ ∞ v O → ContDiffOn ℝ ∞ B O →
    (∀ x ∈ O, inner ℝ (p : E5) (v x) = 0) →
  let S := fun (x : E4) => a x • (1 : M) + G (v x) * G (p : E5);
    (∀ x ∈ O, (S x)ᴴ * S x = (1 : M) ∧ S x * (S x)ᴴ = (1 : M) ∧
      G (q x : E5) * S x = S x * G (p : E5)) →
    (∀ x ∈ O, Binv x * B x = (1 : K) ∧ B x * Binv x = (1 : K)) →
  ∀ (U : Fin 4 → E4 → E5) (Λg : Fin 4 → E4 → K)
    (F : Fin 4 → Fin 4 → E4 → K) (aVol : E4 → ℝ)
    (gInv : Fin 4 → Fin 4 → E4 → ℝ) (LC : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ),
    (∀ i x, x ∈ O → inner ℝ (q x : E5) (U i x) = 0) →
  let e := fun (i : Fin 4) (x : E4) =>
    S4NativeProjectedConnection.tangentProjection (q x) (U i x);
  let c := fun (i : Fin 4) (x : E4) => S4NativeClifford.nativeClifford (q x) (e i x);
  let R := fun (x : E4) => Matrix.kronecker (S x) (B x);
  let Rinv := fun (x : E4) => Matrix.kronecker (S x)ᴴ (Binv x);
  let lambda := fun (i : Fin 4) (x : E4) =>
    Matrix.kronecker (S4GrassmannConnection.connectionForm (q x) (e i x)) (1 : K) +
    Matrix.kronecker (1 : M) (Λg i x);
  let V := fun (x : E4) => (3 : ℂ) • (1 : W) + (1 / 2 : ℂ) •
    ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
      (gInv i k x * gInv j l x) • Matrix.kronecker (c i x * c j x) (F k l x);
  let d := fun (i : Fin 4) (f : E4 → W) (x : E4) =>
    fderiv ℝ f x (S4StereographicMetric.basis i);
  let dR := fun (i : Fin 4) (f : E4 → ℝ) (x : E4) =>
    fderiv ℝ f x (S4StereographicMetric.basis i);
  let Ar := fun (i : Fin 4) (x : E4) => Rinv x * (d i R x + lambda i x * R x);
  let Vr := fun (x : E4) => Rinv x * V x * R x;
  let Lr := fun (x : E4) =>
    ∑ i : Fin 4, ∑ j : Fin 4, gInv i j x •
      (d i (Ar j) x + ((aVol x)⁻¹ * dR i aVol x) • Ar j x +
        ((aVol x)⁻¹ * dR j aVol x) • Ar i x - ∑ k : Fin 4, LC k i j x • Ar k x);
  let lap := fun (f : E4 → W) (x : E4) => ∑ i : Fin 4, d i (d i f) x;
    (∀ i, ContDiffOn ℝ ∞ (Ar i) O) → ContDiffOn ℝ ∞ Vr O → ContDiffOn ℝ ∞ Lr O →
    (∀ x ∈ O, Rinv x * R x = (1 : W) ∧ R x * Rinv x = (1 : W) ∧
      (∀ i, str (Ar i x) = 0) ∧ str (Vr x) = 0 ∧ str (Lr x) = 0) ∧
    ∀ x ∈ O, str (lap Vr x) = 0 ∧ str (lap Lr x) = 0 := by
  intro M K I W G₀ p b hbOrient hbRound c₀ grade str O hO q a v B Binv ha hv hB hOrth S hSpin hBInv U Λg F aVol gInv LC hU e c R Rinv lambda V d dR Ar Vr Lr lap hArSm hVrSm hLrSm
  have hGrade : grade = kron (G (p : E5)) (1 : Gauge) := by
    change kron (-(c₀ 0 * c₀ 1 * c₀ 2 * c₀ 3)) (1 : Gauge) = _
    rw [show -(c₀ 0 * c₀ 1 * c₀ 2 * c₀ 3) = G (p : E5) from
      S4NativeClifford.OutwardVolume.native_outward_volume p b hbOrient hbRound]
  let T := trCLM grade
  have hInv (x : E4) (hx : x ∈ O) : Rinv x * R x = (1 : W) ∧ R x * Rinv x = (1 : W) := by
    constructor
    · change kron (S x)ᴴ (Binv x) * kron (S x) (B x) = _
      rw [kron_mul, (hSpin x hx).1, (hBInv x hx).1, kron_one]
    · change kron (S x) (B x) * kron (S x)ᴴ (Binv x) = _
      rw [kron_mul, (hSpin x hx).2.1, (hBInv x hx).2, kron_one]
  have hc (i : Fin 4) (x : E4) (hx : x ∈ O) :
      c i x = G (q x : E5) * G (U i x) :=
    projected_native_clifford (q x) (U i x) (hU i x hx)
  have hAr (i : Fin 4) (x : E4) (hx : x ∈ O) : T (Ar i x) = 0 := by
    have haAt : DifferentiableAt ℝ a x := (ha.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have hvAt : DifferentiableAt ℝ v x := (hv.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have hSAt : DifferentiableAt ℝ S x := (spin_derivative p a v haAt hvAt).differentiableAt
    have hBAt : DifferentiableAt ℝ B x := (hB.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    let C := S4GrassmannConnection.connectionForm (q x) (e i x)
    have hC : Matrix.trace (G (q x : E5) * C) = 0 := by
      change Matrix.trace (G (q x : E5) * ((1 / 2 : ℂ) • c i x)) = 0
      rw [hc i x hx, mul_smul_comm, ← mul_assoc, (S4AmbientClifford.ambient_clifford.2.2 (q x)).1,
        one_mul, Matrix.trace_smul, cliff_trace, smul_zero]
    have hMove := (hSpin x hx).2.2
    have hCS : Matrix.trace (G (p : E5) * ((S x)ᴴ * C * S x)) = 0 :=
      (trace_transport_grade (G (p : E5)) (G (q x : E5)) (S x) (S x)ᴴ C
        (hSpin x hx).2.1 hMove).trans hC
    have hRderiv : d i R x = kron (S x) (fslot i B x) + kron (fslot i S x) (B x) :=
      kron_derivative hSAt hBAt i
    change Matrix.trace (grade *
      (kron (S x)ᴴ (Binv x) * (d i R x + (kron C 1 + kron 1 (Λg i x)) * kron (S x) (B x)))) = 0
    rw [hGrade, hRderiv]
    exact trace_radial_connection (G (p : E5)) (S x) (fslot i S x) C
      (B x) (Binv x) (fslot i B x) (Λg i x) (hSpin x hx).1 (hBInv x hx).1
      (cliff_trace _) (trace_spin_derivative p a v hO ha hv hOrth i x hx) hCS
  run_tac do liftM (recordBoundary "ACTUAL_RADIAL_CONNECTION_LINEAR_TRACE_ZERO")
  have hVr (x : E4) (hx : x ∈ O) : T (Vr x) = 0 := by
    let Gq := kron (G (q x : E5)) (1 : Gauge)
    have hInter : Gq * R x = R x * grade := by
      rw [hGrade]
      change kron (G (q x : E5)) (1 : Gauge) * kron (S x) (B x) =
        kron (S x) (B x) * kron (G (p : E5)) (1 : Gauge)
      rw [kron_mul, kron_mul, one_mul, mul_one, (hSpin x hx).2.2]
    have hRel : Matrix.trace (grade * (Rinv x * V x * R x)) = Matrix.trace (Gq * V x) :=
      trace_transport_grade grade Gq (R x) (Rinv x) (V x) (hInv x hx).2 hInter
    change Matrix.trace (grade * (Rinv x * V x * R x)) = 0
    rw [hRel]
    have hPot := trace_actual_potential (q x) (fun i => U i x) (fun i => hU i x hx)
      (fun i j => gInv i j x) (fun k l => F k l x)
    simpa only [Gq, V, hc _ x hx] using hPot
  have hDAr (i j : Fin 4) (x : E4) (hx : x ∈ O) : T (d i (Ar j) x) = 0 :=
    zero_linear_derivative T (Ar j) hO (hArSm j) (fun y hy => hAr j y hy) i x hx
  have hLr (x : E4) (hx : x ∈ O) : T (Lr x) = 0 := by
    change T (∑ i : Fin 4, ∑ j : Fin 4, gInv i j x •
      (d i (Ar j) x + ((aVol x)⁻¹ * dR i aVol x) • Ar j x +
        ((aVol x)⁻¹ * dR j aVol x) • Ar i x - ∑ k : Fin 4, LC k i j x • Ar k x)) = 0
    simp only [map_sum, map_smul, map_add, map_sub, hDAr _ _ x hx, hAr _ x hx,
      smul_zero, Finset.sum_const_zero, add_zero, sub_zero]
  refine ⟨?_, ?_⟩
  · intro x hx
    exact ⟨(hInv x hx).1, (hInv x hx).2, fun i => hAr i x hx, hVr x hx, hLr x hx⟩
  · intro x hx
    have hLap (f : E4 → W) (hf : ContDiffOn ℝ ∞ f O)
        (hZero : ∀ y ∈ O, T (f y) = 0) : T (lap f x) = 0 := by
      have hdSm (i : Fin 4) : ContDiffOn ℝ ∞ (d i f) O :=
        (hf.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
      have hd (i : Fin 4) (y : E4) (hy : y ∈ O) : T (d i f y) = 0 :=
        zero_linear_derivative T f hO hf hZero i y hy
      have hdd (i : Fin 4) : T (d i (d i f) x) = 0 :=
        zero_linear_derivative T (d i f) hO (hdSm i) (hd i) i x hx
      change T (∑ i : Fin 4, d i (d i f) x) = 0
      simp only [map_sum, hdd, Finset.sum_const_zero]
    exact ⟨hLap Vr hVrSm hVr, hLap Lr hLrSm hLr⟩

run_cmd recordBoundary "ACTUAL_RADIAL_LINEAR_JETS_TRACE_ZERO"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualRadialSpinFiltrationKillsLinearIdentityHeatJets
