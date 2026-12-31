import KnotHolonomy.ProofExecution20261113.S4ActualNormalChartsMatchTheFixedAxisTube
import KnotHolonomy.ProofExecution20261113.S4FixedSurfaceSpinHeatCoefficients
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Normed

noncomputable section
open Set Function Manifold Module Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

namespace KnotHolonomy.ProofExecution20261113.S4ActualAxisGaugeCurvatureCommutesWithItsLift

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B738:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_fa468e650401_B738_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B738" then
    IO.FS.withFile "B738_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev KMat := Matrix (Fin 2) (Fin 2) ℂ

private theorem smoothAtOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} (ho : IsOpen O) {f : X → Y} (hf : ContDiffOn ℝ ∞ f O)
    {x : X} (hx : x ∈ O) : ContDiffAt ℝ ∞ f x :=
  (hf x hx).contDiffAt (ho.mem_nhds hx)

private theorem diffAtOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} (ho : IsOpen O) {f : X → Y} (hf : ContDiffOn ℝ ∞ f O)
    {x : X} (hx : x ∈ O) : DifferentiableAt ℝ f x :=
  (smoothAtOn ho hf hx).differentiableAt (by simp)

private theorem directionalCommute {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set X} (ho : IsOpen O) {f : X → KMat} (hf : ContDiffOn ℝ ∞ f O)
    {x : X} (hx : x ∈ O) (v w : X) :
    fderiv ℝ (fun t => fderiv ℝ f t w) x v =
      fderiv ℝ (fun t => fderiv ℝ f t v) x w := by
  have h (z : X) :
      fderiv ℝ (fun t => fderiv ℝ f t z) x =
        (ContinuousLinearMap.apply ℝ KMat z).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ KMat z).hasFDerivAt.comp x
      (diffAtOn ho (hf.fderiv_of_isOpen ho (by simp)) hx).hasFDerivAt).fderiv
  rw [h w, h v]
  exact (smoothAtOn ho hf hx).isSymmSndFDerivAt (by simp) v w

private def matrixMul : KMat →L[ℝ] KMat →L[ℝ] KMat :=
  (LinearMap.mk₂ ℝ (fun A B : KMat => A * B)
    add_mul smul_mul_assoc mul_add (fun c A B => by rw [mul_smul_comm])).toContinuousBilinearMap

private theorem mulDirectional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → KMat} {x v : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y * g y) x v =
      f x * fderiv ℝ g x v + fderiv ℝ f x v * g x :=
  congrArg (fun L : X →L[ℝ] KMat => L v)
    (matrixMul.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv

private theorem commutatorDirectional {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → KMat} {x v : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y * g y - g y * f y) x v =
      f x * fderiv ℝ g x v + fderiv ℝ f x v * g x -
        (g x * fderiv ℝ f x v + fderiv ℝ g x v * f x) := by
  have hMul : DifferentiableAt ℝ (fun y => f y * g y) x :=
    (matrixMul.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).differentiableAt
  have hMul' : DifferentiableAt ℝ (fun y => g y * f y) x :=
    (matrixMul.hasFDerivAt_of_bilinear hg.hasFDerivAt hf.hasFDerivAt).differentiableAt
  have h := congrArg (fun L : X →L[ℝ] KMat => L v) (fderiv_sub hMul hMul')
  exact h.trans (congrArg₂ (· - ·) (mulDirectional (v := v) hf hg) (mulDirectional (v := v) hg hf))

private theorem lineDerivative {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {x : X} (hf : DifferentiableAt ℝ f x) (v : X) :
    fderiv ℝ (fun t : ℝ => f (x + t • v)) 0 1 = fderiv ℝ f x v := by
  let L : ℝ →L[ℝ] X := ContinuousLinearMap.toSpanSingleton ℝ v
  have hL : HasFDerivAt (fun t : ℝ => x + t • v) L 0 := L.hasFDerivAt.const_add x
  have h : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact (congrArg (fun A : ℝ →L[ℝ] Y => A 1) (h.comp (0 : ℝ) hL).fderiv).trans
    (by simp [L])

private theorem differentiateOnLine {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : X → Y} {x : X} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : X)
    (h : (fun t : ℝ => f (x + t • v)) =ᶠ[𝓝 0] (fun t : ℝ => g (x + t • v))) :
    fderiv ℝ f x v = fderiv ℝ g x v :=
  (lineDerivative hf v).symm.trans
    ((congrArg (fun L : ℝ →L[ℝ] Y => L 1) h.fderiv_eq).trans (lineDerivative hg v))

private theorem covariantCurvature {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set X} (ho : IsOpen O) {x : X} (hx : x ∈ O) (v w : X)
    {D g h : X → KMat} (hD : ContDiffOn ℝ ∞ D O)
    (hg : ContDiffOn ℝ ∞ g O) (hh : ContDiffOn ℝ ∞ h O)
    (hg0 : fderiv ℝ D x v = D x * g x - g x * D x)
    (hh0 : fderiv ℝ D x w = D x * h x - h x * D x)
    (law_g : (fun t : ℝ => fderiv ℝ D (x + t • w) v) =ᶠ[𝓝 0]
      (fun t : ℝ => D (x + t • w) * g (x + t • w) - g (x + t • w) * D (x + t • w)))
    (law_h : (fun t : ℝ => fderiv ℝ D (x + t • v) w) =ᶠ[𝓝 0]
      (fun t : ℝ => D (x + t • v) * h (x + t • v) - h (x + t • v) * D (x + t • v))) :
    let Ω := fderiv ℝ h x v - fderiv ℝ g x w + g x * h x - h x * g x
    D x * Ω = Ω * D x := by
  have deriv (a b : X) {G : X → KMat} (hG : ContDiffOn ℝ ∞ G O)
      (law : (fun t : ℝ => fderiv ℝ D (x + t • a) b) =ᶠ[𝓝 0]
        (fun t : ℝ => D (x + t • a) * G (x + t • a) - G (x + t • a) * D (x + t • a))) :
      fderiv ℝ (fun y => fderiv ℝ D y b) x a =
        fderiv ℝ (fun y => D y * G y - G y * D y) x a := by
    have hDirectional : ContDiffOn ℝ ∞ (fun y => fderiv ℝ D y b) O :=
      (hD.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const
    have hd := diffAtOn ho hD hx
    have hg := diffAtOn ho hG hx
    have hp := (matrixMul.hasFDerivAt_of_bilinear hd.hasFDerivAt hg.hasFDerivAt).differentiableAt
    have hq := (matrixMul.hasFDerivAt_of_bilinear hg.hasFDerivAt hd.hasFDerivAt).differentiableAt
    exact differentiateOnLine (diffAtOn ho hDirectional hx) (hp.sub hq) a law
  have hmix := (deriv v w hh law_h).symm.trans
    ((directionalCommute ho hD hx v w).trans (deriv w v hg law_g))
  rw [commutatorDirectional (diffAtOn ho hD hx) (diffAtOn ho hh hx),
    commutatorDirectional (diffAtOn ho hD hx) (diffAtOn ho hg hx), hg0, hh0] at hmix
  dsimp only
  apply sub_eq_zero.mp
  calc
    _ = (D x * fderiv ℝ h x v + (D x * g x - g x * D x) * h x -
          (h x * (D x * g x - g x * D x) + fderiv ℝ h x v * D x)) -
        (D x * fderiv ℝ g x w + (D x * h x - h x * D x) * g x -
          (g x * (D x * h x - h x * D x) + fderiv ℝ g x w * D x)) := by noncomm_ring
    _ = 0 := sub_eq_zero.mpr hmix

private theorem traceDirectionalZero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set X} (ho : IsOpen O) {x : X} (hx : x ∈ O) (v : X)
    {f : X → KMat} (hf : ContDiffOn ℝ ∞ f O)
    (ht : ∀ y ∈ O, Matrix.trace (f y) = 0) :
    Matrix.trace (fderiv ℝ f x v) = 0 := by
  let L : KMat →L[ℝ] ℂ := (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap
  have heq : (fun y => L (f y)) =ᶠ[𝓝 x] (fun _ : X => (0 : ℂ)) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact ht y hy
  have hd : fderiv ℝ (fun y => L (f y)) x =
      L.comp (fderiv ℝ f x) :=
    (L.hasFDerivAt.comp x (diffAtOn ho hf hx).hasFDerivAt).fderiv
  have h := congrArg (fun A : X →L[ℝ] ℂ => A v) (hd.symm.trans heq.fderiv_eq)
  simpa [L] using h

private def orderedDiagonal (ell : ℕ) (θ : ℝ) : KMat :=
  Matrix.diagonal ![Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)),
    Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))]

private theorem orderedDiagonalEntries (ell : ℕ) (θ : ℝ) :
    orderedDiagonal ell θ =
      !![Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)), 0;
        0, Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [orderedDiagonal]

private theorem orderedDiagonalPower (ell r : ℕ) (θ : ℝ) :
    orderedDiagonal ell θ ^ r = orderedDiagonal ell ((r : ℝ) * θ) := by
  unfold orderedDiagonal
  rw [Matrix.diagonal_pow]
  congr 1
  funext i
  fin_cases i
  · change Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) ^ r =
      Complex.exp (-Complex.I * (ell : ℂ) * (((r : ℝ) * θ : ℝ) : ℂ))
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · change Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ)) ^ r =
      Complex.exp (Complex.I * (ell : ℂ) * (((r : ℝ) * θ : ℝ) : ℂ))
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

run_cmd recordBoundary "REAL_MATRIX_CALCULUS_AND_ORDERED_POWERS"

private def reflected (c : Bool) (v : E4) : E4 := if c then reflection v else v

private theorem derivativeTail (c : Bool) (y v : E4) (i : Fin 4) :
    derivativeCandidate c y v i.succ = 2 * reflected c v i / denominator y -
      4 * inner ℝ y v * reflected c y i / denominator y ^ 2 := by
  cases c <;> rfl

private theorem reflectedAwayFirst (c : Bool) (v : E4) (i : Fin 4) (hi : i ≠ 0) :
    reflected c v i = v i := by
  cases c <;> simp [reflected, reflection, hi]

private theorem derivativeOnAxis (c : Bool) (y z : E4)
    (hy : y 2 = 0 ∧ y 3 = 0) (hz : z 2 = 0 ∧ z 3 = 0) :
    ambientDerivative c y z 3 = 0 ∧ ambientDerivative c y z 4 = 0 := by
  have h (i : Fin 4) (hi : i ≠ 0) (hyi : y i = 0) (hzi : z i = 0) :
      ambientDerivative c y z i.succ = 0 := by
    rw [(ambient_derivative c y).2 z, derivativeTail,
      reflectedAwayFirst c z i hi, reflectedAwayFirst c y i hi, hyi, hzi]
    simp
  exact ⟨h 2 (by decide) hy.1 hz.1, h 3 (by decide) hy.2 hz.2⟩

private theorem tangentLineEventually {O : Set E4} (ho : IsOpen O) {z : E4} (hz : z ∈ O)
    (ht : z 2 = 0 ∧ z 3 = 0) (j : Fin 4) (hj : j < 2) :
    ∀ᶠ t : ℝ in 𝓝 0, z + t • basis j ∈ O ∧
      (z + t • basis j) 2 = 0 ∧ (z + t • basis j) 3 = 0 := by
  have hBasis : basis j 2 = 0 ∧ basis j 3 = 0 := by
    fin_cases j <;> simp [basis] at hj ⊢
  have hCont : Continuous (fun t : ℝ => z + t • basis j) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hOpen : ∀ᶠ t : ℝ in 𝓝 0, z + t • basis j ∈ O :=
    hCont.continuousAt.eventually_mem (by simpa using ho.mem_nhds hz)
  filter_upwards [hOpen] with t hto
  refine ⟨hto, ?_, ?_⟩
  · change z 2 + t * basis j 2 = 0
    rw [ht.1, hBasis.1, mul_zero, add_zero]
  · change z 3 + t * basis j 3 = 0
    rw [ht.2, hBasis.2, mul_zero, add_zero]

run_cmd recordBoundary "TANGENT_GERMS_AND_NATIVE_AXIS_DERIVATIVE"

set_option linter.unusedTactic false in
theorem the_same_axis_cartan_curvature_commutes_with_the_actual_cyclic_lift :
let Z := E4 × E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let b := S4StereographicMetric.basis;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (a : S4) (c : Bool) (y : E4) (N : Z → S4),
  (∀ z : Z, (N z : E5) =
    Real.cos ‖z.1‖ • (S4StereographicMetric.sphereMap c z.2 : E5) +
      Real.sinc ‖z.1‖ • ((S4StereographicMetric.conformalFactor z.2)⁻¹ •
        S4StereographicMetric.ambientDerivative c z.2 z.1)) →
  S4StereographicMetric.sphereMap c y ∈ RoundS4CyclicGeometry.axis →
  let q := fun z : E4 => N (z,y);
  let chart := S4LocalTwistedCharts.fundamentalChart E a;
  let col := fun (i : Fin 4) (z : E4) =>
    S4NativeProjectedConnection.tangentProjection (q z)
      (fderiv ℝ (fun x : E4 => (q x : E5)) z (b i));
  let Γ := fun (i : Fin 4) (z : E4) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (q z) (col i z);
  let der := fun (i : Fin 4) (h : E4 → K) (z : E4) => fderiv ℝ h z (b i);
  let curvature := fun z : E4 => der 0 (Γ 1) z - der 1 (Γ 0) z +
    Γ 0 z * Γ 1 z - Γ 1 z * Γ 0 z;
  let tangential := {z : E4 | z 2 = 0 ∧ z 3 = 0};
  ∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let θgen := 2 * Real.pi / (ν : ℝ);
  let R := RoundS4CyclicGeometry.sphereRotate θgen;
  let diagonal := fun θ : ℝ =>
    Matrix.diagonal ![Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)),
      Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))];
  ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p))
    (O : Set E4) (D : E4 → K),
    IsOpen O → (0 : E4) ∈ O →
    (∀ z ∈ O, q z ∈ chart.baseSet ∧ R (q z) ∈ chart.baseSet) →
    ContDiffOn ℝ ∞ D O →
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (Γ i) O) →
    (∀ z ∈ O, ∀ v : E.Fiber (q z),
      Matrix.toEuclideanLin (D z) ((chart.continuousLinearMapAt ℂ (q z)) v) =
        (chart.continuousLinearMapAt ℂ (R (q z))) (lift (q z) v)) →
    (∀ z ∈ O, z ∈ tangential → ∀ i : Fin 4, i < 2 →
      der i D z = D z * Γ i z - Γ i z * D z) →
    (∀ z ∈ O, ∀ i : Fin 4, Matrix.trace (Γ i z) = 0) →
    ∀ z ∈ O, z ∈ tangential →
      q z ∈ RoundS4CyclicGeometry.axis ∧ R (q z) = q z ∧
      D z * curvature z = curvature z * D z ∧ Matrix.trace (curvature z) = 0 ∧
      (D z = diagonal θgen →
        curvature z = Matrix.diagonal ![curvature z 0 0, -(curvature z 0 0)] ∧
        ∀ r : ℕ,
          D z ^ r = diagonal ((r : ℝ) * θgen) ∧
          Matrix.trace (D z ^ r * curvature z) =
            (Complex.exp (-Complex.I * (ell : ℂ) * (((r : ℝ) * θgen : ℝ) : ℂ)) -
              Complex.exp (Complex.I * (ell : ℂ) * (((r : ℝ) * θgen : ℝ) : ℂ))) *
                curvature z 0 0) := by
  classical
  intro Z K b E A a c y N hN hAxis q chart col Γ der curvature tangential ν ell hell0 hellν
    θgen R diagonal lift O D ho _hOrigin _hChart hD hΓ _hLift hConnection hTrace
  have hCenter := S4ActualNormalChartsMatchTheFixedAxisTube.the_same_actual_local_normal_chart_matches_the_fixed_axis_tube
    E A a c y N hN hAxis
  have hy : y 2 = 0 ∧ y 3 = 0 := ⟨hCenter.2.1, hCenter.2.2.1⟩
  have hAxisSlice (z : E4) (ht : z ∈ tangential) :
      q z ∈ RoundS4CyclicGeometry.axis := by
    have hd := derivativeOnAxis c y z hy ht
    change (N (z, y) : E5) 3 = 0 ∧ (N (z, y) : E5) 4 = 0
    rw [hN (z, y)]
    have hc3 : (sphereMap c y : E5) 3 = 0 := hAxis.1
    have hc4 : (sphereMap c y : E5) 4 = 0 := hAxis.2
    change Real.cos ‖z‖ * (sphereMap c y : E5) 3 +
        Real.sinc ‖z‖ * ((conformalFactor y)⁻¹ * ambientDerivative c y z 3) = 0 ∧
      Real.cos ‖z‖ * (sphereMap c y : E5) 4 +
        Real.sinc ‖z‖ * ((conformalFactor y)⁻¹ * ambientDerivative c y z 4) = 0
    simp [hc3, hc4, hd.1, hd.2]
  run_tac do liftM (recordBoundary "SAME_NATIVE_TANGENT_SLICE_POINTWISE_AXIS_FIXED")
  intro z hz ht
  have hLaw (i j : Fin 4) (hi : i < 2) (hj : j < 2) :
      (fun t : ℝ => fderiv ℝ D (z + t • b j) (b i)) =ᶠ[𝓝 0]
      (fun t : ℝ => D (z + t • b j) * Γ i (z + t • b j) -
        Γ i (z + t • b j) * D (z + t • b j)) := by
    filter_upwards [tangentLineEventually ho hz ht j hj] with t hto
    exact hConnection (z + t • b j) hto.1 hto.2 i hi
  have hCurvature : D z * curvature z = curvature z * D z :=
    covariantCurvature ho hz (b 0) (b 1) hD (hΓ 0) (hΓ 1)
      (hConnection z hz ht 0 (by decide)) (hConnection z hz ht 1 (by decide))
      (hLaw 0 1 (by decide) (by decide)) (hLaw 1 0 (by decide) (by decide))
  have hDerivativeTrace (i j : Fin 4) : Matrix.trace (der i (Γ j) z) = 0 :=
    traceDirectionalZero ho hz (b i) (hΓ j) (fun x hx => hTrace x hx j)
  have hTr : Matrix.trace (curvature z) = 0 := by
    change Matrix.trace (der 0 (Γ 1) z - der 1 (Γ 0) z + Γ 0 z * Γ 1 z - Γ 1 z * Γ 0 z) = 0
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, hDerivativeTrace 0 1,
      hDerivativeTrace 1 0, sub_self, zero_add, Matrix.trace_mul_comm (Γ 0 z) (Γ 1 z), sub_self]
  run_tac do liftM (recordBoundary "MIXED_TANGENT_DERIVATIVES_AND_TRACE_FREE_CURVATURE")
  refine ⟨hAxisSlice z ht, RoundS4CyclicGeometry.axis_fixed θgen (q z) (hAxisSlice z ht),
    hCurvature, hTr, ?_⟩
  intro hGauge
  have hMatrix (θ : ℝ) : diagonal θ =
      !![Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)), 0;
        0, Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))] :=
    orderedDiagonalEntries ell θ
  have hComm := hCurvature
  rw [hGauge, hMatrix θgen] at hComm
  have hLine := S4FixedSurfaceSpinHeatCoefficients.fixed_surface_original_ordered_line_curvature_trace
    ν ell hell0 hellν (curvature z) hComm hTr
  refine ⟨hLine.2.1, fun r => ?_⟩
  have hPower : D z ^ r = diagonal ((r : ℝ) * θgen) := by
    rw [hGauge]
    exact orderedDiagonalPower ell r θgen
  refine ⟨hPower, ?_⟩
  rw [hPower, hMatrix]
  exact hLine.2.2 ((r : ℝ) * θgen)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualAxisGaugeCurvatureCommutesWithItsLift
