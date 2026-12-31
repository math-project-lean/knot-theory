import KnotHolonomy.ProofExecution20261113.OriginalCyclicCoverTransfersTheActualRoundCurvatureIntegral
import KnotHolonomy.ProofExecution20261113.OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant
import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian
import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch

noncomputable section
open Set Filter Function MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators _root_.Topology ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalKillingCurvaturesGiveTheActualCoverIntegralIdentity

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B848:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6bfd8795d7ca_B848_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B848" then
    IO.FS.withFile "B848_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev S := S4StereographicMetric.S4
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev OneForm := Fin 4 → E4 → K
private abbrev weight := S4StereographicMetric.conformalDensity

private def z4 (x : E4) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private def z5 (x : E5) : ℂ := (x 3 : ℂ) + (x 4 : ℂ) * Complex.I
private def unitNormal (z : ℂ) : ℂ := z / (‖z‖ : ℂ)
private def normalMap (n : ℕ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * unitNormal z ^ n
private def angular (n : ℕ) (x : E4) : E4 :=
  !₂[x 0, x 1, (normalMap n (z4 x)).re, (normalMap n (z4 x)).im]
private def regular : Set E4 := {x | z4 x ≠ 0}

private def killing (ell : ℕ) (x : E4) : K :=
  if z4 x = 0 then 1 else
    Matrix.diagonal ![unitNormal (z4 x) ^ (-(ell : ℤ)), unitNormal (z4 x) ^ ell]

private theorem z4_smooth : ContDiff ℝ ∞ z4 := by
  have hp (i : Fin 4) : ContDiff ℝ ∞ (fun x : E4 => x i) :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : E4 →L[ℝ] ℝ).contDiff
  exact (Complex.ofRealCLM.contDiff.comp (hp 2)).add
    ((Complex.ofRealCLM.contDiff.comp (hp 3)).mul contDiff_const)

private theorem regular_open : IsOpen regular :=
  isOpen_ne_fun z4_smooth.continuous continuous_const

private theorem unit_smooth {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ unitNormal z := by
  have hR : ContDiffAt ℝ ∞ (fun t : ℂ => (‖t‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℂ hz)
  unfold unitNormal
  simp only [div_eq_mul_inv]
  exact (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := z)).mul
    (hR.fun_inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))

private theorem killing_smooth (ell : ℕ) : ContDiffOn ℝ ∞ (killing ell) regular := by
  intro x hx
  have hz : z4 x ≠ 0 := hx
  have hu : unitNormal (z4 x) ≠ 0 :=
    div_ne_zero hz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  have hPos : ContDiffAt ℝ ∞ (fun y : E4 => unitNormal (z4 y) ^ ell) x :=
    ((unit_smooth hz).comp x z4_smooth.contDiffAt).pow ell
  have hNeg : ContDiffAt ℝ ∞ (fun y : E4 => (unitNormal (z4 y) ^ ell)⁻¹) x :=
    hPos.fun_inv (pow_ne_zero ell hu)
  let diag : E4 → K := fun y =>
    Matrix.diagonal ![(unitNormal (z4 y) ^ ell)⁻¹, unitNormal (z4 y) ^ ell]
  have hDiag : ContDiffAt ℝ ∞ diag x := by
    refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
    fin_cases i <;> fin_cases j
    · simpa [diag, Matrix.diagonal_apply] using hNeg
    · simpa [diag, Matrix.diagonal_apply] using
        (contDiffAt_const (c := (0 : ℂ)) (x := x) (𝕜 := ℝ) (n := ∞))
    · simpa [diag, Matrix.diagonal_apply] using
        (contDiffAt_const (c := (0 : ℂ)) (x := x) (𝕜 := ℝ) (n := ∞))
    · simpa [diag, Matrix.diagonal_apply] using hPos
  apply ContDiffAt.contDiffWithinAt
  apply hDiag.congr_of_eventuallyEq
  filter_upwards [regular_open.mem_nhds hx] with y hy
  have hy' : z4 y ≠ 0 := hy
  simp [killing, diag, hy', zpow_neg]

private theorem killing_adjoint_smooth (ell : ℕ) :
    ContDiffOn ℝ ∞ (fun x => (killing ell x).conjTranspose) regular := by
  intro x hx
  have hG := (killing_smooth ell x hx).contDiffAt (regular_open.mem_nhds hx)
  apply ContDiffAt.contDiffWithinAt
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
  have hj := (contDiffAt_pi.1 hG) j
  have hij := (contDiffAt_pi.1 hj) i
  exact Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x hij

private theorem killing_inverse (n ell : ℕ) (hEll : 0 < 2 * ell) (hLt : 2 * ell < n) (x : E4) :
    killing ell x * (killing ell x).conjTranspose = 1 ∧
      (killing ell x).conjTranspose * killing ell x = 1 := by
  obtain ⟨_, _, _, _, _, _, hKill, _⟩ :=
    OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch.the_original_radius_preserving_killing_gauge_descends_its_actual_clutch
      n ell hEll hLt E4
  have hg : killing ell x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := (hKill (z4 x)).1
  have hu := (Matrix.mem_specialUnitaryGroup_iff.mp hg).1
  exact ⟨Matrix.mem_unitaryGroup_iff.mp hu, Matrix.mem_unitaryGroup_iff'.mp hu⟩

private theorem angular_on_regular (n : ℕ) : MapsTo (angular n) regular regular := by
  intro x hx
  have hz : z4 x ≠ 0 := hx
  have hr : (‖z4 x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hu : unitNormal (z4 x) ≠ 0 := div_ne_zero hz hr
  change z4 (angular n x) ≠ 0
  have hVal : z4 (angular n x) = normalMap n (z4 x) := Complex.re_add_im _
  rw [hVal]
  exact mul_ne_zero hr (pow_ne_zero _ hu)

private theorem regular_chart {p : S} (hp : z5 (p : E5) ≠ 0) :
    ∃ x ∈ regular, S4StereographicMetric.sphereMap false x = p := by
  have hNotPole : (p : E5) ≠ -RoundS4CyclicGeometry.north := by
    intro he
    have hz : z5 (-RoundS4CyclicGeometry.north) = 0 := by
      simp [z5, RoundS4CyclicGeometry.north]
    exact hp (by rwa [he])
  let x := RoundS4CyclicGeometry.chartZeroOPH p
  have hChart : S4StereographicMetric.sphereMap false = RoundS4CyclicGeometry.chartZero :=
    S4StereographicTransitionPositive.actual_chart_transition.1.symm
  have hPoint : S4StereographicMetric.sphereMap false x = p := by
    rw [hChart]
    exact RoundS4CyclicGeometry.chartZero_leftInverse p hNotPole
  refine ⟨x, ?_, hPoint⟩
  intro hx
  have h2 := congrArg Complex.re hx
  have h3 := congrArg Complex.im hx
  simp only [z4, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero,
    add_zero, zero_add, Complex.zero_re, Complex.zero_im] at h2 h3
  apply hp
  rw [← hPoint]
  change z5 (S4StereographicMetric.sigmaZero x) = 0
  have hA : S4StereographicMetric.sigmaZero x 3 =
    2 * x 2 / S4StereographicMetric.denominator x := rfl
  have hB : S4StereographicMetric.sigmaZero x 4 =
    2 * x 3 / S4StereographicMetric.denominator x := rfl
  simp [z5, hA, hB, h2, h3]

run_cmd recordBoundary "ACTUAL_KILLING_INVERSE_AND_ORIGINAL_REGULAR_CHART"


private abbrev directionDerivative (i : Fin 4) (f : E4 → K) (x : E4) :=
  fderiv ℝ f x (S4StereographicMetric.basis i)

private def curvature (A : OneForm) (i j : Fin 4) (x : E4) : K :=
  directionDerivative i (A j) x - directionDerivative j (A i) x + A i x * A j x - A j x * A i x

private def wedge (A : OneForm) (x : E4) : ℂ :=
  (2 : ℂ) * Matrix.trace (curvature A 0 1 x * curvature A 2 3 x -
    curvature A 0 2 x * curvature A 1 3 x + curvature A 0 3 x * curvature A 1 2 x)

private def transformed (n ell : ℕ) (A : OneForm) : OneForm := fun i x =>
  killing ell x * (∑ k : Fin 4,
    (fderiv ℝ (angular n) x (S4StereographicMetric.basis i)) k • A k (angular n x)) *
    (killing ell x).conjTranspose -
      directionDerivative i (killing ell) x * (killing ell x).conjTranspose

private theorem wedge_germ {A C : OneForm} (hAC : ∀ i, EqOn (A i) (C i) regular)
    {x : E4} (hx : x ∈ regular) : wedge A x = wedge C x := by
  have hg (i : Fin 4) : A i =ᶠ[𝓝 x] C i := by
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ regular := regular_open.mem_nhds hx
    filter_upwards [hNear] with y hy
    exact hAC i hy
  have hCurv (i j : Fin 4) : curvature A i j x = curvature C i j x := by
    unfold curvature
    rw [show directionDerivative i (A j) x = directionDerivative i (C j) x by
          exact congrArg (fun L : E4 →L[ℝ] K => L (S4StereographicMetric.basis i))
            ((hg j).fderiv_eq (𝕜 := ℝ)),
        show directionDerivative j (A i) x = directionDerivative j (C i) x by
          exact congrArg (fun L : E4 →L[ℝ] K => L (S4StereographicMetric.basis j))
            ((hg i).fderiv_eq (𝕜 := ℝ)),
        hAC i hx, hAC j hx]
  simp only [wedge, hCurv]

private theorem angular_wedge (n ell : ℕ) (hEll : 0 < 2 * ell) (hLt : 2 * ell < n)
    (hSmooth : ContDiffOn ℝ ∞ (angular n) regular)
    (hDet : ∀ x ∈ regular, LinearMap.det (fderiv ℝ (angular n) x).toLinearMap = (n : ℝ))
    (Aup Adown : OneForm)
    (hDown : ∀ i, ContDiffOn ℝ ∞ (Adown i) regular)
    (hConnection : ∀ i, EqOn (Aup i) (transformed n ell Adown i) regular) :
    ∀ x ∈ regular, wedge Aup x = (n : ℂ) * wedge Adown (angular n x) := by
  have hPull :=
    (OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant.the_original_curvature_square_pulls_back_by_its_actual_oriented_determinant
      regular regular (angular n) Adown (killing ell) (fun x => (killing ell x).conjTranspose)
      regular_open regular_open (angular_on_regular n) hSmooth hDown
      (killing_smooth ell) (killing_adjoint_smooth ell) (fun x _ => killing_inverse n ell hEll hLt x)).2.2.2
  intro x hx
  have hExact : wedge (transformed n ell Adown) x =
      ((LinearMap.det (fderiv ℝ (angular n) x).toLinearMap : ℝ) : ℂ) *
        wedge Adown (angular n x) := hPull x hx
  rw [wedge_germ hConnection hx, hExact, hDet x hx, Complex.ofReal_natCast]

run_cmd recordBoundary "ACTUAL_ORIENTED_CURVATURE_PULLBACK_AND_OPEN_GERM"



theorem the_original_Killing_curvatures_give_the_actual_cover_integral_identity :
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let S := S4StereographicMetric.S4;
letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let b := S4StereographicMetric.basis;
let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
let F := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
  d i (A j) x - d j (A i) x + A i x * A j x - A j x * A i x;
let wedge := fun (A : OneForm) (x : E4) => (2 : ℂ) * Matrix.trace
  (F A 0 1 x * F A 2 3 x - F A 0 2 x * F A 1 3 x + F A 0 3 x * F A 1 2 x);
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let z5 := fun x : E5 => (x 3 : ℂ) + (x 4 : ℂ) * Complex.I;
let unit := fun z : ℂ => z / (‖z‖ : ℂ);
let normal := fun (n : ℕ) (z : ℂ) => (‖z‖ : ℂ) * unit z ^ n;
let Q := fun (n : ℕ) (x : E4) =>
  (!₂[x 0, x 1, (normal n (z4 x)).re, (normal n (z4 x)).im] : E4);
let O := {x : E4 | z4 x ≠ 0};
let UA := {p : S | z5 p ≠ 0};
let weight := S4StereographicMetric.conformalDensity;
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let G := fun x : E4 =>
    if z4 x = 0 then (1 : K) else
      Matrix.diagonal ![unit (z4 x) ^ (-(ell : ℤ)), unit (z4 x) ^ ell];
  let H := fun x : E4 => (G x).conjTranspose;
  let D := fun (i j : Fin 4) (x : E4) => (fderiv ℝ (Q ν) x (b j)) i;
  ∃ q : ContinuousMap S S,
    IsOpenMap q ∧ Surjective q ∧
    (∀ (c : Bool) (x : E4), q (S4StereographicMetric.sphereMap c x) =
      S4StereographicMetric.sphereMap c (Q ν x)) ∧
    ∀ (Aup Adown : Bool → OneForm) (up down : S → ℂ),
      (∀ (c : Bool) (i : Fin 4), ContDiffOn ℝ ∞ (Adown c i) O) →
      (∀ (c : Bool) (i : Fin 4) x, x ∈ O →
        Aup c i x = G x * (∑ k : Fin 4, D k i x • Adown c k (Q ν x)) * H x -
          d i G x * H x) →
      (∀ (c : Bool) x, x ∈ O →
        wedge (Aup c) x = weight x • up (S4StereographicMetric.sphereMap c x) ∧
        wedge (Adown c) x = weight x • down (S4StereographicMetric.sphereMap c x)) →
      AEStronglyMeasurable down μ →
      (∀ p ∈ UA, up p = (ν : ℂ) * down (q p)) ∧
      (Integrable up μ ↔ Integrable down μ) ∧
      (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p, up p ∂μ) =
        (ν : ℂ) * ((1 / (8 * (Real.pi : ℂ)^2)) * (∫ p, down p ∂μ)) := by
  intro E4₀ E5₀ S₀
  let _ : MeasurableSpace S₀ := S4RoundVolume.borelMeasurableSpace
  let _ : BorelSpace S₀ := S4RoundVolume.borelSpace
  intro μ K₀ OneForm₀ b d F wedge₀ z4₀ z5₀ unit normal Q O UA weight₀ ν ell hEll hLt G H D
  obtain ⟨q, hOpen, hSurj, _, _, hComm, _, _, hTransfer⟩ :=
    OriginalCyclicCoverTransfersTheActualRoundCurvatureIntegral.the_original_cyclic_cover_transfers_its_actual_round_curvature_integral
      ν ell hEll hLt
  refine ⟨q, hOpen, hSurj, hComm, ?_⟩
  obtain ⟨hGeometry, hJac⟩ :=
    OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian.the_original_angular_map_has_its_positive_cover_jacobian
  have hSmooth : ContDiffOn ℝ ∞ (angular ν) regular := (hGeometry ν).1
  have hDet (x : E4) (hx : x ∈ regular) :
      LinearMap.det (fderiv ℝ (angular ν) x).toLinearMap = (ν : ℝ) := by
    have h := (hJac ν (lt_trans hEll hLt)).2 x hx
    exact h.1.trans h.2.1
  have hWeight (x : E4) : weight (angular ν x) = weight x := by
    have hn : ‖angular ν x‖ = ‖x‖ := (hGeometry ν).2 x
    simp only [S4StereographicMetric.conformalDensity, S4StereographicMetric.conformalFactor,
      S4StereographicMetric.denominator, hn]
  intro Aup Adown up down hDown hConnection hWeighted hDownMeas
  have hWedge (c : Bool) (x : E4) (hx : x ∈ regular) :
      wedge (Aup c) x = (ν : ℂ) * wedge (Adown c) (angular ν x) :=
    angular_wedge ν ell hEll hLt hSmooth hDet (Aup c) (Adown c) (hDown c)
      (fun i _ hx' => hConnection c i _ hx') x hx
  have hPoint (p : S₀) (hp : p ∈ UA) : up p = (ν : ℂ) * down (q p) := by
    obtain ⟨x, hx, hpx⟩ := regular_chart hp
    have hqx : q p = S4StereographicMetric.sphereMap false (angular ν x) := by
      rw [← hpx]
      exact hComm false x
    have hUpW : wedge (Aup false) x = (weight x : ℂ) * up p := by
      have hw := (hWeighted false x hx).1
      change wedge (Aup false) x = weight x • up (S4StereographicMetric.sphereMap false x) at hw
      rw [Complex.real_smul, hpx] at hw
      exact hw
    have hDownW : wedge (Adown false) (angular ν x) = (weight x : ℂ) * down (q p) := by
      have hw := (hWeighted false (angular ν x) (angular_on_regular ν hx)).2
      change wedge (Adown false) (angular ν x) =
        weight (angular ν x) • down (S4StereographicMetric.sphereMap false (angular ν x)) at hw
      rw [Complex.real_smul, hWeight x, ← hqx] at hw
      exact hw
    have hNe : (weight x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_pos (S4StereographicMetric.conformalFactor_positive x) _).ne'
    apply mul_left_cancel₀ hNe
    calc
      _ = wedge (Aup false) x := hUpW.symm
      _ = (ν : ℂ) * wedge (Adown false) (angular ν x) := hWedge false x hx
      _ = _ := by rw [hDownW, mul_left_comm]
  exact ⟨hPoint, hTransfer up down hDownMeas (fun p hp => hPoint p hp)⟩


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalKillingCurvaturesGiveTheActualCoverIntegralIdentity
