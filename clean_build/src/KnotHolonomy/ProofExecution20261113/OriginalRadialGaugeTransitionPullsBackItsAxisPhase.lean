import KnotHolonomy.ProofExecution20261113.OriginalFixedAxisHasItsEquivariantNativeTubeCharts
import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch

noncomputable section
open Set Filter Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalRadialGaugeTransitionPullsBackItsAxisPhase

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B863:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B855_B836_PARENTS"

private abbrev E4 := S4StereographicMetric.E4
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

private def basisVector (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private def axisEmbed (y : E2) : E4 := !₂[y 0,y 1,0,0]
private def axisBase (x : E4) : E2 := !₂[x 0,x 1]
private def radial (x : E4) : E4 := x 2 • basisVector 2 + x 3 • basisVector 3
private def scale (t : ℝ) (x : E4) : E4 := !₂[x 0,x 1,t * x 2,t * x 3]

private theorem scale_eq (t : ℝ) (x : E4) : scale t x = axisEmbed (axisBase x) + t • radial x := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> norm_num [scale,axisEmbed,axisBase,radial,basisVector,PiLp.single_apply,
    PiLp.smul_apply,smul_eq_mul]

private theorem radial_scale (t : ℝ) (x : E4) : radial (scale t x) = t • radial x := by
  change (t * x 2) • basisVector 2 + (t * x 3) • basisVector 3 =
    t • (x 2 • basisVector 2 + x 3 • basisVector 3)
  rw [smul_add,smul_smul,smul_smul]

private theorem scale_zero (x : E4) : scale 0 x = axisEmbed (axisBase x) := by
  rw [scale_eq,zero_smul,add_zero]

private theorem scale_one (x : E4) : scale 1 x = x := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [scale]

private theorem scale_derivative (x : E4) (t : ℝ) :
    HasDerivAt (fun s => scale s x) (radial x) t := by
  have h := ((hasDerivAt_id' t).smul_const (radial x)).const_add (axisEmbed (axisBase x))
  simpa only [scale_eq,one_smul] using h

private theorem axisEmbed_smooth : ContDiff ℝ ∞ axisEmbed := by
  let L : E2 →L[ℝ] E4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (basisVector 0) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (basisVector 1)
  have h : (L : E2 → E4) = axisEmbed := by
    funext y
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> norm_num [L,axisEmbed,basisVector,PiLp.proj_apply,PiLp.single_apply,
      ContinuousLinearMap.smulRight_apply,PiLp.smul_apply,smul_eq_mul]
  rw [← h]
  exact L.contDiff

private theorem rotate_axis (θ : ℝ) (y : E2) :
    RoundS4CyclicGeometry.normalRotate θ (axisEmbed y) = axisEmbed y := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [RoundS4CyclicGeometry.normalRotate,axisEmbed]

private theorem radial_derivative_zero (A0 A1 : Fin 4 → E4 → K) (g : E4 → K) (x : E4)
    (hg : g x ∈ SU2)
    (h0 : x 2 • A0 2 x + x 3 • A0 3 x = 0)
    (h1 : x 2 • A1 2 x + x 3 • A1 3 x = 0)
    (hChange : ∀ i : Fin 4, A1 i x = (g x).conjTranspose * A0 i x * g x +
      (g x).conjTranspose * fderiv ℝ g x (basisVector i)) :
    fderiv ℝ g x (radial x) = 0 := by
  have hSum : x 2 • A1 2 x + x 3 • A1 3 x =
      (g x).conjTranspose * (x 2 • A0 2 x + x 3 • A0 3 x) * g x +
        (g x).conjTranspose * fderiv ℝ g x (radial x) := by
    rw [hChange 2,hChange 3]
    simp only [radial,map_add,map_smul,smul_add,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
    abel
  have hZero : (g x).conjTranspose * fderiv ℝ g x (radial x) = 0 := by
    simpa only [h0,h1,mul_zero,zero_mul,zero_add] using hSum.symm
  have hUnit : g x * (g x).conjTranspose = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hg).1
  calc
    fderiv ℝ g x (radial x) = (g x * (g x).conjTranspose) * fderiv ℝ g x (radial x) := by
      rw [hUnit,one_mul]
    _ = g x * ((g x).conjTranspose * fderiv ℝ g x (radial x)) := mul_assoc _ _ _
    _ = 0 := by rw [hZero,mul_zero]

private theorem gauge_scale_const (U : Set E4) (hU : IsOpen U) (g : E4 → K)
    (hG : ContDiffOn ℝ ∞ g U)
    (hScale : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, scale t x ∈ U)
    (hRad : ∀ x ∈ U, fderiv ℝ g x (radial x) = 0)
    (x : E4) (hx : x ∈ U) :
    ∀ t ∈ Icc (0 : ℝ) 1, g (scale t x) = g x := by
  let path : ℝ → K := fun t => g (scale t x)
  have hPathCont : ContinuousOn path (Icc (0 : ℝ) 1) :=
    hG.continuousOn.comp
      ((continuous_iff_continuousAt.2 (fun t => (scale_derivative x t).continuousAt)).continuousOn)
      (hScale x hx)
  have hDeriv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt path 0 t := by
    have hy : scale t x ∈ U := hScale x hx t (Ioo_subset_Icc_self ht)
    have h := hRad (scale t x) hy
    rw [radial_scale,map_smul] at h
    have hD : fderiv ℝ g (scale t x) (radial x) = 0 :=
      (smul_eq_zero.mp h).resolve_left ht.1.ne'
    have hg : HasFDerivAt g (fderiv ℝ g (scale t x)) (scale t x) :=
      ((hG.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have hc : HasDerivAt path (fderiv ℝ g (scale t x) (radial x)) t :=
      hg.comp_hasDerivAt t (scale_derivative x t)
    exact (congrArg (fun v : K => HasDerivAt path v t) hD).mp hc
  obtain ⟨m,hm⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    ((convex_Ioo (0 : ℝ) 1).isPreconnected)
    (fun t ht => (hDeriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hDeriv t ht).deriv)
  have hEq : EqOn path (fun _ => m) (Ioo (0 : ℝ) 1) := hm
  have hClosed : EqOn path (fun _ => m) (Icc (0 : ℝ) 1) :=
    hEq.of_subset_closure hPathCont continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo zero_ne_one])
  intro t ht
  calc
    g (scale t x) = m := hClosed ht
    _ = g (scale 1 x) := (hClosed (right_mem_Icc.mpr zero_le_one)).symm
    _ = g x := congrArg g (scale_one x)

run_cmd recordBoundary "SAME_GAUGE_CONSTANT_ON_CLOSED_RADIAL_INTERVAL"

private def phaseEntries (ell : ℕ) (a : ℂ) : Fin 2 → ℂ :=
  ![a ^ (-(ell : ℤ)), a ^ ell]

private theorem original_phase_distinct {n ell : ℕ} {a : ℂ} (hPos : 0 < 2 * ell)
    (hLt : 2 * ell < n) (ha : IsPrimitiveRoot a n) :
    phaseEntries ell a 0 ≠ phaseEntries ell a 1 := by
  intro he
  have ha₀ : a ≠ 0 := norm_ne_zero_iff.mp ((ha.norm'_eq_one (by omega)).trans_ne one_ne_zero)
  have he' : (a ^ ell)⁻¹ = a ^ ell := by
    simpa [phaseEntries,zpow_neg,zpow_natCast] using he
  have hp : a ^ (2 * ell) = 1 := calc
    _ = a ^ ell * a ^ ell := by rw [two_mul,pow_add]
    _ = (a ^ ell)⁻¹ * a ^ ell := congrArg (fun x : ℂ => x * a ^ ell) he'.symm
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero ell ha₀)
  exact (not_le_of_gt hLt) (Nat.le_of_dvd hPos ((ha.pow_eq_one_iff_dvd _).mp hp))

private theorem diagonal_of_commutes (M : K) (s : Fin 2 → ℂ) (hDistinct : s 0 ≠ s 1)
    (hComm : M * Matrix.diagonal s = Matrix.diagonal s * M) :
    M = Matrix.diagonal (fun i => M i i) := by
  have hOff (i j : Fin 2) (hij : s i ≠ s j) : M i j = 0 := by
    have h : (M * Matrix.diagonal s) i j = (Matrix.diagonal s * M) i j :=
      congrArg (fun A : K => A i j) hComm
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (M i j)] at h
    have h0 : (s i - s j) * M i j = 0 := by rw [sub_mul,h,sub_self]
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hij)
  have h01 := hOff 0 1 hDistinct
  have h10 := hOff 1 0 hDistinct.symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01,h10]

run_cmd recordBoundary "SAME_AXIS_ROTATION_AND_DISTINCT_PHASES"

theorem the_original_radial_gauge_transition_pulls_back_its_axis_phase :
let E4 := S4StereographicMetric.E4;
let E2 := EuclideanSpace ℝ (Fin 2);
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let scale := fun (s : ℝ) (x : E4) => (!₂[x 0,x 1,s * x 2,s * x 3] : E4);
let base := fun x : E4 => (!₂[x 0,x 1] : E2);
let emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
let time := Set.Icc (0 : ℝ) 1;
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ));
  let τ : K := Matrix.diagonal ![ζ ^ (-(ell : ℤ)), ζ ^ ell];
  let rotate := RoundS4CyclicGeometry.normalRotate (2 * Real.pi / (ν : ℝ));
  ∀ U : Set E4, IsOpen U →
    (∀ x ∈ U, ∀ t ∈ time, scale t x ∈ U) →
    ∀ (A₀ A₁ : OneForm) (gauge : E4 → K),
      ContDiffOn ℝ ∞ gauge U →
      (∀ x ∈ U, gauge x ∈ G) →
      (∀ x ∈ U, x 2 • A₀ 2 x + x 3 • A₀ 3 x = 0 ∧
        x 2 • A₁ 2 x + x 3 • A₁ 3 x = 0) →
      (∀ x ∈ U, ∀ i : Fin 4,
        A₁ i x = (gauge x).conjTranspose * A₀ i x * gauge x +
          (gauge x).conjTranspose * fderiv ℝ gauge x (b i)) →
      (∀ x ∈ U, gauge (rotate x) * τ = τ * gauge x) →
      let W := emb ⁻¹' U;
      let phase := fun (i : Fin 2) (y : E2) => gauge (emb y) i i;
      IsOpen W ∧
      (∀ i : Fin 2, ContDiffOn ℝ ∞ (phase i) W) ∧
      ∀ x ∈ U, base x ∈ W ∧
        (∀ t ∈ time, gauge (scale t x) = gauge x) ∧
        gauge x = gauge (emb (base x)) ∧
        gauge x = Matrix.diagonal (fun i => phase i (base x)) := by
  intro E4' E2' K' G OneForm b step base emb time ν ell hPos hLt ζ τ rotate U hU hScale A0 A1 gauge hSmooth hGauge hRadial hChange hDeck W phase
  have hDerivative (x : E4) (hx : x ∈ U) : fderiv ℝ gauge x (radial x) = 0 :=
    radial_derivative_zero A0 A1 gauge x (hGauge x hx) (hRadial x hx).1 (hRadial x hx).2 (hChange x hx)
  have hConst := gauge_scale_const U hU gauge hSmooth hScale hDerivative
  have hW : IsOpen W := hU.preimage axisEmbed_smooth.continuous
  have hAxisSmooth : ContDiffOn ℝ ∞ (gauge ∘ axisEmbed) W :=
    hSmooth.comp axisEmbed_smooth.contDiffOn (fun _ hy => hy)
  have hAxisPhase (i : Fin 2) : ContDiffOn ℝ ∞ (phase i) W :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hAxisSmooth i) i
  have hν : 0 < ν := hPos.trans hLt
  have hPrim : IsPrimitiveRoot ζ ν := Complex.isPrimitiveRoot_exp ν hν.ne'
  have hDifferent := original_phase_distinct hPos hLt hPrim
  have hAxisDiagonal (y : E2) (hy : y ∈ W) :
      gauge (axisEmbed y) = Matrix.diagonal (fun i => phase i y) := by
    have hRot : rotate (axisEmbed y) = axisEmbed y := rotate_axis _ y
    have hComm := hDeck (axisEmbed y) hy
    rw [hRot] at hComm
    exact diagonal_of_commutes _ (phaseEntries ell ζ) hDifferent hComm
  refine ⟨hW,hAxisPhase,?_⟩
  intro x hx
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hBase : axisBase x ∈ W := by
    have hy : scale 0 x ∈ U := hScale x hx 0 h0
    rw [scale_zero] at hy
    exact hy
  have hEq : gauge x = gauge (axisEmbed (axisBase x)) := by
    have h := hConst x hx 0 h0
    rw [scale_zero] at h
    exact h.symm
  exact ⟨hBase,hConst x hx,hEq,hEq.trans (hAxisDiagonal (axisBase x) hBase)⟩

run_cmd recordBoundary "ACTUAL_SMOOTH_AXIS_PHASE_PULLBACK"

end KnotHolonomy.ProofExecution20261113.OriginalRadialGaugeTransitionPullsBackItsAxisPhase
