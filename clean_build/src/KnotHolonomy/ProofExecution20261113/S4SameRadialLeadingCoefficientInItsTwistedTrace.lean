import KnotHolonomy.ProofExecution20261113.S4SameNativeRadialHeatTransportSplitsIntoActualSpinGauge
import KnotHolonomy.ProofExecution20261113.S4ActualLeadingTwistedHeatTraceVanishesInItsFrame

noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory Module KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped _root_.Topology BigOperators ContDiff InnerProductSpace Manifold Pointwise Matrix ComplexConjugate Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameRadialLeadingCoefficientInItsTwistedTrace

universe u

private abbrev SpinMatrix := S4AmbientClifford.M
private abbrev clifford := S4AmbientClifford.G

private def logBoundary (stage : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B748:{stage}:NOT_PASS {← IO.monoMsNow}"
  err.flush

run_cmd logBoundary "BEGIN"

private def radDirection (c : Bool) (z : E4 × E4) : E5 :=
  (conformalFactor z.2)⁻¹ • ambientDerivative c z.2 z.1

private def exactSpin (c : Bool) (z : E4 × E4) : SpinMatrix :=
  Real.cos (‖z.1‖ / 2) • (1 : SpinMatrix) +
    clifford (((1 / 2 : ℝ) * Real.sinc (‖z.1‖ / 2)) • radDirection c z) *
      clifford (sphereMap c z.2 : E5)

private def chordTransport (p q : S4) : SpinMatrix :=
  (Real.sqrt (2 * (1 + inner ℝ (p : E5) (q : E5))))⁻¹ •
    (1 + clifford (q : E5) * clifford (p : E5))

private theorem radDirection_data (c : Bool) (z : E4 × E4) :
    inner ℝ (sphereMap c z.2 : E5) (radDirection c z) = 0 ∧
      ‖radDirection c z‖ = ‖z.1‖ := by
  let a := conformalFactor z.2
  have ha := conformalFactor_positive z.2
  have hn := (native_metric c z.2 z.1 z.1).2.2
  rw [roundInner, (native_metric c z.2 z.1 z.1).1] at hn
  change inner ℝ (ambientDerivative c z.2 z.1) (ambientDerivative c z.2 z.1) =
    a ^ 2 * inner ℝ z.1 z.1 at hn
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hn
  have hNorm : ‖ambientDerivative c z.2 z.1‖ = a * ‖z.1‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ha.le (norm_nonneg _))).mp
    rw [hn, mul_pow]
  constructor
  · simp only [radDirection, real_inner_smul_right]
    exact mul_eq_zero_of_right _ (native_metric c z.2 z.1 z.1).2.1
  · change ‖a⁻¹ • ambientDerivative c z.2 z.1‖ = ‖z.1‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), hNorm,
      ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

private theorem clifford_smul (s : ℝ) (v : E5) : clifford (s • v) = s • clifford v := by
  change (∑ i : Fin 5, (((s • v) i : ℝ) : ℂ) • S4AmbientClifford.gam i) = _
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul,
    clifford, S4AmbientClifford.G, Finset.smul_sum]
  rfl

private theorem clifford_zero : clifford (0 : E5) = 0 := by
  simp [clifford, S4AmbientClifford.G]

private theorem exactSpin_eq_chord (c : Bool) (z : E4 × E4) (q : S4)
    (hq : (q : E5) = Real.cos ‖z.1‖ • (sphereMap c z.2 : E5) +
      Real.sinc ‖z.1‖ • radDirection c z)
    (hShort : ‖z.1‖ < Real.pi / 2) :
    exactSpin c z = chordTransport (sphereMap c z.2) q := by
  let d := ‖z.1‖
  let p := sphereMap c z.2
  let v := radDirection c z
  have hv : ‖v‖ = d := (radDirection_data c z).2
  have hvp : inner ℝ (p : E5) v = 0 := (radDirection_data c z).1
  change (q : E5) = Real.cos d • (p : E5) + Real.sinc d • v at hq
  change exactSpin c z = chordTransport p q
  by_cases hd : d = 0
  · have hV : v = 0 := norm_eq_zero.mp (hv.trans hd)
    have hEq : q = p := by
      apply Subtype.ext
      simpa only [hd, Real.cos_zero, one_smul, hV, smul_zero, add_zero] using hq
    have hDiag : chordTransport p p = 1 :=
      S4ActualFixedNormalTriangleSpinCancellation.the_actual_short_normal_triangle_gives_zero_twisted_u0_supertrace.1 p
    rw [hEq, hDiag]
    change Real.cos (d / 2) • (1 : SpinMatrix) +
      clifford (((1 / 2 : ℝ) * Real.sinc (d / 2)) • v) * clifford (p : E5) = 1
    simp only [hd, zero_div, Real.cos_zero, one_smul, hV, smul_zero, clifford_zero,
      zero_mul, add_zero]
  · have hdPos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
    let w := d⁻¹ • v
    have hw : ‖w‖ = 1 := by
      change ‖d⁻¹ • v‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdPos), hv, inv_mul_cancel₀ hd]
    have hpw : inner ℝ (p : E5) w = 0 := by
      change inner ℝ (p : E5) (d⁻¹ • v) = 0
      rw [real_inner_smul_right, hvp, mul_zero]
    have hV : d • w = v := by
      change d • (d⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
    have hAngle : (q : E5) = Real.cos d • (p : E5) + Real.sin d • w := by
      calc
        _ = Real.cos d • (p : E5) + Real.sinc d • v := hq
        _ = _ := by rw [← hV, smul_smul, Real.sinc_of_ne_zero hd, div_mul_cancel₀ _ hd]
    have hdπ : d < Real.pi := lt_trans hShort (by linarith [Real.pi_pos])
    have hHalf := S4ActualFixedNormalTriangleSpinCancellation.the_actual_short_normal_triangle_gives_zero_twisted_u0_supertrace.2.1
      p q w d hw hpw hdPos.le hdπ hAngle
    change chordTransport p q = Real.cos (d / 2) • (1 : SpinMatrix) +
      Real.sin (d / 2) • (clifford w * clifford (p : E5)) at hHalf
    have hdHalf : d / 2 ≠ 0 := div_ne_zero hd (by norm_num)
    have hSin : ((1 / 2 : ℝ) * Real.sinc (d / 2)) * d = Real.sin (d / 2) := by
      rw [Real.sinc_of_ne_zero hdHalf]
      field_simp
    have hVec : ((1 / 2 : ℝ) * Real.sinc (d / 2)) • v = Real.sin (d / 2) • w := by
      rw [← hV, smul_smul, hSin]
    rw [hHalf]
    change Real.cos (d / 2) • (1 : SpinMatrix) +
      clifford (((1 / 2 : ℝ) * Real.sinc (d / 2)) • v) * clifford (p : E5) = _
    rw [hVec, clifford_smul, smul_mul_assoc]

run_cmd logBoundary "ORIGINAL_SHORT_SPIN_IS_PUBLISHED_CHORD_TRANSPORT"

private theorem read_scaled_euclidean {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (s : ℝ) (L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (h : ∀ w, L w = s • Matrix.toEuclideanLin C w) :
    LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun ι ℂ).toBasis L.toLinearMap = s • C := by
  have hL : L.toLinearMap = s • Matrix.toEuclideanLin C := LinearMap.ext h
  have hRead :
      LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun ι ℂ).toBasis
        (Matrix.toEuclideanLin C) = C := by
    change LinearMap.toMatrix (EuclideanSpace.basisFun ι ℂ).toBasis
      (EuclideanSpace.basisFun ι ℂ).toBasis (Matrix.toEuclideanLin C) = C
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  rw [hL]
  calc
    _ = s • LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun ι ℂ).toBasis
      (Matrix.toEuclideanLin C) :=
      (LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun ι ℂ).toBasis).toLinearMap.map_smul_of_tower s _
    _ = s • C := by rw [hRead]

run_cmd logBoundary "ORIGINAL_EUCLIDEAN_MATRIX_READOUT"

theorem the_same_cutoff_leading_coefficient_has_zero_twisted_trace :
  let Z := E4 × E4;
  let F₈ := EuclideanSpace ℂ (Fin 8);
  let M₈ := F₈ →L[ℂ] F₈;
  let I := (Fin 2 ⊕ Fin 2) × Fin 2;
  let H := EuclideanSpace ℂ I;
  let M := S4AmbientClifford.M;
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  let G := S4AmbientClifford.G;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a : S4) (c : Bool) (r : ℝ) (Y : Set E4),
    0 < r → r < Real.pi / 2 → IsOpen Y →
  let Ω := Metric.ball (0 : E4) r ×ˢ Y;
  let p := sphereMap c;
  let vN := fun (z : Z) => (conformalFactor z.2)⁻¹ • ambientDerivative c z.2 z.1;
  ∀ (N : Z → S4),
    (∀ z : Z, (N z : E5) = Real.cos ‖z.1‖ • (p z.2 : E5) + Real.sinc ‖z.1‖ • vN z) →
    ContDiffOn ℝ ∞ (fun z : Z => (N z : E5)) Ω →
  let b := S4StereographicMetric.basis;
  let dN := fun (i : Fin 4) (z : Z) => fderiv ℝ (fun z : Z => (N z : E5)) z (b i, (0 : E4));
  let tN := fun (i : Fin 4) (z : Z) => S4NativeProjectedConnection.tangentProjection (N z) (dN i z);
  let Γg := fun (i : Fin 4) (z : Z) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (N z) (tN i z);
  let Λ := fun (i : Fin 4) (z : Z) =>
    Matrix.toEuclideanLin (Matrix.kronecker
      (S4GrassmannConnection.connectionForm (N z) (tN i z)) (1 : K) +
        Matrix.kronecker (1 : M) (Γg i z));
    (∀ i, ContDiffOn ℝ ∞ (Γg i) Ω) →
  ∀ (Γ : Fin 4 → Z → M₈) (Rpar : Z → M₈)
    (J : Z → F₈ →L[ℂ] H) (Jinv : Z → H →L[ℂ] F₈),
    (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) →
    ContDiffOn ℝ ∞ Rpar Ω → ContDiffOn ℝ ∞ J Ω →
    (∀ z ∈ Ω, ∀ v : F₈, Jinv z (J z v) = v) →
    (∀ z ∈ Ω, ∀ w : H, J z (Jinv z w) = w) →
    (∀ z ∈ Ω, (Rpar z).adjoint * Rpar z = (1 : M₈) ∧ Rpar z * (Rpar z).adjoint = (1 : M₈)) →
    (∀ y ∈ Y, Rpar (0,y) = (1 : M₈)) →
    (∀ z ∈ Ω, fderiv ℝ Rpar z (z.1, (0 : E4)) =
      -((∑ i : Fin 4, z.1 i • Γ i z) * Rpar z)) →
    (∀ z ∈ Ω, ∀ (i : Fin 4) (v : F₈),
      (fderiv ℝ J z (b i, (0 : E4))) v + Λ i z (J z v) = J z (Γ i z v)) →
  let ac := fun z : Z => Real.cos (‖z.1‖ / 2);
  let vc := fun z : Z => ((1 / 2 : ℝ) * Real.sinc (‖z.1‖ / 2)) • vN z;
  let spin := fun z : Z => ac z • (1 : M) + G (vc z) * G (p z.2 : E5);
  let transport := fun (x q : S4) =>
    (Real.sqrt (2 * (1 + inner ℝ (x : E5) (q : E5))))⁻¹ •
      ((1 : M) + G (q : E5) * G (x : E5));
  let aVol := fun v : E4 => (Real.sqrt (Real.sinc ‖v‖ ^ 3))⁻¹;
  let read := fun (L : H →L[ℂ] H) =>
    LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun I ℂ).toBasis L.toLinearMap;
  ∀ (U₀ : Z → M₈) (cutoff : Z → ℝ),
    (∀ z ∈ Ω, U₀ z = aVol z.1 • Rpar z) →
    let coefficient := fun z : Z =>
      read ((J z).comp ((cutoff z • U₀ z).comp (Jinv (0,z.2))));
    (∀ z ∈ Ω, spin z = transport (p z.2) (N z)) ∧
    ∃ B Binv : Z → K,
      ContDiffOn ℝ ∞ B Ω ∧ ContDiffOn ℝ ∞ Binv Ω ∧
      (∀ y ∈ Y, B (0,y) = (1 : K) ∧ Binv (0,y) = (1 : K)) ∧
      (∀ z ∈ Ω, Binv z * B z = (1 : K) ∧ B z * Binv z = (1 : K)) ∧
      (∀ z ∈ Ω,
        fderiv ℝ B z (z.1, (0 : E4)) = -((∑ i : Fin 4, z.1 i • Γg i z) * B z)) ∧
      (∀ z ∈ Ω, coefficient z = (cutoff z * aVol z.1) •
        Matrix.kronecker (transport (p z.2) (N z)) (B z)) ∧
      ∀ (center : S4) (e : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) center)),
        center ∈ RoundS4CyclicGeometry.axis →
        e.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation center →
        S4OutwardNativeOrientation.ambientColumn center (e 2) = EuclideanSpace.single 3 (1 : ℝ) →
        S4OutwardNativeOrientation.ambientColumn center (e 3) = EuclideanSpace.single 4 (1 : ℝ) →
        (∀ i j, S4StereographicMetric.roundInner center (e i) (e j) = if i = j then 1 else 0) →
      ∀ (ρ φ θ : ℝ), 0 ≤ ρ → ρ < Real.pi / 4 →
      let direction := Real.cos φ • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
        Real.sin φ • (EuclideanSpace.single 4 (1 : ℝ) : E5);
      ∀ z ∈ Ω,
        (p z.2 : E5) = Real.cos ρ • (center : E5) + Real.sin ρ • direction →
        N z = RoundS4CyclicGeometry.sphereRotate (-θ) (p z.2) →
        ∀ L : K,
          Matrix.trace (Matrix.kronecker (G (p z.2 : E5)) (1 : K) *
            Matrix.kronecker (S4AmbientClifford.U θ) L * coefficient z) = 0
:= by

  intro Z F₈ M₈ I H M K G E A a c r Y hr hrπ hY Ω p vN N hN hNS b dN tN Γg Λ hΓg
    Γ Rpar J Jinv hΓ hR hJ hLeft hRight hUnit hR0 hRD hJd ac vc spin transport aVol read
    U₀ cutoff hU₀ coefficient
  obtain ⟨_, _, _, B, Binv, hB, hBinv, hB0, hBI, hBD, hFactors⟩ :=
    S4SameNativeRadialHeatTransportSplitsIntoActualSpinGauge.the_same_radial_heat_transport_is_the_original_spin_gauge_product
      E A a c r Y hr hrπ hY N hN hNS hΓg Γ Rpar J Jinv hΓ hR hJ hLeft hRight hUnit hR0 hRD hJd
  have hSpin (z : Z) (hz : z ∈ Ω) : spin z = transport (p z.2) (N z) := by
    have hzShort : ‖z.1‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz.1
    exact exactSpin_eq_chord c z (N z) (hN z) (hzShort.trans hrπ)
  refine ⟨hSpin, B, Binv, hB, hBinv, hB0, hBI, hBD, ?_⟩
  have hCoeff (z : Z) (hz : z ∈ Ω) :
      coefficient z = (cutoff z * aVol z.1) • Matrix.kronecker (transport (p z.2) (N z)) (B z) := by
    change read ((J z).comp ((cutoff z • U₀ z).comp (Jinv (0,z.2)))) = _
    apply read_scaled_euclidean
    intro w
    have hValue : J z (Rpar z (Jinv (0,z.2) w)) =
        Matrix.toEuclideanLin (Matrix.kronecker (spin z) (B z)) w := (hFactors z hz w).1
    change J z ((cutoff z • U₀ z) (Jinv (0,z.2) w)) = _
    rw [hU₀ z hz]
    simp only [smul_apply, ContinuousLinearMap.map_smul_of_tower, smul_smul, hValue, hSpin z hz]
  refine ⟨hCoeff, ?_⟩
  intro center e hAxis hOrientation he2 he3 he ρ φ θ hρ hρHigh direction z hz hx hTarget L
  have hVanishing :=
    (S4ActualLeadingTwistedHeatTraceVanishesInItsFrame.the_actual_leading_heat_coefficient_has_zero_twisted_trace_in_its_two_point_frame
      center e hAxis hOrientation he2 he3 he ρ φ θ hρ hρHigh (p z.2) hx).2.2.2.2
      L (B z) (cutoff z * aVol z.1)
  rw [hCoeff z hz, hTarget]
  exact hVanishing.2

run_cmd logBoundary "TRUE_CUTOFF_AND_FUNDAMENTAL_RADIAL_FACTOR_VANISH"
run_cmd logBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameRadialLeadingCoefficientInItsTwistedTrace
