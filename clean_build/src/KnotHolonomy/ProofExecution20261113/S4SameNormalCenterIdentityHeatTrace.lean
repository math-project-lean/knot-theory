import KnotHolonomy.ProofExecution20261113.S4SameJointNormalMetricAndRadialVolumeJet
import KnotHolonomy.ProofExecution20261113.S4ActualRadialSpinFiltrationKillsLinearIdentityHeatJets
import KnotHolonomy.ProofExecution20261113.S4ActualNormalHeatCurvatureInAmbientSpinGaugeFrame
import KnotHolonomy.ProofExecution20261113.S4IdentityFilteredHeatCoefficient

noncomputable section
open Set Function Manifold Module KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 3400000

namespace KnotHolonomy.ProofExecution20261113.S4SameNormalCenterIdentityHeatTrace

universe u

open Filter Asymptotics

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B732:{stage}:NOT_PASS {stamp}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5b46a573d227_B732_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem radial_derivative_at_zero (q : E5) (D : E4 →L[ℝ] E5) :
    HasFDerivAt (fun x : E4 => Real.cos ‖x‖ • q + Real.sinc ‖x‖ • D x) D 0 := by
  have hNorm : Tendsto (fun x : E4 => ‖x‖) (𝓝 0) (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using (continuous_norm.continuousAt (x := (0 : E4))).tendsto
  have hCos' : HasDerivAt Real.cos 0 0 := by
    simpa only [Real.sin_zero, neg_zero] using Real.hasDerivAt_cos 0
  have hCosScalar : (fun r : ℝ => Real.cos r - 1) =o[𝓝 0] fun r => r := by
    simpa only [Real.cos_zero, smul_zero, sub_zero] using hCos'.isLittleO
  have hCos : (fun x : E4 => Real.cos ‖x‖ - 1) =o[𝓝 0] fun x => ‖x‖ :=
    hCosScalar.comp_tendsto hNorm
  have hSincT : Tendsto (fun x : E4 => Real.sinc ‖x‖ - 1) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sinc_zero, sub_self] using
      ((Real.continuous_sinc.continuousAt (x := (0 : ℝ))).tendsto.comp hNorm).sub_const 1
  have hSinc : (fun x : E4 => Real.sinc ‖x‖ - 1) =o[𝓝 0] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 hSincT
  have hqBound : (fun x : E4 => ‖x‖ • q) =O[𝓝 0] fun x => x :=
    isBigO_of_le' (𝓝 0) (c := ‖q‖) (fun x => by rw [norm_smul, Real.norm_eq_abs, abs_norm, mul_comm])
  have hCosVector :=
    (hCos.smul_isBigO (isBigO_refl (fun _ : E4 => q) (𝓝 0))).trans_isBigO hqBound
  have hSincVector := hSinc.smul_isBigO (D.isBigO_id (𝓝 0))
  apply HasFDerivAt.of_isLittleO
  refine (hCosVector.add (by simpa only [one_smul] using hSincVector)).congr ?_ ?_
  · intro x
    simp only [norm_zero, Real.cos_zero, Real.sinc_zero, map_zero, smul_zero, add_zero,
      sub_zero, one_smul, sub_smul]
    abel
  · intro x
    simp only [sub_zero]

run_cmd recordBoundary "LITERAL_RADIAL_CENTER_DERIVATIVE"

private theorem round_inner_columns (p : S4) (v w : TangentSpace (𝓡 4) p) :
    S4StereographicMetric.roundInner p v w =
      inner ℝ (S4OutwardNativeOrientation.ambientColumn p v)
        (S4OutwardNativeOrientation.ambientColumn p w) := rfl

private theorem outward_normalized_chart_basis (c : Bool) (y : E4)
    (p : S4) (hp : p = S4StereographicMetric.sphereMap c y) :
    ∃ B : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p),
      (∀ i, S4OutwardNativeOrientation.ambientColumn p (B i) =
        (S4StereographicMetric.conformalFactor y)⁻¹ •
          S4StereographicMetric.ambientDerivative c y (S4StereographicMetric.basis i)) ∧
      B.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
      (∀ i j, S4StereographicMetric.roundInner p (B i) (B j) = if i = j then 1 else 0) := by
  subst p
  let dilation := S4StereographicMetric.conformalFactor y
  have hDilation : 0 < dilation := S4StereographicMetric.conformalFactor_positive y
  let e := S4OutwardNativeOrientation.chartTangentBasis c y
  let s : ℝˣ := Units.mk0 (dilation⁻¹) (inv_ne_zero hDilation.ne')
  let B := e.unitsSMul (fun _ => s)
  have hB (i : Fin 4) :
      B i = dilation⁻¹ • S4StereographicMetric.nativeTangent c y (S4StereographicMetric.basis i) := by
    change e.unitsSMul (fun _ => s) i = _
    rw [Basis.unitsSMul_apply, Units.smul_def]
    change dilation⁻¹ • e i = _
    rw [S4OutwardNativeOrientation.chartTangentBasis_apply]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i
    rw [hB i]
    simp only [S4OutwardNativeOrientation.ambientColumn, map_smul]
    exact congrArg (fun v : E5 => dilation⁻¹ • v)
      (S4OutwardNativeOrientation.actual_chart_column c y i)
  · have hDet : 0 < e.det B := by
      change 0 < e.det (e.unitsSMul (fun _ => s))
      rw [Basis.det_unitsSMul_self]
      exact Finset.prod_pos (fun _ _ => inv_pos.mpr hDilation)
    exact ((e.orientation_eq_iff_det_pos B).2 hDet).symm.trans
      (S4OutwardNativeOrientation.chart_orientation c y)
  · intro i j
    rw [hB i, hB j]
    simp only [S4StereographicMetric.roundInner, map_smul, real_inner_smul_left,
      real_inner_smul_right]
    change dilation⁻¹ * (dilation⁻¹ * S4StereographicMetric.roundInner _ _ _) = _
    rw [(native_metric c y _ _).2.2]
    have hStd : inner ℝ (S4StereographicMetric.basis i) (S4StereographicMetric.basis j) =
        if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)) i j
    rw [hStd]
    calc
      _ = (dilation⁻¹ * dilation) * (dilation⁻¹ * dilation) * (if i = j then 1 else 0) := by
        change dilation⁻¹ * (dilation⁻¹ * (dilation^2 * _)) = _
        ring
      _ = _ := by rw [inv_mul_cancel₀ hDilation.ne', one_mul, one_mul]

run_cmd recordBoundary "NORMALIZED_OUTWARD_CHART_BASIS"

private theorem contract_identity_gram {X : Type} [AddCommMonoid X] [Module ℝ X]
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → X) :
    (∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
      ((if i = k then 1 else 0) * (if j = l then 1 else 0) : ℝ) • Q i j k l) =
      ∑ i : Fin 4, ∑ j : Fin 4, Q i j i j := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

private theorem half_of_symmetric_pair_sum {X : Type} [AddCommGroup X] [Module ℂ X]
    (Q : Fin 4 → Fin 4 → X) (hSymm : ∀ i j, Q i j = Q j i) (hDiag : ∀ i, Q i i = 0) :
    (1 / 2 : ℂ) • (∑ i : Fin 4, ∑ j : Fin 4, Q i j) =
      ∑ i : Fin 4, ∑ j : Fin 4, if i < j then Q i j else 0 := by
  norm_num [Fin.sum_univ_four, hDiag, hSymm 1 0, hSymm 2 0, hSymm 2 1,
    hSymm 3 0, hSymm 3 1, hSymm 3 2]
  first | module

run_cmd recordBoundary "IDENTITY_GRAM_AND_ORDERED_PAIRS"

-- Progress markers record when the geometry and Cartan steps finish.
set_option linter.unusedTactic false in
theorem same_normal_center_has_its_original_identity_heat_trace :
let Z := E4 × E4;
let M := S4AmbientClifford.M;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let I := (Fin 2 ⊕ Fin 2) × Fin 2;
let Mat := Matrix I I ℂ;
let b₀ := S4StereographicMetric.basis;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (a : S4) (c : Bool) (y : E4) (N : Z → S4),
  (∀ z : Z, (N z : E5) =
    Real.cos ‖z.1‖ • ((S4StereographicMetric.sphereMap c z.2 : S4) : E5) +
      Real.sinc ‖z.1‖ • ((S4StereographicMetric.conformalFactor z.2)⁻¹ •
        S4StereographicMetric.ambientDerivative c z.2 z.1)) →
  let p := N (0,y);
  let nD := fun (i : Fin 4) (z : Z) => fderiv ℝ (fun x : E4 => (N (x,z.2) : E5)) z.1 (b₀ i);
  let gram : Z → Matrix (Fin 4) (Fin 4) ℝ := fun z i j => inner ℝ (nD i z) (nD j z);
  let gi := fun (i j : Fin 4) (z : Z) => (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram z)) i j;
  let tN := fun (i : Fin 4) (z : Z) => S4NativeProjectedConnection.tangentProjection (N z) (nD i z);
  let dG := fun (i : Fin 4) (f : Z → K) (z : Z) => fderiv ℝ (fun x : E4 => f (x,z.2)) z.1 (b₀ i);
  let γG := fun (i : Fin 4) (z : Z) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (N z) (tN i z);
  let F := fun (i j : Fin 4) =>
    dG i (γG j) (0,y) - dG j (γG i) (0,y) +
      γG i (0,y) * γG j (0,y) - γG j (0,y) * γG i (0,y);
  let C := fun i : Fin 4 => S4NativeClifford.nativeClifford p (tN i (0,y));
  let grade := Matrix.kronecker (S4AmbientClifford.G (p : E5)) (1 : K);
  let str := fun T : Mat => Matrix.trace (grade * T);
  let V := (3 : ℂ) • (1 : Mat) + (1 / 2 : ℂ) •
    ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
      (gi i k (0,y) * gi j l (0,y)) • Matrix.kronecker (C i * C j) (F k l);
  let ECartan := ∑ i : Fin 4, ∑ j : Fin 4,
    if i < j then Matrix.kronecker (C i * C j) (F i j) else (0 : Mat);
  let Ω := fun i j : Fin 4 =>
    (if i = j then (0 : Mat) else (-1 / 2 : ℂ) • Matrix.kronecker (C i * C j) (1 : K)) +
      Matrix.kronecker (1 : M) (F i j);
  let wedge := (2 : ℂ) * Matrix.trace (F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2);
  (p = S4StereographicMetric.sphereMap c y) ∧
  (∀ i : Fin 4, nD i (0,y) = (S4StereographicMetric.conformalFactor y)⁻¹ •
    S4StereographicMetric.ambientDerivative c y (b₀ i)) ∧
  (∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p),
    (∀ i, b i = tN i (0,y)) ∧
    b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
    (∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)) ∧
  (∀ i j, gi i j (0,y) = if i = j then 1 else 0) ∧
  (∀ i j, F i j = -F j i) ∧
  V = (3 : ℂ) • (1 : Mat) + ECartan ∧
  ∀ (U0 U1 U2 LV LL : Mat) (scalarJet : ℝ),
    U0 = 1 →
    U1 = (2 : ℝ) • (1 : Mat) - V →
    str LV = 0 → str LL = 0 →
    U2 = (1 / 2 : ℝ) • (V * V) - (2 : ℝ) • V - (1 / 6 : ℝ) • LV +
      (1 / 12 : ℝ) • (∑ i : Fin 4, ∑ j : Fin 4, Ω i j * Ω i j) +
      scalarJet • (1 : Mat) + (1 / 6 : ℝ) • LL →
    str U0 = 0 ∧ str U1 = 0 ∧ str U2 / ((4 * (Real.pi : ℂ))^2) = -wedge / (8 * (Real.pi : ℂ)^2) := by
  intro Z M K I Mat b₀ E A a c y N hN p nD gram gi tN dG γG F C grade str V ECartan Ω wedge
  have hp : p = S4StereographicMetric.sphereMap c y := by
    apply Subtype.ext
    simpa only [norm_zero, Real.cos_zero, Real.sinc_zero, map_zero, smul_zero,
      one_smul, add_zero] using hN (0,y)
  let D : E4 →L[ℝ] E5 :=
    (S4StereographicMetric.conformalFactor y)⁻¹ • S4StereographicMetric.ambientDerivative c y
  have hDerivative : HasFDerivAt (fun x : E4 => (N (x,y) : E5)) D 0 := by
    have hEq : (fun x : E4 => (N (x,y) : E5)) =
        fun x => Real.cos ‖x‖ • (S4StereographicMetric.sphereMap c y : E5) +
          Real.sinc ‖x‖ • D x :=
      funext fun x => hN (x,y)
    rw [hEq]
    exact radial_derivative_at_zero (S4StereographicMetric.sphereMap c y : E5) D
  have hColumn (i : Fin 4) : nD i (0,y) = (S4StereographicMetric.conformalFactor y)⁻¹ •
      S4StereographicMetric.ambientDerivative c y (b₀ i) :=
    DFunLike.congr_fun hDerivative.fderiv (b₀ i)
  obtain ⟨B, hAmbient, hOrient, hRound⟩ := outward_normalized_chart_basis c y p hp
  have hAmbientN (i : Fin 4) : S4OutwardNativeOrientation.ambientColumn p (B i) = nD i (0,y) :=
    (hAmbient i).trans (hColumn i).symm
  have hTangent (i : Fin 4) : B i = tN i (0,y) := by
    change B i = S4NativeProjectedConnection.tangentProjection p (nD i (0,y))
    rw [← hAmbientN i, S4NativeProjectedConnection.projection_values.2]
  have hRoundN (i j : Fin 4) :
      S4StereographicMetric.roundInner p (tN i (0,y)) (tN j (0,y)) =
        if i = j then 1 else 0 := by
    rw [← hTangent i, ← hTangent j, hRound]
  run_tac do liftM (recordBoundary "ACTUAL_NORMAL_VALUES_AND_NATIVE_ORIENTATION")
  have hGram : gram (0,y) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    change inner ℝ (nD i (0,y)) (nD j (0,y)) = _
    rw [← hAmbientN i, ← hAmbientN j, ← round_inner_columns, hRound, Matrix.one_apply]
  have hGi (i j : Fin 4) : gi i j (0,y) = if i = j then 1 else 0 := by
    change (gram (0,y))⁻¹ i j = _
    rw [hGram, inv_one, Matrix.one_apply]
  have hF (i j : Fin 4) : F i j = -F j i := by
    dsimp only [F]
    abel
  have hFDiag (i : Fin 4) : F i i = 0 := by
    simp only [F, sub_self, zero_add]
  have hAnti (i j : Fin 4) (hij : i ≠ j) : C i * C j = -(C j * C i) := by
    have h := (S4NativeClifford.native_clifford_contract.2.1 p (tN i (0,y)) (tN j (0,y))).1
    change C i * C j + C j * C i =
      ((-2 : ℂ) * (S4StereographicMetric.roundInner p (tN i (0,y)) (tN j (0,y)) : ℂ)) • (1 : M)
      at h
    rw [hRoundN] at h
    simp only [hij, ite_false, Complex.ofReal_zero, mul_zero, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  let Q (i j : Fin 4) : Mat := Matrix.kronecker (C i * C j) (F i j)
  have hQDiag (i : Fin 4) : Q i i = 0 := by
    dsimp only [Q]
    rw [hFDiag]
    exact Matrix.kronecker_zero (C i * C i)
  have hQSymm (i j : Fin 4) : Q i j = Q j i := by
    by_cases hij : i = j
    · subst j
      rfl
    change Matrix.kronecker (C i * C j) (F i j) = _
    rw [hAnti i j hij, hF i j]
    ext ⟨a₁,a₂⟩ ⟨b₁,b₂⟩
    change (-((C j * C i) a₁ b₁)) * (-(F j i a₂ b₂)) = (C j * C i) a₁ b₁ * F j i a₂ b₂
    exact neg_mul_neg _ _
  have hContract :
      (∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        (gi i k (0,y) * gi j l (0,y)) • Matrix.kronecker (C i * C j) (F k l)) =
        ∑ i : Fin 4, ∑ j : Fin 4, Q i j := by
    simp only [hGi, Q]
    exact contract_identity_gram (fun i j k l => Matrix.kronecker (C i * C j) (F k l))
  have hV : V = (3 : ℂ) • (1 : Mat) + ECartan := by
    dsimp only [V]
    rw [hContract, half_of_symmetric_pair_sum Q hQSymm hQDiag]
  have hOutward := S4NativeClifford.OutwardVolume.native_outward_volume p B hOrient hRound
  simp only [hTangent] at hOutward
  have hGrade : -(C 0 * C 1 * C 2 * C 3) = S4AmbientClifford.G (p : E5) := hOutward
  run_tac do liftM (recordBoundary "SAME_OUTWARD_GRADE_AND_ORIGINAL_CARTAN_TERM")
  refine ⟨hp, hColumn, ⟨B, hTangent, hOrient, hRound⟩, hGi, hF, hV, ?_⟩
  intro U0 U1 U2 LV LL scalarJet hU0 hU1 hLV hLL hU2
  let str' : Mat → ℂ := fun T => Matrix.trace
    (Matrix.kronecker (-(C 0 * C 1 * C 2 * C 3)) (1 : K) * T)
  have hStr : str' = str := by
    dsimp only [str', str, grade]
    rw [hGrade]
  let V' : Mat := (3 : ℂ) • (1 : Mat) + ECartan
  have hV' : V' = V := hV.symm
  have hDensity :=
    S4IdentityFilteredHeatCoefficient.native_identity_heat_density
      p (fun i => tN i (0,y)) hRoundN F hF U0 U1 U2 LV LL scalarJet
  change U0 = 1 → U1 = (2 : ℝ) • (1 : Mat) - V' → str' LV = 0 → str' LL = 0 →
    U2 = (1 / 2 : ℝ) • (V' * V') - (2 : ℝ) • V' - (1 / 6 : ℝ) • LV +
      (1 / 12 : ℝ) • (∑ i : Fin 4, ∑ j : Fin 4, Ω i j * Ω i j) +
      scalarJet • (1 : Mat) + (1 / 6 : ℝ) • LL →
    str' U0 = 0 ∧ str' U1 = 0 ∧
      str' U2 / ((4 * (Real.pi : ℂ))^2) = -wedge / (8 * (Real.pi : ℂ)^2) at hDensity
  rw [hStr, hV'] at hDensity
  exact hDensity hU0 hU1 hLV hLL hU2

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNormalCenterIdentityHeatTrace
