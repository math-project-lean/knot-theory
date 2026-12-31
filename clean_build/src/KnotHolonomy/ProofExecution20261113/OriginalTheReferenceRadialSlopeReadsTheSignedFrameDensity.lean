import KnotHolonomy.ProofExecution20261113.OriginalTheReferenceRadialCutoffReadsThePositiveChartDensity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Function MeasureTheory Bundle Manifold Module
open scoped _root_.Topology ContDiff MeasureTheory ENNReal Matrix Matrix.Norms.Elementwise Manifold BigOperators Bundle InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
open OriginalFixedNativeFrameReadsConnectionDifferenceAndBothCurvatures
open ASDGeometry
open OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open OriginalGlobalNativeRelativeThreeFormReadsItsAbelianCenter
open OriginalRadialTestWedgeReadsTheActualHorizontalCurvature
open OriginalRadialTestDensityRetainsItsSignedFrameDeterminant
open OriginalPositiveChartPullbackReadsTheSignedVolumeCoefficient
open OriginalPositiveRadialChartReadsTheActualRelativeDensity
open OriginalTheReferenceNormalFrameSuppliesTheActualAbelianRows

open OriginalTheReferenceRadialCutoffReadsThePositiveChartDensity

namespace KnotHolonomy.ProofExecution20261113.OriginalTheReferenceRadialSlopeReadsTheSignedFrameDensity

universe u

/-- The linear test has the prescribed slope after the minus sign in
the complement cutoff. Only its derivative at the given radius is used. -/
private theorem cutoffSlope (s t : ℝ) :
    -deriv (fun y : ℝ => (-s) * y) t = s := by
  rw [deriv_const_mul_id, neg_neg]

/-- Eliminate equality of the two footpoints before comparing columns.
This transports the scalar density, the signed coefficient and the
actual wedge together, without an identification of unrelated fibres. -/
private theorem identifyReadings
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (ψ : ASDGeometry.Complement S.completion → ℝ)
    (p q : ASDGeometry.Complement S.completion)
    (v : Fin 4 → TangentSpace (𝓡 4) p)
    (w : Fin 4 → TangentSpace (𝓡 4) q)
    (h : p = q) (hv : ∀ i, HEq (v i) (w i)) :
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion p (v j)).ofLp i
    let N : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion q (w j)).ofLp i
    M = N ∧
    ASDGeometry.volumeCoefficient S.completion S.metricData.metric p =
      ASDGeometry.volumeCoefficient S.completion S.metricData.metric q ∧
    nativeRelativeDerivativeDensity S S.reference B ψ p =
      nativeRelativeDerivativeDensity S S.reference B ψ q ∧
    nativeDifferentialWedgedWithRelative S S.reference B ψ p v =
      nativeDifferentialWedgedWithRelative S S.reference B ψ q w := by
  subst q
  have hframe : v = w := funext fun i => eq_of_heq (hv i)
  subst w
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Scalar consequences needed when integration uses a positive measure.
The Jacobian may reverse orientation. The vanishing criterion also
covers zero weight and zero horizontal curvature. -/
private theorem orientationCases (omega r s F j J : ℝ) (hr : 0 < r)
    (hJ : J ≠ 0)
    (hj : j * J = omega / (4 * Real.pi ^ 2) * (s / r) * F) :
    let c := omega / (4 * Real.pi ^ 2) * (s / r) * F
    |j| * |J| = |c| ∧
    j * |J| = c * Real.sign J ∧
    (j = 0 ↔ omega = 0 ∨ s = 0 ∨ F = 0) ∧
    (0 < J → j * |J| = c ∧ (0 < j ↔ 0 < c) ∧ (j < 0 ↔ c < 0)) ∧
    (J < 0 → j * |J| = -c ∧ (0 < j ↔ c < 0) ∧ (j < 0 ↔ 0 < c)) := by
  intro c
  have hc : j * J = c := hj
  have habs : |j| * |J| = |c| := by
    rw [← hc, abs_mul]
  have hs : j * |J| = c * Real.sign J := by
    rcases lt_or_gt_of_ne hJ with h | h
    · rw [abs_of_neg h, Real.sign_of_neg h, mul_neg, hc, mul_neg_one]
    · rw [abs_of_pos h, Real.sign_of_pos h, hc, mul_one]
  have hden : (4 : ℝ) * Real.pi ^ 2 ≠ 0 := by positivity
  have hz : j = 0 ↔ omega = 0 ∨ s = 0 ∨ F = 0 := by
    calc
      j = 0 ↔ j * J = 0 := by simp [hJ]
      _ ↔ omega = 0 ∨ s = 0 ∨ F = 0 := by
        rw [hj, mul_eq_zero, mul_eq_zero, div_eq_zero_iff, div_eq_zero_iff]
        simp only [hden, hr.ne', or_false, or_assoc]
  have hp : 0 < j ↔ 0 < j * |J| :=
    (mul_pos_iff_of_pos_right (abs_pos.mpr hJ)).symm
  have hn : j < 0 ↔ j * |J| < 0 := by
    calc
      j < 0 ↔ 0 < -j := neg_pos.symm
      _ ↔ 0 < (-j) * |J| := (mul_pos_iff_of_pos_right (abs_pos.mpr hJ)).symm
      _ ↔ j * |J| < 0 := by rw [neg_mul, neg_pos]
  refine ⟨habs, hs, hz, ?_, ?_⟩
  · intro h
    have he : j * |J| = c := by rw [abs_of_pos h, hc]
    rw [he] at hp hn
    exact ⟨he, hp, hn⟩
  · intro h
    have he : j * |J| = -c := by rw [abs_of_neg h, mul_neg, hc]
    rw [he, neg_pos] at hp
    rw [he, neg_lt_zero] at hn
    exact ⟨he, hp, hn⟩

/-- Cancellation against the positive polar factor is available even
before the orientation is identified. Multiplying by the full angular
length gives the normalization used in the one dimensional integral. -/
private theorem integrateCircleFactor (omega r s F j J : ℝ) (hr : 0 < r)
    (hj : j * J = omega / (4 * Real.pi ^ 2) * (s / r) * F)
    (habs : |j| * |J| = |omega / (4 * Real.pi ^ 2) * (s / r) * F|)
    (hs : j * |J| = omega / (4 * Real.pi ^ 2) * (s / r) * F * Real.sign J) :
    let k := omega / (4 * Real.pi ^ 2) * s * F
    let a := omega / (2 * Real.pi) * s * F
    j * J * r = k ∧
    j * |J| * r = k * Real.sign J ∧
    |j| * |J| * r = |k| ∧
    2 * Real.pi * (j * J * r) = a ∧
    2 * Real.pi * (j * |J| * r) = a * Real.sign J ∧
    2 * Real.pi * (|j| * |J| * r) = |a| := by
  intro k a
  have hrad : omega / (4 * Real.pi ^ 2) * (s / r) * F * r = k := by
    calc
      _ = omega / (4 * Real.pi ^ 2) * (s / r * r) * F := by ring
      _ = k := by rw [div_mul_cancel₀ s hr.ne']
  have hpolar : j * J * r = k := by rw [hj, hrad]
  have horiented : j * |J| * r = k * Real.sign J := by
    rw [hs, mul_right_comm _ (Real.sign J) r, hrad]
  have hsize : |j| * |J| * r = |k| := by
    calc
      _ = |omega / (4 * Real.pi ^ 2) * (s / r) * F| * |r| := by
        rw [abs_of_pos hr, habs]
      _ = |k| := by rw [← abs_mul, hrad]
  have hangle : 2 * Real.pi * k = a := by
    dsimp only [k, a]
    have hden : (4 : ℝ) * Real.pi ^ 2 ≠ 0 := by positivity
    have hhalf : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    have hcoeff : 2 * Real.pi * (omega / (4 * Real.pi ^ 2)) =
        omega / (2 * Real.pi) := by
      rw [← mul_div_assoc]
      apply (div_eq_div_iff hden hhalf).mpr
      ring
    rw [← mul_assoc, ← mul_assoc, hcoeff]
  refine ⟨hpolar, horiented, hsize, ?_, ?_, ?_⟩
  · rw [hpolar, hangle]
  · rw [horiented, ← mul_assoc, hangle]
  · rw [hsize, ← hangle, abs_mul (2 * Real.pi) k, abs_of_pos (show 0 < 2 * Real.pi by positivity)]

/-- Both a direct test and a complementary test are used in cutoff
arguments. The sign is attached to the derivative of the scalar test,
independently of the orientation of the chart. -/
private theorem profileSpecializations (omega r s F j J : ℝ)
    (h : j * J = omega / (4 * Real.pi ^ 2) * (s / r) * F)
    (habs : j * |J| = omega / (4 * Real.pi ^ 2) * (s / r) * F * Real.sign J) :
    ∀ η : ℝ → ℝ,
      let k := omega / (4 * Real.pi ^ 2) * (deriv η r / r) * F
      (s = deriv η r → j * J = k ∧ j * |J| = k * Real.sign J) ∧
      (s = -deriv η r → j * J = -k ∧ j * |J| = -k * Real.sign J) := by
  intro η k
  constructor
  · intro he
    rw [he] at h habs
    exact ⟨h, habs⟩
  · intro he
    have hk : omega / (4 * Real.pi ^ 2) * (s / r) * F = -k := by
      rw [he, neg_div, mul_neg, neg_mul]
    exact ⟨h.trans hk, habs.trans (congrArg (fun y => y * Real.sign J) hk)⟩

theorem theReferenceRadialSlopeReadsTheSignedFrameDensity :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA : ASDClosedGraph.TwoForm S.bundle),
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val FA →
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    ∀ (C : AdaptedNormalChart S.completion) (z : Model 4)
      (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
      (b' : Model 2 → Model 2 →L[ℝ] ℝ),
    let q := normalChartPoint S.completion C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
    let F := normalCurvatureRead b' (baseCoordinates z)
    let r := normalRadius z
    ∀ H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q,
    H₀ ^ 2 = -1 →
    (∀ i j : Fin 4, i < j →
      ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (FA q ![w i,w j]) =
        (F * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)) • H₀) →
    (∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection S.bundle),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model S.bundle.Fiber)) q →
      S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
        ((b' (baseCoordinates z) (baseCoordinates (E i)) -
          omega * angularCoefficient z (E i)) • H₀) (σ q)) →
    ∀ (ψ R : ASDGeometry.Complement S.completion → ℝ) (s : ℝ),
    R q = r →
    (∀ v : Model 4,
      mvfderiv (𝓡 4) R q (normalChartVector S.completion C z hz hn v) =
        fderiv ℝ normalRadius z v ∧
      fderiv ℝ normalRadius z v = radialCoefficient z v) →
    mvfderiv (𝓡 4) ψ q = s • mvfderiv (𝓡 4) R q →
    let dψ := fun i : Fin 4 => mvfderiv (𝓡 4) ψ q (w i)
    0 < r ∧
    (∀ v : Model 4,
      mvfderiv (𝓡 4) ψ q (normalChartVector S.completion C z hz hn v) =
        s * radialCoefficient z v) ∧
    dψ 0 = 0 ∧ dψ 1 = 0 ∧
    dψ 2 = s * z 2 / r ∧ dψ 3 = s * z 3 / r ∧
    dψ 2 ^ 2 + dψ 3 ^ 2 = s ^ 2 ∧
    (dψ 2 = 0 ∧ dψ 3 = 0 ↔ s = 0) ∧
    ∀ (p : ASDGeometry.Complement S.completion)
      (v : Fin 4 → TangentSpace (𝓡 4) p),
    p = q → (∀ i, HEq (v i) (w i)) →
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion p (v j)).ofLp i
    let V := ASDGeometry.volumeCoefficient S.completion S.metricData.metric p
    let J := V * M.det
    let j := nativeRelativeDerivativeDensity S S.reference B ψ p
    let c := omega / (4 * Real.pi ^ 2) * (s / r) * F
    M.det ≠ 0 →
    V ≠ 0 ∧ J ≠ 0 ∧
    nativeDifferentialWedgedWithRelative S S.reference B ψ p v = c ∧
    j * J = c ∧ j = c / J ∧
    |j| * |J| = |c| ∧
    j * |J| = c * Real.sign J ∧
    (j = 0 ↔ omega = 0 ∨ s = 0 ∨ F = 0) ∧
    (j * J * r = omega / (4 * Real.pi ^ 2) * s * F ∧
      j * |J| * r = omega / (4 * Real.pi ^ 2) * s * F * Real.sign J ∧
      |j| * |J| * r = |omega / (4 * Real.pi ^ 2) * s * F| ∧
      2 * Real.pi * (j * J * r) = omega / (2 * Real.pi) * s * F ∧
      2 * Real.pi * (j * |J| * r) = omega / (2 * Real.pi) * s * F * Real.sign J ∧
      2 * Real.pi * (|j| * |J| * r) = |omega / (2 * Real.pi) * s * F|) ∧
    (∀ η : ℝ → ℝ,
      let k := omega / (4 * Real.pi ^ 2) * (deriv η r / r) * F
      (s = deriv η r → j * J = k ∧ j * |J| = k * Real.sign J) ∧
      (s = -deriv η r → j * J = -k ∧ j * |J| = -k * Real.sign J)) ∧
    (0 < J → j * |J| = c ∧ (0 < j ↔ 0 < c) ∧ (j < 0 ↔ c < 0)) ∧
    (J < 0 → j * |J| = -c ∧ (0 < j ↔ c < 0) ∧ (j < 0 ↔ 0 < c)) := by
  intro K d ν omega S B FA hFA hFB C z hz hn b' q E w F r H₀ hsq hcurv hdiff
    ψ R s hR hread hd dψ
  let χ := fun y : ℝ => (-s) * y
  have hslope (t : ℝ) : -deriv χ t = s := cutoffSlope s t
  have htest : mvfderiv (𝓡 4) ψ q =
      (-deriv χ (R q)) • mvfderiv (𝓡 4) R q := by
    rw [hslope]
    exact hd
  obtain ⟨hfull, h₀, h₁, h₂, h₃, _, _, hnorm, hzero, hrows, _⟩ :=
    theReferenceRadialCutoffReadsThePositiveChartDensity
      S B FA hFA hFB C z hz hn b' H₀ hsq hcurv hdiff ψ R χ hR hread htest
  obtain ⟨a₀, f₀, x, y, H, hr, hrad, h01, hvertical, ha₂, ha₃,
    he₀, he₁, he₂, he₃, htrace, hP, hA, hB⟩ := hrows
  have hs : -deriv χ (normalRadius z) = s := hslope r
  have hv : ∀ v : Model 4,
      mvfderiv (𝓡 4) ψ q (normalChartVector S.completion C z hz hn v) =
        s * radialCoefficient z v := by
    intro v
    exact (hfull v).trans (congrArg (fun k => k * radialCoefficient z v) hs)
  have ht₂ : dψ 2 = s * z 2 / r :=
    h₂.trans (congrArg (fun k => k * z 2 / r) hs)
  have ht₃ : dψ 3 = s * z 3 / r :=
    h₃.trans (congrArg (fun k => k * z 3 / r) hs)
  have hsum : dψ 2 ^ 2 + dψ 3 ^ 2 = s ^ 2 :=
    hnorm.trans (congrArg (fun k => k ^ 2) hs)
  have hvanish : dψ 2 = 0 ∧ dψ 3 = 0 ↔ s = 0 := by
    calc
      dψ 2 = 0 ∧ dψ 3 = 0 ↔ deriv χ r = 0 := hzero
      _ ↔ -deriv χ r = 0 := neg_eq_zero.symm
      _ ↔ s = 0 := by rw [hslope]
  refine ⟨hr, hv, h₀, h₁, ht₂, ht₃, hsum, hvanish, ?_⟩
  intro p v hp hvw M V J j c hdet
  let N : Matrix (Fin 4) (Fin 4) ℝ := fun i k =>
    (ASDGeometry.tangentCoordinates S.completion q (w k)).ofLp i
  let V₀ := ASDGeometry.volumeCoefficient S.completion S.metricData.metric q
  let j₀ := nativeRelativeDerivativeDensity S S.reference B ψ q
  obtain ⟨hM, hV, hj, hwed⟩ := identifyReadings S B ψ p q v w hp hvw
  have hdetEq : M.det = N.det := congrArg Matrix.det hM
  have hdet₀ : N.det ≠ 0 := by
    intro h
    exact hdet (hdetEq.trans h)
  have hx : dψ 2 = s * x / r :=
    he₂.trans (congrArg (fun k => k * x / r) hs)
  have hy : dψ 3 = s * y / r :=
    he₃.trans (congrArg (fun k => k * y / r) hs)
  obtain ⟨hvol, hwedge, hprod, hdiv⟩ :=
    the_radial_test_density_retains_its_signed_frame_determinant
      S S.reference B ψ q w a₀ f₀ x y r s F hr hrad h01 hvertical ha₂ ha₃
      he₀ he₁ hx hy H htrace hP hA hB hdet₀
  have hVne : V ≠ 0 := fun h => hvol (hV.symm.trans h)
  have hJ : J ≠ 0 := mul_ne_zero hVne hdet
  have hJac : J = V₀ * N.det := congrArg₂ (· * ·) hV hdetEq
  have hvalue : j * J = c := by
    calc
      j * J = j₀ * (V₀ * N.det) := congrArg₂ (· * ·) hj hJac
      _ = c := hprod
  have hquot : j = c / J := by
    calc
      j = j₀ := hj
      _ = c / (V₀ * N.det) := hdiv
      _ = c / J := congrArg (fun t => c / t) hJac.symm
  obtain ⟨habs, hsign, hzero', hplus, hminus⟩ :=
    orientationCases omega r s F j J hr hJ hvalue
  have hangle := integrateCircleFactor omega r s F j J hr hvalue habs hsign
  have hprofiles := profileSpecializations omega r s F j J hvalue hsign
  exact ⟨hVne, hJ, hwed.trans hwedge, hvalue, hquot, habs, hsign, hzero',
    hangle, hprofiles, hplus, hminus⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA : ASDClosedGraph.TwoForm S.bundle),
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val FA →
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    ∀ (C : AdaptedNormalChart S.completion) (z : Model 4)
      (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
      (b' : Model 2 → Model 2 →L[ℝ] ℝ),
    let q := normalChartPoint S.completion C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
    let F := normalCurvatureRead b' (baseCoordinates z)
    let r := normalRadius z
    ∀ H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q,
    H₀ ^ 2 = -1 →
    (∀ i j : Fin 4, i < j →
      ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (FA q ![w i,w j]) =
        (F * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)) • H₀) →
    (∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection S.bundle),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model S.bundle.Fiber)) q →
      S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
        ((b' (baseCoordinates z) (baseCoordinates (E i)) -
          omega * angularCoefficient z (E i)) • H₀) (σ q)) →
    ∀ (ψ R : ASDGeometry.Complement S.completion → ℝ) (s : ℝ),
    R q = r →
    (∀ v : Model 4,
      mvfderiv (𝓡 4) R q (normalChartVector S.completion C z hz hn v) =
        fderiv ℝ normalRadius z v ∧
      fderiv ℝ normalRadius z v = radialCoefficient z v) →
    mvfderiv (𝓡 4) ψ q = s • mvfderiv (𝓡 4) R q →
    let dψ := fun i : Fin 4 => mvfderiv (𝓡 4) ψ q (w i)
    0 < r ∧
    (∀ v : Model 4,
      mvfderiv (𝓡 4) ψ q (normalChartVector S.completion C z hz hn v) =
        s * radialCoefficient z v) ∧
    dψ 0 = 0 ∧ dψ 1 = 0 ∧
    dψ 2 = s * z 2 / r ∧ dψ 3 = s * z 3 / r ∧
    dψ 2 ^ 2 + dψ 3 ^ 2 = s ^ 2 ∧
    (dψ 2 = 0 ∧ dψ 3 = 0 ↔ s = 0) ∧
    ∀ (p : ASDGeometry.Complement S.completion)
      (v : Fin 4 → TangentSpace (𝓡 4) p),
    p = q → (∀ i, HEq (v i) (w i)) →
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion p (v j)).ofLp i
    let V := ASDGeometry.volumeCoefficient S.completion S.metricData.metric p
    let J := V * M.det
    let j := nativeRelativeDerivativeDensity S S.reference B ψ p
    let c := omega / (4 * Real.pi ^ 2) * (s / r) * F
    M.det ≠ 0 →
    V ≠ 0 ∧ J ≠ 0 ∧
    nativeDifferentialWedgedWithRelative S S.reference B ψ p v = c ∧
    j * J = c ∧ j = c / J ∧
    |j| * |J| = |c| ∧
    j * |J| = c * Real.sign J ∧
    (j = 0 ↔ omega = 0 ∨ s = 0 ∨ F = 0) ∧
    (j * J * r = omega / (4 * Real.pi ^ 2) * s * F ∧
      j * |J| * r = omega / (4 * Real.pi ^ 2) * s * F * Real.sign J ∧
      |j| * |J| * r = |omega / (4 * Real.pi ^ 2) * s * F| ∧
      2 * Real.pi * (j * J * r) = omega / (2 * Real.pi) * s * F ∧
      2 * Real.pi * (j * |J| * r) = omega / (2 * Real.pi) * s * F * Real.sign J ∧
      2 * Real.pi * (|j| * |J| * r) = |omega / (2 * Real.pi) * s * F|) ∧
    (∀ η : ℝ → ℝ,
      let k := omega / (4 * Real.pi ^ 2) * (deriv η r / r) * F
      (s = deriv η r → j * J = k ∧ j * |J| = k * Real.sign J) ∧
      (s = -deriv η r → j * J = -k ∧ j * |J| = -k * Real.sign J)) ∧
    (0 < J → j * |J| = c ∧ (0 < j ↔ 0 < c) ∧ (j < 0 ↔ c < 0)) ∧
    (J < 0 → j * |J| = -c ∧ (0 < j ↔ c < 0) ∧ (j < 0 ↔ 0 < c)) := theReferenceRadialSlopeReadsTheSignedFrameDensity.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheReferenceRadialSlopeReadsTheSignedFrameDensity
