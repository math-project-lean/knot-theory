import KnotHolonomy.ProofExecution20261113.OriginalTheReferenceNormalFrameSuppliesTheActualAbelianRows
import KnotHolonomy.ProofExecution20261113.OriginalPositiveRadialChartReadsTheActualRelativeDensity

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheReferenceRadialCutoffReadsThePositiveChartDensity

universe u

/-- The derivative is read at the same point and in the same normal
chart as the connection. The intermediate Fréchet derivative here is
the one obtained by differentiating the physical radius. -/
private theorem cutoffOnFrame
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (z : Model 4)
    (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    let q := normalChartPoint G C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector G C z hz hn (E i)
    let r := normalRadius z
    ∀ (ψ R : ASDGeometry.Complement G → ℝ) (χ : ℝ → ℝ),
    R q = r →
    (∀ v : Model 4,
      mvfderiv (𝓡 4) R q (normalChartVector G C z hz hn v) =
        fderiv ℝ normalRadius z v ∧
      fderiv ℝ normalRadius z v = radialCoefficient z v) →
    mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q →
    let s := -deriv χ r
    let dψ := fun i : Fin 4 => mvfderiv (𝓡 4) ψ q (w i)
    (∀ v : Model 4, mvfderiv (𝓡 4) ψ q (normalChartVector G C z hz hn v) =
      s * radialCoefficient z v) ∧
    dψ 0 = 0 ∧ dψ 1 = 0 ∧
    dψ 2 = s * z 2 / r ∧ dψ 3 = s * z 3 / r := by
  intro q E w r ψ R χ hR hread hd s dψ
  have hfull (v : Model 4) :
      mvfderiv (𝓡 4) ψ q (normalChartVector G C z hz hn v) =
        s * radialCoefficient z v := by
    obtain ⟨hdR, hrad⟩ := hread v
    rw [hd, smul_apply, smul_eq_mul, hR, hdR, hrad]
  have hrow (i : Fin 4) :
      dψ i = s * ((z 2 * (E i) 2 + z 3 * (E i) 3) / r) :=
    hfull (E i)
  have he (i k : Fin 4) : (E i) k = if k = i then 1 else 0 := by
    change (EuclideanSpace.basisFun (Fin 4) ℝ i) k = _
    rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  refine ⟨hfull, ?_, ?_, ?_, ?_⟩
  · rw [hrow]
    simp [he]
  · rw [hrow]
    simp [he]
  · rw [hrow]
    simp [he, mul_div_assoc]
  · rw [hrow]
    simp [he, mul_div_assoc]

/-- Vanishing in the two normal directions detects the cutoff derivative,
including points on either of the two coordinate axes. -/
private theorem detectDerivative (u v t : ℝ)
    (hn : u ^ 2 + v ^ 2 = (-t) ^ 2) :
    (u = 0 ∧ v = 0 ↔ t = 0) := by
  constructor
  · rintro ⟨hu, hv⟩
    rw [hu, hv] at hn
    exact neg_eq_zero.mp (eq_zero_of_pow_eq_zero (show (-t) ^ 2 = 0 by linarith))
  · intro ht
    rw [ht] at hn
    constructor
    · exact eq_zero_of_pow_eq_zero (show u ^ 2 = 0 by nlinarith [sq_nonneg v])
    · exact eq_zero_of_pow_eq_zero (show v ^ 2 = 0 by nlinarith [sq_nonneg u])

/-- Transport the point and its tangent vectors together. Equality in
the base is eliminated before any of the native matrix columns are read.
This avoids a choice of identification of different tangent spaces. -/
private theorem sameFrameDensity
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (ψ : ASDGeometry.Complement S.completion → ℝ)
    (q : ASDGeometry.Complement S.completion)
    (w : Fin 4 → TangentSpace (𝓡 4) q)
    (a : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ)
    (x y r s F : ℝ) (H : RankMatrix) :
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let x₀ := originalRelativeNativeChartCenter q
    let J := originalRelativeActualCenterTangentEquiv S.bundle q
    let A₀ := originalNativeMatrixColumn S.bundle S.reference q
    let B₀ := originalNativeMatrixColumn S.bundle B q
    let P := fun u : TangentSpace (𝓡 4) q =>
      ∑ l : Fin 4, (J.symm u) l • (A₀ l x₀ - B₀ l x₀)
    let L := fun (D : RankForm) (u v : TangentSpace (𝓡 4) q) =>
      ∑ l : Fin 4, ∑ m : Fin 4, ((J.symm u) l * (J.symm v) m) • rank_curv D l m x₀
    0 < r → x ^ 2 + y ^ 2 = r ^ 2 →
    f 0 1 = F → (∀ i j, i < j → 2 ≤ j → f i j = 0) →
    a 2 = omega * y / r ^ 2 → a 3 = -(omega * x / r ^ 2) →
    mvfderiv (𝓡 4) ψ q (w 0) = 0 → mvfderiv (𝓡 4) ψ q (w 1) = 0 →
    mvfderiv (𝓡 4) ψ q (w 2) = s * x / r →
    mvfderiv (𝓡 4) ψ q (w 3) = s * y / r →
    (Matrix.trace (H * H)).re = -2 →
    (∀ i, P (w i) = a i • H) →
    (∀ i j, i < j → L A₀ (w i) (w j) = f i j • H) →
    (∀ i j, i < j → L B₀ (w i) (w j) = 0) →
    ∀ (τ : Model 4 → ASDGeometry.Complement S.completion)
      (y₀ : Model 4) (b : ASDGeometry.Complement S.completion),
    let e := extChartAt (𝓡 4) b
    let D := fderiv ℝ (e ∘ τ) y₀
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion q (w j)).ofLp i
    let V := ASDGeometry.volumeCoefficient S.completion S.metricData.metric q
    τ y₀ = q →
    (∀ i : Fin 4, HEq
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ y₀
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm (E i))) (w i)) →
    MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) τ y₀ →
    q ∈ e.source → 0 < V * M.det →
    let j := nativeRelativeDerivativeDensity S S.reference B ψ q
    let c := omega / (4 * Real.pi ^ 2) * (s / r) * F
    let ρ := AdjointCoordinateDensity.density S.completion S.metricData.metric b (e q)
    V ≠ 0 ∧
    nativeDifferentialWedgedWithRelative S S.reference B ψ q w = c ∧
    j * (V * M.det) = c ∧
    j = c / (V * M.det) ∧
    D.det ≠ 0 ∧ |D.det| * ρ = V * M.det ∧
    j * (|D.det| * ρ) = c := by
  intro E x₀ J A₀ B₀ P L hr hs hf hv ha₂ ha₃ h₀ h₁ h₂ h₃ htrace hP hA hB
    τ y₀ b e D M V hq hw ht he hpos
  subst q
  have hframe : w = fun i : Fin 4 =>
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ y₀
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm (E i)) := by
    funext i
    exact (eq_of_heq (hw i)).symm
  subst w
  exact the_positive_radial_chart_reads_the_actual_relative_density
    S S.reference B ψ τ y₀ b a f x y r s F
    hr hs hf hv ha₂ ha₃ h₀ h₁ h₂ h₃ H htrace hP hA hB ht he hpos

/-- The physical density and the model integrand have the same sign.
In particular their zero sets match even when the curvature coefficient
vanishes identically or the holonomy parameter is zero. -/
private theorem densityConsequences (omega r t F j J d ρ : ℝ)
    (hr : 0 < r) (hJ : 0 < J) (hd : d ≠ 0)
    (he : |d| * ρ = J)
    (hj : j * J = omega / (4 * Real.pi ^ 2) * (-t / r) * F) :
    let c := omega / (4 * Real.pi ^ 2) * (-t / r) * F
    0 < ρ ∧
    |j| * (|d| * ρ) = |c| ∧
    (j = 0 ↔ omega = 0 ∨ t = 0 ∨ F = 0) ∧
    (0 < j ↔ 0 < c) ∧ (j < 0 ↔ c < 0) := by
  intro c
  have hρ : 0 < ρ := by
    have hp : 0 < |d| * ρ := he.symm ▸ hJ
    exact pos_of_mul_pos_right hp (abs_pos.mpr hd).le
  have hc : j * J = c := hj
  have habs : |j| * (|d| * ρ) = |c| := by
    rw [he, ← hc, abs_mul, abs_of_pos hJ]
  have hden : (4 : ℝ) * Real.pi ^ 2 ≠ 0 := by positivity
  have hz : j = 0 ↔ omega = 0 ∨ t = 0 ∨ F = 0 := by
    calc
      j = 0 ↔ j * J = 0 := by simp [hJ.ne']
      _ ↔ omega = 0 ∨ t = 0 ∨ F = 0 := by
        rw [hj]
        rw [mul_eq_zero, mul_eq_zero, div_eq_zero_iff, div_eq_zero_iff]
        simp only [hden, hr.ne', neg_eq_zero, or_false, or_assoc]
  have hp : 0 < j ↔ 0 < c := by
    rw [← hc]
    exact (mul_pos_iff_of_pos_right hJ).symm
  have hn : j < 0 ↔ c < 0 := by
    calc
      j < 0 ↔ 0 < -j := neg_pos.symm
      _ ↔ 0 < (-j) * J := (mul_pos_iff_of_pos_right hJ).symm
      _ ↔ c < 0 := by rw [neg_mul, hc, neg_pos]
  exact ⟨hρ, habs, hz, hp, hn⟩

theorem theReferenceRadialCutoffReadsThePositiveChartDensity :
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
    let x₀ := originalRelativeNativeChartCenter q
    let J := originalRelativeActualCenterTangentEquiv S.bundle q
    let A₀ := originalNativeMatrixColumn S.bundle S.reference q
    let B₀ := originalNativeMatrixColumn S.bundle B q
    let P := fun u : TangentSpace (𝓡 4) q =>
      ∑ l : Fin 4, (J.symm u) l • (A₀ l x₀ - B₀ l x₀)
    let L := fun (D : RankForm) (u v : TangentSpace (𝓡 4) q) =>
      ∑ l : Fin 4, ∑ m : Fin 4, ((J.symm u) l * (J.symm v) m) • rank_curv D l m x₀
    let a := fun i : Fin 4 =>
      b' (baseCoordinates z) (baseCoordinates (E i)) - omega * angularCoefficient z (E i)
    ∀ (ψ R : ASDGeometry.Complement S.completion → ℝ) (χ : ℝ → ℝ),
    R q = r →
    (∀ v : Model 4,
      mvfderiv (𝓡 4) R q (normalChartVector S.completion C z hz hn v) =
        fderiv ℝ normalRadius z v ∧
      fderiv ℝ normalRadius z v = radialCoefficient z v) →
    mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q →
    let s := -deriv χ r
    let dψ := fun i : Fin 4 => mvfderiv (𝓡 4) ψ q (w i)
    (∀ v : Model 4,
      mvfderiv (𝓡 4) ψ q (normalChartVector S.completion C z hz hn v) =
        s * radialCoefficient z v) ∧
    dψ 0 = 0 ∧ dψ 1 = 0 ∧
    dψ 2 = s * z 2 / r ∧ dψ 3 = s * z 3 / r ∧
    dψ 2 * a 2 + dψ 3 * a 3 = 0 ∧
    dψ 2 * a 3 - dψ 3 * a 2 = -(omega * (s / r)) ∧
    dψ 2 ^ 2 + dψ 3 ^ 2 = s ^ 2 ∧
    (dψ 2 = 0 ∧ dψ 3 = 0 ↔ deriv χ r = 0) ∧
    (∃ (a₀ : Fin 4 → ℝ) (f₀ : Fin 4 → Fin 4 → ℝ) (x y : ℝ) (H : RankMatrix),
      0 < r ∧ x ^ 2 + y ^ 2 = r ^ 2 ∧
      f₀ 0 1 = F ∧ (∀ i j, i < j → 2 ≤ j → f₀ i j = 0) ∧
      a₀ 2 = omega * y / r ^ 2 ∧ a₀ 3 = -(omega * x / r ^ 2) ∧
      dψ 0 = 0 ∧ dψ 1 = 0 ∧ dψ 2 = s * x / r ∧ dψ 3 = s * y / r ∧
      (Matrix.trace (H * H)).re = -2 ∧
      (∀ i, P (w i) = a₀ i • H) ∧
      (∀ i j, i < j → L A₀ (w i) (w j) = f₀ i j • H) ∧
      (∀ i j, i < j → L B₀ (w i) (w j) = 0)) ∧
    ∀ (τ : Model 4 → ASDGeometry.Complement S.completion)
      (y₀ : Model 4) (b : ASDGeometry.Complement S.completion),
    let e := extChartAt (𝓡 4) b
    let D := fderiv ℝ (e ∘ τ) y₀
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion q (w j)).ofLp i
    let V := ASDGeometry.volumeCoefficient S.completion S.metricData.metric q
    τ y₀ = q →
    (∀ i : Fin 4, HEq
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ y₀
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm (E i))) (w i)) →
    MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) τ y₀ →
    q ∈ e.source → 0 < V * M.det →
    let j := nativeRelativeDerivativeDensity S S.reference B ψ q
    let c := omega / (4 * Real.pi ^ 2) * (s / r) * F
    let ρ := AdjointCoordinateDensity.density S.completion S.metricData.metric b (e q)
    V ≠ 0 ∧
    nativeDifferentialWedgedWithRelative S S.reference B ψ q w = c ∧
    j * (V * M.det) = c ∧
    j = c / (V * M.det) ∧
    D.det ≠ 0 ∧ |D.det| * ρ = V * M.det ∧
    j * (|D.det| * ρ) = c ∧
    0 < ρ ∧
    |j| * (|D.det| * ρ) = |c| ∧
    (j = 0 ↔ omega = 0 ∨ deriv χ r = 0 ∨ F = 0) ∧
    (0 < j ↔ 0 < c) ∧ (j < 0 ↔ c < 0) := by
  intro K d ν omega S B FA hFA hFB C z hz hn b' q E w F r H₀ hsq hcurv hdiff
    x₀ J A₀ B₀ P L a ψ R χ hR hread hd s dψ
  let f := fun i j : Fin 4 => F * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)
  obtain ⟨hr, hs, hf, hv, ha₂, ha₃, _, _, _, _, _, _, _, _, hminor,
      H, htrace, hP, hA, hB, _⟩ :=
    theReferenceNormalFrameSuppliesTheActualAbelianRows
      S B FA hFA hFB C z hz hn b' H₀ hsq hcurv hdiff
  obtain ⟨hfull, h₀, h₁, h₂, h₃⟩ :=
    cutoffOnFrame S.completion C z hz hn ψ R χ hR hread hd
  have he₂ : dψ 2 = s * z 2 / r := h₂
  have he₃ : dψ 3 = s * z 3 / r := h₃
  have hnormal :
      dψ 2 * a 2 + dψ 3 * a 3 = 0 ∧
      dψ 2 * a 3 - dψ 3 * a 2 = -(omega * (s / r)) ∧
      dψ 2 ^ 2 + dψ 3 ^ 2 = s ^ 2 := by
    rw [he₂, he₃]
    exact hminor s
  have hzero : dψ 2 = 0 ∧ dψ 3 = 0 ↔ deriv χ r = 0 :=
    detectDerivative (dψ 2) (dψ 3) (deriv χ r) hnormal.2.2
  refine ⟨hfull, h₀, h₁, h₂, h₃, hnormal.1, hnormal.2.1, hnormal.2.2,
    hzero, ?_, ?_⟩
  · exact ⟨a, f, z 2, z 3, H, hr, hs, hf, hv, ha₂, ha₃,
      h₀, h₁, h₂, h₃, htrace, hP, hA, hB⟩
  · intro τ y₀ b e D M V hq hw ht he hpos j c ρ
    obtain ⟨hV, hwedge, hprod, hquot, hdet, hvol, hdens⟩ :=
      sameFrameDensity S B ψ q w a f (z 2) (z 3) r s F H
        hr hs hf hv ha₂ ha₃ h₀ h₁ h₂ h₃ htrace hP hA hB
        τ y₀ b hq hw ht he hpos
    have hrest := densityConsequences omega r (deriv χ r) F j
      (V * M.det) D.det ρ hr hpos hdet hvol hprod
    exact ⟨hV, hwedge, hprod, hquot, hdet, hvol, hdens, hrest⟩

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
    let x₀ := originalRelativeNativeChartCenter q
    let J := originalRelativeActualCenterTangentEquiv S.bundle q
    let A₀ := originalNativeMatrixColumn S.bundle S.reference q
    let B₀ := originalNativeMatrixColumn S.bundle B q
    let P := fun u : TangentSpace (𝓡 4) q =>
      ∑ l : Fin 4, (J.symm u) l • (A₀ l x₀ - B₀ l x₀)
    let L := fun (D : RankForm) (u v : TangentSpace (𝓡 4) q) =>
      ∑ l : Fin 4, ∑ m : Fin 4, ((J.symm u) l * (J.symm v) m) • rank_curv D l m x₀
    let a := fun i : Fin 4 =>
      b' (baseCoordinates z) (baseCoordinates (E i)) - omega * angularCoefficient z (E i)
    ∀ (ψ R : ASDGeometry.Complement S.completion → ℝ) (χ : ℝ → ℝ),
    R q = r →
    (∀ v : Model 4,
      mvfderiv (𝓡 4) R q (normalChartVector S.completion C z hz hn v) =
        fderiv ℝ normalRadius z v ∧
      fderiv ℝ normalRadius z v = radialCoefficient z v) →
    mvfderiv (𝓡 4) ψ q = (-deriv χ (R q)) • mvfderiv (𝓡 4) R q →
    let s := -deriv χ r
    let dψ := fun i : Fin 4 => mvfderiv (𝓡 4) ψ q (w i)
    (∀ v : Model 4,
      mvfderiv (𝓡 4) ψ q (normalChartVector S.completion C z hz hn v) =
        s * radialCoefficient z v) ∧
    dψ 0 = 0 ∧ dψ 1 = 0 ∧
    dψ 2 = s * z 2 / r ∧ dψ 3 = s * z 3 / r ∧
    dψ 2 * a 2 + dψ 3 * a 3 = 0 ∧
    dψ 2 * a 3 - dψ 3 * a 2 = -(omega * (s / r)) ∧
    dψ 2 ^ 2 + dψ 3 ^ 2 = s ^ 2 ∧
    (dψ 2 = 0 ∧ dψ 3 = 0 ↔ deriv χ r = 0) ∧
    (∃ (a₀ : Fin 4 → ℝ) (f₀ : Fin 4 → Fin 4 → ℝ) (x y : ℝ) (H : RankMatrix),
      0 < r ∧ x ^ 2 + y ^ 2 = r ^ 2 ∧
      f₀ 0 1 = F ∧ (∀ i j, i < j → 2 ≤ j → f₀ i j = 0) ∧
      a₀ 2 = omega * y / r ^ 2 ∧ a₀ 3 = -(omega * x / r ^ 2) ∧
      dψ 0 = 0 ∧ dψ 1 = 0 ∧ dψ 2 = s * x / r ∧ dψ 3 = s * y / r ∧
      (Matrix.trace (H * H)).re = -2 ∧
      (∀ i, P (w i) = a₀ i • H) ∧
      (∀ i j, i < j → L A₀ (w i) (w j) = f₀ i j • H) ∧
      (∀ i j, i < j → L B₀ (w i) (w j) = 0)) ∧
    ∀ (τ : Model 4 → ASDGeometry.Complement S.completion)
      (y₀ : Model 4) (b : ASDGeometry.Complement S.completion),
    let e := extChartAt (𝓡 4) b
    let D := fderiv ℝ (e ∘ τ) y₀
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion q (w j)).ofLp i
    let V := ASDGeometry.volumeCoefficient S.completion S.metricData.metric q
    τ y₀ = q →
    (∀ i : Fin 4, HEq
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ y₀
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm (E i))) (w i)) →
    MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) τ y₀ →
    q ∈ e.source → 0 < V * M.det →
    let j := nativeRelativeDerivativeDensity S S.reference B ψ q
    let c := omega / (4 * Real.pi ^ 2) * (s / r) * F
    let ρ := AdjointCoordinateDensity.density S.completion S.metricData.metric b (e q)
    V ≠ 0 ∧
    nativeDifferentialWedgedWithRelative S S.reference B ψ q w = c ∧
    j * (V * M.det) = c ∧
    j = c / (V * M.det) ∧
    D.det ≠ 0 ∧ |D.det| * ρ = V * M.det ∧
    j * (|D.det| * ρ) = c ∧
    0 < ρ ∧
    |j| * (|D.det| * ρ) = |c| ∧
    (j = 0 ↔ omega = 0 ∨ deriv χ r = 0 ∨ F = 0) ∧
    (0 < j ↔ 0 < c) ∧ (j < 0 ↔ c < 0) := theReferenceRadialCutoffReadsThePositiveChartDensity.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheReferenceRadialCutoffReadsThePositiveChartDensity
