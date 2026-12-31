import KnotHolonomy.ProofExecution20261113.OriginalTheReferenceRadialSlopeReadsTheSignedFrameDensity
import KnotHolonomy.ProofExecution20261113.OriginalNormalFibresKeepTheActualSurfaceChartSign
import KnotHolonomy.ProofExecution20261113.OriginalThePuncturedNormalJacobianHasTheActualAmbientOrientationOnBothSigns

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

open scoped Classical
open CompletionOrientedNormalFrame ASDNormalConventions
open OriginalTheAdaptedNormalChartIdentifiesThePuncturedSourceAndItsInverseDifferential
open OriginalTheReferenceRadialSlopeReadsTheSignedFrameDensity
open OriginalNormalFibresKeepTheActualSurfaceChartSign
open OriginalThePuncturedNormalJacobianHasTheActualAmbientOrientationOnBothSigns

namespace KnotHolonomy.ProofExecution20261113.OriginalThePuncturedDensityReadsTheOrientedSurfaceCoefficient

universe u

/-- The only identification of completion data is the equality to
the geometry of this disk. The chart hypotheses are the ones on the
axis and the source. No sign of the surface chart is supplied. -/
private theorem chartSign
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (he : G = CompletionGeometryAssembly.geometryData d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (C : AdaptedNormalChart G) (t : Completion.Surface d)
      (U : Set (Model 2)) (a : ℝ),
    let χ := surfaceChart d t
    PositiveNormalChartCondition G C →
    IsOpen U → U ⊆ χ.source → 0 < a →
    C.chart.source = {w | baseCoordinates w ∈ U ∧ normalRadius w < a} →
    (∀ x ∈ U, C.chart (axisCoordinates x) = Completion.surfaceMap d (χ x)) →
    let A := fun w => G.ambientOrientation.topForm (C.chart w)
      (fun i => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart w
        (EuclideanSpace.basisFun (Fin 4) ℝ i))
    let T := fun x => G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
    ContDiffOn ℝ ∞ T U ∧
    (∀ x ∈ U, T x ≠ 0) ∧
    ∀ z ∈ C.chart.source,
      let x := baseCoordinates z
      x ∈ U ∧ A z ≠ 0 ∧ T x ≠ 0 ∧
      Real.sign (A z) = Real.sign (T x) ∧
      (0 < A z ↔ 0 < T x) ∧ (A z < 0 ↔ T x < 0) := by
  subst G
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  dsimp only
  intro C t U a hpos ho hU ha hsrc haxis
  obtain ⟨_, hT, hn, _, hpoint⟩ :=
    normal_fibres_keep_the_actual_surface_chart_sign d C t U a hpos ho hU ha hsrc haxis
  refine ⟨hT, hn, ?_⟩
  intro z hz
  obtain ⟨hx, hA, _, _, hp, hm, _⟩ := hpoint z hz
  refine ⟨hx, hA, hn _ hx, ?_, hp, hm⟩
  rcases lt_or_gt_of_ne hA with h | h
  · exact (Real.sign_of_neg h).trans (Real.sign_of_neg (hm.mp h)).symm
  · exact (Real.sign_of_pos h).trans (Real.sign_of_pos (hp.mp h)).symm

/-- Interpret the signed expression as a density against the positive
chart measure. The two strict alternatives retain their zero cases
in the sense that neither requires nonvanishing of the curvature. -/
private theorem convertSigns (j J T c : ℝ)
    (hn : J ≠ 0) (ht : T ≠ 0)
    (hp : 0 < J ↔ 0 < T) (hm : J < 0 ↔ T < 0)
    (hs : j * |J| = c * Real.sign T)
    (hplus : 0 < J → j * |J| = c ∧ (0 < j ↔ 0 < c) ∧ (j < 0 ↔ c < 0))
    (hminus : J < 0 → j * |J| = -c ∧ (0 < j ↔ c < 0) ∧ (j < 0 ↔ 0 < c)) :
    j = (c * Real.sign T) / |J| ∧
    j * |J| * Real.sign T = c ∧
    (0 < j ↔ 0 < c * Real.sign T) ∧
    (j < 0 ↔ c * Real.sign T < 0) ∧
    (0 < T → j * |J| = c ∧ (0 < j ↔ 0 < c) ∧ (j < 0 ↔ c < 0)) ∧
    (T < 0 → j * |J| = -c ∧ (0 < j ↔ c < 0) ∧ (j < 0 ↔ 0 < c)) := by
  have hpos := abs_pos.mpr hn
  have hcancel : j * |J| * Real.sign T = c := by
    rcases lt_or_gt_of_ne ht with h | h
    · rw [(hminus (hm.mpr h)).1, Real.sign_of_neg h, mul_neg_one, neg_neg]
    · rw [(hplus (hp.mpr h)).1, Real.sign_of_pos h, mul_one]
  have hjp : 0 < j ↔ 0 < c * Real.sign T := by
    rw [← hs]
    exact (mul_pos_iff_of_pos_right hpos).symm
  have hjn : j < 0 ↔ c * Real.sign T < 0 := by
    calc
      j < 0 ↔ 0 < -j := neg_pos.symm
      _ ↔ 0 < (-j) * |J| := (mul_pos_iff_of_pos_right hpos).symm
      _ ↔ c * Real.sign T < 0 := by rw [neg_mul, hs, neg_pos]
  exact ⟨(eq_div_iff hpos.ne').mpr hs, hcancel, hjp, hjn,
    fun h => hplus (hp.mpr h), fun h => hminus (hm.mpr h)⟩

/-- For ordinary coordinates the absolute derivative determinant
and the positive metric density appear separately in the measure. -/
private theorem coordinateReading (j J T c D ρ : ℝ)
    (hD : D ≠ 0) (hρ : 0 < ρ)
    (hvol : |D| * ρ = |J|)
    (hor : Real.sign T * (|D| * ρ) = J)
    (hread : j * |J| = c * Real.sign T)
    (hsize : |j| * |J| = |c|) :
    0 < |D| * ρ ∧
    j * (|D| * ρ) = c * Real.sign T ∧
    |j| * (|D| * ρ) = |c| ∧
    j = (c * Real.sign T) / (|D| * ρ) ∧
    j * ρ = (c * Real.sign T) / |D| ∧
    j * (Real.sign T * (|D| * ρ)) = j * J := by
  have hd := abs_pos.mpr hD
  have hp := mul_pos hd hρ
  have hh : j * (|D| * ρ) = c * Real.sign T := by rw [hvol, hread]
  have ha : |j| * (|D| * ρ) = |c| := by rw [hvol, hsize]
  have hfactor : j * ρ = (c * Real.sign T) / |D| := by
    apply (eq_div_iff hd.ne').mpr
    calc
      j * ρ * |D| = j * (|D| * ρ) := by rw [mul_assoc, mul_comm ρ]
      _ = c * Real.sign T := hh
  exact ⟨hp, hh, ha, (eq_div_iff hp.ne').mpr hh, hfactor,
    congrArg (fun x => j * x) hor⟩

theorem thePuncturedDensityReadsTheOrientedSurfaceCoefficient :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA : ASDClosedGraph.TwoForm S.bundle),
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val FA →
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    S.GeometryConditions →
    S.completion = CompletionGeometryAssembly.geometryData d →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (C : AdaptedNormalChart G) (t : Completion.Surface d)
      (U : Set (Model 2)) (a : ℝ),
    let χ := surfaceChart d t
    PositiveNormalChartCondition G C →
    IsOpen U → U ⊆ χ.source → 0 < a →
    C.chart.source = {w | baseCoordinates w ∈ U ∧ normalRadius w < a} →
    (∀ x ∈ U, C.chart (axisCoordinates x) = Completion.surfaceMap d (χ x)) →
    let A := fun w => G.ambientOrientation.topForm (C.chart w)
      (fun i => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart w
        (EuclideanSpace.basisFun (Fin 4) ℝ i))
    let T := fun x => G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
    ∀ q₀ : ASDGeometry.Complement G,
    let W := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
    let τ : Model 4 → ASDGeometry.Complement G := fun z =>
      if h : z ∈ W then normalChartPoint G C z h.1 h.2 else q₀
    ContDiffOn ℝ ∞ T U ∧
    (∀ x ∈ U, T x ≠ 0) ∧
    ∀ (z : Model 4) (hw : z ∈ W),
    let hz := hw.1
    let hn := hw.2
    ∀ (b' : Model 2 → Model 2 →L[ℝ] ℝ),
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
    let p := τ z
    let v := fun i : Fin 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i k =>
      (ASDGeometry.tangentCoordinates G p (v k)).ofLp i
    let V := ASDGeometry.volumeCoefficient G S.metricData.metric p
    let J := V * M.det
    let j := nativeRelativeDerivativeDensity S S.reference B ψ p
    let c := omega / (4 * Real.pi ^ 2) * (s / r) * F
    let x := baseCoordinates z
    let ε := Real.sign (T x)
    x ∈ U ∧ 0 < r ∧ p = q ∧
    V ≠ 0 ∧ M.det ≠ 0 ∧ J ≠ 0 ∧ T x ≠ 0 ∧
    Real.sign (A z) = ε ∧ Real.sign J = ε ∧
    (0 < J ↔ 0 < T x) ∧ (J < 0 ↔ T x < 0) ∧
    nativeDifferentialWedgedWithRelative S S.reference B ψ p v = c ∧
    j * J = c ∧ j = c / J ∧
    j * |J| = c * ε ∧ |j| * |J| = |c| ∧
    (j = 0 ↔ omega = 0 ∨ s = 0 ∨ F = 0) ∧
    j = (c * ε) / |J| ∧
    j * |J| * ε = c ∧
    (0 < j ↔ 0 < c * ε) ∧ (j < 0 ↔ c * ε < 0) ∧
    (0 < T x → j * |J| = c ∧ (0 < j ↔ 0 < c) ∧ (j < 0 ↔ c < 0)) ∧
    (T x < 0 → j * |J| = -c ∧ (0 < j ↔ c < 0) ∧ (j < 0 ↔ 0 < c)) ∧
    j * |J| * r = omega / (4 * Real.pi ^ 2) * s * F * ε ∧
    |j| * |J| * r = |omega / (4 * Real.pi ^ 2) * s * F| ∧
    2 * Real.pi * (j * |J| * r) = omega / (2 * Real.pi) * s * F * ε ∧
    2 * Real.pi * (|j| * |J| * r) = |omega / (2 * Real.pi) * s * F| ∧
    (∀ η : ℝ → ℝ,
      let k := omega / (4 * Real.pi ^ 2) * (deriv η r / r) * F
      (s = deriv η r → j * J = k ∧ j * |J| = k * ε) ∧
      (s = -deriv η r → j * J = -k ∧ j * |J| = -k * ε)) ∧
    ∀ b : ASDGeometry.Complement G,
      let e := extChartAt (𝓡 4) b
      let D := fderiv ℝ (e ∘ τ) z
      let ρ := AdjointCoordinateDensity.density G S.metricData.metric b (e p)
      p ∈ e.source →
      D.det ≠ 0 ∧ 0 < ρ ∧
      |D.det| * ρ = |J| ∧ ε * (|D.det| * ρ) = J ∧
      0 < |D.det| * ρ ∧
      j * (|D.det| * ρ) = c * ε ∧
      |j| * (|D.det| * ρ) = |c| ∧
      j = (c * ε) / (|D.det| * ρ) ∧
      j * ρ = (c * ε) / |D.det| ∧
      j * (ε * (|D.det| * ρ)) = c := by
  intro K d ν omega S B FA hFA hFB hg he G C t U a χ hpos ho hU ha hsrc haxis
    A T q₀ W τ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  obtain ⟨hsmooth, hnz, hsign⟩ := chartSign G he C t U a hpos ho hU ha hsrc haxis
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hpoint, _, hvec, _, _, _⟩ :=
    the_adapted_normal_chart_identifies_the_punctured_source_and_its_inverse_differential
      G C q₀
  obtain ⟨hjac, _⟩ :=
    the_punctured_normal_jacobian_has_the_actual_ambient_orientation_on_both_signs
      S C q₀ hg
  refine ⟨hsmooth, hnz, ?_⟩
  intro z hw hz hn b' q E w F r H₀ hsq hcurv hdiff ψ R s hR hread hd
    p v M V J j c x ε
  obtain ⟨hx, _, ht, hAT, haPos, haNeg⟩ := hsign z hz
  obtain ⟨_, _, hdet, _, _, _, _, hJA, hjPos, hjNeg,
    _, _, _, _, _, _, _, _, _, hcoord⟩ := hjac z hw
  have hsignJ : Real.sign J = ε := hJA.trans hAT
  have hp : 0 < J ↔ 0 < T x := hjPos.trans haPos
  have hm : J < 0 ↔ T x < 0 := hjNeg.trans haNeg
  have hpq : p = q := hpoint z hw
  obtain ⟨_, _, _, _, hcolumns⟩ := hvec z hw
  have hv : ∀ i : Fin 4, HEq (v i) (w i) := fun i => hcolumns (E i)
  obtain ⟨hr, _, _, _, _, _, _, _, hframe⟩ :=
    theReferenceRadialSlopeReadsTheSignedFrameDensity
      S B FA hFA hFB C z hz hn b' H₀ hsq hcurv hdiff ψ R s hR hread hd
  obtain ⟨hV, hJ, hwedge, hprod, hquot, habs, hreadJ, hzero, hpolar, hprofiles, hplus, hminus⟩ :=
    hframe p v hpq hv hdet
  have hreadT : j * |J| = c * ε :=
    hreadJ.trans (congrArg (fun y => c * y) hsignJ)
  obtain ⟨hdiv, hcancel, hpositive, hnegative, hforward, hreverse⟩ :=
    convertSigns j J (T x) c hJ ht hp hm hreadT hplus hminus
  obtain ⟨_, hrad, hsize, _, hangle, hangleSize⟩ := hpolar
  have hradial : j * |J| * r = omega / (4 * Real.pi ^ 2) * s * F * ε := by
    rw [← hsignJ]
    exact hrad
  have hcircle : 2 * Real.pi * (j * |J| * r) =
      omega / (2 * Real.pi) * s * F * ε := by
    rw [← hsignJ]
    exact hangle
  refine ⟨hx, hr, hpq, hV, hdet, hJ, ht, hAT, hsignJ, hp, hm, hwedge,
    hprod, hquot, hreadT, habs, hzero, hdiv, hcancel, hpositive, hnegative,
    hforward, hreverse, hradial, hsize, hcircle, hangleSize, ?_, ?_⟩
  · intro η k
    obtain ⟨hdirect, hcomplement⟩ := hprofiles η
    constructor
    · intro heq
      obtain ⟨h₁, h₂⟩ := hdirect heq
      exact ⟨h₁, h₂.trans (congrArg (fun y => k * y) hsignJ)⟩
    · intro heq
      obtain ⟨h₁, h₂⟩ := hcomplement heq
      exact ⟨h₁, h₂.trans (congrArg (fun y => -k * y) hsignJ)⟩
  intro b e D ρ hb
  obtain ⟨hD, hρ, hmeasure, _, horient, _⟩ := hcoord b hb
  have hs : ε * (|D.det| * ρ) = J := by
    calc
      ε * (|D.det| * ρ) = Real.sign (A z) * (|D.det| * ρ) :=
        congrArg (fun y => y * (|D.det| * ρ)) hAT.symm
      _ = J := horient
  obtain ⟨hposρ, hchart, hchartAbs, hchartDiv, hmetric, hcorrect⟩ :=
    coordinateReading j J (T x) c D.det ρ hD hρ hmeasure hs hreadT habs
  exact ⟨hD, hρ, hmeasure, hs, hposρ, hchart, hchartAbs, hchartDiv,
    hmetric, hcorrect.trans hprod⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA : ASDClosedGraph.TwoForm S.bundle),
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val FA →
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    S.GeometryConditions →
    S.completion = CompletionGeometryAssembly.geometryData d →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (C : AdaptedNormalChart G) (t : Completion.Surface d)
      (U : Set (Model 2)) (a : ℝ),
    let χ := surfaceChart d t
    PositiveNormalChartCondition G C →
    IsOpen U → U ⊆ χ.source → 0 < a →
    C.chart.source = {w | baseCoordinates w ∈ U ∧ normalRadius w < a} →
    (∀ x ∈ U, C.chart (axisCoordinates x) = Completion.surfaceMap d (χ x)) →
    let A := fun w => G.ambientOrientation.topForm (C.chart w)
      (fun i => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart w
        (EuclideanSpace.basisFun (Fin 4) ℝ i))
    let T := fun x => G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
    ∀ q₀ : ASDGeometry.Complement G,
    let W := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
    let τ : Model 4 → ASDGeometry.Complement G := fun z =>
      if h : z ∈ W then normalChartPoint G C z h.1 h.2 else q₀
    ContDiffOn ℝ ∞ T U ∧
    (∀ x ∈ U, T x ≠ 0) ∧
    ∀ (z : Model 4) (hw : z ∈ W),
    let hz := hw.1
    let hn := hw.2
    ∀ (b' : Model 2 → Model 2 →L[ℝ] ℝ),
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
    let p := τ z
    let v := fun i : Fin 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i k =>
      (ASDGeometry.tangentCoordinates G p (v k)).ofLp i
    let V := ASDGeometry.volumeCoefficient G S.metricData.metric p
    let J := V * M.det
    let j := nativeRelativeDerivativeDensity S S.reference B ψ p
    let c := omega / (4 * Real.pi ^ 2) * (s / r) * F
    let x := baseCoordinates z
    let ε := Real.sign (T x)
    x ∈ U ∧ 0 < r ∧ p = q ∧
    V ≠ 0 ∧ M.det ≠ 0 ∧ J ≠ 0 ∧ T x ≠ 0 ∧
    Real.sign (A z) = ε ∧ Real.sign J = ε ∧
    (0 < J ↔ 0 < T x) ∧ (J < 0 ↔ T x < 0) ∧
    nativeDifferentialWedgedWithRelative S S.reference B ψ p v = c ∧
    j * J = c ∧ j = c / J ∧
    j * |J| = c * ε ∧ |j| * |J| = |c| ∧
    (j = 0 ↔ omega = 0 ∨ s = 0 ∨ F = 0) ∧
    j = (c * ε) / |J| ∧
    j * |J| * ε = c ∧
    (0 < j ↔ 0 < c * ε) ∧ (j < 0 ↔ c * ε < 0) ∧
    (0 < T x → j * |J| = c ∧ (0 < j ↔ 0 < c) ∧ (j < 0 ↔ c < 0)) ∧
    (T x < 0 → j * |J| = -c ∧ (0 < j ↔ c < 0) ∧ (j < 0 ↔ 0 < c)) ∧
    j * |J| * r = omega / (4 * Real.pi ^ 2) * s * F * ε ∧
    |j| * |J| * r = |omega / (4 * Real.pi ^ 2) * s * F| ∧
    2 * Real.pi * (j * |J| * r) = omega / (2 * Real.pi) * s * F * ε ∧
    2 * Real.pi * (|j| * |J| * r) = |omega / (2 * Real.pi) * s * F| ∧
    (∀ η : ℝ → ℝ,
      let k := omega / (4 * Real.pi ^ 2) * (deriv η r / r) * F
      (s = deriv η r → j * J = k ∧ j * |J| = k * ε) ∧
      (s = -deriv η r → j * J = -k ∧ j * |J| = -k * ε)) ∧
    ∀ b : ASDGeometry.Complement G,
      let e := extChartAt (𝓡 4) b
      let D := fderiv ℝ (e ∘ τ) z
      let ρ := AdjointCoordinateDensity.density G S.metricData.metric b (e p)
      p ∈ e.source →
      D.det ≠ 0 ∧ 0 < ρ ∧
      |D.det| * ρ = |J| ∧ ε * (|D.det| * ρ) = J ∧
      0 < |D.det| * ρ ∧
      j * (|D.det| * ρ) = c * ε ∧
      |j| * (|D.det| * ρ) = |c| ∧
      j = (c * ε) / (|D.det| * ρ) ∧
      j * ρ = (c * ε) / |D.det| ∧
      j * (ε * (|D.det| * ρ)) = c := thePuncturedDensityReadsTheOrientedSurfaceCoefficient.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePuncturedDensityReadsTheOrientedSurfaceCoefficient
