import KnotHolonomy.ProofExecution20261113.OriginalAmbientCovectorCurlHasItsSignedPhysicalChartDensity
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartsTransportEveryTwoFormAndNormalCurvature

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 9000000
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalProperSourceCurrentReferenceStokes
open OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient (normalCurvatureRead)
open OriginalAmbientCovectorPullbackHasItsIntrinsicPhysicalCoreCurl
open OriginalAmbientCovectorCurlHasItsSignedPhysicalChartDensity
open OriginalPhysicalCoreChartsHaveTheirSignedInclusionJacobian
open OriginalPhysicalCoreChartsTransportEveryTwoFormAndNormalCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalCorrectedChartCurlHasItsSignedProperSourceCoefficient

local notation "E" => Model 2

private theorem corrected_derivative
    (b A A₀ : E → E →L[ℝ] ℝ) (omega : ℝ) (x : E)
    (hb : ContDiffAt ℝ ∞ b x) (hA₀ : ContDiffAt ℝ ∞ A₀ x)
    (he : A =ᶠ[𝓝 x] A₀) :
    let b' := fun y => b y - omega • A y
    ContDiffAt ℝ ∞ b' x ∧
    fderiv ℝ b' x = fderiv ℝ b x - omega • fderiv ℝ A₀ x ∧
    normalCurvatureRead b' x =
      normalCurvatureRead b x - omega * normalCurvatureRead A₀ x := by
  intro b'
  have hA := hA₀.congr_of_eventuallyEq he
  have db := hb.differentiableAt (by simp)
  have dA := hA.differentiableAt (by simp)
  have hscaled : DifferentiableAt ℝ (fun y => omega • A y) x :=
    dA.const_smul omega
  have hd : fderiv ℝ b' x = fderiv ℝ b x - omega • fderiv ℝ A₀ x := by
    unfold b'
    rw [fderiv_fun_sub db hscaled, fderiv_fun_const_smul dA,
      he.fderiv_eq (𝕜 := ℝ)]
  refine ⟨hb.sub (hA.const_smul omega), hd, ?_⟩
  unfold normalCurvatureRead
  rw [hd]
  simp only [sub_apply, smul_apply, smul_eq_mul]
  ring

private theorem corrected_on_open
    (W : Set E) (hW : IsOpen W) (b A A₀ : E → E →L[ℝ] ℝ) (omega : ℝ)
    (hb : ContDiffOn ℝ ∞ b W) (hA₀ : ContDiffOn ℝ ∞ A₀ W)
    (he : EqOn A A₀ W) :
    let b' := fun y => b y - omega • A y
    ContDiffOn ℝ ∞ b' W ∧
    EqOn (normalCurvatureRead b')
      (fun x => normalCurvatureRead b x - omega * normalCurvatureRead A₀ x) W := by
  intro b'
  have h (x : E) (hx : x ∈ W) :
      ContDiffAt ℝ ∞ b' x ∧
      normalCurvatureRead b' x =
        normalCurvatureRead b x - omega * normalCurvatureRead A₀ x := by
    have hloc : W ∈ 𝓝 x := hW.mem_nhds hx
    have hnear : A =ᶠ[𝓝 x] A₀ := by
      filter_upwards [hloc] with y hy
      exact he hy
    have hjet := corrected_derivative b A A₀ omega x (hb.contDiffAt hloc)
      (hA₀.contDiffAt hloc) hnear
    exact ⟨hjet.1, hjet.2.2⟩
  exact ⟨fun x hx => (h x hx).1.contDiffWithinAt, fun x hx => (h x hx).2⟩

private theorem coefficient_sign (t k f : ℝ) (ht : t ≠ 0)
    (hf : f = Real.sign t * k) :
    |f| = |k| ∧ Real.sign t * f = k ∧
    (f = 0 ↔ k = 0) ∧
    (0 < f ↔ 0 < t * k) ∧
    (f < 0 ↔ t * k < 0) := by
  subst f
  rcases lt_or_gt_of_ne ht with hn | hp
  · rw [Real.sign_of_neg hn]
    simp [mul_pos_iff, mul_neg_iff, hn, not_lt_of_ge hn.le]
  · rw [Real.sign_of_pos hp]
    simp [mul_neg_iff, hp, not_lt_of_ge hp.le]

private theorem weighted_chart_sign
    (W : Set E) (T F₀ K₀ : E → ℝ)
    (hs : EqOn F₀ (fun x => Real.sign (T x) * K₀ x) W)
    (w : E → ℝ) :
    EqOn (fun x => w x * F₀ x)
      (fun x => w x * K₀ x * Real.sign (T x)) W ∧
    ∀ x ∈ W, T x ≠ 0 →
      |w x * F₀ x| = |w x * K₀ x| ∧
      (w x * F₀ x = 0 ↔ w x = 0 ∨ K₀ x = 0) := by
  constructor
  · intro x hx
    have h : F₀ x = Real.sign (T x) * K₀ x := hs hx
    change w x * F₀ x = w x * K₀ x * Real.sign (T x)
    rw [h, mul_comm (Real.sign (T x)), mul_assoc]
  · intro x hx ht
    obtain ⟨ha, _, hz, _, _⟩ :=
      coefficient_sign (T x) (K₀ x) (F₀ x) ht (hs hx)
    constructor
    · rw [abs_mul, abs_mul, ha]
    · rw [mul_eq_zero, hz]

private theorem coefficient_transport
    (t j b c k f omega u v : ℝ)
    (hj : j ≠ 0) (hs : Real.sign t * |j| = j)
    (hk : k = b - omega * c) (hf : f = Real.sign t * k)
    (hu : u = b * j - omega * (c * j)) (hv : v = u) :
    k * j = u ∧
    f * |j| = u ∧
    Real.sign t * (b - omega * c) * |j| = v ∧
    |f| * |j| = |u| ∧
    f = u / |j| ∧
    (f = 0 ↔ u = 0) ∧
    (0 < f ↔ 0 < u) ∧
    (f < 0 ↔ u < 0) := by
  have hpos : 0 < |j| := abs_pos.mpr hj
  have h₁ : k * j = u := by rw [hk, hu, sub_mul, mul_assoc omega c j]
  have h₂ : f * |j| = u := by
    rw [hf, mul_comm (Real.sign t), mul_assoc, hs, h₁]
  refine ⟨h₁, h₂, ?_, ?_, (eq_div_iff hpos.ne').mpr h₂, ?_, ?_, ?_⟩
  · rw [← hk, ← hf, h₂, hv]
  · rw [← h₂, abs_mul, abs_abs]
  · rw [← h₂, mul_eq_zero, or_iff_left hpos.ne']
  · rw [← h₂, mul_pos_iff_of_pos_right hpos]
  · rw [← h₂, mul_neg_iff]
    simp [hpos, not_lt_of_ge hpos.le]

private theorem affine_ratio {K : Representative} (d : ImmersedDisk K)
    (β α : ProperSourceTwoForm d) (omega : ℝ) (p : PuncturedSource d) :
    properSourceFormRatio d p (β p - omega • α p) =
      properSourceFormRatio d p (β p) - omega * properSourceFormRatio d p (α p) := by
  rw [properSourceFormRatio_inclusion_coefficient,
    properSourceFormRatio_inclusion_coefficient d p (β p),
    properSourceFormRatio_inclusion_coefficient d p (α p)]
  rfl

private theorem corrected_integral {K : Representative} (d : ImmersedDisk K)
    (β α : ProperSourceTwoForm d) (omega : ℝ)
    (C : Set (PuncturedSource d)) (hm : MeasurableSet C)
    (f : PuncturedSource d → ℝ)
    (hf : ∀ p ∈ C, f p =
      properSourceFormRatio d p (β p) - omega * properSourceFormRatio d p (α p))
    (hβ : ProperSourceFormIntegrable d β) (hα : ProperSourceFormIntegrable d α) :
    IntegrableOn f C (properSourceAreaMeasure d) ∧
    (∫ p in C, f p ∂properSourceAreaMeasure d) =
      (∫ p in C, properSourceFormRatio d p (β p) ∂properSourceAreaMeasure d) -
        omega * ∫ p in C, properSourceFormRatio d p (α p) ∂properSourceAreaMeasure d := by
  let g := fun p => properSourceFormRatio d p (β p)
  let h := fun p => properSourceFormRatio d p (α p)
  let μ := properSourceAreaMeasure d
  have hg : Integrable g μ := hβ
  have hh : Integrable h μ := hα
  have hi : IntegrableOn g C μ := hg.integrableOn
  have hj : IntegrableOn (fun p => omega * h p) C μ := (hh.const_mul omega).integrableOn
  have he : EqOn f (fun p => g p - omega * h p) C := fun p hp => hf p hp
  refine ⟨(integrableOn_congr_fun he hm).mpr (hi.sub hj), ?_⟩
  rw [setIntegral_congr_fun hm he, integral_sub hi hj, integral_const_mul]

theorem corrected_chart_curl_has_its_signed_proper_source_coefficient :
    ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ b₀ : (q : Completion.Ambient d) → TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => b₀ z.proj z.2) →
    ∀ (a : Completion.Surface d) (W : Set (Model 2))
      (A : Model 2 → Model 2 →L[ℝ] ℝ) (omega : ℝ),
    let χ := CompletionOrientedNormalFrame.surfaceChart d a
    let A₀ := CompletionScalarNormalReadout.chartConnection d a
    IsOpen W → W ⊆ χ.source → EqOn A A₀ W →
    let L := Completion.surfaceMap d ∘ χ
    let b := fun x : Model 2 => (b₀ (L x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b' := fun x => b x - omega • A x
    let T := fun x => G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
    let ε := fun x => Real.sign (T x)
    let K₀ := fun x => normalCurvatureRead b x - omega * normalCurvatureRead A₀ x
    let F₀ := fun x => ε x * normalCurvatureRead b' x
    let θ := χ.symm ∘ Completion.surfaceCore d
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let B := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) F p)
    let β := properSourceIntrinsicExteriorDerivative d B
    let J := fun p => ((mvfderiv (𝓡∂ 2) θ p).comp
      (properSourceInclusionEquiv d p).symm.toContinuousLinearMap).det
    ContDiffOn ℝ ∞ b' W ∧
    EqOn (normalCurvatureRead b') K₀ W ∧
    EqOn F₀ (fun x => ε x * K₀ x) W ∧
    EqOn F₀ (fun x => K₀ x * Real.sign (T x)) W ∧
    (∀ x ∈ W, T x ≠ 0 →
      |F₀ x| = |K₀ x| ∧ ε x * F₀ x = K₀ x ∧
      (F₀ x = 0 ↔ K₀ x = 0) ∧
      (0 < F₀ x ↔ 0 < T x * K₀ x) ∧
      (F₀ x < 0 ↔ T x * K₀ x < 0)) ∧
    (∀ w : Model 2 → ℝ,
      EqOn (fun x => w x * F₀ x) (fun x => w x * K₀ x * ε x) W ∧
      ∀ x ∈ W, T x ≠ 0 →
        |w x * F₀ x| = |w x * K₀ x| ∧
        (w x * F₀ x = 0 ↔ w x = 0 ∨ K₀ x = 0)) ∧
    ∀ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
    let γ : ProperSourceTwoForm d := fun p => β p - omega • α p
    let u := fun p => properSourceFormRatio d p (β p) - omega * properSourceFormRatio d p (α p)
    (∀ p ∈ goodCorePatch d a, θ p ∈ W →
      J p ≠ 0 ∧ T (θ p) ≠ 0 ∧ ε (θ p) * |J p| = J p ∧
      normalCurvatureRead b' (θ p) * J p = u p ∧
      F₀ (θ p) * |J p| = u p ∧
      ε (θ p) * K₀ (θ p) * |J p| = properSourceFormRatio d p (γ p) ∧
      |F₀ (θ p)| * |J p| = |u p| ∧
      F₀ (θ p) = u p / |J p| ∧
      (F₀ (θ p) = 0 ↔ u p = 0) ∧
      (0 < F₀ (θ p) ↔ 0 < u p) ∧
      (F₀ (θ p) < 0 ↔ u p < 0)) ∧
    (ProperSourceFormIntegrable d α →
      ProperSourceFormIntegrable d γ ∧
      properSourceIntrinsicIntegral d γ =
        properSourceIntrinsicIntegral d β - omega * properSourceIntrinsicIntegral d α) ∧
    ∀ C ⊆ goodCorePatch d a, MeasurableSet C → MapsTo θ C W →
      ProperSourceFormIntegrable d α →
      IntegrableOn (fun p => F₀ (θ p) * |J p|) C (properSourceAreaMeasure d) ∧
      (∫ p in C, F₀ (θ p) * |J p| ∂properSourceAreaMeasure d) =
        (∫ p in C, properSourceFormRatio d p (β p) ∂properSourceAreaMeasure d) -
          omega * (∫ p in C, properSourceFormRatio d p (α p) ∂properSourceAreaMeasure d) ∧
      IntegrableOn (fun p => |F₀ (θ p)| * |J p|) C (properSourceAreaMeasure d) ∧
      (∫ p in C, |F₀ (θ p)| * |J p| ∂properSourceAreaMeasure d) =
        ∫ p in C, |u p| ∂properSourceAreaMeasure d := by
  intro K d G b₀ hb a W A omega χ A₀ hW hsource hA
    L b b' T ε K₀ F₀ θ F B β J
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  have hPull := ambient_covector_pullback_has_its_intrinsic_physical_core_curl d b₀ hb a
  have hBase : ContDiffOn ℝ ∞ b W := hPull.2.1.mono hsource
  have hNative : ContDiffOn ℝ ∞ A₀ W :=
    (CompletionScalarNormalReadout.chartConnection_smoothOn d a).mono hsource
  obtain ⟨hSmooth, hCurl⟩ := corrected_on_open W hW b A A₀ omega hBase hNative hA
  have hSigned : EqOn F₀ (fun x => ε x * K₀ x) W := by
    intro x hx
    exact congrArg (fun y => ε x * y) (hCurl hx)
  have hReverse : EqOn F₀ (fun x => K₀ x * Real.sign (T x)) W := by
    intro x hx
    exact (hSigned hx).trans (mul_comm _ _)
  refine ⟨hSmooth, hCurl, hSigned, hReverse, ?_,
    weighted_chart_sign W T F₀ K₀ hSigned, ?_⟩
  · intro x hx ht
    exact coefficient_sign (T x) (K₀ x) (F₀ x) ht (hSigned hx)
  intro Ω α hRead γ u
  have hRows := ambient_covector_curl_has_its_signed_physical_chart_density d b₀ hb
  have hRatio (p : PuncturedSource d) (hp : p ∈ goodCorePatch d a) :
      u p = normalCurvatureRead b (θ p) * J p -
        omega * (normalCurvatureRead A₀ (θ p) * J p) := by
    have hβ : properSourceFormRatio d p (β p) = normalCurvatureRead b (θ p) * J p :=
      hRows.1 a p hp
    have hα : normalCurvatureRead A₀ (θ p) * J p = properSourceFormRatio d p (α p) :=
      ((physical_core_charts_transport_every_two_form_and_normal_curvature
        d a p hp).2.2 Ω α hRead).1
    unfold u
    rw [hβ, hα]
  have hOrientation (p : PuncturedSource d) (hp : p ∈ goodCorePatch d a) :
      J p ≠ 0 ∧ T (θ p) ≠ 0 ∧ ε (θ p) * |J p| = J p := by
    have hJac := physical_core_charts_have_their_signed_inclusion_jacobian d a p hp
    let y := θ p
    let U := (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
    let t := G.surfaceOrientation.topForm (χ y) (fun i => U (basis2 i))
    have he : T (θ p) = t := by
      change G.surfaceOrientation.topForm (χ y)
        (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
        G.surfaceOrientation.topForm (χ y) (fun i => U (basis2 i))
      simp only [EuclideanSpace.basisFun_apply, basis2]
      rfl
    change J p ≠ 0 ∧ T (θ p) ≠ 0 ∧ Real.sign (T (θ p)) * |J p| = J p
    rw [he]
    exact ⟨hJac.1, hJac.2.1, hJac.2.2.1⟩
  have hLocal (p : PuncturedSource d) (hp : p ∈ goodCorePatch d a) (hy : θ p ∈ W) :
      normalCurvatureRead b' (θ p) * J p = u p ∧
      F₀ (θ p) * |J p| = u p ∧
      ε (θ p) * K₀ (θ p) * |J p| = properSourceFormRatio d p (γ p) ∧
      |F₀ (θ p)| * |J p| = |u p| ∧
      F₀ (θ p) = u p / |J p| ∧
      (F₀ (θ p) = 0 ↔ u p = 0) ∧
      (0 < F₀ (θ p) ↔ 0 < u p) ∧
      (F₀ (θ p) < 0 ↔ u p < 0) := by
    obtain ⟨hj, _, hs⟩ := hOrientation p hp
    exact coefficient_transport (T (θ p)) (J p) (normalCurvatureRead b (θ p))
      (normalCurvatureRead A₀ (θ p)) (normalCurvatureRead b' (θ p))
      (F₀ (θ p)) omega (u p) (properSourceFormRatio d p (γ p)) hj hs
      (hCurl hy) rfl (hRatio p hp) (affine_ratio d β α omega p)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hy
    obtain ⟨hj, ht, hs⟩ := hOrientation p hp
    exact ⟨hj, ht, hs, hLocal p hp hy⟩
  · intro hα
    exact hRows.2.2.2.2.2.1 α hα omega
  · intro C hC hm hθ hα
    obtain ⟨hi, hv⟩ := corrected_integral d β α omega C hm
      (fun p => F₀ (θ p) * |J p|)
      (fun p hp => (hLocal p (hC hp) (hθ hp)).2.1) hRows.2.1 hα
    have he : EqOn (fun p => |F₀ (θ p)| * |J p|) (fun p => |u p|) C := by
      intro p hp
      exact (hLocal p (hC hp) (hθ hp)).2.2.2.1
    have habs : IntegrableOn (fun p => |F₀ (θ p)| * |J p|) C
        (properSourceAreaMeasure d) := by
      have hi' : IntegrableOn (fun p => |F₀ (θ p) * (|J p|)|) C
          (properSourceAreaMeasure d) := hi.integrable.abs
      simpa only [abs_mul, abs_abs] using hi'
    exact ⟨hi, hv, habs, setIntegral_congr_fun hm he⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ b₀ : (q : Completion.Ambient d) → TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => b₀ z.proj z.2) →
    ∀ (a : Completion.Surface d) (W : Set (Model 2))
      (A : Model 2 → Model 2 →L[ℝ] ℝ) (omega : ℝ),
    let χ := CompletionOrientedNormalFrame.surfaceChart d a
    let A₀ := CompletionScalarNormalReadout.chartConnection d a
    IsOpen W → W ⊆ χ.source → EqOn A A₀ W →
    let L := Completion.surfaceMap d ∘ χ
    let b := fun x : Model 2 => (b₀ (L x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b' := fun x => b x - omega • A x
    let T := fun x => G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
    let ε := fun x => Real.sign (T x)
    let K₀ := fun x => normalCurvatureRead b x - omega * normalCurvatureRead A₀ x
    let F₀ := fun x => ε x * normalCurvatureRead b' x
    let θ := χ.symm ∘ Completion.surfaceCore d
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let B := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) F p)
    let β := properSourceIntrinsicExteriorDerivative d B
    let J := fun p => ((mvfderiv (𝓡∂ 2) θ p).comp
      (properSourceInclusionEquiv d p).symm.toContinuousLinearMap).det
    ContDiffOn ℝ ∞ b' W ∧
    EqOn (normalCurvatureRead b') K₀ W ∧
    EqOn F₀ (fun x => ε x * K₀ x) W ∧
    EqOn F₀ (fun x => K₀ x * Real.sign (T x)) W ∧
    (∀ x ∈ W, T x ≠ 0 →
      |F₀ x| = |K₀ x| ∧ ε x * F₀ x = K₀ x ∧
      (F₀ x = 0 ↔ K₀ x = 0) ∧
      (0 < F₀ x ↔ 0 < T x * K₀ x) ∧
      (F₀ x < 0 ↔ T x * K₀ x < 0)) ∧
    (∀ w : Model 2 → ℝ,
      EqOn (fun x => w x * F₀ x) (fun x => w x * K₀ x * ε x) W ∧
      ∀ x ∈ W, T x ≠ 0 →
        |w x * F₀ x| = |w x * K₀ x| ∧
        (w x * F₀ x = 0 ↔ w x = 0 ∨ K₀ x = 0)) ∧
    ∀ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
    let γ : ProperSourceTwoForm d := fun p => β p - omega • α p
    let u := fun p => properSourceFormRatio d p (β p) - omega * properSourceFormRatio d p (α p)
    (∀ p ∈ goodCorePatch d a, θ p ∈ W →
      J p ≠ 0 ∧ T (θ p) ≠ 0 ∧ ε (θ p) * |J p| = J p ∧
      normalCurvatureRead b' (θ p) * J p = u p ∧
      F₀ (θ p) * |J p| = u p ∧
      ε (θ p) * K₀ (θ p) * |J p| = properSourceFormRatio d p (γ p) ∧
      |F₀ (θ p)| * |J p| = |u p| ∧
      F₀ (θ p) = u p / |J p| ∧
      (F₀ (θ p) = 0 ↔ u p = 0) ∧
      (0 < F₀ (θ p) ↔ 0 < u p) ∧
      (F₀ (θ p) < 0 ↔ u p < 0)) ∧
    (ProperSourceFormIntegrable d α →
      ProperSourceFormIntegrable d γ ∧
      properSourceIntrinsicIntegral d γ =
        properSourceIntrinsicIntegral d β - omega * properSourceIntrinsicIntegral d α) ∧
    ∀ C ⊆ goodCorePatch d a, MeasurableSet C → MapsTo θ C W →
      ProperSourceFormIntegrable d α →
      IntegrableOn (fun p => F₀ (θ p) * |J p|) C (properSourceAreaMeasure d) ∧
      (∫ p in C, F₀ (θ p) * |J p| ∂properSourceAreaMeasure d) =
        (∫ p in C, properSourceFormRatio d p (β p) ∂properSourceAreaMeasure d) -
          omega * (∫ p in C, properSourceFormRatio d p (α p) ∂properSourceAreaMeasure d) ∧
      IntegrableOn (fun p => |F₀ (θ p)| * |J p|) C (properSourceAreaMeasure d) ∧
      (∫ p in C, |F₀ (θ p)| * |J p| ∂properSourceAreaMeasure d) =
        ∫ p in C, |u p| ∂properSourceAreaMeasure d := corrected_chart_curl_has_its_signed_proper_source_coefficient

end KnotHolonomy.ProofExecution20261113.OriginalCorrectedChartCurlHasItsSignedProperSourceCoefficient
