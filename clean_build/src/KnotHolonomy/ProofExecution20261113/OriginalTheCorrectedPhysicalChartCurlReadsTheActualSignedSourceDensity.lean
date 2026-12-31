import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartsTransportEveryTwoFormAndNormalCurvature
import KnotHolonomy.ProofExecution20261113.OriginalAmbientCovectorCurlHasItsSignedPhysicalChartDensity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold ENNReal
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
open OriginalPhysicalCoreChartsHaveTheirSignedInclusionJacobian
open OriginalPhysicalCoreChartsTransportEveryTwoFormAndNormalCurvature
open OriginalAmbientCovectorPullbackHasItsIntrinsicPhysicalCoreCurl
open OriginalAmbientCovectorCurlHasItsSignedPhysicalChartDensity

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedPhysicalChartCurlReadsTheActualSignedSourceDensity

local notation "E" => Model 2

-- Agreement of the connection coefficients on a window is enough, even when
-- the extensions outside the window use different cutoffs.
private theorem local_read
    (W : Set E) (hW : IsOpen W)
    (A A' : E → E →L[ℝ] ℝ)
    (hA : ∀ y ∈ W, A y = A' y)
    (y : E) (hy : y ∈ W) :
    normalCurvatureRead A y = normalCurvatureRead A' y := by
  have he : A =ᶠ[𝓝 y] A' := by
    filter_upwards [hW.mem_nhds hy] with z hz
    exact hA z hz
  have hd : fderiv ℝ A y = fderiv ℝ A' y := he.fderiv_eq
  unfold normalCurvatureRead
  rw [hd]

private theorem image_orientation
    {X : Type*} (C : Set X) (θ : X → E)
    (t u : E → ℝ)
    (ht : ∀ p ∈ C, t (θ p) ≠ 0) :
    ∀ y ∈ θ '' C,
      t y ≠ 0 ∧
      Real.sign (t y) * u y = u y * Real.sign (t y) ∧
      |Real.sign (t y) * u y| = |u y| := by
  rintro _ ⟨p, hp, rfl⟩
  have hn := ht p hp
  refine ⟨hn, mul_comm _ _, ?_⟩
  rcases lt_or_gt_of_ne hn with h | h
  · rw [Real.sign_of_neg h, neg_one_mul, abs_neg]
  · rw [Real.sign_of_pos h, one_mul]

-- The absolute value is applied only to the coordinate determinant.
-- For the unsigned row one has to keep the sign of that determinant.
private theorem weighted_rows
    (t j x y X Y omegaReal : ℝ)
    (hj : j ≠ 0)
    (hs : Real.sign t * |j| = j)
    (hx : x * j = X) (hy : y * j = Y) :
    Real.sign t * (x - omegaReal * y) * |j| = X - omegaReal * Y ∧
    (x - omegaReal * y) * j = X - omegaReal * Y ∧
    |x - omegaReal * y| * |j| = |X - omegaReal * Y| ∧
    Real.sign t * (x - omegaReal * y) = (X - omegaReal * Y) / |j| := by
  have h : (x - omegaReal * y) * j = X - omegaReal * Y := by
    rw [sub_mul, mul_assoc omegaReal, hx, hy]
  have ha : Real.sign t * (x - omegaReal * y) * |j| = X - omegaReal * Y := by
    rw [mul_comm (Real.sign t), mul_assoc, hs, h]
  refine ⟨ha, h, ?_, (eq_div_iff (abs_ne_zero.mpr hj)).2 ha⟩
  rw [← abs_mul, h]

-- Both representatives of the absolute density occur in the estimates.
-- This comparison is valid for any measurable subpiece, including when
-- the normal two-form has not yet been shown integrable.
private theorem absolute_source_tests
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (C : Set X) (u v j f : X → ℝ)
    (hu : ∀ p ∈ C, |u p| * |j p| = |f p|)
    (hv : ∀ p ∈ C, v p * |j p| = f p) :
    ∀ S ⊆ C, MeasurableSet S →
      (IntegrableOn (fun p => |u p| * |j p|) S μ ↔
        IntegrableOn (fun p => |f p|) S μ) ∧
      (∫ p in S, |u p| * |j p| ∂μ) = (∫ p in S, |f p| ∂μ) ∧
      (IntegrableOn (fun p => |v p| * |j p|) S μ ↔
        IntegrableOn (fun p => |f p|) S μ) ∧
      (∫ p in S, |v p| * |j p| ∂μ) = (∫ p in S, |f p| ∂μ) := by
  intro S hs hm
  have h₁ : EqOn (fun p => |u p| * |j p|) (fun p => |f p|) S :=
    fun p hp => hu p (hs hp)
  have h₂ : EqOn (fun p => |v p| * |j p|) (fun p => |f p|) S := by
    intro p hp
    have h := congrArg (fun x : ℝ => |x|) (hv p (hs hp))
    change abs (v p * |j p|) = |f p| at h
    rw [abs_mul, abs_abs] at h
    exact h
  exact ⟨integrableOn_congr_fun h₁ hm, setIntegral_congr_fun hm h₁,
    integrableOn_congr_fun h₂ hm, setIntegral_congr_fun hm h₂⟩

section Flux

variable {K : Representative} (d : ImmersedDisk K)

private theorem corrected_ratio
    (β α : ProperSourceTwoForm d) (omegaReal : ℝ) (p : PuncturedSource d) :
    properSourceFormRatio d p (β p) - omegaReal * properSourceFormRatio d p (α p) =
      properSourceFormRatio d p (β p - omegaReal • α p) := by
  rw [properSourceFormRatio_inclusion_coefficient d p (β p),
    properSourceFormRatio_inclusion_coefficient d p (α p),
    properSourceFormRatio_inclusion_coefficient d p (β p - omegaReal • α p)]
  rfl

private theorem source_integrals
    (β α : ProperSourceTwoForm d)
    (hβ : ProperSourceFormIntegrable d β)
    (hα : ProperSourceFormIntegrable d α)
    (omegaReal : ℝ) (C : Set (PuncturedSource d))
    (v : PuncturedSource d → ℝ)
    (hv : ∀ p ∈ C, v p =
      properSourceFormRatio d p (β p) - omegaReal * properSourceFormRatio d p (α p)) :
    let μ := properSourceAreaMeasure d
    let f := fun p => properSourceFormRatio d p (β p) - omegaReal * properSourceFormRatio d p (α p)
    Integrable f μ ∧
    (∫ p, f p ∂μ) = properSourceIntrinsicIntegral d β - omegaReal * properSourceIntrinsicIntegral d α ∧
    ∀ S ⊆ C, MeasurableSet S →
      IntegrableOn v S μ ∧
      (∫ p in S, v p ∂μ) =
        (∫ p in S, properSourceFormRatio d p (β p) ∂μ) -
          omegaReal * ∫ p in S, properSourceFormRatio d p (α p) ∂μ := by
  intro μ f
  let x := fun p => properSourceFormRatio d p (β p)
  let y := fun p => properSourceFormRatio d p (α p)
  have hx : Integrable x μ := hβ
  have hy : Integrable y μ := hα
  have hf : Integrable f μ := hx.sub (hy.const_mul omegaReal)
  refine ⟨hf, ?_, ?_⟩
  · change (∫ p, x p - omegaReal * y p ∂μ) = (∫ p, x p ∂μ) - omegaReal * ∫ p, y p ∂μ
    rw [integral_sub hx (hy.const_mul omegaReal), integral_const_mul]
  · intro S hS hmeas
    have he : EqOn v f S := fun p hp => hv p (hS hp)
    refine ⟨hf.integrableOn.congr_fun he.symm hmeas, ?_⟩
    have hxs : IntegrableOn x S μ := hx.integrableOn
    have hys : IntegrableOn (fun p => omegaReal * y p) S μ := (hy.const_mul omegaReal).integrableOn
    calc
      (∫ p in S, v p ∂μ) = ∫ p in S, f p ∂μ := setIntegral_congr_fun hmeas he
      _ = (∫ p in S, x p ∂μ) - omegaReal * ∫ p in S, y p ∂μ := by
        change (∫ p in S, x p - omegaReal * y p ∂μ) = _
        rw [integral_sub hxs hys, integral_const_mul]

end Flux

/-- Read the two actual curvature rows using the same chart and inclusion.
The potential in the normal row can be chosen independently outside the
open window containing the image of the piece. -/
theorem the_corrected_physical_chart_curl_reads_the_actual_signed_source_density :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ b₀ : (q : Completion.Ambient d) → TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => b₀ z.proj z.2) →
    ∀ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
    ∀ (W : Completion.Surface d → Set (Model 2))
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
      (a : Completion.Surface d), IsOpen (W a) →
    (∀ y ∈ W a, A a y = CompletionScalarNormalReadout.chartConnection d a y) →
    ∀ (omegaReal : ℝ) (C : Set (PuncturedSource d)), C ⊆ goodCorePatch d a →
    let χ := CompletionOrientedNormalFrame.surfaceChart d a
    let θ := χ.symm ∘ Completion.surfaceCore d
    MapsTo θ C (W a) →
    let B := θ '' C
    let L := Completion.surfaceMap d ∘ χ
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let bChart := fun x : Model 2 => (b₀ (L x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) F p)
    let Db := properSourceIntrinsicExteriorDerivative d b
    let D := fun p : PuncturedSource d => (mvfderiv (𝓡∂ 2) θ p).comp
      (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
    let t := fun y : Model 2 =>
      let H := (mfderiv 𝓘(ℝ,Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      G.surfaceOrientation.topForm (χ y) (fun i => H (basis2 i))
    let u := fun y => normalCurvatureRead bChart y - omegaReal * normalCurvatureRead (A a) y
    let F₀ := fun y => Real.sign (t y) * u y
    let f := fun p => properSourceFormRatio d p (Db p) - omegaReal * properSourceFormRatio d p (α p)
    let μ := properSourceAreaMeasure d
    B ⊆ W a ∧
    (∀ y ∈ B, t y ≠ 0 ∧ F₀ y = u y * Real.sign (t y) ∧ |F₀ y| = |u y|) ∧
    (∀ p ∈ C, F₀ (θ p) * |(D p).det| = f p) ∧
    (∀ p ∈ C,
      (D p).det ≠ 0 ∧
      normalCurvatureRead (A a) (θ p) * (D p).det = properSourceFormRatio d p (α p) ∧
      normalCurvatureRead bChart (θ p) * (D p).det = properSourceFormRatio d p (Db p) ∧
      u (θ p) * (D p).det = f p ∧
      |u (θ p)| * |(D p).det| = |f p| ∧
      F₀ (θ p) = f p / |(D p).det|) ∧
    (∀ p ∈ C, f p = properSourceFormRatio d p (Db p - omegaReal • α p)) ∧
    (∀ p ∈ C,
      Real.sign (t (θ p)) *
        (normalCurvatureRead (A a) (θ p) - normalCurvatureRead bChart (θ p)) * |(D p).det| =
          properSourceFormRatio d p (α p - Db p)) ∧
    (∀ S ⊆ C, MeasurableSet S →
      (IntegrableOn (fun p => |u (θ p)| * |(D p).det|) S μ ↔
        IntegrableOn (fun p => |f p|) S μ) ∧
      (∫ p in S, |u (θ p)| * |(D p).det| ∂μ) = (∫ p in S, |f p| ∂μ) ∧
      (IntegrableOn (fun p => |F₀ (θ p)| * |(D p).det|) S μ ↔
        IntegrableOn (fun p => |f p|) S μ) ∧
      (∫ p in S, |F₀ (θ p)| * |(D p).det| ∂μ) = (∫ p in S, |f p| ∂μ)) ∧
    ProperSourceFormIntegrable d Db ∧
    (ProperSourceFormIntegrable d α →
      (let γ : ProperSourceTwoForm d := fun p => Db p - omegaReal • α p
       ProperSourceFormIntegrable d γ ∧
       properSourceIntrinsicIntegral d γ =
         properSourceIntrinsicIntegral d Db - omegaReal * properSourceIntrinsicIntegral d α) ∧
      Integrable f μ ∧
      (∫ p, f p ∂μ) = properSourceIntrinsicIntegral d Db - omegaReal * properSourceIntrinsicIntegral d α ∧
      ∀ S ⊆ C, MeasurableSet S →
        IntegrableOn (fun p => F₀ (θ p) * |(D p).det|) S μ ∧
        (∫ p in S, F₀ (θ p) * |(D p).det| ∂μ) =
          (∫ p in S, properSourceFormRatio d p (Db p) ∂μ) -
            omegaReal * ∫ p in S, properSourceFormRatio d p (α p) ∂μ) := by
  intro K d G b₀ hb Ω α hΩ W A a hW hA omegaReal C hC χ θ hθ B L F bChart b Db D t u F₀ f μ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  let A₀ := CompletionScalarNormalReadout.chartConnection d a
  have hB : B ⊆ W a := by
    rintro _ ⟨p, hp, rfl⟩
    exact hθ hp
  have hlocal (p : PuncturedSource d) (hp : p ∈ C) :
      normalCurvatureRead (A a) (θ p) = normalCurvatureRead A₀ (θ p) :=
    local_read (W a) hW (A a) A₀ hA (θ p) (hθ hp)
  have hsign (p : PuncturedSource d) (hp : p ∈ C) :
      (D p).det ≠ 0 ∧ t (θ p) ≠ 0 ∧ Real.sign (t (θ p)) * |(D p).det| = (D p).det := by
    have hj :=
      physical_core_charts_have_their_signed_inclusion_jacobian d a p (hC hp)
    exact ⟨hj.1, hj.2.1, hj.2.2.1⟩
  have himage : ∀ y ∈ B,
      t y ≠ 0 ∧ F₀ y = u y * Real.sign (t y) ∧ |F₀ y| = |u y| :=
    image_orientation C θ t u (fun p hp => (hsign p hp).2.1)
  have hphysical :=
    ambient_covector_curl_has_its_signed_physical_chart_density d b₀ hb
  have hDb : ProperSourceFormIntegrable d Db := hphysical.2.1
  have hambient (p : PuncturedSource d) (hp : p ∈ C) :
      normalCurvatureRead bChart (θ p) * (D p).det = properSourceFormRatio d p (Db p) :=
    (hphysical.1 a p (hC hp)).symm
  have hnormal (p : PuncturedSource d) (hp : p ∈ C) :
      normalCurvatureRead (A a) (θ p) * (D p).det = properSourceFormRatio d p (α p) := by
    have hread :=
      physical_core_charts_transport_every_two_form_and_normal_curvature d a p (hC hp)
    rw [hlocal p hp]
    exact (hread.2.2 Ω α hΩ).1
  have hrows (p : PuncturedSource d) (hp : p ∈ C) :
      F₀ (θ p) * |(D p).det| = f p ∧
      u (θ p) * (D p).det = f p ∧
      |u (θ p)| * |(D p).det| = |f p| ∧
      F₀ (θ p) = f p / |(D p).det| := by
    obtain ⟨hj, _, hs⟩ := hsign p hp
    exact weighted_rows (t (θ p)) (D p).det
      (normalCurvatureRead bChart (θ p)) (normalCurvatureRead (A a) (θ p))
      (properSourceFormRatio d p (Db p)) (properSourceFormRatio d p (α p))
      omegaReal hj hs (hambient p hp) (hnormal p hp)
  have hvalue : ∀ p ∈ C, F₀ (θ p) * |(D p).det| = f p :=
    fun p hp => (hrows p hp).1
  refine ⟨hB, himage, hvalue, ?_, fun p _ => corrected_ratio d Db α omegaReal p,
    ?_, ?_, hDb, ?_⟩
  · intro p hp
    exact ⟨(hsign p hp).1, hnormal p hp, hambient p hp, (hrows p hp).2⟩
  · intro p hp
    -- Identify the full exterior derivative of the chart pullback before
    -- substituting it in the difference of intrinsic forms.
    have hpatch := hC hp
    have hread :=
      physical_core_charts_transport_every_two_form_and_normal_curvature d a p hpatch
    have hpull :=
      ambient_covector_pullback_has_its_intrinsic_physical_core_curl d b₀ hb a
    have hy : θ p ∈ χ.source := χ.symm.map_source hpatch
    have hsmooth : ContDiffAt ℝ ∞ bChart (θ p) :=
      hpull.2.1.contDiffAt (χ.open_source.mem_nhds hy)
    let P := fun q : PuncturedSource d =>
      (bChart (θ q)).comp (mvfderiv (𝓡∂ 2) θ q)
    have hfirst : properSourceIntrinsicExteriorDerivative d P p =
        (realCovectorExteriorDerivativeWithin bChart Set.univ (θ p)).compContinuousLinearMap
          (mvfderiv (𝓡∂ 2) θ p) :=
      (hread.2.1 bChart hsmooth).1
    have hsecond : Db p =
        (realCovectorExteriorDerivativeWithin bChart Set.univ (θ p)).compContinuousLinearMap
          (mvfderiv (𝓡∂ 2) θ p) :=
      (hpull.2.2 p hpatch).2.1
    have hderiv : Db p = properSourceIntrinsicExteriorDerivative d P p :=
      hsecond.trans hfirst.symm
    rw [hlocal p hp, hderiv]
    exact (hread.2.2 Ω α hΩ).2.2 bChart hsmooth
  · exact absolute_source_tests μ C (u ∘ θ) (F₀ ∘ θ) (fun p => (D p).det) f
      (fun p hp => (hrows p hp).2.2.1) hvalue
  · intro hα
    have hγ := hphysical.2.2.2.2.2.1 α hα omegaReal
    refine ⟨hγ, ?_⟩
    exact source_integrals d Db α hDb hα omegaReal C
      (fun p => F₀ (θ p) * |(D p).det|) hvalue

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
    ∀ (Ω : ∀ q : Completion.Surface d,
        TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
    ∀ (W : Completion.Surface d → Set (Model 2))
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
      (a : Completion.Surface d), IsOpen (W a) →
    (∀ y ∈ W a, A a y = CompletionScalarNormalReadout.chartConnection d a y) →
    ∀ (omegaReal : ℝ) (C : Set (PuncturedSource d)), C ⊆ goodCorePatch d a →
    let χ := CompletionOrientedNormalFrame.surfaceChart d a
    let θ := χ.symm ∘ Completion.surfaceCore d
    MapsTo θ C (W a) →
    let B := θ '' C
    let L := Completion.surfaceMap d ∘ χ
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let bChart := fun x : Model 2 => (b₀ (L x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let b := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) F p)
    let Db := properSourceIntrinsicExteriorDerivative d b
    let D := fun p : PuncturedSource d => (mvfderiv (𝓡∂ 2) θ p).comp
      (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
    let t := fun y : Model 2 =>
      let H := (mfderiv 𝓘(ℝ,Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      G.surfaceOrientation.topForm (χ y) (fun i => H (basis2 i))
    let u := fun y => normalCurvatureRead bChart y - omegaReal * normalCurvatureRead (A a) y
    let F₀ := fun y => Real.sign (t y) * u y
    let f := fun p => properSourceFormRatio d p (Db p) - omegaReal * properSourceFormRatio d p (α p)
    let μ := properSourceAreaMeasure d
    B ⊆ W a ∧
    (∀ y ∈ B, t y ≠ 0 ∧ F₀ y = u y * Real.sign (t y) ∧ |F₀ y| = |u y|) ∧
    (∀ p ∈ C, F₀ (θ p) * |(D p).det| = f p) ∧
    (∀ p ∈ C,
      (D p).det ≠ 0 ∧
      normalCurvatureRead (A a) (θ p) * (D p).det = properSourceFormRatio d p (α p) ∧
      normalCurvatureRead bChart (θ p) * (D p).det = properSourceFormRatio d p (Db p) ∧
      u (θ p) * (D p).det = f p ∧
      |u (θ p)| * |(D p).det| = |f p| ∧
      F₀ (θ p) = f p / |(D p).det|) ∧
    (∀ p ∈ C, f p = properSourceFormRatio d p (Db p - omegaReal • α p)) ∧
    (∀ p ∈ C,
      Real.sign (t (θ p)) *
        (normalCurvatureRead (A a) (θ p) - normalCurvatureRead bChart (θ p)) * |(D p).det| =
          properSourceFormRatio d p (α p - Db p)) ∧
    (∀ S ⊆ C, MeasurableSet S →
      (IntegrableOn (fun p => |u (θ p)| * |(D p).det|) S μ ↔
        IntegrableOn (fun p => |f p|) S μ) ∧
      (∫ p in S, |u (θ p)| * |(D p).det| ∂μ) = (∫ p in S, |f p| ∂μ) ∧
      (IntegrableOn (fun p => |F₀ (θ p)| * |(D p).det|) S μ ↔
        IntegrableOn (fun p => |f p|) S μ) ∧
      (∫ p in S, |F₀ (θ p)| * |(D p).det| ∂μ) = (∫ p in S, |f p| ∂μ)) ∧
    ProperSourceFormIntegrable d Db ∧
    (ProperSourceFormIntegrable d α →
      (let γ : ProperSourceTwoForm d := fun p => Db p - omegaReal • α p
       ProperSourceFormIntegrable d γ ∧
       properSourceIntrinsicIntegral d γ =
         properSourceIntrinsicIntegral d Db - omegaReal * properSourceIntrinsicIntegral d α) ∧
      Integrable f μ ∧
      (∫ p, f p ∂μ) = properSourceIntrinsicIntegral d Db - omegaReal * properSourceIntrinsicIntegral d α ∧
      ∀ S ⊆ C, MeasurableSet S →
        IntegrableOn (fun p => F₀ (θ p) * |(D p).det|) S μ ∧
        (∫ p in S, F₀ (θ p) * |(D p).det| ∂μ) =
          (∫ p in S, properSourceFormRatio d p (Db p) ∂μ) -
            omegaReal * ∫ p in S, properSourceFormRatio d p (α p) ∂μ) := the_corrected_physical_chart_curl_reads_the_actual_signed_source_density

end KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedPhysicalChartCurlReadsTheActualSignedSourceDensity
