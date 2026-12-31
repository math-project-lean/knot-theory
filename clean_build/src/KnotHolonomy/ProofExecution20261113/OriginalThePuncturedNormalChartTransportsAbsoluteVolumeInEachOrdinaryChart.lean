import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Ring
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
set_option maxHeartbeats 12000000
open Set Filter Function Bundle Manifold Module MeasureTheory
open scoped Classical Topology ContDiff Manifold BigOperators Bundle Matrix MeasureTheory ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalTheAdaptedNormalChartIdentifiesThePuncturedSourceAndItsInverseDifferential
open OriginalThePuncturedNormalJacobianHasTheActualAmbientOrientationOnBothSigns

namespace KnotHolonomy.ProofExecution20261113.OriginalThePuncturedNormalChartTransportsAbsoluteVolumeInEachOrdinaryChart

universe u

private theorem restricted_chart_integral {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
    (e : PartialEquiv X (Model 4)) (μ : Measure X) (ρ : Model 4 → ℝ)
    (hs : MeasurableSet e.source) (he : ContinuousOn e e.source)
    (hi : ContinuousOn e.symm e.target) (hc : ContinuousOn ρ e.target)
    (hn : ∀ z ∈ e.target, 0 ≤ ρ z)
    (hm : (μ.restrict e.source).map e =
      ((volume : Measure (Model 4)).restrict e.target).withDensity (fun z => ENNReal.ofReal (ρ z)))
    (U : Set X) (hu : MeasurableSet U) (hus : U ⊆ e.source) (hv : MeasurableSet (e '' U))
    (h : X → ℝ) :
    (∫ q in U, h q ∂μ) = ∫ z in e '' U, ρ z * h (e.symm z) := by
  let V := e '' U
  let ν := (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (ρ z))
  have ht : V ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hus hx)
  have heq : (e ⁻¹' V) ∩ e.source = U := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hxy⟩, hx⟩
      exact (e.injOn (hus hy) hx hxy) ▸ hy
    · exact fun hx => ⟨⟨x, hx, rfl⟩, hus hx⟩
  have hf : (μ.restrict U).map e = ν.restrict V := by
    have h₁ := Measure.restrict_map_of_aemeasurable
      (he.aemeasurable (μ := μ) hs) hv
    rw [Measure.restrict_restrict' hs, heq, hm, restrict_withDensity hv,
      Measure.restrict_restrict_of_subset ht] at h₁
    exact h₁.symm.trans (restrict_withDensity hv _).symm
  have hg : AEMeasurable e.symm ((μ.restrict U).map e) := by
    rw [hf]
    exact (hi.mono ht).aemeasurable hv
  have hinv : (ν.restrict V).map e.symm = μ.restrict U := by
    rw [← hf, AEMeasurable.map_map_of_aemeasurable hg ((he.mono hus).aemeasurable hu)]
    have hl : e.symm ∘ e =ᵐ[μ.restrict U] id := by
      filter_upwards [ae_restrict_mem hu] with x hx using e.left_inv (hus hx)
    exact (Measure.map_congr hl).trans Measure.map_id
  have hem : MeasurableEmbedding (V.domRestrict e.symm) :=
    ContinuousOn.measurableEmbedding hv (hi.mono ht) (e.symm.injOn.mono ht)
  have hsub : (ν.comap (Subtype.val : V → Model 4)).map (V.domRestrict e.symm) =
      μ.restrict U := by
    change Measure.map (e.symm ∘ (Subtype.val : V → Model 4)) _ = _
    rw [← AEMeasurable.map_map_of_aemeasurable _ measurable_subtype_coe.aemeasurable,
      map_comap_subtype_coe hv, hinv]
    rw [map_comap_subtype_coe hv, ← hf]
    exact hg
  calc
    _ = ∫ z : V, h (e.symm z) ∂ν.comap (Subtype.val : V → Model 4) := by
      rw [← hsub]
      exact hem.integral_map h
    _ = ∫ z in V, h (e.symm z) ∂ν := integral_subtype_comap hv (fun z => h (e.symm z))
    _ = _ := by
      unfold ν
      rw [restrict_withDensity hv, integral_withDensity_eq_integral_toReal_smul₀
        ((hc.mono ht).aemeasurable hv).ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun hv fun z hz => ?_
      rw [ENNReal.toReal_ofReal (hn z (ht hz)), smul_eq_mul]

private theorem chart_change_integral {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Model 4) X] [IsManifold (𝓡 4) ∞ X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
    (τ : Model 4 → X) (b : X) (W D : Set (Model 4)) (μ : Measure X) (ρ : Model 4 → ℝ)
    (ho : IsOpen W) (hd : MDifferentiableOn 𝓘(ℝ, Model 4) (𝓡 4) τ W)
    (hi : InjOn τ W) (hs : MapsTo τ W (extChartAt (𝓡 4) b).source)
    (hD : MeasurableSet D) (hDW : D ⊆ W)
    (hc : ContinuousOn ρ (extChartAt (𝓡 4) b).target)
    (hn : ∀ z ∈ (extChartAt (𝓡 4) b).target, 0 ≤ ρ z)
    (hm : (μ.restrict (extChartAt (𝓡 4) b).source).map (extChartAt (𝓡 4) b) =
      ((volume : Measure (Model 4)).restrict (extChartAt (𝓡 4) b).target).withDensity
        (fun z => ENNReal.ofReal (ρ z))) :
    let e := extChartAt (𝓡 4) b
    MeasurableSet (τ '' D) ∧ ∀ h : X → ℝ,
      (∫ q in τ '' D, h q ∂μ) =
        ∫ y in D, h (τ y) * (|(fderiv ℝ (e ∘ τ) y).det| * ρ (e (τ y))) := by
  intro e
  let F := e ∘ τ
  have hiD := hi.mono hDW
  have hτ := hd.continuousOn.mono hDW
  have hu := hD.image_of_continuousOn_injOn hτ hiD
  have hmap : MapsTo τ D e.source := fun y hy => hs (hDW hy)
  have hinj : InjOn F D := e.injOn.comp hiD hmap
  have hdF (y) (hy : y ∈ D) : HasFDerivWithinAt F (fderiv ℝ F y) D y := by
    have hsrc : τ y ∈ (chartAt (Model 4) b).source := by
      simpa only [e, extChartAt_source] using hmap hy
    have hF : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) F y :=
      (mdifferentiableAt_extChartAt (I := 𝓡 4) hsrc).comp y
        (hd.mdifferentiableAt (ho.mem_nhds (hDW hy)))
    exact hF.differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hv : MeasurableSet (e '' (τ '' D)) := by
    rw [image_image]
    exact hD.image_of_continuousOn_injOn
      ((continuousOn_extChartAt (I := 𝓡 4) b).comp hτ hmap) hinj
  refine ⟨hu, fun h => ?_⟩
  have hh := restricted_chart_integral e μ ρ (isOpen_extChartAt_source b).measurableSet
    (continuousOn_extChartAt b) (continuousOn_extChartAt_symm b) hc hn hm
    (τ '' D) hu hmap.image_subset hv h
  rw [image_image] at hh
  refine hh.trans ((integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure (Model 4)) hD hdF hinj (fun z => ρ z * h (e.symm z))).trans ?_)
  refine setIntegral_congr_fun hD fun y hy => ?_
  simp only [F, comp_apply, e.left_inv (hmap hy), smul_eq_mul]
  ring

/- Tests on a single chart do not require integrability. In particular the
   signed quotient must retain its sign when the Jacobian is negative. -/
private theorem absolute_tests {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (τ : Model 4 → X) (σ : X → Model 4)
    (J : Model 4 → ℝ) (F : Set (Model 4)) (hm : MeasurableSet F)
    (hl : LeftInvOn σ τ F) (hn : ∀ z ∈ F, J z ≠ 0)
    (he : ∀ k : X → ℝ, (∫ p in τ '' F, k p ∂μ) = ∫ z in F, k (τ z) * |J z|) :
    (∀ k : X → ℝ,
      (∫ p in τ '' F, ‖k p‖ ∂μ) = ∫ z in F, ‖k (τ z) * |J z|‖) ∧
    (∀ k : X → ℝ, ∀ g : Model 4 → ℝ, (∀ z ∈ F, k (τ z) * |J z| = g z) →
      (∫ p in τ '' F, k p ∂μ) = ∫ z in F, g z) ∧
    (∀ g : Model 4 → ℝ,
      (∫ p in τ '' F, g (σ p) / |J (σ p)| ∂μ) = ∫ z in F, g z) ∧
    (∀ g : Model 4 → ℝ,
      (∫ p in τ '' F, g (σ p) / J (σ p) ∂μ) =
        ∫ z in F, Real.sign (J z) * g z) := by
  have hsub (k : X → ℝ) (g : Model 4 → ℝ)
      (hk : ∀ z ∈ F, k (τ z) * |J z| = g z) :
      (∫ p in τ '' F, k p ∂μ) = ∫ z in F, g z :=
    (he k).trans (setIntegral_congr_fun hm (by
      intro z hz
      exact hk z hz))
  refine ⟨?_, hsub, ?_, ?_⟩
  · intro k
    refine hsub (fun p => ‖k p‖) _ ?_
    intro z _hz
    rw [norm_mul, Real.norm_of_nonneg (abs_nonneg (J z))]
  · intro g
    refine hsub (fun p => g (σ p) / |J (σ p)|) g ?_
    intro z hz
    rw [hl hz, div_mul_cancel₀ _ (abs_ne_zero.mpr (hn z hz))]
  · intro g
    refine hsub (fun p => g (σ p) / J (σ p)) _ ?_
    intro z hz
    rw [hl hz]
    rcases (hn z hz).lt_or_gt with hneg | hpos
    · rw [abs_of_neg hneg, Real.sign_of_neg hneg, mul_neg,
        div_mul_cancel₀ _ hneg.ne, neg_one_mul]
    · rw [abs_of_pos hpos, Real.sign_of_pos hpos, div_mul_cancel₀ _ hpos.ne', one_mul]

private theorem transport_in_patch
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (τ : Model 4 → ASDGeometry.Complement S.completion)
    (J : Model 4 → ℝ) (b : ASDGeometry.Complement S.completion)
    (A F : Set (Model 4)) (ho : IsOpen A)
    (hd : MDifferentiableOn 𝓘(ℝ, Model 4) (𝓡 4) τ A)
    (hi : InjOn τ A) (hs : MapsTo τ A (extChartAt (𝓡 4) b).source)
    (hm : MeasurableSet F) (hf : F ⊆ A) :
    let e := extChartAt (𝓡 4) b
    let ρ := AdjointCoordinateDensity.density S.completion S.metricData.metric b
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    Measure.map e (S.measure.restrict e.source) =
      ((volume : Measure (Model 4)).restrict e.target).withDensity
        (fun z => ENNReal.ofReal (ρ z)) →
    (∀ z ∈ A, |(fderiv ℝ (e ∘ τ) z).det| * ρ (e (τ z)) = |J z|) →
    MeasurableSet (τ '' F) ∧
    ∀ k : ASDGeometry.Complement S.completion → ℝ,
      (∫ p in τ '' F, k p ∂S.measure) = ∫ z in F, k (τ z) * |J z| := by
  intro e ρ hmap hdet
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let _ : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  obtain ⟨himage, hint⟩ :=
    chart_change_integral τ b A F S.measure ρ ho hd hi hs hm hf
      (AdjointCoordinateDensity.density_contDiffOn (G := S.completion)
        S.metricData.metric b).continuousOn
      (fun z hz => (AdjointCoordinateDensity.density_pos (G := S.completion)
        S.metricData.metric b z hz).le) hmap
  refine ⟨himage, fun k => (hint k).trans ?_⟩
  refine setIntegral_congr_fun hm fun z hz => ?_
  exact congrArg (fun r : ℝ => k (τ z) * r) (hdet z (hf hz))

/- On a finite piece the reciprocal weight integrates to the source volume.
This supplies a test with nonzero integral even for signed inputs of mean zero.
It also avoids assuming measurability of the signed Jacobian outside the chart. -/
private theorem transfer_integrability {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (τ : Model 4 → Y) (σ : Y → Model 4)
    (J : Model 4 → ℝ) (E : Set (Model 4))
    (hm : MeasurableSet E) (hf : volume E < ⊤)
    (hl : LeftInvOn σ τ E) (hp : ∀ z ∈ E, 0 < J z)
    (heq : ∀ k : Y → ℝ,
      (∫ p in τ '' E, k p ∂μ) = ∫ z in E, k (τ z) * J z)
    (h : Y → ℝ) (hi : IntegrableOn h (τ '' E) μ) :
    IntegrableOn (fun z => h (τ z) * J z) E volume := by
  by_cases hzero : volume E = 0
  · unfold IntegrableOn
    rw [Measure.restrict_eq_zero.mpr hzero]
    exact integrable_zero_measure
  have hnonzero (k : Y → ℝ) (hk : (∫ p in τ '' E, k p ∂μ) ≠ 0) :
      IntegrableOn (fun z => k (τ z) * J z) E volume := by
    have hpull : (∫ z in E, k (τ z) * J z) ≠ 0 := by
      rw [← heq k]
      exact hk
    exact Integrable.of_integral_ne_zero hpull
  by_cases hmean : (∫ p in τ '' E, h p ∂μ) = 0
  · let k := fun p => (J (σ p))⁻¹
    have hk : (∫ p in τ '' E, k p ∂μ) ≠ 0 := by
      have he : (∫ p in τ '' E, k p ∂μ) = ∫ _ in E, (1 : ℝ) := by
        rw [heq k]
        refine setIntegral_congr_fun hm fun z hz => ?_
        unfold k
        rw [hl hz, inv_mul_cancel₀ (hp z hz).ne']
      rw [he, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
      exact (ENNReal.toReal_pos hzero hf.ne).ne'
    have hki : IntegrableOn k (τ '' E) μ := by
      exact Integrable.of_integral_ne_zero hk
    have hsum : (∫ p in τ '' E, h p + k p ∂μ) ≠ 0 := by
      rw [integral_add hi.integrable hki.integrable, hmean, zero_add]
      exact hk
    have hsub := (hnonzero (fun p => h p + k p) hsum).sub (hnonzero k hk)
    refine (integrableOn_congr_fun ?_ hm).mp hsub
    intro z _hz
    change (h (τ z) + k (τ z)) * J z - k (τ z) * J z = h (τ z) * J z
    ring
  exact hnonzero h hmean

/- When a form has been evaluated on the ordered tangent columns, its scalar
   coefficient is expressed with J rather than |J|. These substitutions
   preserve both the signed integral and its L¹ control on finite patches. -/
private theorem finite_patch_substitution {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (τ : Model 4 → Y) (J : Model 4 → ℝ)
    (F : Set (Model 4)) (hm : MeasurableSet F) (hn : ∀ z ∈ F, J z ≠ 0)
    (he : ∀ k : Y → ℝ,
      (∫ p in τ '' F, k p ∂μ) = ∫ z in F, k (τ z) * |J z|)
    (ht : ∀ h : Y → ℝ, IntegrableOn h (τ '' F) μ →
      IntegrableOn (fun z => h (τ z) * |J z|) F volume)
    (h : Y → ℝ) (hi : IntegrableOn h (τ '' F) μ) (g : Model 4 → ℝ) :
    ((∀ z ∈ F, h (τ z) * |J z| = g z) →
      IntegrableOn g F volume ∧
      (∫ p in τ '' F, h p ∂μ) = (∫ z in F, g z) ∧
      (∫ p in τ '' F, ‖h p‖ ∂μ) = ∫ z in F, ‖g z‖) ∧
    ((∀ z ∈ F, h (τ z) * J z = g z) →
      IntegrableOn (fun z => Real.sign (J z) * g z) F volume ∧
      IntegrableOn (fun z => ‖g z‖) F volume ∧
      (∫ p in τ '' F, h p ∂μ) = (∫ z in F, Real.sign (J z) * g z) ∧
      (∫ p in τ '' F, ‖h p‖ ∂μ) = ∫ z in F, ‖g z‖) := by
  have hval := ht h hi
  have hnorm := ht (fun p => ‖h p‖) hi.integrable.norm
  have hnsub (hk : ∀ z ∈ F, ‖h (τ z)‖ * |J z| = ‖g z‖) :
      IntegrableOn (fun z => ‖g z‖) F volume ∧
      (∫ p in τ '' F, ‖h p‖ ∂μ) = ∫ z in F, ‖g z‖ := by
    have heq : EqOn (fun z => ‖h (τ z)‖ * |J z|) (fun z => ‖g z‖) F := by
      intro z hz
      exact hk z hz
    exact ⟨(integrableOn_congr_fun heq hm).mp hnorm,
      (he (fun p => ‖h p‖)).trans (setIntegral_congr_fun hm heq)⟩
  constructor
  · intro hk
    have heq : EqOn (fun z => h (τ z) * |J z|) g F := by
      intro z hz
      exact hk z hz
    refine ⟨(integrableOn_congr_fun heq hm).mp hval,
      (he h).trans (setIntegral_congr_fun hm heq), ?_⟩
    have hkn (z : Model 4) (hz : z ∈ F) : ‖h (τ z)‖ * |J z| = ‖g z‖ := by
      rw [← hk z hz, norm_mul, Real.norm_of_nonneg (abs_nonneg (J z))]
    exact (hnsub hkn).2
  · intro hk
    have heq : EqOn (fun z => h (τ z) * |J z|)
        (fun z => Real.sign (J z) * g z) F := by
      intro z hz
      change h (τ z) * |J z| = Real.sign (J z) * g z
      rw [← hk z hz]
      rcases (hn z hz).lt_or_gt with hneg | hpos
      · rw [abs_of_neg hneg, Real.sign_of_neg hneg, neg_one_mul, mul_neg]
      · rw [abs_of_pos hpos, Real.sign_of_pos hpos, one_mul]
    have hkn (z : Model 4) (hz : z ∈ F) : ‖h (τ z)‖ * |J z| = ‖g z‖ := by
      rw [← hk z hz, norm_mul, Real.norm_eq_abs (J z)]
    obtain ⟨hni, hne⟩ := hnsub hkn
    exact ⟨(integrableOn_congr_fun heq hm).mp hval, hni,
      (he h).trans (setIntegral_congr_fun hm heq), hne⟩

theorem the_punctured_normal_chart_transports_absolute_volume_in_each_ordinary_chart :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (C : ASDGeometry.AdaptedNormalChart S.completion)
    (q₀ : ASDGeometry.Complement S.completion),
    let W := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
    let τ : Model 4 → ASDGeometry.Complement S.completion := fun z =>
      if h : z ∈ W then ASDGeometry.normalChartPoint S.completion C z h.1 h.2 else q₀
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun (z : Model 4) (i : Fin 4) => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    let M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates S.completion (τ z) (w z j)).ofLp i
    let V := fun z => ASDGeometry.volumeCoefficient S.completion S.metricData.metric (τ z)
    let J := fun z => V z * (M z).det
    let σ := fun p : ASDGeometry.Complement S.completion => C.chart.symm p.val
    S.GeometryConditions →
    (∀ z ∈ W, V z ≠ 0 ∧ (M z).det ≠ 0 ∧ 0 < |J z|) ∧
    ∀ b : ASDGeometry.Complement S.completion, ∀ A : Set (Model 4),
      IsOpen A → A ⊆ W → MapsTo τ A (extChartAt (𝓡 4) b).source →
      ∀ F : Set (Model 4), MeasurableSet F → F ⊆ A →
      letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
      MeasurableSet (τ '' F) ∧
      (∀ k : ASDGeometry.Complement S.completion → ℝ,
        (∫ p in τ '' F, k p ∂S.measure) = ∫ z in F, k (τ z) * |J z|) ∧
      (volume F < ⊤ → ∀ h : ASDGeometry.Complement S.completion → ℝ,
        IntegrableOn h (τ '' F) S.measure →
          IntegrableOn (fun z => h (τ z) * |J z|) F volume) ∧
      (volume F < ⊤ → ∀ h : ASDGeometry.Complement S.completion → ℝ,
        IntegrableOn h (τ '' F) S.measure → ∀ g : Model 4 → ℝ,
        ((∀ z ∈ F, h (τ z) * |J z| = g z) →
          IntegrableOn g F volume ∧
          (∫ p in τ '' F, h p ∂S.measure) = (∫ z in F, g z) ∧
          (∫ p in τ '' F, ‖h p‖ ∂S.measure) = ∫ z in F, ‖g z‖) ∧
        ((∀ z ∈ F, h (τ z) * J z = g z) →
          IntegrableOn (fun z => Real.sign (J z) * g z) F volume ∧
          IntegrableOn (fun z => ‖g z‖) F volume ∧
          (∫ p in τ '' F, h p ∂S.measure) = (∫ z in F, Real.sign (J z) * g z) ∧
          (∫ p in τ '' F, ‖h p‖ ∂S.measure) = ∫ z in F, ‖g z‖)) ∧
      (∀ k : ASDGeometry.Complement S.completion → ℝ,
        (∫ p in τ '' F, ‖k p‖ ∂S.measure) = ∫ z in F, ‖k (τ z) * |J z|‖) ∧
      (∀ k : ASDGeometry.Complement S.completion → ℝ, ∀ g : Model 4 → ℝ,
        (∀ z ∈ F, k (τ z) * |J z| = g z) →
        (∫ p in τ '' F, k p ∂S.measure) = ∫ z in F, g z) ∧
      (∀ g : Model 4 → ℝ,
        (∫ p in τ '' F, g (σ p) / |J (σ p)| ∂S.measure) = ∫ z in F, g z) ∧
      (∀ g : Model 4 → ℝ,
        (∫ p in τ '' F, g (σ p) / J (σ p) ∂S.measure) =
          ∫ z in F, Real.sign (J z) * g z) := by
  intro K d ν omega S C q₀ W τ E w M V J σ hg
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  obtain ⟨hjac, hmap⟩ :=
    the_punctured_normal_jacobian_has_the_actual_ambient_orientation_on_both_signs S C q₀ hg
  obtain ⟨_, _, hτ, _, hi, _, _, _, hl, _, _, _, _, _, _, _⟩ :=
    the_adapted_normal_chart_identifies_the_punctured_source_and_its_inverse_differential
      S.completion C q₀
  have hn (z : Model 4) (hz : z ∈ W) : J z ≠ 0 := (hjac z hz).2.2.2.1
  constructor
  · intro z hz
    exact ⟨(hjac z hz).2.1, (hjac z hz).2.2.1, abs_pos.mpr (hn z hz)⟩
  · intro b A ho hA hs F hm hf
    let e := extChartAt (𝓡 4) b
    let ρ := AdjointCoordinateDensity.density S.completion S.metricData.metric b
    have hdet (z : Model 4) (hz : z ∈ A) :
        |(fderiv ℝ (e ∘ τ) z).det| * ρ (e (τ z)) = |J z| := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchart⟩ :=
        hjac z (hA hz)
      exact (hchart b (hs hz)).2.2.1
    have hd : MDifferentiableOn 𝓘(ℝ, Model 4) (𝓡 4) τ A :=
      (hτ.mdifferentiableOn (by simp)).mono hA
    obtain ⟨himage, he⟩ := transport_in_patch S τ J b A F ho hd (hi.mono hA)
      hs hm hf (hmap b) hdet
    have hleft : LeftInvOn σ τ F := fun _ hz => hl (hA (hf hz))
    have hne : ∀ z ∈ F, J z ≠ 0 := fun z hz => hn z (hA (hf hz))
    have ht (hfin : volume F < ⊤) :=
      transfer_integrability S.measure τ σ (fun z => |J z|) F hm hfin
        hleft (fun z hz => abs_pos.mpr (hne z hz)) he
    refine ⟨himage, he, ht, ?_, absolute_tests S.measure τ σ J F hm hleft hne he⟩
    intro hfin
    exact finite_patch_substitution S.measure τ J F hm hne he (ht hfin)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (C : ASDGeometry.AdaptedNormalChart S.completion)
    (q₀ : ASDGeometry.Complement S.completion),
    let W := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
    let τ : Model 4 → ASDGeometry.Complement S.completion := fun z =>
      if h : z ∈ W then ASDGeometry.normalChartPoint S.completion C z h.1 h.2 else q₀
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun (z : Model 4) (i : Fin 4) => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    let M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates S.completion (τ z) (w z j)).ofLp i
    let V := fun z => ASDGeometry.volumeCoefficient S.completion S.metricData.metric (τ z)
    let J := fun z => V z * (M z).det
    let σ := fun p : ASDGeometry.Complement S.completion => C.chart.symm p.val
    S.GeometryConditions →
    (∀ z ∈ W, V z ≠ 0 ∧ (M z).det ≠ 0 ∧ 0 < |J z|) ∧
    ∀ b : ASDGeometry.Complement S.completion, ∀ A : Set (Model 4),
      IsOpen A → A ⊆ W → MapsTo τ A (extChartAt (𝓡 4) b).source →
      ∀ F : Set (Model 4), MeasurableSet F → F ⊆ A →
      letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
      MeasurableSet (τ '' F) ∧
      (∀ k : ASDGeometry.Complement S.completion → ℝ,
        (∫ p in τ '' F, k p ∂S.measure) = ∫ z in F, k (τ z) * |J z|) ∧
      (volume F < ⊤ → ∀ h : ASDGeometry.Complement S.completion → ℝ,
        IntegrableOn h (τ '' F) S.measure →
          IntegrableOn (fun z => h (τ z) * |J z|) F volume) ∧
      (volume F < ⊤ → ∀ h : ASDGeometry.Complement S.completion → ℝ,
        IntegrableOn h (τ '' F) S.measure → ∀ g : Model 4 → ℝ,
        ((∀ z ∈ F, h (τ z) * |J z| = g z) →
          IntegrableOn g F volume ∧
          (∫ p in τ '' F, h p ∂S.measure) = (∫ z in F, g z) ∧
          (∫ p in τ '' F, ‖h p‖ ∂S.measure) = ∫ z in F, ‖g z‖) ∧
        ((∀ z ∈ F, h (τ z) * J z = g z) →
          IntegrableOn (fun z => Real.sign (J z) * g z) F volume ∧
          IntegrableOn (fun z => ‖g z‖) F volume ∧
          (∫ p in τ '' F, h p ∂S.measure) = (∫ z in F, Real.sign (J z) * g z) ∧
          (∫ p in τ '' F, ‖h p‖ ∂S.measure) = ∫ z in F, ‖g z‖)) ∧
      (∀ k : ASDGeometry.Complement S.completion → ℝ,
        (∫ p in τ '' F, ‖k p‖ ∂S.measure) = ∫ z in F, ‖k (τ z) * |J z|‖) ∧
      (∀ k : ASDGeometry.Complement S.completion → ℝ, ∀ g : Model 4 → ℝ,
        (∀ z ∈ F, k (τ z) * |J z| = g z) →
        (∫ p in τ '' F, k p ∂S.measure) = ∫ z in F, g z) ∧
      (∀ g : Model 4 → ℝ,
        (∫ p in τ '' F, g (σ p) / |J (σ p)| ∂S.measure) = ∫ z in F, g z) ∧
      (∀ g : Model 4 → ℝ,
        (∫ p in τ '' F, g (σ p) / J (σ p) ∂S.measure) =
          ∫ z in F, Real.sign (J z) * g z) := the_punctured_normal_chart_transports_absolute_volume_in_each_ordinary_chart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePuncturedNormalChartTransportsAbsoluteVolumeInEachOrdinaryChart
