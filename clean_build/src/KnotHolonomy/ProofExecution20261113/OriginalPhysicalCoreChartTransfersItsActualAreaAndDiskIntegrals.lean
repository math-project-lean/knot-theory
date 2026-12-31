import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartHasItsTrueWithinJacobian

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold ENNReal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartHasItsTrueWithinJacobian

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartTransfersItsActualAreaAndDiskIntegrals

local notation "E" => Model 2

-- No regularity of the test is needed here. An embedding gives the reverse
-- implication for integrability even when the test is not measurable off the
-- image. Use the equality of restricted measures before composing the test.
section Transfer
variable {X Y : Type} [MeasurableSpace X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  (μ : Measure X) (ν : Measure Y) [Measure.IsAddHaarMeasure ν]
  (C : Set X) (U : Set Y) (ι : X → Y)
  (he : MeasurableEmbedding ι)
  (hm : Measure.map ι (μ.restrict C) = ν.restrict U)
  (f : Y → Y) (L : Y → Y →L[ℝ] Y)
  (hU : MeasurableSet U) (hi : InjOn f U)
  (hd : ∀ y ∈ U, HasFDerivWithinAt f (L y) U y)
  (q : X → Y) (J : X → ℝ)
  (hq : ∀ x, f (ι x) = q x)
  (hJ : ∀ x, (L (ι x)).det = J x)

include he hm hU hi hd hq hJ in
private theorem real_tests (g : Y → ℝ) :
    (IntegrableOn g (f '' U) ν ↔
      IntegrableOn (fun x => g (q x) * |J x|) C μ) ∧
    (∫ y in f '' U, g y ∂ν) = ∫ x in C, g (q x) * |J x| ∂μ := by
  let F := fun y => |(L y).det| • g (f y)
  let R := fun x => g (q x) * |J x|
  have hF : F ∘ ι = R := by
    funext x
    change |(L (ι x)).det| • g (f (ι x)) = g (q x) * |J x|
    rw [hq x, hJ x, smul_eq_mul, mul_comm]
  constructor
  · calc
      IntegrableOn g (f '' U) ν ↔ IntegrableOn F U ν :=
        integrableOn_image_iff_integrableOn_abs_det_fderiv_smul ν hU hd hi g
      _ ↔ Integrable F (Measure.map ι (μ.restrict C)) := by
        change Integrable F (ν.restrict U) ↔ _
        rw [hm]
      _ ↔ Integrable (F ∘ ι) (μ.restrict C) := he.integrable_map_iff
      _ ↔ IntegrableOn R C μ := by
        change _ ↔ Integrable R (μ.restrict C)
        rw [hF]
  · calc
      (∫ y in f '' U, g y ∂ν) = ∫ y in U, F y ∂ν :=
        integral_image_eq_integral_abs_det_fderiv_smul ν hU hd hi g
      _ = ∫ y, F y ∂Measure.map ι (μ.restrict C) := by rw [hm]
      _ = ∫ x in C, (F ∘ ι) x ∂μ := he.integral_map F
      _ = ∫ x in C, R x ∂μ := by rw [hF]

-- This version also transports infinite mass. In particular the area identity
-- below does not infer finiteness from a real integral whose default is zero.
include he hm hU hi hd hq hJ in
private theorem positive_tests (g : Y → ℝ≥0∞) :
    (∫⁻ y in f '' U, g y ∂ν) =
      ∫⁻ x in C, ENNReal.ofReal |J x| * g (q x) ∂μ := by
  let F := fun y => ENNReal.ofReal |(L y).det| * g (f y)
  have hF : F ∘ ι = fun x => ENNReal.ofReal |J x| * g (q x) := by
    funext x
    change ENNReal.ofReal |(L (ι x)).det| * g (f (ι x)) = _
    rw [hJ x, hq x]
  calc
    (∫⁻ y in f '' U, g y ∂ν) = ∫⁻ y in U, F y ∂ν :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul ν hU hd hi g
    _ = ∫⁻ y, F y ∂Measure.map ι (μ.restrict C) := by rw [hm]
    _ = ∫⁻ x in C, (F ∘ ι) x ∂μ := he.lintegral_map F
    _ = ∫⁻ x in C, ENNReal.ofReal |J x| * g (q x) ∂μ := by rw [hF]

include he hm hU hi hd hq hJ in
private theorem all_tests (B : Set Y) (hB : f '' U = B) :
    (∀ g : Y → ℝ,
      (IntegrableOn g B ν ↔ IntegrableOn (fun x => g (q x) * |J x|) C μ) ∧
      (∫ y in B, g y ∂ν) = ∫ x in C, g (q x) * |J x| ∂μ) ∧
    (∀ g : Y → ℝ≥0∞,
      (∫⁻ y in B, g y ∂ν) = ∫⁻ x in C, ENNReal.ofReal |J x| * g (q x) ∂μ) ∧
    ν B = (∫⁻ x in C, ENNReal.ofReal |J x| ∂μ) ∧
    ν.real B = (∫ x in C, |J x| ∂μ) ∧
    (ν B < (⊤ : ℝ≥0∞) ↔ IntegrableOn (fun x => |J x|) C μ) := by
  subst B
  have hr := real_tests μ ν C U ι he hm f L hU hi hd q J hq hJ
  have hp := positive_tests μ ν C U ι he hm f L hU hi hd q J hq hJ
  refine ⟨hr, hp, ?_, ?_, ?_⟩
  · simpa only [lintegral_one, Measure.restrict_apply_univ, mul_one] using
      hp (fun _ => 1)
  · simpa only [setIntegral_const, smul_eq_mul, mul_one, one_mul] using
      (hr (fun _ => 1)).2
  · simpa [integrableOn_const_iff] using (hr (fun _ => 1)).1

end Transfer

-- In product coordinates the determinant supplied by the within derivative is
-- a block determinant. Reduce it to the first factor before transferring any
-- integrability assertions. This avoids slicing a possibly nonintegrable test.
private theorem transfer_product
    {K : Representative} (d : ImmersedDisk K)
    (C : Set (PuncturedSource d)) (U B T : Set E)
    (q : PuncturedSource d → E) (τ : E → PuncturedSource d)
    (D : PuncturedSource d → E →L[ℝ] E)
    (ht : ∀ p : PuncturedSource d, τ p = p)
    (Φ : E × E → E × E)
    (hΦ : Φ = Prod.map (q ∘ τ) (id : E → E))
    (A : E × E → (E × E) →L[ℝ] (E × E))
    (hs : MeasurableSet (U ×ˢ T))
    (him : Φ '' (U ×ˢ T) = B ×ˢ T)
    (hi : InjOn Φ (U ×ˢ T))
    (hd : ∀ z ∈ U ×ˢ T, HasFDerivWithinAt Φ (A z) (U ×ˢ T) z)
    (hm : Measure.map (Prod.map (Subtype.val : PuncturedSource d → E)
      (id : E → E)) (((properSourceAreaMeasure d).prod volume).restrict (C ×ˢ T)) =
      volume.restrict (U ×ˢ T))
    (hdet : ∀ z, (A z).det = (D (τ z.1)).det) :
    let μ := (properSourceAreaMeasure d).prod (volume : Measure E)
    let Q := fun z : PuncturedSource d × E => (q z.1, z.2)
    let J := fun z : PuncturedSource d × E => (D z.1).det
    (∀ g : E × E → ℝ,
      (IntegrableOn g (B ×ˢ T) volume ↔
        IntegrableOn (fun z => g (Q z) * |J z|) (C ×ˢ T) μ) ∧
      (∫ w in B ×ˢ T, g w) = ∫ z in C ×ˢ T, g (Q z) * |J z| ∂μ) ∧
    (∀ g : E × E → ℝ≥0∞,
      (∫⁻ w in B ×ˢ T, g w) =
        ∫⁻ z in C ×ˢ T, ENNReal.ofReal |J z| * g (Q z) ∂μ) ∧
    volume (B ×ˢ T) = (∫⁻ z in C ×ˢ T, ENNReal.ofReal |J z| ∂μ) ∧
    volume.real (B ×ˢ T) = (∫ z in C ×ˢ T, |J z| ∂μ) ∧
    (volume (B ×ˢ T) < (⊤ : ℝ≥0∞) ↔ IntegrableOn (fun z => |J z|) (C ×ˢ T) μ) := by
  intro μ Q J
  let ι := Prod.map (Subtype.val : PuncturedSource d → E) (id : E → E)
  have he : MeasurableEmbedding ι :=
    (properSourceInclusion_measurableEmbedding d).prodMap MeasurableEmbedding.id
  have hq : ∀ z, Φ (ι z) = Q z := by
    intro z
    rw [hΦ]
    change (q (τ z.1.val), z.2) = (q z.1, z.2)
    rw [ht z.1]
  have hJ : ∀ z, (A (ι z)).det = J z := by
    intro z
    rw [hdet]
    change (D (τ z.1.val)).det = (D z.1).det
    rw [ht z.1]
  let _ : Measure.IsAddHaarMeasure (volume : Measure (E × E)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure E) (volume : Measure E)
  exact all_tests μ volume (C ×ˢ T) (U ×ˢ T) ι he hm Φ A hs hi hd
    Q J hq hJ (B ×ˢ T) him

/- Area, integrability and integration in a physical core chart and with a
second planar variable. Taking T to be the unit disk retains the actual
product measure and requires no integrability assumptions on individual fibers. -/
set_option maxHeartbeats 5000000 in
theorem physical_core_chart_transfers_its_actual_area_and_disk_integrals :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : Completion.Surface d) (p₀ : PuncturedSource d)
      (C : Set (PuncturedSource d)), MeasurableSet C → C ⊆ goodCorePatch d a →
    let e := CompletionOrientedNormalFrame.surfaceChart d a
    let q := e.symm ∘ Completion.surfaceCore d
    let τ := properSourceTotalization d p₀
    let θ := q ∘ τ
    let U := (Subtype.val : PuncturedSource d → Model 2) '' C
    let D := fun p : PuncturedSource d => (mvfderiv (𝓡∂ 2) q p).comp
      (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
    ∀ B : Set (Model 2), θ '' U = B →
    MeasurableSet B ∧ B = q '' C ∧ B ⊆ e.source ∧
    (volume B = 0 ↔ properSourceAreaMeasure d C = 0) ∧
    (∀ g : Model 2 → ℝ,
      (IntegrableOn g B volume ↔
        IntegrableOn (fun p => g (q p) * |(D p).det|) C (properSourceAreaMeasure d)) ∧
      (∫ y in B, g y) =
        ∫ p in C, g (q p) * |(D p).det| ∂properSourceAreaMeasure d) ∧
    (∀ g : Model 2 → ℝ≥0∞,
      (∫⁻ y in B, g y) =
        ∫⁻ p in C, ENNReal.ofReal |(D p).det| * g (q p) ∂properSourceAreaMeasure d) ∧
    volume B = (∫⁻ p in C, ENNReal.ofReal |(D p).det| ∂properSourceAreaMeasure d) ∧
    volume.real B = (∫ p in C, |(D p).det| ∂properSourceAreaMeasure d) ∧
    (volume B < (⊤ : ℝ≥0∞) ↔
      IntegrableOn (fun p => |(D p).det|) C (properSourceAreaMeasure d)) ∧
    ∀ T : Set (Model 2), MeasurableSet T →
      let μ := (properSourceAreaMeasure d).prod (volume : Measure (Model 2))
      MeasurableSet (B ×ˢ T) ∧
      (volume (B ×ˢ T) = 0 ↔ μ (C ×ˢ T) = 0) ∧
      (∀ g : Model 2 × Model 2 → ℝ,
        (IntegrableOn g (B ×ˢ T) volume ↔
          IntegrableOn (fun z => g (q z.1, z.2) * |(D z.1).det|) (C ×ˢ T) μ) ∧
        (∫ w in B ×ˢ T, g w) =
          ∫ z in C ×ˢ T, g (q z.1, z.2) * |(D z.1).det| ∂μ) ∧
      (∀ g : Model 2 × Model 2 → ℝ≥0∞,
        (∫⁻ w in B ×ˢ T, g w) =
          ∫⁻ z in C ×ˢ T, ENNReal.ofReal |(D z.1).det| * g (q z.1, z.2) ∂μ) ∧
      volume (B ×ˢ T) =
        (∫⁻ z in C ×ˢ T, ENNReal.ofReal |(D z.1).det| ∂μ) ∧
      volume.real (B ×ˢ T) = (∫ z in C ×ˢ T, |(D z.1).det| ∂μ) ∧
      (volume (B ×ˢ T) < (⊤ : ℝ≥0∞) ↔
        IntegrableOn (fun z => |(D z.1).det|) (C ×ˢ T) μ) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  dsimp only
  intro a p₀ C hC hc B hB
  let e := CompletionOrientedNormalFrame.surfaceChart d a
  let q := e.symm ∘ Completion.surfaceCore d
  let τ := properSourceTotalization d p₀
  let θ := q ∘ τ
  let ι := (Subtype.val : PuncturedSource d → E)
  let U := ι '' C
  let D := fun p : PuncturedSource d => (mvfderiv (𝓡∂ 2) q p).comp
    (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
  obtain ⟨hU, _, _, him, hs, _, hi, _, hd, hmeas, _, _, _, hn, hm, _, hprod⟩ :=
    physical_core_chart_has_its_true_within_jacobian d a p₀ C hC hc
  have he : MeasurableEmbedding ι := properSourceInclusion_measurableEmbedding d
  have ht : ∀ p : PuncturedSource d, τ (ι p) = p :=
    properSourceTotalization_coe d p₀
  have hq : ∀ p, θ (ι p) = q p :=
    fun p => congrArg q (ht p)
  have hJ : ∀ p, (D (τ (ι p))).det = (D p).det :=
    fun p => congrArg (fun r => (D r).det) (ht p)
  have hmb : MeasurableSet B := by rw [← hB]; exact hmeas
  have hsub : B ⊆ e.source := by rw [← hB]; exact hs
  have hnull : volume B = 0 ↔ properSourceAreaMeasure d C = 0 := by
    rw [← hB]
    exact hn
  have himB : B = q '' C := hB.symm.trans him
  obtain ⟨hr, hp, hmass, hreal, hfin⟩ :=
    all_tests (properSourceAreaMeasure d) volume C U ι he hm θ
      (fun x => D (τ x)) hU hi hd q (fun p => (D p).det) hq hJ B hB
  refine ⟨hmb, himB, hsub, hnull, hr, hp, hmass, hreal, hfin, ?_⟩
  intro T hT
  let Φ := Prod.map θ (id : E → E)
  let A := fun z : E × E => (D (τ z.1)).prodMap (ContinuousLinearMap.id ℝ E)
  obtain ⟨hUT, hEq, hInj, hDer, _, hzero, hMap, _, hDet⟩ := hprod T hT
  have htarget : Φ '' (U ×ˢ T) = B ×ˢ T :=
    hEq.trans (congrArg (fun s => s ×ˢ T) hB)
  have hzeroB : volume (B ×ˢ T) = 0 ↔
      ((properSourceAreaMeasure d).prod (volume : Measure E)) (C ×ˢ T) = 0 := by
    rw [← hB]
    exact hzero
  exact ⟨hmb.prod hT, hzeroB, transfer_product d C U B T q τ D ht Φ rfl A
    hUT htarget hInj hDer hMap hDet⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : Completion.Surface d) (p₀ : PuncturedSource d)
      (C : Set (PuncturedSource d)), MeasurableSet C → C ⊆ goodCorePatch d a →
    let e := CompletionOrientedNormalFrame.surfaceChart d a
    let q := e.symm ∘ Completion.surfaceCore d
    let τ := properSourceTotalization d p₀
    let θ := q ∘ τ
    let U := (Subtype.val : PuncturedSource d → Model 2) '' C
    let D := fun p : PuncturedSource d => (mvfderiv (𝓡∂ 2) q p).comp
      (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
    ∀ B : Set (Model 2), θ '' U = B →
    MeasurableSet B ∧ B = q '' C ∧ B ⊆ e.source ∧
    (volume B = 0 ↔ properSourceAreaMeasure d C = 0) ∧
    (∀ g : Model 2 → ℝ,
      (IntegrableOn g B volume ↔
        IntegrableOn (fun p => g (q p) * |(D p).det|) C (properSourceAreaMeasure d)) ∧
      (∫ y in B, g y) =
        ∫ p in C, g (q p) * |(D p).det| ∂properSourceAreaMeasure d) ∧
    (∀ g : Model 2 → ℝ≥0∞,
      (∫⁻ y in B, g y) =
        ∫⁻ p in C, ENNReal.ofReal |(D p).det| * g (q p) ∂properSourceAreaMeasure d) ∧
    volume B = (∫⁻ p in C, ENNReal.ofReal |(D p).det| ∂properSourceAreaMeasure d) ∧
    volume.real B = (∫ p in C, |(D p).det| ∂properSourceAreaMeasure d) ∧
    (volume B < (⊤ : ℝ≥0∞) ↔
      IntegrableOn (fun p => |(D p).det|) C (properSourceAreaMeasure d)) ∧
    ∀ T : Set (Model 2), MeasurableSet T →
      let μ := (properSourceAreaMeasure d).prod (volume : Measure (Model 2))
      MeasurableSet (B ×ˢ T) ∧
      (volume (B ×ˢ T) = 0 ↔ μ (C ×ˢ T) = 0) ∧
      (∀ g : Model 2 × Model 2 → ℝ,
        (IntegrableOn g (B ×ˢ T) volume ↔
          IntegrableOn (fun z => g (q z.1, z.2) * |(D z.1).det|) (C ×ˢ T) μ) ∧
        (∫ w in B ×ˢ T, g w) =
          ∫ z in C ×ˢ T, g (q z.1, z.2) * |(D z.1).det| ∂μ) ∧
      (∀ g : Model 2 × Model 2 → ℝ≥0∞,
        (∫⁻ w in B ×ˢ T, g w) =
          ∫⁻ z in C ×ˢ T, ENNReal.ofReal |(D z.1).det| * g (q z.1, z.2) ∂μ) ∧
      volume (B ×ˢ T) =
        (∫⁻ z in C ×ˢ T, ENNReal.ofReal |(D z.1).det| ∂μ) ∧
      volume.real (B ×ˢ T) = (∫ z in C ×ˢ T, |(D z.1).det| ∂μ) ∧
      (volume (B ×ˢ T) < (⊤ : ℝ≥0∞) ↔
        IntegrableOn (fun z => |(D z.1).det|) (C ×ˢ T) μ) := physical_core_chart_transfers_its_actual_area_and_disk_integrals

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartTransfersItsActualAreaAndDiskIntegrals
