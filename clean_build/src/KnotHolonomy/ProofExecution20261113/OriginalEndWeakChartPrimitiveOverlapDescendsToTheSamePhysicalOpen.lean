import KnotHolonomy.ProofExecution20261113.OriginalEndPhysicalChartPrimitivesHaveTheirActualLocalConstantDifference

noncomputable section
open Set Filter Function Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration ReferenceConnection

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndWeakChartPrimitiveOverlapDescendsToTheSamePhysicalOpen

def ExpectedWholeB2441 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    let m := (volume : Measure E)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let basis := EuclideanSpace.basisFun (Fin 3) ℝ
    let D := fun (i : Fin 3) (f : E → ℝ) (z : E) => fderiv ℝ f z (basis i)
    let J := fun (p : E → P) (z v : E) =>
      mfderiv 𝓘(ℝ,E) (𝓡 3) p z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
    ∀ (v : Lp E 2 μ) (p : P) (f₁ f₂ : P → ℝ)
      (C₁ C₂ : OpenPartialHomeomorph E P),
      let IsActual (f : P → ℝ) (C : OpenPartialHomeomorph E P) :=
        let ν := m.restrict C.source
        p ∈ C.target ∧
        ContMDiffOn 𝓘(ℝ,E) (𝓡 3) ∞ C C.source ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ,E) ∞ C.symm C.target ∧
        ContinuousOn f C.target ∧
        ∃ u : Lp E 2 ν,
          (∀ᵐ z ∂ν, ∀ i : Fin 3,
            u z i = ∑ j : Fin 3, v (C z) j * g.tensor (C z) (J C z (basis i)) (e (C z) j)) ∧
          ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ C.source →
            ∀ i : Fin 3,
              Integrable (fun z => f (C z) * D i φ z) ν ∧
              Integrable (fun z => u z i * φ z) ν ∧
              (∫ z, f (C z) * D i φ z ∂ν) = -(∫ z, u z i * φ z ∂ν)
      IsActual f₁ C₁ → IsActual f₂ C₂ →
        ∃ (U : Set P) (c : ℝ), IsOpen U ∧ p ∈ U ∧ U ⊆ C₁.target ∩ C₂.target ∧
          ∀ q ∈ U, f₂ q - f₁ q = c

private abbrev Coordinates := EuclideanSpace ℝ (Fin 3)
private abbrev spatialVolume : Measure Coordinates := volume

private def partialRead (i : Fin 3) (φ : Coordinates → ℝ) (x : Coordinates) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i)

private def WeakTests (S : Set Coordinates) (F : Coordinates → ℝ)
    (u : Lp Coordinates 2 (spatialVolume.restrict S)) : Prop :=
  ∀ φ : Coordinates → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
    ∀ i : Fin 3,
      Integrable (fun x => F x * partialRead i φ x) (spatialVolume.restrict S) ∧
      Integrable (fun x => u x i * φ x) (spatialVolume.restrict S) ∧
      (∫ x, F x * partialRead i φ x ∂spatialVolume.restrict S) =
        -(∫ x, u x i * φ x ∂spatialVolume.restrict S)

private theorem gradient_restrict_readback {ν η : Measure Coordinates}
    (u : Lp Coordinates 2 ν) (S : Set Coordinates) (h : ν.restrict S = η) :
    ∃ uS : Lp Coordinates 2 η, ⇑uS =ᵐ[η] ⇑u := by
  subst η
  exact ⟨LpToLpRestrictCLM Coordinates Coordinates ℝ ν 2 S u, LpToLpRestrictCLM_coeFn ℝ S u⟩

private theorem integral_restrict_of_zero_off {S : Set Coordinates} (hS : MeasurableSet S)
    (ν : Measure Coordinates) (g : Coordinates → ℝ) (hZero : ∀ x ∉ S, g x = 0) :
    (∫ x, g x ∂ν.restrict S) = ∫ x, g x ∂ν := by
  rw [← integral_indicator hS]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hZero x hx]

private theorem restrict_readback_and_weak_tests {S V : Set Coordinates}
    (hS : MeasurableSet S) (hSV : S ⊆ V)
    (F : Coordinates → ℝ) (read : Coordinates → Fin 3 → ℝ)
    (u : Lp Coordinates 2 (spatialVolume.restrict V))
    (hRead : ∀ᵐ x ∂spatialVolume.restrict V, ∀ i, u x i = read x i)
    (hWeak : WeakTests V F u) :
    ∃ uS : Lp Coordinates 2 (spatialVolume.restrict S),
      (∀ᵐ x ∂spatialVolume.restrict S, ∀ i, uS x i = read x i) ∧ WeakTests S F uS := by
  have hMeasure : (spatialVolume.restrict V).restrict S = spatialVolume.restrict S :=
    Measure.restrict_restrict_of_subset hSV
  have hLe : spatialVolume.restrict S ≤ spatialVolume.restrict V :=
    Measure.restrict_mono hSV le_rfl
  obtain ⟨uS, huS⟩ := gradient_restrict_readback u S hMeasure
  refine ⟨uS, ?_, ?_⟩
  · filter_upwards [huS, hRead.filter_mono (ae_mono hLe)] with x hx hReadx
    exact fun i => (congrArg (fun w : Coordinates => w i) hx).trans (hReadx i)
  · intro φ hφ hφc hφS i
    obtain ⟨hF, hU, hPair⟩ := hWeak φ hφ hφc (hφS.trans hSV) i
    have hEq : (fun x => uS x i * φ x) =ᵐ[spatialVolume.restrict S]
        (fun x => u x i * φ x) :=
      huS.mono fun x hx => congrArg (fun w : Coordinates => w i * φ x) hx
    have hZeroF (x : Coordinates) (hx : x ∉ S) : F x * partialRead i φ x = 0 := by
      have hOutside : x ∉ tsupport φ := fun ht => hx (hφS ht)
      simp [partialRead, fderiv_of_notMem_tsupport ℝ hOutside]
    have hZeroU (x : Coordinates) (hx : x ∉ S) : u x i * φ x = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hφS ht)), mul_zero]
    refine ⟨hF.mono_measure hLe, (hU.mono_measure hLe).congr hEq.symm, ?_⟩
    rw [integral_congr_ae hEq, ← hMeasure, integral_restrict_of_zero_off hS _ _ hZeroF,
      integral_restrict_of_zero_off hS _ _ hZeroU]
    exact hPair

set_option maxHeartbeats 9000000 in
theorem the_original_end_weak_chart_primitive_overlap_descends_to_the_same_physical_open :
    ExpectedWholeB2441 := by
  classical
  intro K n hnPos hn P E μ m g e basis D J v p f₁ f₂ C₁ C₂ IsActual h₁ h₂
  obtain ⟨hp₁, hC₁, hC₁inv, hf₁, u₁, hu₁, hWeak₁⟩ := h₁
  obtain ⟨hp₂, hC₂, hC₂inv, hf₂, u₂, hu₂, hWeak₂⟩ := h₂
  let T := C₁.trans C₂.symm
  let a := C₁.symm p
  let b := C₂.symm p
  have hSource : T.source = C₁.source ∩ C₁ ⁻¹' C₂.target :=
    OpenPartialHomeomorph.trans_source _ _
  have hTarget : T.target = C₂.source ∩ C₂ ⁻¹' C₁.target :=
    OpenPartialHomeomorph.trans_target _ _
  have hTsource₁ : T.source ⊆ C₁.source := fun _ hx => (hSource ▸ hx).1
  have hTsource₂ : MapsTo C₁ T.source C₂.target := fun _ hx => (hSource ▸ hx).2
  have hTtarget₂ : T.target ⊆ C₂.source := fun _ hx => (hTarget ▸ hx).1
  have hTtarget₁ : MapsTo C₂ T.target C₁.target := fun _ hx => (hTarget ▸ hx).2
  have hT : ContDiffOn ℝ ∞ T T.source := by
    apply contMDiffOn_iff_contDiffOn.mp
    change ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ((C₂.symm : P → E) ∘ (C₁ : E → P)) T.source
    exact hC₂inv.comp (hC₁.mono hTsource₁) hTsource₂
  have hInv : ContDiffOn ℝ ∞ T.symm T.target := by
    apply contMDiffOn_iff_contDiffOn.mp
    change ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ((C₁.symm : P → E) ∘ (C₂ : E → P)) T.target
    exact hC₁inv.comp (hC₂.mono hTtarget₂) hTtarget₁
  have haT : a ∈ T.source := by
    rw [hSource]
    exact ⟨C₁.map_target hp₁, show C₁ a ∈ C₂.target from (C₁.right_inv hp₁).symm ▸ hp₂⟩
  have haImage : T a = b := by
    change C₂.symm (C₁ a) = b
    rw [show C₁ a = p from C₁.right_inv hp₁]
  have hbT : b ∈ T.target := haImage ▸ T.map_source haT
  have hb₂ : b ∈ C₂.source := C₂.map_target hp₂
  obtain ⟨δ, hδ, hδSub⟩ :=
    Metric.isOpen_iff.mp (T.open_target.inter C₂.open_source) b ⟨hbT, hb₂⟩
  let O := Metric.ball b (δ / 2)
  let W := T.source ∩ T ⁻¹' O
  have hOOpen : IsOpen O := Metric.isOpen_ball
  have hOsub : O ⊆ T.target ∩ C₂.source :=
    (Metric.ball_subset_ball (half_le_self hδ.le)).trans hδSub
  have hOT : O ⊆ T.target := hOsub.trans inter_subset_left
  have hO₂ : O ⊆ C₂.source := hOsub.trans inter_subset_right
  have hWOpen : IsOpen W := T.isOpen_inter_preimage hOOpen
  have hWT : W ⊆ T.source := inter_subset_left
  have hW₁ : W ⊆ C₁.source := hWT.trans hTsource₁
  have hMaps : MapsTo T W O := fun _ hx => hx.2
  have haW : a ∈ W := ⟨haT, show T a ∈ O from haImage.symm ▸ Metric.mem_ball_self (half_pos hδ)⟩
  have hOCompact : IsCompact (closure O) :=
    (isCompact_closedBall b (δ / 2)).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
  have hEq : EqOn ((C₂ : E → P) ∘ (T : E → E)) C₁ W := by
    intro z hz
    change C₂ (C₂.symm (C₁ z)) = C₁ z
    exact C₂.right_inv (hTsource₂ (hWT hz))
  let F₁ : E → ℝ := fun z => f₁ (C₁ z)
  let F₂ : E → ℝ := fun z => f₂ (C₂ z)
  have hF₁ : ContinuousOn F₁ W := hf₁.comp (C₁.continuousOn.mono hW₁) (C₁.mapsTo.mono_left hW₁)
  have hF₂ : ContinuousOn F₂ O := hf₂.comp (C₂.continuousOn.mono hO₂) (C₂.mapsTo.mono_left hO₂)
  obtain ⟨uW, huW, hWW⟩ :=
    restrict_readback_and_weak_tests hWOpen.measurableSet hW₁ F₁ _ u₁ hu₁ hWeak₁
  obtain ⟨uO, huO, hWO⟩ :=
    restrict_readback_and_weak_tests hOOpen.measurableSet hO₂ F₂ _ u₂ hu₂ hWeak₂
  obtain ⟨r, c, hr, hClosed, hc⟩ :=
    OriginalEndPhysicalChartPrimitivesHaveTheirActualLocalConstantDifference.the_original_end_physical_chart_primitives_have_their_actual_local_constant_difference
      K n hnPos hn T hT hInv W O hWOpen hOOpen hWT hOT hMaps C₁ C₂
      (hC₁.mono hW₁) (hC₂.mono hO₂) hEq v uW uO huW huO F₁ F₂ hF₁ hF₂ hWW hWO hOCompact a haW
  let B := Metric.ball a r
  let U := C₁ '' B
  have hBW : B ⊆ W := Metric.ball_subset_closedBall.trans hClosed
  refine ⟨U, c, C₁.isOpen_image_of_subset_source Metric.isOpen_ball (hBW.trans hW₁),
    ⟨a, Metric.mem_ball_self hr, C₁.right_inv hp₁⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨C₁.map_source (hW₁ (hBW hz)), hTsource₂ (hWT (hBW hz))⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hzEq : C₂ (T z) = C₁ z := hEq (hBW hz)
    simpa only [F₁, F₂, hzEq] using hc z hz

end KnotHolonomy.ProofExecution20261113.OriginalEndWeakChartPrimitiveOverlapDescendsToTheSamePhysicalOpen
