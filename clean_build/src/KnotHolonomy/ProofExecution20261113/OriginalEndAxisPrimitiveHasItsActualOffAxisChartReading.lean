import KnotHolonomy.ProofExecution20261113.OriginalAxisCoverOffAxisHasItsActualSmoothLocalSheet
import KnotHolonomy.ProofExecution20261113.OriginalEndWeakAxisKernelHasItsActualPhysicalLocalPrimitive

noncomputable section
open Set Filter Function Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration ReferenceConnection

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndAxisPrimitiveHasItsActualOffAxisChartReading

def ExpectedWholeB2446 : Prop :=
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
    ∀ (c : Circle) (R : ℝ), 0 < R → R ≤ innerRadius K →
      let A := tubeArclengthSpatialChart K c
      let W := tubeArclengthSpatialRegion K c R
      let Φ := fun z : E => tubeMap K (tubeSourceCover n (A.symm z))
      ∀ (O B : Set E), B ⊆ O → O ⊆ W → IsOpen B →
        let ν := m.restrict O
        ∀ (v : Lp E 2 μ) (u : Lp E 2 ν) (prim : S3 → ℝ)
          (off : ∀ z ∈ O, (A.symm z).2 ≠ 0 → Φ z ∉ range K),
          ContinuousOn prim (Φ '' B) →
          (∀ᵐ z ∂ν, ∀ (hz : z ∈ O) (hnz : (A.symm z).2 ≠ 0),
            let q : P := ⟨Φ z,off z hz hnz⟩
            let L := (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse.comp
              ((mfderiv 𝓘(ℝ,E) (𝓡 3) Φ z).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
            ∀ i : Fin 3, u z i = ∑ j : Fin 3, v q j * g.tensor q (L (basis i)) (e q j)) →
          (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
            ∀ i : Fin 3,
              Integrable (fun z => prim (Φ z) * D i φ z) ν ∧
              Integrable (fun z => u z i * φ z) ν ∧
              (∫ z, prim (Φ z) * D i φ z ∂ν) = -(∫ z, u z i * φ z ∂ν)) →
          ∀ q : P, q.val ∈ Φ '' B →
            ∃ C : OpenPartialHomeomorph E P,
              q ∈ C.target ∧ C.source ⊆ B ∧ C.target ⊆ {p : P | p.val ∈ Φ '' B} ∧
              ContMDiffOn 𝓘(ℝ,E) (𝓡 3) ∞ C C.source ∧
              ContMDiffOn (𝓡 3) 𝓘(ℝ,E) ∞ C.symm C.target ∧
              ContinuousOn (fun p : P => prim p.val) C.target ∧
              let ν' := m.restrict C.source
              ∃ uc : Lp E 2 ν',
                (∀ᵐ z ∂ν', ∀ i : Fin 3,
                  uc z i = ∑ j : Fin 3, v (C z) j * g.tensor (C z) (J C z (basis i)) (e (C z) j)) ∧
                ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ C.source →
                  ∀ i : Fin 3,
                    Integrable (fun z => prim (C z).val * D i φ z) ν' ∧
                    Integrable (fun z => uc z i * φ z) ν' ∧
                    (∫ z, prim (C z).val * D i φ z ∂ν') = -(∫ z, uc z i * φ z ∂ν')


private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem dependent_read_eq {P : Type} {V : P → Type} {p q : P}
    (hpq : p = q) {v : V p} {w : V q} (hvw : HEq v w) (read : (a : P) → V a → ℝ) :
    read p v = read q w := by
  cases hpq
  cases hvw
  rfl

private theorem integral_restrict_eq_of_zero_off {μ : Measure E3} {S : Set E3}
    (hS : MeasurableSet S) {f : E3 → ℝ} (hf : ∀ z ∉ S, f z = 0) :
    (∫ z, f z ∂μ.restrict S) = ∫ z, f z ∂μ := by
  rw [← integral_indicator hS]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hf z hz]

/-- The same descended axis primitive has its given weak rows on a genuine off-axis sheet. -/
theorem the_original_end_axis_primitive_has_its_actual_off_axis_chart_reading
    : ExpectedWholeB2446 := by
  intro K n hnPos hn P E μ m g e basis D J c R hR hInner A W Φ O B hBO hOW hB ν
    v u prim off hPrim hRead hWeak q hq
  obtain ⟨a, ha, haq⟩ := hq
  have haOff : (A.symm a).2 ≠ 0 := by
    intro haZero
    apply q.property
    rw [← haq]
    refine ⟨(A.symm a).1, ?_⟩
    have hCoverZero : tubeSourceCover n (A.symm a) = ((A.symm a).1, 0) := by
      refine Prod.ext rfl ?_
      change NormalCone.coverMap n (A.symm a).2 = 0
      apply norm_eq_zero.mp
      rw [NormalCone.coverMap_norm, haZero, norm_zero]
    change K (A.symm a).1 = tubeMap K (tubeSourceCover n (A.symm a))
    rw [hCoverZero, tubeMap_zero]
  obtain ⟨C, haSource, hCSub, hC, hCInv, hSheet⟩ :=
    OriginalAxisCoverOffAxisHasItsActualSmoothLocalSheet.the_same_original_axis_cover_off_axis_has_its_actual_smooth_local_sheet
      K n hnPos hn c R hR hInner B hB (hBO.trans hOW) a ha haOff
  have hSource : C.source ⊆ B := hCSub.trans inter_subset_left
  have hSourceO : C.source ⊆ O := hSource.trans hBO
  have hPoint (z : E) (hz : z ∈ C.source) : (C z).val = Φ z := by
    obtain ⟨_, heq, _⟩ := hSheet z hz
    exact congrArg Subtype.val heq
  have hqTarget : q ∈ C.target := by
    have haPoint : C a = q := Subtype.ext ((hPoint a haSource).trans haq)
    exact haPoint ▸ C.map_source haSource
  have hTarget : C.target ⊆ {p : P | p.val ∈ Φ '' B} := by
    intro p hp
    have hpSource := C.map_target hp
    exact ⟨C.symm p, hSource hpSource,
      (hPoint _ hpSource).symm.trans (congrArg Subtype.val (C.right_inv hp))⟩
  have hPrimC : ContinuousOn (fun p : P => prim p.val) C.target :=
    hPrim.comp continuous_subtype_val.continuousOn hTarget
  refine ⟨C, hqTarget, hSource, hTarget, hC, hCInv, hPrimC, ?_⟩
  let ν' := m.restrict C.source
  have hMeasure : ν.restrict C.source = ν' := Measure.restrict_restrict_of_subset hSourceO
  have hMeasureLe : ν' ≤ ν := Measure.restrict_mono_set m hSourceO
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hRestrict : ∃ uc : Lp E 2 ν', ⇑uc =ᵐ[ν'] ⇑u := by
    rw [← hMeasure]
    exact ⟨LpToLpRestrictCLM E E ℝ ν 2 C.source u, LpToLpRestrictCLM_coeFn ℝ C.source u⟩
  obtain ⟨uc, huc⟩ := hRestrict
  refine ⟨uc, ?_, ?_⟩
  · have hReadRestricted := ae_mono hMeasureLe hRead
    filter_upwards [ae_restrict_mem C.open_source.measurableSet (μ := m), hReadRestricted, huc]
      with z hz hReadZ hSame
    intro i
    have hOffZ : (A.symm z).2 ≠ 0 := (hCSub hz).2
    obtain ⟨hzOff, hEq, hDer⟩ := hSheet z hz
    rw [show uc z i = u z i from congrArg (fun a : E => a i) hSame,
      hReadZ (hSourceO hz) hOffZ i]
    apply Finset.sum_congr rfl
    intro j _
    exact (dependent_read_eq (V := fun p : P => TangentSpace (𝓡 3) p)
      hEq (hDer (basis i)) (fun p ξ => v p j * g.tensor p ξ (e p j))).symm
  · intro φ hφ hφc hφSub i
    obtain ⟨hL, hR, hIBP⟩ := hWeak φ hφ hφc (hφSub.trans hSource) i
    have hLRead : (fun z => prim (C z).val * D i φ z) =ᵐ[ν'] fun z => prim (Φ z) * D i φ z := by
      filter_upwards [ae_restrict_mem C.open_source.measurableSet (μ := m)] with z hz
      exact congrArg (fun p => prim p * D i φ z) (hPoint z hz)
    have hRRead : (fun z => uc z i * φ z) =ᵐ[ν'] fun z => u z i * φ z :=
      huc.mono fun z hz => congrArg (fun w : E => w i * φ z) hz
    refine ⟨(hL.mono_measure hMeasureLe).congr hLRead.symm,
      (hR.mono_measure hMeasureLe).congr hRRead.symm, ?_⟩
    have hSupportD : tsupport (D i φ) ⊆ C.source :=
      (tsupport_fderiv_apply_subset ℝ (basis i)).trans hφSub
    have hZeroL (z : E) (hz : z ∉ C.source) : prim (Φ z) * D i φ z = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun hz' => hz (hSupportD hz')), mul_zero]
    have hZeroR (z : E) (hz : z ∉ C.source) : u z i * φ z = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun hz' => hz (hφSub hz')), mul_zero]
    have hS := C.open_source.measurableSet
    have hRestrictL : (∫ z, prim (Φ z) * D i φ z ∂ν') = ∫ z, prim (Φ z) * D i φ z ∂ν := by
      rw [← hMeasure]
      exact integral_restrict_eq_of_zero_off hS hZeroL
    have hRestrictR : (∫ z, u z i * φ z ∂ν') = ∫ z, u z i * φ z ∂ν := by
      rw [← hMeasure]
      exact integral_restrict_eq_of_zero_off hS hZeroR
    rw [integral_congr_ae hLRead, integral_congr_ae hRRead, hRestrictL, hRestrictR]
    exact hIBP

end KnotHolonomy.ProofExecution20261113.OriginalEndAxisPrimitiveHasItsActualOffAxisChartReading
