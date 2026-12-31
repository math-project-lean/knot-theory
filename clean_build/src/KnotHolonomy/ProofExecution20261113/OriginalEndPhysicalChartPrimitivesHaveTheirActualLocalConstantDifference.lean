import KnotHolonomy.ProofExecution20261113.OriginalEndOverlapReadbacksKeepTheirActualCovector
import KnotHolonomy.ProofExecution20261113.SpatialWeakGradientsPullBackThroughTheirActualSmoothChart
import KnotHolonomy.ProofExecution20261113.SpatialContinuousWeakPrimitivesHaveTheirActualConstantDifference

noncomputable section
open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration ReferenceConnection

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndPhysicalChartPrimitivesHaveTheirActualLocalConstantDifference

def ExpectedWholeB2434 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    let m := (volume : Measure E)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let basis := EuclideanSpace.basisFun (Fin 3) ℝ
    let D := fun (i : Fin 3) (f : E → ℝ) (z : E) => fderiv ℝ f z (basis i)
    let J := fun (p : E → P) (z v : E) =>
      mfderiv 𝓘(ℝ,E) (𝓡 3) p z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
    ∀ (T : OpenPartialHomeomorph E E),
      ContDiffOn ℝ ∞ T T.source → ContDiffOn ℝ ∞ T.symm T.target →
      ∀ (W O : Set E), IsOpen W → IsOpen O → W ⊆ T.source → O ⊆ T.target →
        MapsTo T W O →
        ∀ (p₁ p₂ : E → P),
          ContMDiffOn 𝓘(ℝ,E) (𝓡 3) ∞ p₁ W →
          ContMDiffOn 𝓘(ℝ,E) (𝓡 3) ∞ p₂ O →
          EqOn (p₂ ∘ T) p₁ W →
          let ν₁ := m.restrict W
          let ν₂ := m.restrict O
          ∀ (v : Lp E 2 μ) (u₁ : Lp E 2 ν₁) (u₂ : Lp E 2 ν₂),
            (∀ᵐ z ∂ν₁, ∀ i : Fin 3, u₁ z i =
              ∑ j : Fin 3, v (p₁ z) j * g.tensor (p₁ z) (J p₁ z (basis i)) (e (p₁ z) j)) →
            (∀ᵐ z ∂ν₂, ∀ i : Fin 3, u₂ z i =
              ∑ j : Fin 3, v (p₂ z) j * g.tensor (p₂ z) (J p₂ z (basis i)) (e (p₂ z) j)) →
            ∀ (f₁ f₂ : E → ℝ), ContinuousOn f₁ W → ContinuousOn f₂ O →
              (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
                ∀ i : Fin 3,
                  Integrable (fun z => f₁ z * D i φ z) ν₁ ∧
                  Integrable (fun z => u₁ z i * φ z) ν₁ ∧
                  (∫ z, f₁ z * D i φ z ∂ν₁) = -(∫ z, u₁ z i * φ z ∂ν₁)) →
              (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
                ∀ i : Fin 3,
                  Integrable (fun z => f₂ z * D i φ z) ν₂ ∧
                  Integrable (fun z => u₂ z i * φ z) ν₂ ∧
                  (∫ z, f₂ z * D i φ z ∂ν₂) = -(∫ z, u₂ z i * φ z ∂ν₂)) →
              IsCompact (closure O) →
              ∀ a ∈ W,
                ∃ (r c : ℝ), 0 < r ∧ Metric.closedBall a r ⊆ W ∧
                  ∀ z ∈ Metric.ball a r, f₂ (T z) - f₁ z = c

private abbrev Coordinates := EuclideanSpace ℝ (Fin 3)
private abbrev spatialVolume : Measure Coordinates := volume

private def partialRead (i : Fin 3) (φ : Coordinates → ℝ) (x : Coordinates) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i)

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

private theorem weak_pair_on_smaller_set {S V : Set Coordinates} (hS : MeasurableSet S)
    (hSV : S ⊆ V) (f g : Coordinates → ℝ) (i : Fin 3) (φ : Coordinates → ℝ)
    (hφ : tsupport φ ⊆ S)
    (hPair : (∫ x, f x * partialRead i φ x ∂spatialVolume.restrict V) =
      -(∫ x, g x * φ x ∂spatialVolume.restrict V)) :
    (∫ x, f x * partialRead i φ x ∂spatialVolume.restrict S) =
      -(∫ x, g x * φ x ∂spatialVolume.restrict S) := by
  have hf (x : Coordinates) (hx : x ∉ S) : f x * partialRead i φ x = 0 := by
    have hOutside : x ∉ tsupport φ := fun ht => hx (hφ ht)
    simp [partialRead, fderiv_of_notMem_tsupport ℝ hOutside]
  have hg (x : Coordinates) (hx : x ∉ S) : g x * φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hφ ht)), mul_zero]
  rw [← Measure.restrict_restrict_of_subset (μ := spatialVolume) hSV,
    integral_restrict_of_zero_off hS _ _ hf, integral_restrict_of_zero_off hS _ _ hg]
  exact hPair

private theorem continuous_on_closed_ball_memLp {a : Coordinates} {r : ℝ} {f : Coordinates → ℝ}
    (hf : ContinuousOn f (Metric.closedBall a r)) :
    MemLp f 2 (spatialVolume.restrict (Metric.ball a r)) := by
  let B := Metric.ball a r
  have hMeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hSub : B ⊆ Metric.closedBall a r := Metric.ball_subset_closedBall
  have hCompact : IsCompact (Metric.closedBall a r) := isCompact_closedBall a r
  let : IsFiniteMeasure (spatialVolume.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hSub).trans_lt hCompact.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hCompact.exists_bound_of_continuousOn hf
  have hMeasF : AEStronglyMeasurable f (spatialVolume.restrict B) :=
    (hf.mono hSub).aestronglyMeasurable hMeas
  apply MemLp.of_bound hMeasF M
  filter_upwards [ae_restrict_mem hMeas] with x hx using hM x (hSub hx)

set_option maxHeartbeats 9000000 in
theorem the_original_end_physical_chart_primitives_have_their_actual_local_constant_difference :
    ExpectedWholeB2434 := by
  classical
  intro K n hnPos hn P E μ m g e basis D J T hT hInv W O hW hO hWS hOT hMaps
    p₁ p₂ hp₁ hp₂ hp ν₁ ν₂ v u₁ u₂ hv₁ hv₂ f₁ f₂ hf₁ hf₂ hWeak₁ hWeak₂ hOCompact a ha
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW a ha
  let r₀ := ε / 2
  have hr₀ : 0 < r₀ := half_pos hε
  let B₀ := Metric.ball a r₀
  have hClosed₀ : Metric.closedBall a r₀ ⊆ W :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεW
  have hB₀W : B₀ ⊆ W := Metric.ball_subset_closedBall.trans hClosed₀
  have hB₀Open : IsOpen B₀ := Metric.isOpen_ball
  have ha₀ : a ∈ B₀ := Metric.mem_ball_self hr₀
  have hCov :=
    OriginalEndOverlapReadbacksKeepTheirActualCovector.the_original_end_overlap_readbacks_keep_their_actual_covector
      K n hnPos hn T hT hInv W O hW hO hWS hOT hMaps p₁ p₂ hp₁ hp₂ hp v u₁ u₂ hv₁ hv₂ a r₀ hr₀ hClosed₀
  obtain ⟨u₀, hu₀⟩ := gradient_restrict_readback u₁ B₀
    (Measure.restrict_restrict_of_subset (μ := m) hB₀W)
  have hCompatible : ∀ᵐ x ∂m.restrict B₀, T x ∈ O → ∀ i : Fin 3,
      u₀ x i = ∑ j : Fin 3, u₂ (T x) j * (fderiv ℝ T x (basis i)) j := by
    filter_upwards [hu₀, hCov] with x hu hx
    intro _ i
    exact (congrArg (fun p : E => p i) hu).trans (hx i)
  obtain ⟨R, hR, hClosedR, _, hPullCont, hPullWeak⟩ :=
    SpatialWeakGradientsPullBackThroughTheirActualSmoothChart.the_spatial_weak_gradients_pull_back_through_their_actual_smooth_chart
      T hT hInv O B₀ hO hOCompact hOT hB₀Open (hB₀W.trans hWS)
      f₂ u₂ u₀ hf₂ hWeak₂ hCompatible a ha₀ (hMaps ha)
  let r := R / 2
  let S := Metric.ball a r
  let νS := m.restrict S
  let pull : E → ℝ := fun x => f₂ (T x)
  have hr : 0 < r := half_pos hR
  have hSOpen : IsOpen S := Metric.isOpen_ball
  have hSMeas : MeasurableSet S := hSOpen.measurableSet
  have hSmall : Metric.closedBall a r ⊆ Metric.ball a R := Metric.closedBall_subset_ball (half_lt_self hR)
  have hPullIn₀ : Metric.ball a R ⊆ B₀ := Metric.ball_subset_closedBall.trans hClosedR
  have hSClosed₀ : Metric.closedBall a r ⊆ B₀ := hSmall.trans hPullIn₀
  have hSClosedW : Metric.closedBall a r ⊆ W := hSClosed₀.trans hB₀W
  have hSPull : S ⊆ Metric.ball a R := Metric.ball_subset_closedBall.trans hSmall
  have hS₀ : S ⊆ B₀ := hSPull.trans hPullIn₀
  have hSW : S ⊆ W := hS₀.trans hB₀W
  have hSCompact : IsCompact (closure S) :=
    (isCompact_closedBall a r).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
  have hFmem : MemLp f₁ 2 νS := continuous_on_closed_ball_memLp (hf₁.mono hSClosedW)
  have hPullMem : MemLp pull 2 νS := continuous_on_closed_ball_memLp (hPullCont.mono hSmall)
  let F := hFmem.toLp f₁
  let G := hPullMem.toLp pull
  have hF : f₁ =ᵐ[νS] ⇑F := hFmem.coeFn_toLp.symm
  have hG : pull =ᵐ[νS] ⇑G := hPullMem.coeFn_toLp.symm
  have huS : ⇑u₀ =ᵐ[νS] ⇑u₁ := hu₀.filter_mono (ae_mono (Measure.restrict_mono (μ := m) hS₀ le_rfl))
  have hShared (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφS : tsupport φ ⊆ S) (i : Fin 3) :
      (∫ x, G x * D i φ x ∂νS) = ∫ x, F x * D i φ x ∂νS := by
    calc
      _ = ∫ x, pull x * D i φ x ∂νS :=
        integral_congr_ae (hG.symm.mono fun x hx => congrArg (· * D i φ x) hx)
      _ = -(∫ x, u₀ x i * φ x ∂νS) :=
        weak_pair_on_smaller_set hSMeas hS₀ pull (fun x => u₀ x i) i φ hφS
          (hPullWeak φ hφ hφc (hφS.trans hSPull) i).2.2
      _ = -(∫ x, u₁ x i * φ x ∂νS) := congrArg Neg.neg (integral_congr_ae
        (huS.mono fun x hx => congrArg (fun p : E => p i * φ x) hx))
      _ = ∫ x, f₁ x * D i φ x ∂νS :=
        (weak_pair_on_smaller_set hSMeas hSW f₁ (fun x => u₁ x i) i φ hφS
          (hWeak₁ φ hφ hφc (hφS.trans hSW) i).2.2).symm
      _ = _ := integral_congr_ae (hF.mono fun x hx => congrArg (· * D i φ x) hx)
  obtain ⟨c, hc⟩ :=
    (SpatialContinuousWeakPrimitivesHaveTheirActualConstantDifference.the_spatial_continuous_weak_primitives_have_their_actual_constant_difference
      S hSOpen Metric.isPreconnected_ball hSCompact).2 G F pull f₁
      (hPullCont.mono hSPull) (hf₁.mono hSW) hG hF hShared
  exact ⟨r, c, hr, hSClosedW, hc⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndPhysicalChartPrimitivesHaveTheirActualLocalConstantDifference
