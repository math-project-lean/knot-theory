import KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarKernelHasItsActualWeakRegularPrimitivesInput
import KnotHolonomy.ProofExecution20261113.SpatialSmoothChartOverlapsBoundTheirActualMeasurePullback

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEndOverlapReadbacksKeepTheirActualCovector

def ExpectedWholeB2431 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    let m := (volume : Measure E)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let basis := EuclideanSpace.basisFun (Fin 3) ℝ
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
            ∀ (a : E) (r : ℝ), 0 < r → Metric.closedBall a r ⊆ W →
              let B := Metric.ball a r
              ∀ᵐ z ∂(m.restrict B), ∀ i : Fin 3,
                u₁ z i = ∑ j : Fin 3, u₂ (T z) j * (fderiv ℝ T z (basis i)) j

private abbrev Coordinates := EuclideanSpace ℝ (Fin 3)
private abbrev OriginalComplement (K : Representative) :=
  KnotHolonomy.Family.KnotComplement.Complement K

private def coordinateDerivative {K : Representative}
    (p : Coordinates → OriginalComplement K) (z : Coordinates) :
    Coordinates →L[ℝ] TangentSpace (𝓡 3) (p z) :=
  (mfderiv 𝓘(ℝ,Coordinates) (𝓡 3) p z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap

private theorem coordinate_derivative_overlap {K : Representative}
    {T : OpenPartialHomeomorph Coordinates Coordinates} {W O : Set Coordinates}
    (hT : ContDiffOn ℝ ∞ T T.source) (hW : IsOpen W) (hO : IsOpen O)
    (hWs : W ⊆ T.source) (hMaps : MapsTo T W O)
    {p₁ p₂ : Coordinates → OriginalComplement K}
    (h₂ : ContMDiffOn 𝓘(ℝ,Coordinates) (𝓡 3) ∞ p₂ O)
    (hEq : EqOn (p₂ ∘ T) p₁ W) {z : Coordinates} (hz : z ∈ W) (w : Coordinates) :
    @Eq Coordinates (coordinateDerivative p₁ z w)
      (coordinateDerivative p₂ (T z) (fderiv ℝ T z w)) := by
  have hDT : MDifferentiableAt 𝓘(ℝ,Coordinates) 𝓘(ℝ,Coordinates) T z :=
    ((hT.differentiableOn (by simp) z (hWs hz)).differentiableAt
      (T.open_source.mem_nhds (hWs hz))).mdifferentiableAt
  have hD₂ : MDifferentiableAt 𝓘(ℝ,Coordinates) (𝓡 3) p₂ (T z) :=
    ((h₂ (T z) (hMaps hz)).contMDiffAt (hO.mem_nhds (hMaps hz))).mdifferentiableAt (by simp)
  have hLoc : (p₂ ∘ T) =ᶠ[𝓝 z] p₁ := by
    filter_upwards [hW.mem_nhds hz] with x hx
    exact hEq hx
  let tan := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w
  have hLocTan := DFunLike.congr_fun
    (hLoc.mfderiv_eq (I := 𝓘(ℝ,Coordinates)) (I' := 𝓡 3)) tan
  change (mfderiv 𝓘(ℝ,Coordinates) (𝓡 3) (p₂ ∘ T) z tan : Coordinates) =
    coordinateDerivative p₁ z w at hLocTan
  have hChain := mfderiv_comp z hD₂ hDT
  rw [mfderiv_eq_fderiv] at hChain
  have hChainTan := DFunLike.congr_fun hChain tan
  change (mfderiv 𝓘(ℝ,Coordinates) (𝓡 3) (p₂ ∘ T) z tan : Coordinates) =
    coordinateDerivative p₂ (T z)
      (fderiv ℝ T z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) tan)) at hChainTan
  rw [show (NormedSpace.fromTangentSpace (𝕜 := ℝ) z) tan = w from
    ContinuousLinearEquiv.apply_symm_apply _ _] at hChainTan
  exact hLocTan.symm.trans hChainTan

private def originalCovector (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (v : OriginalComplement K → Coordinates) (q : OriginalComplement K) :
    TangentSpace (𝓡 3) q →L[ℝ] ℝ :=
  ∑ j : Fin 3, v q j • (BoundaryConeMetric.metric K (n : ℝ) hn).tensor q
    (patchedConeFrame K (n : ℝ) 1 q j)

private theorem original_covector_apply (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (v : OriginalComplement K → Coordinates) (q : OriginalComplement K)
    (w : TangentSpace (𝓡 3) q) :
    originalCovector K n hn v q w = ∑ j : Fin 3, v q j *
      (BoundaryConeMetric.metric K (n : ℝ) hn).tensor q w (patchedConeFrame K (n : ℝ) 1 q j) := by
  simp only [originalCovector, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun t : ℝ => v q j * t)
    ((BoundaryConeMetric.metric K (n : ℝ) hn).symmetric q (patchedConeFrame K (n : ℝ) 1 q j) w))

private theorem coordinate_covector_basis (A : Coordinates →L[ℝ] ℝ) (w : Coordinates) :
    (∑ j : Fin 3, A (EuclideanSpace.basisFun (Fin 3) ℝ j) * w j) = A w := by
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  have hw : (∑ j : Fin 3, w j • basis j) = w := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
  calc
    _ = ∑ j : Fin 3, w j * A (basis j) :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    _ = A (∑ j : Fin 3, w j • basis j) := by simp only [map_sum, map_smul, smul_eq_mul]
    _ = A w := congrArg A hw

set_option maxHeartbeats 8000000 in
theorem the_original_end_overlap_readbacks_keep_their_actual_covector :
    ExpectedWholeB2431 := by
  classical
  intro K n _hn hn P E μ m g e basis J T hT hTinv W O hW hO hWs _hOt hMaps
    p₁ p₂ _h₁ h₂ hEq ν₁ ν₂ v u₁ u₂ hRead₁ hRead₂ a r hr hClosed B
  have hBW : B ⊆ W := Metric.ball_subset_closedBall.trans hClosed
  have hImgO : T '' B ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact hMaps (hBW hz)
  obtain ⟨_, hMeas, D, _, _, _, hMap⟩ :=
    SpatialSmoothChartOverlapsBoundTheirActualMeasurePullback.the_spatial_smooth_chart_overlaps_bound_their_actual_measure_pullback
      T hT hTinv a r hr (hClosed.trans hWs)
  have hRead₁B := hRead₁.filter_mono
    (ae_mono (Measure.restrict_mono (μ := m) hBW le_rfl))
  have hRead₂Image := hRead₂.filter_mono
    (ae_mono (Measure.restrict_mono (μ := m) hImgO le_rfl))
  have hRead₂Map := (Measure.ae_smul_measure hRead₂Image (ENNReal.ofReal D)).filter_mono (ae_mono hMap)
  have hRead₂B := ae_of_ae_map hMeas hRead₂Map
  have hBae : ∀ᵐ z ∂m.restrict B, z ∈ B := ae_restrict_mem Metric.isOpen_ball.measurableSet
  filter_upwards [hBae, hRead₁B, hRead₂B] with z hz hRead₁z hRead₂z
  intro i
  have hzW := hBW hz
  have hSamePoint : p₂ (T z) = p₁ z := hEq hzW
  let A : E →L[ℝ] ℝ :=
    (originalCovector K n hn (fun q => v q) (p₂ (T z))).comp (coordinateDerivative p₂ (T z))
  have hSecond (j : Fin 3) : u₂ (T z) j = A (basis j) := by
    change u₂ (T z) j = originalCovector K n hn (fun q => v q) (p₂ (T z)) (J p₂ (T z) (basis j))
    rw [original_covector_apply]
    exact hRead₂z j
  let w := fderiv ℝ T z (basis i)
  have hJ : @Eq E (J p₁ z (basis i)) (J p₂ (T z) w) :=
    coordinate_derivative_overlap hT hW hO hWs hMaps h₂ hEq hzW (basis i)
  calc
    u₁ z i = originalCovector K n hn (fun q => v q) (p₁ z) (J p₁ z (basis i)) := by
      rw [original_covector_apply]
      exact hRead₁z i
    _ = originalCovector K n hn (fun q => v q) (p₂ (T z)) (J p₁ z (basis i)) :=
      congrArg (fun q : P => originalCovector K n hn (fun x => v x) q (J p₁ z (basis i)))
        hSamePoint.symm
    _ = A w := congrArg (fun t : E => originalCovector K n hn (fun q => v q) (p₂ (T z)) t) hJ
    _ = ∑ j : Fin 3, A (basis j) * w j := (coordinate_covector_basis A w).symm
    _ = ∑ j : Fin 3, u₂ (T z) j * w j :=
      Finset.sum_congr rfl fun j _ => congrArg (fun t : ℝ => t * w j) (hSecond j).symm

end KnotHolonomy.ProofExecution20261113.OriginalEndOverlapReadbacksKeepTheirActualCovector
