import KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover

noncomputable section
open Set Filter Function Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open SingularAnalysis SphereIntegration ReferenceConnection

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndRegularChartEstimateKeepsItsActualSmallerRadius

def ExpectedWholeB2444 : Prop :=
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (q : Complement K)
    (C : OriginalEndConeHasItsActualFiniteRegularAndAxisCover.RegularChartData K n hn q)
    (r : ℝ), 0 < r → r ≤ C.r →
    ∃ D : OriginalEndConeHasItsActualFiniteRegularAndAxisCover.RegularChartData K n hn q,
      D.L = C.L ∧ D.r = r ∧ D.m = C.m ∧ D.M = C.M ∧ D.C = C.C

set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

open OriginalEndConeHasItsActualFiniteRegularAndAxisCover
open private regular_domain_open from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover
open private coord_continuousOn coord_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeCompactChartsHaveTheirActualFirstJetEstimate

private abbrev Spatial := EuclideanSpace ℝ (Fin 3)

/-- Restriction of the original normalized chart, keeping its normalizer and all quantitative constants. -/
theorem the_same_original_end_regular_chart_estimate_keeps_its_actual_smaller_radius :
    ExpectedWholeB2444 := by
  classical
  intro K n hn q C r hr hSmall
  let μ := patchedConeMeasure K (n : ℝ)
  let chart := extChartAt (𝓡 3) q
  let coord := fun p : Complement K => C.L.symm (chart p - chart q)
  let z := fun w : Spatial => chart q + C.L w
  let point := fun w : Spatial => chart.symm (z w)
  let Bsmall := Metric.ball (0 : Spatial) r
  let Bbig := Metric.ball (0 : Spatial) C.r
  let Usmall := regularDomain q C.L r
  let Ubig := regularDomain q C.L C.r
  let ψ := fun w : Spatial => SourceCoordinateDensity.coordinates K 1 (point w)
  let ρ := fun w : Spatial => |(fderiv ℝ ψ w).toLinearMap.det| *
    SourceCoordinateDensity.density K (n : ℝ) 1 (ψ w)
  have h := C.estimate
  have hBall : Bsmall ⊆ Bbig := Metric.ball_subset_ball hSmall
  have hClosed : Metric.closedBall (0 : Spatial) r ⊆ Metric.closedBall (0 : Spatial) C.r :=
    Metric.closedBall_subset_closedBall hSmall
  have hSub : Usmall ⊆ Ubig := fun _ hp => ⟨hp.1,hBall hp.2⟩
  have hSmallInter : coord ⁻¹' Bsmall ∩ Ubig = Usmall := by
    ext p
    constructor
    · rintro ⟨hp,hU⟩
      exact ⟨hU.1,hp⟩
    · intro hp
      exact ⟨hp.2,hSub hp⟩
  have hUmeas : MeasurableSet Ubig := (regular_domain_open q C.L C.r).measurableSet
  have hBmeas : MeasurableSet Bsmall := Metric.isOpen_ball.measurableSet
  have hCoord : AEMeasurable coord (μ.restrict Ubig) :=
    ((coord_continuousOn q C.L).mono inter_subset_left).aemeasurable hUmeas
  have hMapLarge : Measure.map coord (μ.restrict Ubig) =
      ((volume : Measure Spatial).restrict Bbig).withDensity (fun w => ENNReal.ofReal (ρ w)) :=
    h.2.2.2.2.2.2.1
  have hMapSmall : Measure.map coord (μ.restrict Usmall) =
      ((volume : Measure Spatial).restrict Bsmall).withDensity (fun w => ENNReal.ofReal (ρ w)) := by
    rw [← hSmallInter, ← Measure.restrict_restrict' hUmeas,
      ← Measure.restrict_map_of_aemeasurable hCoord hBmeas, hMapLarge,
      restrict_withDensity hBmeas, Measure.restrict_restrict_of_subset hBall]
  have hEstimate : RegularChartEstimate K n hn q C.L r C.m C.M C.C := by
    refine ⟨hr,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_,hMapSmall,?_⟩
    · intro w hw
      exact h.2.2.2.2.2.1 w (hClosed hw)
    · intro a T hSmooth hSupp coef du α Q
      obtain ⟨S, hCompact, hSU, hZero⟩ := hSupp
      have hSuppBig : ∃ S : Set (Complement K),
          IsCompact S ∧ S ⊆ Ubig ∧ ∀ p ∉ S, a p = 0 :=
        ⟨S,hCompact,hSU.trans hSub,hZero⟩
      let oldCoef (i : Fin 3) (w : Spatial) := if w ∈ Bbig then
        a (point w) (mfderiv 𝓘(ℝ,Spatial) (𝓡 3) chart.symm (z w)
          (C.L (EuclideanSpace.basisFun (Fin 3) ℝ i))) else 0
      have hEq : coef = oldCoef := by
        funext i w
        let v := mfderiv 𝓘(ℝ,Spatial) (𝓡 3) chart.symm (z w)
          (C.L (EuclideanSpace.basisFun (Fin 3) ℝ i))
        change (if w ∈ Bsmall then a (point w) v else 0) =
          (if w ∈ Bbig then a (point w) v else 0)
        by_cases hw : w ∈ Bsmall
        · rw [ite_eq_left hw, ite_eq_left (hBall hw)]
        · by_cases hwBig : w ∈ Bbig
          · have hTarget : z w ∈ chart.target :=
              (h.2.2.2.2.2.1 w (Metric.ball_subset_closedBall hwBig)).1
            have hInv : coord (point w) = w := coord_inverse q C.L hTarget
            have hOutside : point w ∉ S := by
              intro hp
              have hHere : coord (point w) ∈ Bsmall := (hSU hp).2
              exact hw (hInv ▸ hHere)
            rw [ite_eq_right hw, ite_eq_left hwBig, hZero _ hOutside, _root_.zero_apply]
          · rw [ite_eq_right hw, ite_eq_right hwBig]
      dsimp only [du]
      rw [hEq]
      exact h.2.2.2.2.2.2.2 a hSmooth hSuppBig
  exact ⟨⟨C.L,r,C.m,C.M,C.C,hEstimate⟩,rfl,rfl,rfl,rfl,rfl⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndRegularChartEstimateKeepsItsActualSmallerRadius
