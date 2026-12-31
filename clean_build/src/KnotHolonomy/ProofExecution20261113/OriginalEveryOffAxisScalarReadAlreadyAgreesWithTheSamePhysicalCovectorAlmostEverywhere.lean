import KnotHolonomy.ProofExecution20261113.OriginalTheSameOffAxisReadIsSmoothAndClosedBeforeExtendingAcrossTheAxis
import KnotHolonomy.ProofExecution20261113.OriginalTheActualAxisRepresentativeOnlyNeedsTheSameAlmostEverywhereScalarRows
import KnotHolonomy.ProofExecution20261113.OriginalOneMeasurableExtensionAndTheActualFiniteGroupReadEveryRegularOrbit

noncomputable section
open Set Filter Function Manifold
open scoped Classical _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open MeasureTheory

open private transfer_along_positive_density from KnotHolonomy.ProofExecution20261113.OriginalTheActualAxisRepresentativeOnlyNeedsTheSameAlmostEverywhereScalarRows

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryOffAxisScalarReadAlreadyAgreesWithTheSamePhysicalCovectorAlmostEverywhere

universe u

theorem every_off_axis_scalar_read_already_agrees_with_the_same_physical_covector_almost_everywhere :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let c := fun p : P => extChartAt (𝓡 4) p;
    ∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((c p).symm z)).comp
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (c p).symm z)) (c p).target) →
    (∀ q : P, ∃ (V : Set P) (u : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u x = α x) →
    0 < ν →
    S.GeometryConditions →
    ∀ β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        let a := fun x : E => if h : x ∈ D then (α (φ ⟨x,h⟩)).comp (j ⟨x,h⟩) else 0
        let b := EuclideanSpace.basisFun (Fin 4) ℝ
        let c := C.chart.symm (Completion.surfaceMap disk s)
        let U := ASDGeometry.uniformizingSource G ν C
        ∀ R : ℝ, 0 < R → Metric.closedBall c R ⊆ U →
        let Ω := Metric.ball c R
        let X := fun (x : E) (i : Fin 4) => a x (b i)
        (∀ i, AEStronglyMeasurable (fun z => X z i) (volume.restrict Ω)) ∧
        (∀ᵐ x ∂volume.restrict Ω, ∀ h : x ∈ D, ∀ i,
          X x i = β (φ ⟨x,h⟩) (j ⟨x,h⟩ (b i))) ∧
        IsOpen (D : Set E) ∧ ContDiffOn ℝ ∞ a D ∧
        (∀ x ∈ D, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
        ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ D →
          ∀ i k : Fin 4, (∫ z, a z (b k) * fderiv ℝ f z (b i)) =
            (∫ z, a z (b i) * fderiv ℝ f z (b k)) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro chart α hα hLoc hν hG β heq s C D φ j E a b c U R hR hsub Ω X
  have hmain :=
    OriginalTheSameOffAxisReadIsSmoothAndClosedBeforeExtendingAcrossTheAxis.the_same_off_axis_read_is_smooth_and_closed_before_extending_across_the_axis.{u}
      S α hα hLoc hν s
  refine ⟨?_, ?_, hmain⟩
  · intro i
    have hD : IsOpen (D : Set E) := hmain.1
    have ha : ContDiffOn ℝ ∞ a D := hmain.2.1
    have hc : ContinuousOn (fun z => X z i) D :=
      (ha.clm_apply (contDiffOn_const (c := b i))).continuousOn
    have hm : Measurable (D.piecewise (fun z => X z i) (fun _ => 0)) :=
      hc.measurable_piecewise continuousOn_const hD.measurableSet
    have hp : D.piecewise (fun z => X z i) (fun _ => 0) = (fun z => X z i) := by
      funext z
      by_cases hz : z ∈ D
      · exact piecewise_eq_of_mem _ _ _ hz
      · rw [piecewise_eq_of_notMem _ _ _ hz]
        simp only [X, a, dite_eq_right hz, _root_.zero_apply]
    rw [hp] at hm
    exact hm.aestronglyMeasurable
  · obtain ⟨_, hρ, hpos, _, _, q, hq, hmap, hval, _⟩ :=
      OriginalOneMeasurableExtensionAndTheActualFiniteGroupReadEveryRegularOrbit.one_measurable_extension_and_the_actual_finite_group_read_every_regular_orbit.{u}
        S hG s R hν hR hsub
    have hphys : ∀ᵐ y ∂volume.restrict Ω, ∀ v, α (q y) v = β (q y) v :=
      transfer_along_positive_density hρ hpos q hq hmap
        (R := fun p => ∀ v, α p v = β p v) heq
    filter_upwards [hphys] with x hx
    intro h i
    have hpoint : q x = φ ⟨x,h⟩ := hval x h
    rw [hpoint] at hx
    simp only [X, a, dite_eq_left h, ContinuousLinearMap.comp_apply]
    exact hx (j ⟨x,h⟩ (b i))

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let c := fun p : P => extChartAt (𝓡 4) p;
    ∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((c p).symm z)).comp
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (c p).symm z)) (c p).target) →
    (∀ q : P, ∃ (V : Set P) (u : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u x = α x) →
    0 < ν →
    S.GeometryConditions →
    ∀ β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
      ∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        let a := fun x : E => if h : x ∈ D then (α (φ ⟨x,h⟩)).comp (j ⟨x,h⟩) else 0
        let b := EuclideanSpace.basisFun (Fin 4) ℝ
        let c := C.chart.symm (Completion.surfaceMap disk s)
        let U := ASDGeometry.uniformizingSource G ν C
        ∀ R : ℝ, 0 < R → Metric.closedBall c R ⊆ U →
        let Ω := Metric.ball c R
        let X := fun (x : E) (i : Fin 4) => a x (b i)
        (∀ i, AEStronglyMeasurable (fun z => X z i) (volume.restrict Ω)) ∧
        (∀ᵐ x ∂volume.restrict Ω, ∀ h : x ∈ D, ∀ i,
          X x i = β (φ ⟨x,h⟩) (j ⟨x,h⟩ (b i))) ∧
        IsOpen (D : Set E) ∧ ContDiffOn ℝ ∞ a D ∧
        (∀ x ∈ D, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v) ∧
        ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ D →
          ∀ i k : Fin 4, (∫ z, a z (b k) * fderiv ℝ f z (b i)) =
            (∫ z, a z (b i) * fderiv ℝ f z (b k)) := every_off_axis_scalar_read_already_agrees_with_the_same_physical_covector_almost_everywhere.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryOffAxisScalarReadAlreadyAgreesWithTheSamePhysicalCovectorAlmostEverywhere
