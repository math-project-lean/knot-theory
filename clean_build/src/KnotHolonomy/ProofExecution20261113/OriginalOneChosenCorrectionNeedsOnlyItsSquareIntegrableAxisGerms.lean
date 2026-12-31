import KnotHolonomy.ProofExecution20261113.OriginalEverySmoothAxisGermRestoresTheSameNativeTensorAndItsDeckAction
import KnotHolonomy.ProofExecution20261113.OriginalTheSameChosenAxisCorrectionEntersThePhysicalTwelveRowSystem

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open scoped Topology ContDiff Manifold BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 900000

local notation "V" => Model 4
local notation "Twelve" => EuclideanSpace ℝ (Fin 3 × Fin 4)

open ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalEverySmoothAxisGermRestoresTheSameNativeTensorAndItsDeckAction
open OriginalTheSameChosenAxisCorrectionEntersThePhysicalTwelveRowSystem

namespace KnotHolonomy.ProofExecution20261113.OriginalOneChosenCorrectionNeedsOnlyItsSquareIntegrableAxisGerms

universe u

private theorem remove_identity_coordinates
    (θ : V → CoverOneTensor) (Off : Set V) :
    let L := ContinuousLinearEquiv.refl ℝ V
    let coord := fun z : V => (0 : V) + L z
    let u := fun z : V => tensorBodyRead
      ((θ (coord z)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
    ContDiffOn ℝ ∞ u (coord ⁻¹' Off) →
      ContDiffOn ℝ ∞ (fun z => tensorBodyRead (θ z)) Off := by
  intro L coord u h
  have hcoord (z : V) : coord z = z := zero_add z
  have hsub : Off ⊆ coord ⁻¹' Off := by
    intro z hz
    change coord z ∈ Off
    rwa [hcoord]
  apply (h.mono hsub).congr
  intro z _
  change tensorBodyRead (θ z) = tensorBodyRead
    ((θ (coord z)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
  rw [hcoord]
  apply congrArg tensorBodyRead
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

/-- Only the local axis extension remains to be supplied for the chosen
correction. Its affine square integrability and regular smoothness both
come from the zero slot of that very correction. -/
theorem one_chosen_correction_needs_only_its_square_integrable_axis_germs :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI : MeasurableSpace P := borel _
      let E := S.bundle
      let J := S.adjoint
      letI := J.fiberBundle
      letI := J.vectorBundle
      letI := J.smoothBundle
      let μ := S.measure
      let g := S.metricData.metric
      S.GeometryConditions → ActualSourceFrameReads S → 0 < ν →
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        let e := fun q : P => CovariantSobolev.metricFrame g q
        ∀ (j : ASDAdjoint.CovariantTensor E 0)
          (y : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) (d : ℝ),
          (∀ᵐ q ∂μ, ‖j q 0‖ = d) →
          (∀ᵐ q ∂μ, ∀ i, T q ![e q i] = y q i • j q 0) →
          ∀ _q₀ : P,
          (∀ s : Completion.Surface disk,
            let C := S.atlas.charts s
            let U := ASDGeometry.uniformizingSource G ν C.chart
            let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
            let θ := actualOriginalNativeTensorRawCoverRead S.bundle C 1 T
            ∀ c ∈ U, ASDGeometry.normalProjection c = 0 →
            ∀ R : ℝ, 0 < R → Metric.closedBall c R ⊆ U →
            (∀ L : V ≃L[ℝ] V,
              let coord := fun x : V => c + L x
              let u := fun x : V => tensorBodyRead
                ((θ (coord x)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
              MemLp u 2 ((volume : Measure V).restrict (coord ⁻¹' Metric.ball c R)) ∧
              ContDiffOn ℝ ∞ u (coord ⁻¹' Off)) →
            ∃ (L : V ≃L[ℝ] V) (t : ℝ), 0 < t ∧
              let coord := fun x : V => c + L x
              let O := Metric.ball (0 : V) t
              let u := fun x : V => tensorBodyRead
                ((θ (coord x)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
              ∃ f : V → Twelve, ContDiffOn ℝ ∞ f O ∧ Set.EqOn f u (O ∩ coord ⁻¹' Off)) →
          ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel _
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g hG hFrame hν T hT e j y d hnorm hTrow q₀ haxis
  obtain ⟨_, _, hrows⟩ :=
    the_same_chosen_axis_correction_enters_the_physical_twelve_row_system
      S hG hFrame hν T hT j y d hnorm hTrow
  intro s
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let θ := actualOriginalNativeTensorRawCoverRead S.bundle C 1 T
  have hregular : ContDiffOn ℝ ∞ (fun z => tensorBodyRead (θ z)) Off := by
    have hc : IsCompact (closure (∅ : Set V)) := by
      rw [closure_empty]
      exact isCompact_empty
    have hs : closure (∅ : Set V) ⊆ U := by
      rw [closure_empty]
      exact Set.empty_subset _
    have h0 := hrows s q₀ 0 (ContinuousLinearEquiv.refl ℝ V) ∅ isOpen_empty hc hs
    exact remove_identity_coordinates θ Off h0.2.1
  refine every_smooth_axis_germ_restores_the_same_native_tensor_and_its_deck_action
    S s T hregular ?_
  intro c hc hn
  have hopen : IsOpen U := C.uniformizing_open
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hc)
  refine haxis s c hc hn R hR hRU ?_
  intro L
  have hcompact : IsCompact (closure (Metric.ball c R)) :=
    (isCompact_closedBall c R).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hsub : closure (Metric.ball c R) ⊆ U :=
    Metric.closure_ball_subset_closedBall.trans hRU
  have hL := hrows s q₀ c L (Metric.ball c R) Metric.isOpen_ball hcompact hsub
  exact ⟨hL.1, hL.2.1⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI : MeasurableSpace P := borel _
      let E := S.bundle
      let J := S.adjoint
      letI := J.fiberBundle
      letI := J.vectorBundle
      letI := J.smoothBundle
      let μ := S.measure
      let g := S.metricData.metric
      S.GeometryConditions → ActualSourceFrameReads S → 0 < ν →
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        let e := fun q : P => CovariantSobolev.metricFrame g q
        ∀ (j : ASDAdjoint.CovariantTensor E 0)
          (y : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) (d : ℝ),
          (∀ᵐ q ∂μ, ‖j q 0‖ = d) →
          (∀ᵐ q ∂μ, ∀ i, T q ![e q i] = y q i • j q 0) →
          ∀ _q₀ : P,
          (∀ s : Completion.Surface disk,
            let C := S.atlas.charts s
            let U := ASDGeometry.uniformizingSource G ν C.chart
            let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
            let θ := actualOriginalNativeTensorRawCoverRead S.bundle C 1 T
            ∀ c ∈ U, ASDGeometry.normalProjection c = 0 →
            ∀ R : ℝ, 0 < R → Metric.closedBall c R ⊆ U →
            (∀ L : V ≃L[ℝ] V,
              let coord := fun x : V => c + L x
              let u := fun x : V => tensorBodyRead
                ((θ (coord x)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
              MemLp u 2 ((volume : Measure V).restrict (coord ⁻¹' Metric.ball c R)) ∧
              ContDiffOn ℝ ∞ u (coord ⁻¹' Off)) →
            ∃ (L : V ≃L[ℝ] V) (t : ℝ), 0 < t ∧
              let coord := fun x : V => c + L x
              let O := Metric.ball (0 : V) t
              let u := fun x : V => tensorBodyRead
                ((θ (coord x)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
              ∃ f : V → Twelve, ContDiffOn ℝ ∞ f O ∧ Set.EqOn f u (O ∩ coord ⁻¹' Off)) →
          ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T := one_chosen_correction_needs_only_its_square_integrable_axis_germs.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneChosenCorrectionNeedsOnlyItsSquareIntegrableAxisGerms
