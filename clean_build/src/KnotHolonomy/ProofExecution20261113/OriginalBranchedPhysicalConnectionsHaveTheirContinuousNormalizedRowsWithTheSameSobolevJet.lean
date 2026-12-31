import KnotHolonomy.ProofExecution20261113.OriginalBranchedChartReadsTheActualUnweightedTensorOnTheFullAxisBall
import KnotHolonomy.ProofExecution20261113.OriginalAffineOneFormAndReferenceHaveTheirActualContinuousConnectionRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead Colors)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (E4 Flat OrderedWeakJets)
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalASDRegularSourcePRO002HigherFullAxisPhysicalWeakJets
open OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open private complement_has_a_point_on_the_original_inner_end from
  KnotHolonomy.ProofExecution20261113.OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality
open OriginalBranchedChartReadsTheActualUnweightedTensorOnTheFullAxisBall
open OriginalAffineOneFormAndReferenceHaveTheirActualContinuousConnectionRows

namespace KnotHolonomy.ProofExecution20261113.OriginalBranchedPhysicalConnectionsHaveTheirContinuousNormalizedRowsWithTheSameSobolevJet

universe u

/-- The same full cover ball supplies both the ordered jet and the continuous
reference for the affine one-form theorem. In particular the representative
on the closed quarter ball refers to the entire connection. -/
theorem the_branched_physical_connection_has_all_normalized_slots_and_its_actual_continuous_value_through_the_axis :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let b := stdOrthonormalBasis ℝ V
    let e := S4StereographicMetric.basis
    let phys := fun (x : S.Configuration) H => ASDDomains.PhysicalRealization E J S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1)
      (fun _ => 1) x H
    S.GeometryConditions → 0 < ν → ∀ (s : Completion.Surface disk) (origin : E4) (R : ℝ),
      let C := S.atlas.charts s
      0 < R → Metric.closedBall origin R ⊆ ASDGeometry.uniformizingSource G ν C.chart →
      ∀ (x : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1)
        (Y : E4 → E4 →L[ℝ] V →L[ℝ] V) (Z : (V →L[ℝ] V) →L[ℝ] V)
        (A : Fin 4 → E4 → V),
        let r := fun j z => Z (Y z (e j))
        phys x H → ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint Y →
        A = (fun j z => r j z + originalActualOffAxisCoverTensor E J C 1 H z ![e j]) →
        ∀ L : E4 ≃L[ℝ] E4,
          let θ := fun z : E4 => origin + L z
          let W := Metric.ball (0 : E4) (1/2)
          let Q := Metric.closedBall (0 : E4) (1/4)
          let act := fun (F : Fin 4 → E4 → V) (j : Fin 4) (z : E4) =>
            ∑ i : Fin 4, (L (e j)).ofLp i • F i (θ z)
          MapsTo θ W (Metric.ball origin R) →
          (∃ J₀ : List (Fin 4) → Lp (FullRead 1) 2 (Flat W),
            OrderedWeakJets W (S.order - 1) J₀ ∧
            ∀ᵐ z ∂(Flat W), ∀ j (c : Fin Colors),
              (J₀ [] z).ofLp (![j], c) = b.repr (act A j z - act r j z) c) ∧
          ∃ f : Fin 4 → E4 → V,
            (∀ j, ContinuousOn (f j) Q) ∧
            (∀ᵐ z ∂(Flat Q), ∀ j, f j z = act A j z) ∧
            ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ j z, z ∈ Q → ‖f j z‖ ≤ C₀ := by
  classical
  intro K disk ν omega S G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro b e phys hG hν s origin R C hR hclosed x H Y Z A r hx hY hA
  let Ω := Metric.ball origin R
  have hk : 3 ≤ S.order - 1 :=
    Nat.sub_le_sub_right hG.order_admissible 1
  obtain ⟨hr, jets, hordered, hread⟩ :=
    the_actual_cover_connection_minus_its_reference_has_the_original_ordered_jet_through_the_axis
      S hG hν s origin R hR hclosed x H Y Z A hx hY hA
  have hcontinuous : ∀ j, ContinuousOn (r j) Ω :=
    fun j => (hr j).continuousOn
  intro L θ W Q act hmap
  exact
    the_affine_one_form_and_reference_have_one_continuous_representative_of_the_actual_connection_on_the_quarter_ball
      (S.order - 1) origin L Ω hk Metric.isOpen_ball hmap
      jets r A hordered hcontinuous hread

end KnotHolonomy.ProofExecution20261113.OriginalBranchedPhysicalConnectionsHaveTheirContinuousNormalizedRowsWithTheSameSobolevJet
