import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartReadsTheActualUnweightedTensorAndEveryOrderedPhysicalRow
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
open OriginalASDRegularSourcePRO002HigherOrdinaryPhysicalWeakJets
open OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume
open OriginalASDRegularSourcePRO002OrdinaryAffineTangentReturn
open OriginalOrdinaryChartReadsTheActualUnweightedTensorAndEveryOrderedPhysicalRow
open OriginalAffineOneFormAndReferenceHaveTheirActualContinuousConnectionRows

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalConnectionsHaveTheirContinuousNormalizedRowsWithTheSameSobolevJet

universe u

theorem the_ordinary_physical_connection_has_all_normalized_slots_and_its_actual_continuous_value_on_the_quarter :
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
    let b₀ := ASDDomains.coefficientBasis
    S.GeometryConditions → ∀ (a : P) (R : ℝ),
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      let origin := χ a
      0 < R → Metric.closedBall origin R ⊆ U →
      ∀ (x : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1)
        (r A : Fin 4 → E4 → V),
        phys x H → (∀ j, ContDiffOn ℝ ∞ (r j) U) →
        A = (fun j z => r j z +
          ∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![j] l z • b₀ l) →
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
  intro b e phys b₀ hG a R χ T U origin hR hsub x H r A hx hr hA L θ W Q act hmap
  let Ω := Metric.ball (0 : E4) R
  let shift := fun (F : Fin 4 → E4 → V) (j : Fin 4) (y : E4) =>
    F j (origin + y)
  have hk : 3 ≤ S.order - 1 := Nat.sub_le_sub_right hG.order_admissible 1
  have hcenter : MapsTo (fun z : E4 => (0 : E4) + L z) W Ω := by
    intro z hz
    have hdist : dist (origin + L z) origin < R := hmap hz
    change dist (0 + L z) 0 < R
    simpa only [dist_eq_norm, add_sub_cancel_left, zero_add, sub_zero] using hdist
  obtain ⟨hshift, jets, hw, hvalue⟩ :=
    the_actual_ordinary_connection_minus_its_reference_recovers_the_original_ordered_weak_jet_at_each_slot
      S hG a R hR hsub x H r A hx hr hA
  have hc : ∀ j, ContinuousOn (shift r j) Ω := fun j => (hshift j).continuousOn
  have hnormalized :=
    the_affine_one_form_and_reference_have_one_continuous_representative_of_the_actual_connection_on_the_quarter_ball
      (S.order - 1) 0 L Ω hk Metric.isOpen_ball hcenter jets (shift r) (shift A)
      hw hc hvalue
  simp only [zero_add, shift] at hnormalized
  exact hnormalized

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalConnectionsHaveTheirContinuousNormalizedRowsWithTheSameSobolevJet
