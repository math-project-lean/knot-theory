import KnotHolonomy.ProofExecution20261113.OriginalEachPhysicalOrdinaryOneFormRowIsALinearReadOfTheSameZeroJet
import KnotHolonomy.ProofExecution20261113.OriginalUniformLocalReadOnTheSameUnweightedConfigurationClosure
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalConnectionsHaveTheirContinuousNormalizedRowsWithTheSameSobolevJet
import KnotHolonomy.ProofExecution20261113.OriginalASDZeroJetHasItsExactPhysicalRepresentative

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (Flat)
open OriginalASDZeroJetHasItsExactPhysicalRepresentative
open OriginalOrdinaryPhysicalConnectionsHaveTheirContinuousNormalizedRowsWithTheSameSobolevJet
open OriginalEachPhysicalOrdinaryOneFormRowIsALinearReadOfTheSameZeroJet OriginalUniformLocalReadOnTheSameUnweightedConfigurationClosure
set_option maxHeartbeats 60000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAllUnweightedConfigurationsHaveCommonContinuousOrdinaryReadingsWithOneUniformDifferenceEstimate

universe u

/-- The normalized open half supplies the volume formula. The closed
quarter is compact and is recovered by closing its interior, including
the whole boundary where the final estimate will be used. -/
private theorem quarter_geometry :
    let W := Metric.ball (0 : E4) (1/2)
    let Q := Metric.closedBall (0 : E4) (1/4)
    IsOpen W ∧ Q ⊆ W ∧ IsCompact Q ∧ Q ⊆ closure (interior Q) := by
  intro W Q
  have hsmall : (1/4 : ℝ) < 1/2 := by norm_num
  have hrad : (1/4 : ℝ) ≠ 0 := by norm_num
  have hsub : Q ⊆ W :=
    Metric.closedBall_subset_ball hsmall
  let B := Metric.ball (0 : E4) (1/4)
  have hB : B ⊆ interior Q :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
  have hcl : closure B = Q := closure_ball (0 : E4) hrad
  have hreg : Q ⊆ closure (interior Q) := calc
    Q = closure B := hcl.symm
    _ ⊆ closure (interior Q) := closure_mono hB
  exact ⟨Metric.isOpen_ball, hsub, isCompact_closedBall _ _, hreg⟩

/-- The equality of measures on the affine image gives a conull test
for the weighted measure. Only strict positivity on the open window
is needed to discard its density before restriction to the quarter. -/
private theorem pullback_from_affine_volume
    {P : Type*} [MeasurableSpace P] (m : Measure P)
    {W Q : Set E4} (ho : IsOpen W) (hsub : Q ⊆ W)
    (q : E4 → P) (hq : AEMeasurable q (Flat W))
    {ρ : E4 → ℝ} (hc : ContDiffOn ℝ ∞ ρ W)
    (hp : ∀ z ∈ W, 0 < ρ z)
    {Ω : Set P}
    (hm : Measure.map q ((Flat W).withDensity (fun z => ENNReal.ofReal (ρ z))) =
      m.restrict Ω) :
    ∀ p : P → Prop, (∀ᵐ c ∂m, p c) → ∀ᵐ z ∂(Flat Q), p (q z) := by
  let density := fun z => ENNReal.ofReal (ρ z)
  let weighted := (Flat W).withDensity density
  have hρ : AEMeasurable ρ (Flat W) :=
    hc.continuousOn.aemeasurable ho.measurableSet
  have hd : AEMeasurable density (Flat W) := hρ.ennreal_ofReal
  have hmem : ∀ᵐ z ∂(Flat W), z ∈ W :=
    ae_restrict_mem ho.measurableSet
  have hn : ∀ᵐ z ∂(Flat W), density z ≠ 0 := by
    filter_upwards [hmem] with z hz
    exact (ENNReal.ofReal_pos.mpr (hp z hz)).ne'
  have hac : Flat W ≪ weighted :=
    withDensity_absolutelyContinuous' hd hn
  have hqw : AEMeasurable q weighted :=
    hq.mono_ac (withDensity_absolutelyContinuous _ _)
  have hmap : Measure.map q weighted = m.restrict Ω := hm
  have hle : Flat Q ≤ Flat W :=
    Measure.restrict_mono hsub le_rfl
  intro p h
  have himage : ∀ᵐ c ∂(Measure.map q weighted), p c := by
    rw [hmap]
    exact ae_restrict_of_ae h
  have hweighted : ∀ᵐ z ∂weighted, p (q z) :=
    ae_of_ae_map hqw himage
  have hflat : ∀ᵐ z ∂(Flat W), p (q z) := hac.ae_le hweighted
  exact ae_mono hle hflat

/-- Normalize a continuous physical representative with the smooth
reference set to zero. Transpose the four continuous functions so the
value is a single element of the finite product. -/
private theorem continuous_affine_read
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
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
    let b₀ := ASDDomains.coefficientBasis
    let phys := fun (x : S.Configuration) H => ASDDomains.PhysicalRealization E J S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1)
      (fun _ => 1) x H
    S.GeometryConditions → ∀ (a : P) (R : ℝ),
    let χ := extChartAt (𝓡 4) a
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
    let origin := χ a
    0 < R → Metric.closedBall origin R ⊆ U →
    ∀ L : E4 ≃L[ℝ] E4,
    let θ := fun z : E4 => origin + L z
    let W := Metric.ball (0 : E4) (1/2)
    let Q := Metric.closedBall (0 : E4) (1/4)
    let read := fun (H : ASDAdjoint.CovariantTensor E 1) z (j : Fin 4) =>
      ∑ i : Fin 4, (L (S4StereographicMetric.basis j)).ofLp i •
        (∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![i] l (θ z) • b₀ l)
    MapsTo θ W (Metric.ball origin R) →
    ∀ (x : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1),
      phys x H → ∃ f : E4 → Fin 4 → V,
        ContinuousOn f Q ∧ (f =ᵐ[Flat Q] read H) := by
  intro G E J P b₀ phys hg a R χ T U origin hR hU L θ W Q read hθ x H hx
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  let ms : MeasurableSpace P := borel _
  let r : Fin 4 → E4 → V := fun _ _ => 0
  let A : Fin 4 → E4 → V := fun j z =>
    ∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![j] l z • b₀ l
  have hr : ∀ j, ContDiffOn ℝ ∞ (r j) U := fun _ => contDiffOn_const
  have hA : A = (fun j z => r j z +
      ∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![j] l z • b₀ l) := by
    funext j z
    exact (zero_add (A j z)).symm
  obtain ⟨f, hf, ha, _⟩ :=
    (the_ordinary_physical_connection_has_all_normalized_slots_and_its_actual_continuous_value_on_the_quarter
      S hg a R hR hU x H r A hx hr hA L hθ).2
  refine ⟨fun z j => f j z, ?_, ?_⟩
  · apply continuousOn_pi.mpr
    intro j
    exact hf j
  · filter_upwards [ha] with z hz
    funext j
    exact hz j

/-- A representative is chosen separately at each configuration.
Agreement with the same zero jet removes that choice from the result. -/
private theorem common_continuous_values
    {X H : Type*} (Q : Set E4) (phys : X → H → Prop)
    (read : H → E4 → Fin 4 → V) (val : X → E4 → Fin 4 → V)
    (supply : ∀ x, ∃ h, phys x h)
    (continuous : ∀ x h, phys x h →
      ∃ f : E4 → Fin 4 → V, ContinuousOn f Q ∧ (f =ᵐ[Flat Q] read h))
    (agree : ∀ x h, phys x h → (read h =ᵐ[Flat Q] val x)) :
    ∃ f : X → E4 → Fin 4 → V,
      (∀ x, ContinuousOn (f x) Q) ∧
      (∀ x, f x =ᵐ[Flat Q] val x) ∧
      ∀ x h, phys x h → (f x =ᵐ[Flat Q] read h) := by
  classical
  have one (x : X) :
      ∃ f : E4 → Fin 4 → V, ContinuousOn f Q ∧ (f =ᵐ[Flat Q] val x) := by
    obtain ⟨h, hh⟩ := supply x
    obtain ⟨f, hf, he⟩ := continuous x h hh
    exact ⟨f, hf, he.trans (agree x h hh)⟩
  choose f hf he using one
  refine ⟨f, hf, he, ?_⟩
  intro x h hh
  exact (he x).trans (agree x h hh).symm


theorem the_same_affine_quarter_reads_all_physical_one_forms_continuously_with_a_uniform_configuration_error_bound :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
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
    let b₀ := ASDDomains.coefficientBasis
    let phys := fun (x : S.Configuration) H => ASDDomains.PhysicalRealization E J S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1)
      (fun _ => 1) x H
    S.GeometryConditions → ∀ (a : P) (R : ℝ),
    let χ := extChartAt (𝓡 4) a
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
    let origin := χ a
    0 < R → Metric.closedBall origin R ⊆ U →
    ∀ L : E4 ≃L[ℝ] E4,
    let θ := fun z : E4 => origin + L z
    let W := Metric.ball (0 : E4) (1/2)
    let Q := Metric.closedBall (0 : E4) (1/4)
    let read := fun (H : ASDAdjoint.CovariantTensor E 1) z (j : Fin 4) =>
      ∑ i : Fin 4, (L (S4StereographicMetric.basis j)).ofLp i •
        (∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![i] l (θ z) • b₀ l)
    MapsTo θ W (Metric.ball origin R) →
    ∃ (C : ℝ) (f : S.Configuration → E4 → Fin 4 → V), 0 ≤ C ∧
      (∀ x, ContinuousOn (f x) Q) ∧
      (∀ (x : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1),
        phys x H → (f x =ᵐ[Flat Q] read H)) ∧
      ∀ x y z, z ∈ Q → ‖f x z - f y z‖ ≤ C * dist x y := by
  intro Knot disk ν omega S G E J P b₀ phys hg a R χ T U origin hR hU L θ W Q read hθ
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  let ms : MeasurableSpace P := borel _
  let bs : BorelSpace P := ⟨rfl⟩
  let q := fun z : E4 => χ.symm (θ z)
  have hgeom : IsOpen W ∧ Q ⊆ W ∧ IsCompact Q ∧ Q ⊆ closure (interior Q) :=
    quarter_geometry
  obtain ⟨ho, hsub, hcompact, hreg⟩ := hgeom
  have hθU : MapsTo θ W U := by
    intro z hz
    exact hU (Metric.ball_subset_closedBall (hθ hz))
  have htarget : MapsTo θ W χ.target := by
    intro z hz
    exact (hθU hz).1
  have hθc : Continuous θ := continuous_const.add L.continuous
  have hqc : ContinuousOn q W :=
    (continuousOn_extChartAt_symm a).comp hθc.continuousOn htarget
  have hqm : AEMeasurable q (Flat W) := hqc.aemeasurable ho.measurableSet
  have hpull : ∀ p : P → Prop, (∀ᵐ c ∂S.measure, p c) →
      ∀ᵐ z ∂(Flat Q), p (q z) := by
    obtain ⟨_, hc, hp, hm⟩ :=
      same_original_metric_volume_supplies_its_actual_affine_physical_measure
        G S.metricData.metric S.measure hg.volume a L W ho (fun _ hz => htarget hz)
    exact pullback_from_affine_volume S.measure ho hsub q hqm hc hp hm
  let D := fun j i : Fin 4 => (L (S4StereographicMetric.basis j)).ofLp i
  have hQ : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet
  have hQθ : MapsTo θ Q U := fun _ hz => hθU (hsub hz)
  obtain ⟨M, _, hM⟩ :=
    the_metric_readout_of_the_original_unweighted_configuration_recovers_every_ordinary_affine_component
      S a θ D Q hQ hQθ hpull
  let zero := fun x : S.Configuration => ASDDomains.zeroJet E J S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) x
  let value := fun (x : S.Configuration) z => M z (zero x (q z))
  have supply (x : S.Configuration) :
      ∃ H : ASDAdjoint.CovariantTensor E 1, phys x H := by
    obtain ⟨H, _, hx⟩ :=
      (the_original_asd_zero_jet_has_its_exact_physical_representative S).1
        (S.order - 1) (fun _ => 1) x
    exact ⟨H, hx⟩
  obtain ⟨f, hf, he, hall⟩ :=
    common_continuous_values Q phys read value supply
      (continuous_affine_read S hg a R hR hU L hθ) hM
  have hcont (x : S.Configuration) :
      ∃ g : E4 → Fin 4 → V, ContinuousOn g Q ∧ (g =ᵐ[Flat Q] value x) :=
    ⟨f x, hf x, he x⟩
  obtain ⟨C, hC, hbound⟩ :=
    all_continuous_linear_tensor_readings_on_one_physical_window_have_the_same_uniform_core_estimate
      S (Fin 4 → V) Q q M hcompact hreg hpull hcont
  refine ⟨C, f, hC, hf, hall, ?_⟩
  intro x y
  exact hbound x y (f x) (f y) (hf x) (hf y) (he x) (he y)

end KnotHolonomy.ProofExecution20261113.OriginalAllUnweightedConfigurationsHaveCommonContinuousOrdinaryReadingsWithOneUniformDifferenceEstimate
