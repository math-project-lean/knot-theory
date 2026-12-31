import KnotHolonomy.ProofExecution20261113.AdjointTensorRealization
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisPhysicalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport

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

namespace KnotHolonomy.ProofExecution20261113.OriginalBranchedChartReadsTheActualUnweightedTensorOnTheFullAxisBall

universe u

/-- The adapted complement chart can be based at a single point for the
whole window. The target condition only concerns the image of the actual
cover point, so the point chosen on the end need not lie in this window. -/
private theorem adaptedTargetOnWindow
    {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (s : Completion.Surface disk) (W : Set E4) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let C := S.atlas.charts s
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
    closure W ⊆ ASDGeometry.uniformizingSource G ν C.chart →
    ∃ q₀ : ASDGeometry.Complement G,
      ∀ z : Off, z.val ∈ closure W →
        ASDAdjoint.coverPoint ν C.chart z ∈
          (originalComplementAdaptedChart G C.chart q₀).target := by
  intro G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro C Off hU
  obtain ⟨q₀⟩ := complement_has_a_point_on_the_original_inner_end G
  refine ⟨q₀, ?_⟩
  intro z hz
  rw [original_complement_adapted_chart_target]
  have hs : ASDGeometry.normalUniformizingCoordinates ν z.val ∈
      C.chart.chart.source := hU hz
  have ht : C.chart.chart (ASDGeometry.normalUniformizingCoordinates ν z.val) ∈
      C.chart.chart.target :=
    C.chart.chart.map_source hs
  exact ht

/-- Evaluate the rank-one read at a singleton list of directions. In
particular the single argument of the tensor is transported by the actual
cover tangent, before the result is read in the fiber isometry. -/
private theorem singletonCoverRead
    {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (s : Completion.Surface disk) :
    let E := S.bundle
    let J := S.adjoint
    let C := S.atlas.charts s
    let Off := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
    let e := S4StereographicMetric.basis
    let b := stdOrthonormalBasis ℝ V
    ∀ (H : ASDAdjoint.CovariantTensor E 1) (z : Off) (w : FullRead 1),
      w = (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 (Module.finrank ℝ V) 1 =>
        b.repr (C.fiberIsometry z
          (H (ASDAdjoint.coverPoint ν C.chart z)
            (fun l => ASDAdjoint.coverTangent ν C.chart z (e (i.1 l))))) i.2)) →
      ∀ j (c : Fin Colors),
        w.ofLp (![j], c) =
          b.repr (originalActualOffAxisCoverTensor E J C 1 H z.val ![e j]) c := by
  intro E J C Off e b H z w hw j c
  let q := ASDAdjoint.coverPoint ν C.chart z
  let tangent := ASDAdjoint.coverTangent ν C.chart z
  have hargs : (fun l : Fin 1 => e (![j] l)) = ![e j] := by
    funext l
    have hzero : l = 0 := Subsingleton.elim _ _
    subst l
    rfl
  have htensor :
      originalActualOffAxisCoverTensor E J C 1 H z.val ![e j] =
        C.fiberIsometry z (H q (fun l => tangent (![e j] l))) :=
    original_actual_off_axis_cover_tensor_full_value E J C 1 H z ![e j]
  let slot := fun v : Fin 1 → E4 =>
    b.repr (C.fiberIsometry z (H q (fun l => tangent (v l)))) c
  calc
    w.ofLp (![j], c) = slot (fun l => e (![j] l)) := by
      subst w
      rfl
    _ = slot ![e j] := congrArg slot hargs
    _ = _ := by rw [htensor]

/-- Specialize the physical estimate before changing measures. This keeps
the full ordered family in flat L² while the singleton identities are
initially asserted in the physical measure of the off-axis subtype. -/
private theorem physicalSingletonJets
    {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (s : Completion.Surface disk) (origin : E4) (R : ℝ) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let C := S.atlas.charts s
    let Ω := Metric.ball origin R
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
    let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
    let μ := (((volume : Measure E4).comap (Subtype.val : Off → E4)).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict (Subtype.val ⁻¹' Ω)
    let b := stdOrthonormalBasis ℝ V
    let e := S4StereographicMetric.basis
    S.GeometryConditions → 0 < ν → 0 < R →
    Metric.closedBall origin R ⊆ ASDGeometry.uniformizingSource G ν C.chart →
    ∀ (x : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1),
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x H →
      ∃ jets : List (Fin 4) → Lp (FullRead 1) 2 (Flat Ω),
        OrderedWeakJets Ω (S.order - 1) jets ∧
        ∀ᵐ z ∂μ, ∀ j (c : Fin Colors),
          (jets [] z.val).ofLp (![j], c) =
            b.repr (originalActualOffAxisCoverTensor E J C 1 H z.val ![e j]) c := by
  classical
  intro G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro C Ω Off ρ μ b e hG hν hR hU x H hx
  have hcl : closure Ω = Metric.closedBall origin R :=
    closure_ball origin hR.ne'
  have hcompact : IsCompact (closure Ω) := by
    rw [hcl]
    exact isCompact_closedBall origin R
  have hsubset : closure Ω ⊆ ASDGeometry.uniformizingSource G ν C.chart := by
    rw [hcl]
    exact hU
  obtain ⟨q₀, htarget⟩ := adaptedTargetOnWindow S s Ω hsubset
  obtain ⟨D, hD, estimate⟩ :=
    same_original_unweighted_physical_tensor_has_its_actual_full_axis_ordered_weak_jets
      S hG hν s q₀ 1 (S.order - 1) Ω
      Metric.isOpen_ball hcompact hsubset htarget
  obtain ⟨jets, hordered, _, hread, _⟩ := estimate x H hx
  refine ⟨jets, hordered, ?_⟩
  filter_upwards [hread] with z hz
  exact singletonCoverRead S s H z (jets [] z.val) hz

/-- Change null sets once, with all directions and colors inside the
predicate. The actual off-axis value then gives the ordinary subtraction
identity for every component of the connection in that same row. -/
private theorem physicalReadSubtractsReference
    {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (s : Completion.Surface disk) (Ω : Set E4) :
    let E := S.bundle
    let J := S.adjoint
    let C := S.atlas.charts s
    let Off := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
    let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
    let μ := (((volume : Measure E4).comap (Subtype.val : Off → E4)).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict (Subtype.val ⁻¹' Ω)
    let b := stdOrthonormalBasis ℝ V
    let e := S4StereographicMetric.basis
    0 < ν → IsOpen Ω →
    Ω ⊆ ASDGeometry.uniformizingSource S.completion ν C.chart →
    ∀ (H : ASDAdjoint.CovariantTensor E 1) (r A : Fin 4 → E4 → V)
      (w : Lp (FullRead 1) 2 (Flat Ω)),
      A = (fun j z => r j z + originalActualOffAxisCoverTensor E J C 1 H z ![e j]) →
      (∀ᵐ z ∂μ, ∀ j (c : Fin Colors),
        (w z.val).ofLp (![j], c) =
          b.repr (originalActualOffAxisCoverTensor E J C 1 H z.val ![e j]) c) →
      ∀ᵐ z ∂(Flat Ω), ∀ j (c : Fin Colors),
        (w z).ofLp (![j], c) = b.repr (A j z - r j z) c := by
  intro E J C Off ρ μ b e hν hopen hU H r A w hA hw
  let value := fun (j : Fin 4) (z : E4) =>
    originalActualOffAxisCoverTensor E J C 1 H z ![e j]
  let row := fun z : Off =>
    ∀ j (c : Fin Colors), (w z.val).ofLp (![j], c) =
      b.repr (value j z.val) c
  have hflat : ∀ᵐ z ∂(Flat Ω), ∃ hz : z ∈ Off, row ⟨z, hz⟩ :=
    same_original_full_cover_weak_read_has_its_flat_almost_everywhere_value
      S hν s Ω hopen hU row hw
  filter_upwards [hflat] with z hz
  obtain ⟨hOff, hrow⟩ := hz
  intro j c
  have hsum : A j z = r j z + value j z :=
    congrFun (congrFun hA j) z
  have hsub : A j z - r j z = value j z := by
    rw [hsum, add_sub_cancel_left]
  rw [hsub]
  exact hrow j c

/-- The reference is smooth on the whole source, including the normal
axis. Evaluation at a fixed direction and application of the specified
continuous linear map preserve this smoothness on the chosen ball. -/
private theorem smoothReferenceComponents
    (U Ω : Set E4) (hU : Ω ⊆ U)
    (Y : E4 → E4 →L[ℝ] V →L[ℝ] V)
    (Z : (V →L[ℝ] V) →L[ℝ] V)
    (hY : ContDiffOn ℝ ∞ Y U) :
    ∀ j : Fin 4, ContDiffOn ℝ ∞
      (fun z => Z (Y z (S4StereographicMetric.basis j))) Ω := by
  intro j
  let v := S4StereographicMetric.basis j
  have hYΩ : ContDiffOn ℝ ∞ Y Ω := hY.mono hU
  have hconst : ContDiffOn ℝ ∞ (fun _ : E4 => v) Ω :=
    contDiffOn_const
  have heval : ContDiffOn ℝ ∞ (fun z => Y z v) Ω :=
    hYΩ.clm_apply hconst
  exact Z.contDiff.comp_contDiffOn heval


theorem the_actual_cover_connection_minus_its_reference_has_the_original_ordered_jet_through_the_axis :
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
      let Ω := Metric.ball origin R
      0 < R → Metric.closedBall origin R ⊆ ASDGeometry.uniformizingSource G ν C.chart →
      ∀ (x : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1)
        (Y : E4 → E4 →L[ℝ] V →L[ℝ] V) (Z : (V →L[ℝ] V) →L[ℝ] V)
        (A : Fin 4 → E4 → V),
        let r := fun j z => Z (Y z (e j))
        phys x H → ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint Y →
        A = (fun j z => r j z + originalActualOffAxisCoverTensor E J C 1 H z ![e j]) →
        (∀ j, ContDiffOn ℝ ∞ (r j) Ω) ∧
        ∃ jets : List (Fin 4) → Lp (FullRead 1) 2 (Flat Ω),
          OrderedWeakJets Ω (S.order - 1) jets ∧
          ∀ᵐ z ∂(Flat Ω), ∀ j (c : Fin Colors),
            (jets [] z).ofLp (![j], c) = b.repr (A j z - r j z) c := by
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
  intro b e phys hG hν s origin R C Ω hR hclosed x H Y Z A r hx hY hA
  let U := ASDGeometry.uniformizingSource G ν C.chart
  have hU : Ω ⊆ U :=
    Set.Subset.trans Metric.ball_subset_closedBall hclosed
  have href : ContDiffOn ℝ ∞ Y U := hY.1
  have hsmooth : ∀ j, ContDiffOn ℝ ∞ (r j) Ω :=
    smoothReferenceComponents U Ω hU Y Z href
  refine ⟨hsmooth, ?_⟩
  obtain ⟨jets, hordered, hphysical⟩ :=
    physicalSingletonJets S s origin R hG hν hR hclosed x H hx
  refine ⟨jets, hordered, ?_⟩
  exact physicalReadSubtractsReference S s Ω hν Metric.isOpen_ball hU
    H r A (jets []) hA hphysical

end KnotHolonomy.ProofExecution20261113.OriginalBranchedChartReadsTheActualUnweightedTensorOnTheFullAxisBall
