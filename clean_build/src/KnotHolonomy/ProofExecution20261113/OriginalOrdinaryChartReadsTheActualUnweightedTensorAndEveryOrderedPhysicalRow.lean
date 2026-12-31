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
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineTangentReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryPhysicalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartReadsTheActualUnweightedTensorAndEveryOrderedPhysicalRow

universe u

/-- The closed ball stays inside both domains.  Keeping its closure here lets
the physical theorem use the very same open set as the weak test identities. -/
private theorem centered_window
    (origin : E4) (U : Set E4) (R : ℝ)
    (hU : IsOpen U) (hR : 0 < R)
    (hsub : Metric.closedBall origin R ⊆ U)
    (r : Fin 4 → E4 → V) (hr : ∀ j, ContDiffOn ℝ ∞ (r j) U) :
    let coord := fun z : E4 => origin + z
    let Ω := Metric.ball (0 : E4) R
    IsOpen (coord ⁻¹' U) ∧ IsOpen Ω ∧ IsCompact (closure Ω) ∧
    closure Ω ⊆ coord ⁻¹' U ∧
    ∀ j, ContDiffOn ℝ ∞ (fun z => r j (coord z)) Ω := by
  intro coord Ω
  have hc : ContDiff ℝ ∞ coord := contDiff_const.add contDiff_id
  have hcl : closure Ω = Metric.closedBall (0 : E4) R :=
    closure_ball (0 : E4) (ne_of_gt hR)
  have hmap : closure Ω ⊆ coord ⁻¹' U := by
    intro z hz
    rw [hcl] at hz
    apply hsub
    change dist (origin + z) origin ≤ R
    simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using
      (Metric.mem_closedBall.mp hz)
  have hcompact : IsCompact (closure Ω) := by
    rw [hcl]
    exact isCompact_closedBall _ _
  refine ⟨hU.preimage hc.continuous, Metric.isOpen_ball, hcompact, hmap, ?_⟩
  intro j
  exact (hr j).comp hc.contDiffOn (fun _ hz => hmap (subset_closure hz))

/-- Absolute continuity in the direction needed to read the zero word.
Continuity and strict positivity are used only on the restricted window. -/
private theorem recover_flat_read
    (Ω : Set E4) (hΩ : IsOpen Ω) (ρ : E4 → ℝ)
    (hc : ContDiffOn ℝ ∞ ρ Ω)
    (hp : ∀ z ∈ Ω, 0 < ρ z)
    (f g : E4 → FullRead 1)
    (heq : f =ᵐ[(Flat Ω).withDensity (fun z => ENNReal.ofReal (ρ z))] g) :
    f =ᵐ[Flat Ω] g := by
  let density := fun z => ENNReal.ofReal (ρ z)
  have hm : AEMeasurable ρ (Flat Ω) :=
    (hc.continuousOn.aestronglyMeasurable hΩ.measurableSet).aemeasurable
  have hd : AEMeasurable density (Flat Ω) := hm.ennreal_ofReal
  have hmem : ∀ᵐ z ∂(Flat Ω), z ∈ Ω :=
    ae_restrict_mem hΩ.measurableSet
  have hn : ∀ᵐ z ∂(Flat Ω), density z ≠ 0 := by
    filter_upwards [hmem] with z hz
    exact (ENNReal.ofReal_pos.mpr (hp z hz)).ne'
  have hac : Flat Ω ≪ (Flat Ω).withDensity density :=
    withDensity_absolutelyContinuous' hd hn
  exact hac.ae_le heq

/-- Translation acts by the identity on tangent directions.  The resulting
vector lives in the actual tangent fiber of the inverse chart. -/
private theorem translated_direction
    {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
    [IsManifold (𝓡 4) ∞ M] (a : M) (z : E4)
    (hz : extChartAt (𝓡 4) a a + z ∈ (extChartAt (𝓡 4) a).target)
    (i : Fin 4) :
    let χ := extChartAt (𝓡 4) a
    let coord := fun y : E4 => χ a + y
    mfderiv 𝓘(ℝ,E4) (𝓡 4) (fun y => χ.symm (coord y)) z
      (EuclideanSpace.single i (1 : ℝ)) =
      chartFrame a (coord z) i := by
  intro χ coord
  let L := ContinuousLinearEquiv.refl ℝ E4
  have htrans : HasMFDerivAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) coord z L.toContinuousLinearMap :=
    (L.toContinuousLinearMap.hasFDerivAt.const_add (χ a)).hasMFDerivAt
  have hinv : MDifferentiableAt 𝓘(ℝ,E4) (𝓡 4) χ.symm (coord z) := by
    simpa only [χ, coord, mfld_simps, mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 4) hz)
  have hchain := mfderiv_comp z hinv htrans.mdifferentiableAt
  change mfderiv 𝓘(ℝ,E4) (𝓡 4) (χ.symm ∘ coord) z
    (EuclideanSpace.single i (1 : ℝ)) = _
  rw [hchain, htrans.mfderiv]
  unfold chartFrame
  rw [EuclideanSpace.basisFun_apply]
  rfl


private theorem reconstruct_tensor_from_coefficients :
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
    let b := ASDDomains.coefficientBasis
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let U := fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet)
    ∀ (a : P) (z : Model 4), z ∈ U a →
      ∀ (A : ASDAdjoint.CovariantTensor E 1) (i : Fin 4),
        (∑ l, CovariantWeakSobolev.tensorCoefficient V b A a ![i] l z • b l) =
          (T a).continuousLinearMapAt ℝ ((χ a).symm z)
            (A ((χ a).symm z) ![chartFrame a z i]) := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P b χ T U a z hz A i
  let x := (χ a).symm z
  have hx : x ∈ (T a).baseSet := hz.2
  have hargs : (fun j : Fin 1 => chartFrame a z (![i] j)) =
      ![chartFrame a z i] := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  let v := A x ![chartFrame a z i]
  let y := (T a).continuousLinearMapAt ℝ x v
  have hentry (l : Fin ASDDomains.coefficientDimension) :
      CovariantWeakSobolev.tensorCoefficient V b A a ![i] l z = b.repr y l := by
    change b.repr ((T a) ⟨x, A x (fun j : Fin 1 => chartFrame a z (![i] j))⟩).2 l =
      b.repr ((T a).continuousLinearMapAt ℝ x v) l
    rw [hargs, (T a).continuousLinearMapAt_apply_of_mem ℝ hx]
  calc
    _ = ∑ l, b.repr y l • b l := by
      apply Finset.sum_congr rfl
      intro l _
      rw [hentry l]
    _ = y := b.sum_repr y

/-- Apply the physical theorem on the translated chart and retain all ordered
rows, with the zero word read on the same flat measure as the tests. -/
private theorem physical_rows_on_centered_window :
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
    S.GeometryConditions → ∀ (a : P) (Ω : Set E4),
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let coord := fun z : E4 => χ a + z
      let Uhat := coord ⁻¹' (χ.target ∩ (χ.symm ⁻¹' T.baseSet))
      let q := fun z => χ.symm (coord z)
      let d := fun z (i : Fin 4) =>
        mfderiv 𝓘(ℝ,E4) (𝓡 4) q z (EuclideanSpace.single i (1 : ℝ))
      let b := stdOrthonormalBasis ℝ V
      IsOpen Uhat → IsOpen Ω → IsCompact (closure Ω) → closure Ω ⊆ Uhat →
      ∀ (x : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1),
        ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x H →
        ∃ jets : List (Fin 4) → Lp (FullRead 1) 2 (Flat Ω),
          OrderedWeakJets Ω (S.order - 1) jets ∧
          ∀ᵐ z ∂(Flat Ω), ∀ j (c : Fin Colors),
            (jets [] z).ofLp (![j], c) =
              b.repr (T.continuousLinearMapAt ℝ (q z)
                (H (q z) (fun s : Fin 1 => d z (![j] s)))) c := by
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
  intro hGeom a Ω χ T coord Uhat q d b hu ho hc hs x H hx
  let L := ContinuousLinearEquiv.refl ℝ E4
  have huχ (z : E4) (hz : z ∈ Uhat) : coord z ∈ χ.target := hz.1
  have hoχ (z : E4) (hz : z ∈ Ω) : coord z ∈ χ.target :=
    huχ z (hs (subset_closure hz))
  have hchart : Uhat ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain E J a :=
    Set.Subset.rfl
  obtain ⟨_, hρ, hp, _⟩ :=
    same_original_metric_volume_supplies_its_actual_affine_physical_measure
      G S.metricData.metric S.measure hGeom.volume a L Uhat hu huχ
  have hm := (same_original_metric_volume_supplies_its_actual_affine_physical_measure
      G S.metricData.metric S.measure hGeom.volume a L Ω ho hoχ).2.2.2
  -- Only the auxiliary smooth weight is specialized.  All geometry, the
  -- original configuration and the tensor witness are passed unchanged.
  let S₁ : ASDSetup.Raw disk ν omega := { S with weight := fun _ => 1 }
  have hg : S₁.GeometryConditions :=
    ⟨hGeom.order_admissible, hGeom.metric, hGeom.volume, hGeom.ambient_smooth,
      hGeom.ambient_su2, hGeom.parallelReduction, hGeom.angular,
      hGeom.normalReference, hGeom.ends, hGeom.atlasReduction, hGeom.coverConnection⟩
  obtain ⟨_, _, jets, hread, _, hweak, _⟩ :=
    same_original_unweighted_physical_tensor_has_its_actual_ordinary_ordered_weak_jets
      S₁ hg contMDiff_const (fun _ => zero_lt_one)
      a L Uhat Ω hu ho hc hs hchart hρ hp hm 1 (S.order - 1) x H hx
  refine ⟨jets, hweak, ?_⟩
  have hΩU : Ω ⊆ Uhat := subset_closure.trans hs
  have hflat := recover_flat_read Ω ho _ (hρ.mono hΩU)
    (fun z hz => hp z (hΩU hz)) _ _ hread
  filter_upwards [hflat] with z hz
  intro j c
  exact congrArg (fun y : FullRead 1 => y.ofLp (![j], c)) hz


theorem the_actual_ordinary_connection_minus_its_reference_recovers_the_original_ordered_weak_jet_at_each_slot :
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
    let phys := fun (x : S.Configuration) H => ASDDomains.PhysicalRealization E J S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1)
      (fun _ => 1) x H
    let b₀ := ASDDomains.coefficientBasis
    S.GeometryConditions → ∀ (a : P) (R : ℝ),
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      let origin := χ a
      let Ω := Metric.ball (0 : E4) R
      0 < R → Metric.closedBall origin R ⊆ U →
      ∀ (x : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1)
        (r A : Fin 4 → E4 → V),
        phys x H → (∀ j, ContDiffOn ℝ ∞ (r j) U) →
        A = (fun j z => r j z +
          ∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![j] l z • b₀ l) →
        (∀ j, ContDiffOn ℝ ∞ (fun z => r j (origin + z)) Ω) ∧
        ∃ jets : List (Fin 4) → Lp (FullRead 1) 2 (Flat Ω),
          OrderedWeakJets Ω (S.order - 1) jets ∧
          ∀ᵐ z ∂(Flat Ω), ∀ j (c : Fin Colors),
            (jets [] z).ofLp (![j], c) = b.repr (A j (origin + z) - r j (origin + z)) c := by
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
  intro b phys b₀ hg a R χ T U origin Ω hR hsub x H r A hx hr hA
  have hopen : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  obtain ⟨hu, ho, hc, hs, hsmooth⟩ :=
    centered_window origin U R hopen hR hsub r hr
  obtain ⟨jets, hw, hread⟩ :=
    physical_rows_on_centered_window S hg a Ω hu ho hc hs x H hx
  refine ⟨hsmooth, jets, hw, ?_⟩
  have hmem : ∀ᵐ z ∂(Flat Ω), z ∈ Ω := ae_restrict_mem ho.measurableSet
  filter_upwards [hmem, hread] with z hz hzread
  intro j c
  let y := origin + z
  let q := fun w : E4 => χ.symm (origin + w)
  let dir := fun i : Fin 4 =>
    mfderiv 𝓘(ℝ,E4) (𝓡 4) q z (EuclideanSpace.single i (1 : ℝ))
  have hy : y ∈ U := hs (subset_closure hz)
  have hdir (i : Fin 4) : dir i = chartFrame a y i :=
    translated_direction a z hy.1 i
  have hargs : (fun s : Fin 1 => dir (![j] s)) = ![chartFrame a y j] := by
    funext s
    have hs0 : s = 0 := Subsingleton.elim _ _
    subst s
    exact hdir j
  have hvalue : A j y - r j y =
      T.continuousLinearMapAt ℝ (q z) (H (q z) ![chartFrame a y j]) := by
    rw [hA]
    change r j y + (∑ l, CovariantWeakSobolev.tensorCoefficient
      V b₀ H a ![j] l y • b₀ l) - r j y = _
    rw [add_sub_cancel_left]
    exact reconstruct_tensor_from_coefficients S a y hy H j
  refine (hzread j c).trans ?_
  change b.repr (T.continuousLinearMapAt ℝ (q z)
      (H (q z) (fun s : Fin 1 => dir (![j] s)))) c =
    b.repr (A j y - r j y) c
  rw [hargs, hvalue]

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartReadsTheActualUnweightedTensorAndEveryOrderedPhysicalRow
