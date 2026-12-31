import KnotHolonomy.ProofExecution20261113.OriginalBoundaryParallelSectionsKillTheReferenceCurvatureOnBothEnds
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalHeightCutoffIsConstantOffTheTwoActualEnds
import KnotHolonomy.ProofExecution20261113.OriginalSinglePlaneCurvatureKillsTheActualKappaDensity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

open Module KnotHolonomy.FullContracts20261013.ASDSectors
open scoped MeasureTheory Matrix.Norms.Elementwise Bundle
open KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues
open KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer
open OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open OriginalSinglePlaneCurvatureKillsTheActualKappaDensity
open OriginalPhysicalHeightCutoffIsConstantOffTheTwoActualEnds
open OriginalBoundaryParallelSectionsKillTheReferenceCurvatureOnBothEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatBoundaryLocalizesThePhysicalReferenceKappaToTheUnitCore

universe u

variable {K : Representative} {disk : ImmersedDisk K}

/-- Transport a dependent two-form value from an actual end chart.
The range equality is in the ambient completion, whereas the equality
used to transport the vanishing tensor is in the complement. -/
private theorem read_end_at_point
    (G : Completion.Geometry disk) (E : FramedSU2Bundle.{u} disk G)
    (F : ASDClosedGraph.TwoForm E)
    (hend : ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) e p ∉ range (Completion.surfaceMap disk)),
      1 < p.2.val → F (ASDGeometry.endPoint G e p hp) = 0)
    (q : ASDGeometry.Complement G) (e : Bool) (p : UnitS3 × Completion.PositiveTime)
    (ht : 1 < p.2.val) (he : q.val = ASDGeometry.openEndMap (d := disk) e p) :
    F q = 0 := by
  have hp : ASDGeometry.openEndMap (d := disk) e p ∉ range (Completion.surfaceMap disk) := by
    rw [← he]
    exact q.property
  have hq : q = ASDGeometry.endPoint G e p hp := Subtype.ext he
  rw [hq]
  exact hend e p hp ht

/-- This argument only closes the nonzero set in the punctured carrier.
The additional excision below is what gives compact support. -/
private theorem unit_support (G : Completion.Geometry disk)
    (f : ASDGeometry.Complement G → ℝ)
    (hz : ∀ q : ASDGeometry.Complement G, 1 < actualCompletedHeight disk q.val → f q = 0) :
    tsupport f ⊆ {q | actualCompletedHeight disk q.val ≤ 1} := by
  have hv : Continuous (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) :=
    continuous_subtype_val
  have ht := (actualCompletedHeight_continuous disk).comp hv
  refine closure_minimal ?_ (isClosed_le ht continuous_const)
  intro q hq
  change actualCompletedHeight disk q.val ≤ 1
  exact le_of_not_gt fun h => hq (hz q h)

/-- A scalar weight can be truncated at either end without changing
the weighted density. Its derivative term vanishes on the same support. -/
private theorem weighted_read {P : Type} (f τ : P → ℝ)
    (h : ∀ p, τ p ≠ 1 → f p = 0) :
    τ * f = f ∧ ∀ ψ : P → ℝ, (ψ * τ) * f = ψ * f := by
  have hm : τ * f = f := by
    funext q
    change τ q * f q = f q
    by_cases ht : τ q = 1
    · rw [ht, one_mul]
    · rw [h q ht, mul_zero]
  exact ⟨hm, fun ψ => by rw [mul_assoc, hm]⟩

/-- Keep both forms of the restriction, so integrability is used only
for the estimate and never inferred from the value of a total integral. -/
private theorem restrict_density {P : Type} [MeasurableSpace P]
    (μ : Measure P) (f : P → ℝ) (W : Set P) (hz : ∀ q ∉ W, f q = 0) :
    (∫ q in W, f q ∂μ) = (∫ q, f q ∂μ) ∧
    (Integrable f μ → IntegrableOn f W μ ∧
      |∫ q, f q ∂μ| ≤ ∫ q in W, |f q| ∂μ) := by
  have he : (∫ q in W, f q ∂μ) = ∫ q, f q ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hz
  refine ⟨he, ?_⟩
  intro hf
  refine ⟨hf.integrableOn, ?_⟩
  rw [← he]
  exact abs_integral_le_integral_abs

theorem flat_boundary_localizes_the_physical_reference_kappa_to_the_unit_core :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → S.BoundaryIsFlat →
    ∀ FA : ASDClosedGraph.TwoForm S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val FA →
    let G := S.completion
    let P := ASDGeometry.Complement G
    let t := fun q : P => actualCompletedHeight disk q.val
    let w := ASDClosedGraph.traceWedgeCoefficient S.bundle FA
    let ρ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric FA
    let κ := ASDConfiguration.kappaDensity S.bundle S.metricData.metric S.reference
    let k := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference
    let vanish := fun q : P => FA q = 0 ∧ w q = 0 ∧ ρ q = 0 ∧ κ q = 0 ∧
      ∀ i j : Fin 4, rank_curv (originalNativeMatrixColumn S.bundle S.reference q)
        i j (originalRelativeNativeChartCenter q) = 0
    letI : MeasurableSpace P := borel P
    (∀ q : P, 1 < t q → vanish q) ∧
    (∀ (q : P) (e : Bool) (p : UnitS3 × Completion.PositiveTime),
      1 < p.2.val → q.val = ASDGeometry.openEndMap (d := disk) e p → vanish q) ∧
    tsupport w ⊆ {q | t q ≤ 1} ∧ tsupport ρ ⊆ {q | t q ≤ 1} ∧
    tsupport κ ⊆ {q | t q ≤ 1} ∧
    (∀ W : Set P, {q | t q ≤ 1} ⊆ W →
      (∫ q in W, κ q ∂S.measure) = k ∧
      (ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference →
        IntegrableOn κ W S.measure ∧ |k| ≤ ∫ q in W, |κ q| ∂S.measure)) ∧
    ∀ χ χ' : ℝ → ℝ,
    ContDiff ℝ ∞ χ → (∀ r, HasDerivAt χ (χ' r) r) → Continuous χ' →
    (∀ r, χ r ∈ Icc (0 : ℝ) 1) →
    (∀ r ≤ (5 : ℝ) / 4, χ r = 0 ∧ χ' r = 0) →
    (∀ r ≥ (7 : ℝ) / 4, χ r = 1 ∧ χ' r = 0) →
    let τ := fun q : P => 1 - χ (t q)
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ ∧
    (∀ q : P, τ q ≠ 1 ∨ mvfderiv (𝓡 4) τ q ≠ 0 → vanish q) ∧
    (∀ q ∈ tsupport κ, (τ =ᶠ[𝓝 q] fun _ => 1) ∧ mvfderiv (𝓡 4) τ q = 0) ∧
    tsupport κ ⊆ nativeCore G ∧
    (∫ q in nativeCore G, κ q ∂S.measure) = k ∧
    τ * w = w ∧ τ * ρ = ρ ∧ τ * κ = κ ∧
    (∀ q : P, κ q • mvfderiv (𝓡 4) τ q = 0) ∧
    (∀ ψ : P → ℝ, (ψ * τ) * κ = ψ * κ) ∧
    ∀ V : Set (Completion.Ambient disk), IsOpen V → range (Completion.surfaceMap disk) ⊆ V →
    ∀ ψ : P → ℝ, (∀ q : P, q.val ∈ V → ψ q = 0) →
    let R := {q : P | t q ≤ 1 ∧ q.val ∉ V}
    IsCompact R ∧ tsupport (ψ * κ) ⊆ R ∧ HasCompactSupport (ψ * κ) ∧
    (∫ q in R, ψ q * κ q ∂S.measure) = ∫ q, (ψ * τ) q * κ q ∂S.measure := by
  intro K disk ν omega S hG hB FA hFA G P t w ρ κ k vanish
  let _ : MeasurableSpace P := borel P
  have hend := boundary_parallel_sections_kill_the_reference_curvature_on_both_ends
    S.bundle S.boundary S.reference hB hG.ends FA hFA
  have hread (q : P) (e : Bool) (p : UnitS3 × Completion.PositiveTime)
      (ht : 1 < p.2.val) (he : q.val = ASDGeometry.openEndMap (d := disk) e p) :
      vanish q := by
    have hz := read_end_at_point G S.bundle FA hend q e p ht he
    obtain ⟨⟨hw, hρ, hκ⟩, hr⟩ :=
      (the_single_plane_curvature_kills_the_actual_kappa_density
        S S.reference FA hFA q).2 hz
    exact ⟨hz, hw, hρ, hκ, hr⟩
  have hout (q : P) (ht : 1 < t q) : vanish q := by
    obtain ⟨e, p, hp, he⟩ := actual_completed_height_above_core_is_on_an_original_end
      disk 1 (by norm_num) q.val ht
    exact hread q e p hp he.symm
  have hs : tsupport κ ⊆ {q | t q ≤ 1} := unit_support G κ (fun q h => (hout q h).2.2.2.1)
  have hW (W : Set P) (h : {q | t q ≤ 1} ⊆ W) :=
    restrict_density S.measure κ W (by
      intro q hq
      have ht : 1 < t q := lt_of_not_ge fun hle => hq (h hle)
      exact (hout q ht).2.2.2.1)
  refine ⟨hout, hread, unit_support G w (fun q h => (hout q h).2.1),
    unit_support G ρ (fun q h => (hout q h).2.2.1), hs, hW, ?_⟩
  intro χ χ' hχ hd hc hbox hlo hhi τ
  obtain ⟨hτ, hchange, _, _, _, _, _, _, _, _, hgerm, _, _, hcore, _, hexcise⟩ :=
    physical_height_cutoff_is_constant_off_the_two_actual_ends
      S hG χ χ' hχ hd hc hbox hlo hhi
  have hx (q : P) (h : τ q ≠ 1 ∨ mvfderiv (𝓡 4) τ q ≠ 0) : vanish q := by
    obtain ⟨e, p, hp, he⟩ := hchange q h
    exact hread q e p hp he
  have hsub : {q | t q ≤ 1} ⊆ nativeCore G := fun q hq => (hcore q).mpr hq
  have hm := weighted_read κ τ (fun q h => (hx q (Or.inl h)).2.2.2.1)
  refine ⟨hτ, hx, ?_, fun q hq => hsub (hs hq), (hW _ hsub).1,
    (weighted_read w τ (fun q h => (hx q (Or.inl h)).2.1)).1,
    (weighted_read ρ τ (fun q h => (hx q (Or.inl h)).2.2.1)).1,
    hm.1, ?_, hm.2, ?_⟩
  · intro q hq
    have hle : t q ≤ 1 := hs hq
    exact hgerm q (lt_of_le_of_lt hle (by norm_num))
  · intro q
    by_cases h : mvfderiv (𝓡 4) τ q = 0
    · rw [h, smul_zero]
    · rw [(hx q (Or.inr h)).2.2.2.1, zero_smul]
  · intro V ho ha ψ hz R
    have hR : IsCompact R := (hexcise V ho ha).2.1
    let _ := G.ambientT2
    have hzero (q : P) (hq : q ∉ R) : (ψ * κ) q = 0 := by
      change ψ q * κ q = 0
      by_cases hv : q.val ∈ V
      · rw [hz q hv, zero_mul]
      · have ht : 1 < t q := lt_of_not_ge fun h => hq ⟨h, hv⟩
        rw [(hout q ht).2.2.2.1, mul_zero]
    have hsupport : tsupport (ψ * κ) ⊆ R := by
      refine closure_minimal ?_ hR.isClosed
      intro q hq
      by_contra h
      exact hq (hzero q h)
    refine ⟨hR, hsupport, hR.of_isClosed_subset (isClosed_tsupport _) hsupport, ?_⟩
    change (∫ q in R, (ψ * κ) q ∂S.measure) = ∫ q, ((ψ * τ) * κ) q ∂S.measure
    rw [hm.2 ψ]
    exact (restrict_density S.measure (ψ * κ) R hzero).1

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → S.BoundaryIsFlat →
    ∀ FA : ASDClosedGraph.TwoForm S.bundle,
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val FA →
    let G := S.completion
    let P := ASDGeometry.Complement G
    let t := fun q : P => actualCompletedHeight disk q.val
    let w := ASDClosedGraph.traceWedgeCoefficient S.bundle FA
    let ρ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric FA
    let κ := ASDConfiguration.kappaDensity S.bundle S.metricData.metric S.reference
    let k := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference
    let vanish := fun q : P => FA q = 0 ∧ w q = 0 ∧ ρ q = 0 ∧ κ q = 0 ∧
      ∀ i j : Fin 4, rank_curv (originalNativeMatrixColumn S.bundle S.reference q)
        i j (originalRelativeNativeChartCenter q) = 0
    letI : MeasurableSpace P := borel P
    (∀ q : P, 1 < t q → vanish q) ∧
    (∀ (q : P) (e : Bool) (p : UnitS3 × Completion.PositiveTime),
      1 < p.2.val → q.val = ASDGeometry.openEndMap (d := disk) e p → vanish q) ∧
    tsupport w ⊆ {q | t q ≤ 1} ∧ tsupport ρ ⊆ {q | t q ≤ 1} ∧
    tsupport κ ⊆ {q | t q ≤ 1} ∧
    (∀ W : Set P, {q | t q ≤ 1} ⊆ W →
      (∫ q in W, κ q ∂S.measure) = k ∧
      (ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure S.reference →
        IntegrableOn κ W S.measure ∧ |k| ≤ ∫ q in W, |κ q| ∂S.measure)) ∧
    ∀ χ χ' : ℝ → ℝ,
    ContDiff ℝ ∞ χ → (∀ r, HasDerivAt χ (χ' r) r) → Continuous χ' →
    (∀ r, χ r ∈ Icc (0 : ℝ) 1) →
    (∀ r ≤ (5 : ℝ) / 4, χ r = 0 ∧ χ' r = 0) →
    (∀ r ≥ (7 : ℝ) / 4, χ r = 1 ∧ χ' r = 0) →
    let τ := fun q : P => 1 - χ (t q)
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ ∧
    (∀ q : P, τ q ≠ 1 ∨ mvfderiv (𝓡 4) τ q ≠ 0 → vanish q) ∧
    (∀ q ∈ tsupport κ, (τ =ᶠ[𝓝 q] fun _ => 1) ∧ mvfderiv (𝓡 4) τ q = 0) ∧
    tsupport κ ⊆ nativeCore G ∧
    (∫ q in nativeCore G, κ q ∂S.measure) = k ∧
    τ * w = w ∧ τ * ρ = ρ ∧ τ * κ = κ ∧
    (∀ q : P, κ q • mvfderiv (𝓡 4) τ q = 0) ∧
    (∀ ψ : P → ℝ, (ψ * τ) * κ = ψ * κ) ∧
    ∀ V : Set (Completion.Ambient disk), IsOpen V → range (Completion.surfaceMap disk) ⊆ V →
    ∀ ψ : P → ℝ, (∀ q : P, q.val ∈ V → ψ q = 0) →
    let R := {q : P | t q ≤ 1 ∧ q.val ∉ V}
    IsCompact R ∧ tsupport (ψ * κ) ⊆ R ∧ HasCompactSupport (ψ * κ) ∧
    (∫ q in R, ψ q * κ q ∂S.measure) = ∫ q, (ψ * τ) q * κ q ∂S.measure := flat_boundary_localizes_the_physical_reference_kappa_to_the_unit_core.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFlatBoundaryLocalizesThePhysicalReferenceKappaToTheUnitCore
