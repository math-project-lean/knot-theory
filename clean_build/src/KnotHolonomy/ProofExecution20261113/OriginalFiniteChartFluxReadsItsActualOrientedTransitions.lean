import KnotHolonomy.ProofExecution20261113.OriginalNormalChartsHaveTheirActualFinitePartitionFlux
import KnotHolonomy.ProofExecution20261113.OriginalCoreNormalCurvatureHasActualLocalizedSignedStokes
import KnotHolonomy.ProofExecution20261113.OriginalNormalChartOverlapHasItsActualCompactCurvatureDefect

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold BigOperators
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open KnotHolonomy.ProofExecution20261113.OriginalNormalChartsHaveTheirActualFinitePartitionFlux
open KnotHolonomy.ProofExecution20261113.OriginalCoreNormalCurvatureHasActualLocalizedSignedStokes
open KnotHolonomy.ProofExecution20261113.OriginalNormalChartOverlapHasItsActualCompactCurvatureDefect

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteChartFluxReadsItsActualOrientedTransitions

open private physicalCoord physicalCoord_forward_inverse from KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open private chartLift chart_inverse_signed_value from KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsProperSourceIntrinsicIntegral

local notation "E" => Model 2
local notation "I" => 𝓡∂ 2
local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "χ" => CompletionOrientedNormalFrame.surfaceChart
local notation "φ" => Completion.surfaceCore

section Consumer
variable {K : Representative} (d : ImmersedDisk K)
local instance : ChartedSpace (Model 4) (Completion.Ambient d) := (G₀ d).ambientCharts
local instance : IsManifold (𝓡 4) ∞ (Completion.Ambient d) := (G₀ d).ambientManifold
local instance : ChartedSpace E (Completion.Surface d) := (G₀ d).surfaceCharts
local instance : IsManifold (𝓡 2) ∞ (Completion.Surface d) := (G₀ d).surfaceManifold
local notation "Core" => PuncturedSource d
local notation "Σ" => Completion.Surface d
local notation "F" => TangentSpace I
local notation "CF" => TangentSpace (𝓡 2)

/-- The chart data determine the same operator, not just its integral. -/
private theorem actual_curvature_witness_unique
    (Ω Ω' : ∀ q : Σ, CF q →L[ℝ] CF q →L[ℝ] ℝ) (α α' : ProperSourceTwoForm d)
    (h : readsActualCurvature d Ω α) (h' : readsActualCurvature d Ω' α') :
    Ω = Ω' ∧ α = α' := by
  have hΩ : Ω = Ω' := by
    funext q
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    let e := χ d q
    let y := e.symm q
    have hq : q ∈ e.target := (CompletionOrientedNormalFrame.surfaceChart_spec d q).2.1
    have hy : y ∈ e.source := e.symm.map_source hq
    let U := mvfderiv (𝓡 2) e.symm q u
    let V := mvfderiv (𝓡 2) e.symm q v
    have hc := (h.1 q y hy U V).trans (h'.1 q y hy U V).symm
    rw [chart_inverse_signed_value d q q hq, chart_inverse_signed_value d q q hq,
      show e y = q from e.right_inv hq] at hc
    exact hc
  refine ⟨hΩ, ?_⟩
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv := h.2 p v
  rw [hΩ] at hv
  exact hv.trans (h'.2 p v).symm

private theorem normal_potential_reads_tangent (a : Σ) (p : Core)
    (hp : p ∈ goodCorePatch d a) (v : F p) :
    physicalChartCorePotential d a p v =
      CompletionScalarNormalReadout.scalarConnection d a (φ d p)
        (mfderiv I (𝓡 2) (φ d) p v) := by
  let y := physicalCoord d a p
  let u := mvfderiv I (physicalCoord d a) p v
  change CompletionScalarNormalReadout.chartConnection d a y u = _
  rw [CompletionScalarNormalReadout.chartConnection_apply]
  change CompletionScalarNormalReadout.scalarConnection d a (χ d a y)
    (chartLift d a y u) = _
  rw [physicalCoord_forward_inverse d a p hp, show χ d a y = φ d p from (χ d a).right_inv hp]

/-- On the genuine common domain, A_b - A_a is the pullback of the ordered
positive rotation a → b; therefore A_a - A_b uses its negative. -/
private theorem actual_positive_rotation_reads_difference (a b : Σ) (p : Core)
    (ha : p ∈ goodCorePatch d a) (hb : p ∈ goodCorePatch d b) (v : F p) :
    physicalChartCorePotential d b p v = physicalChartCorePotential d a p v +
      actualRotationOneForm d a b (physicalCoord d a p) (mvfderiv I (physicalCoord d a) p v) := by
  let x := φ d p
  let y := physicalCoord d a p
  let u := mvfderiv I (physicalCoord d a) p v
  have hx : χ d a y = x := (χ d a).right_inv ha
  have hy : y ∈ actualOverlap d a b := by
    refine ⟨(χ d a).symm.map_source ha, ?_⟩
    change χ d a y ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a ∩
      CompletionNormalQuotientLocalFactory.localBaseSet d b
    rw [hx, ← (CompletionOrientedNormalFrame.surfaceChart_spec d a).1,
      ← (CompletionOrientedNormalFrame.surfaceChart_spec d b).1]
    exact ⟨ha, hb⟩
  have h := congrArg (fun A : E →L[ℝ] ℝ => A u) (actualSecondFrameInFirst_eq d a b hy)
  rw [add_apply] at h
  change CompletionScalarNormalReadout.scalarConnection d b (χ d a y) (chartLift d a y u) =
    physicalChartCorePotential d a p v + actualRotationOneForm d a b y u at h
  rw [physicalCoord_forward_inverse d a p ha, hx] at h
  exact (normal_potential_reads_tangent d b p hb v).trans h

private theorem weighted_pair_sum {t : Finset Core} (ρ : ↥t → Core → ℝ)
    (a : ↥t → Σ) (p : Core) (v : Fin 2 → F p)
    (hSum : ∑ j : ↥t, ρ j p = 1)
    (hD0 : ∑ i : ↥t, mvfderiv I (ρ i) p (v 0) = 0)
    (hD1 : ∑ i : ↥t, mvfderiv I (ρ i) p (v 1) = 0) :
    (∑ i : ↥t, cutoffCorrection d (a i) (ρ i) p v) =
      ∑ i : ↥t, ∑ j : ↥t, ρ j p *
        (mvfderiv I (ρ i) p (v 0) *
          (physicalChartCorePotential d (a i) p (v 1) - physicalChartCorePotential d (a j) p (v 1)) -
         mvfderiv I (ρ i) p (v 1) *
          (physicalChartCorePotential d (a i) p (v 0) - physicalChartCorePotential d (a j) p (v 0))) := by
  classical
  let W (i : ↥t) := ρ i p
  let B (i : ↥t) (k : Fin 2) := physicalChartCorePotential d (a i) p (v k)
  let D (i : ↥t) (k : Fin 2) := mvfderiv I (ρ i) p (v k)
  let L (i : ↥t) := D i 0 * B i 1 - D i 1 * B i 0
  let avg (k : Fin 2) := ∑ j : ↥t, W j * B j k
  have hrow (i : ↥t) :
      (∑ j : ↥t, W j * (D i 0 * (B i 1 - B j 1) - D i 1 * (B i 0 - B j 0))) =
        L i - (D i 0 * avg 1 - D i 1 * avg 0) := by
    have hterm (j : ↥t) :
        W j * (D i 0 * (B i 1 - B j 1) - D i 1 * (B i 0 - B j 0)) =
          W j * L i - (D i 0 * (W j * B j 1) - D i 1 * (W j * B j 0)) := by
      dsimp only [L]
      ring
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    change (∑ j : ↥t, ρ j p) * L i - (D i 0 * avg 1 - D i 1 * avg 0) = _
    rw [hSum, one_mul]
  change (∑ i : ↥t, L i) =
    ∑ i : ↥t, ∑ j : ↥t, W j * (D i 0 * (B i 1 - B j 1) - D i 1 * (B i 0 - B j 0))
  simp only [hrow, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (∑ i : ↥t, L i) =
    (∑ i : ↥t, L i) -
      ((∑ i : ↥t, mvfderiv I (ρ i) p (v 0)) * avg 1 -
        (∑ i : ↥t, mvfderiv I (ρ i) p (v 1)) * avg 0)
  simp only [hD0, hD1, zero_mul, sub_self, sub_zero]

end Consumer

theorem the_original_finite_chart_flux_reads_its_actual_oriented_transitions :
    ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let Core := PuncturedSource d
    let TF := TangentSpace (𝓡∂ 2)
    ∃ (Ω : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d) (c : Model 2 → ℝ),
      readsActualCurvature d Ω α ∧
      (∀ p : Core, properSourceFormRatio d p (α p) = c p) ∧
      ProperSourceFormIntegrable d α ∧
      properSourceIntrinsicIntegral d α = (∫ x in (PuncturedSource d), c x) ∧
      (∀ (side : Bool) (θ : ℝ), Ω (Completion.surfaceCore d (properSourceBoundaryCurve d side θ)) = 0) ∧
      ∃ t : Finset Core, ∃ b ρ : ↥t → Core → ℝ,
        let a := fun i : ↥t => Completion.surfaceCore d i.1
        let pos := fun (i : ↥t) => (CompletionOrientedNormalFrame.surfaceChart d (a i)).symm ∘ Completion.surfaceCore d
        let V := fun p : Core => fun k : Fin 2 => (properSourceInclusionEquiv d p).symm (basis2 k)
        let P := fun (i j : ↥t) (p : Core) (v : TF p) =>
          actualRotationOneForm d (a i) (a j) (pos i p) (mvfderiv (𝓡∂ 2) (pos i) p v)
        let Q := fun (i j : ↥t) (p : Core) (v : Fin 2 → TF p) => ρ j p *
          (mvfderiv (𝓡∂ 2) (ρ i) p (v 1) * P i j p (v 0) -
           mvfderiv (𝓡∂ 2) (ρ i) p (v 0) * P i j p (v 1))
        let R := fun i : ↥t => cutoffCorrection d (a i) (ρ i)
        let T := fun (i : ↥t) (side : Bool) (θ : ℝ) =>
          ρ i (properSourceBoundaryCurve d side θ) *
            properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d (a i)) side θ
        (∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ,ℝ) ∞ (b i) ∧
          tsupport (b i) ⊆ goodCorePatch d (a i) ∧ b i =ᶠ[𝓝 i.1] 1) ∧
        (∀ p : Core, ∃ i : ↥t, b i p = 1) ∧
        (∀ i p, ρ i p = (b i p)^2 / (∑ j : ↥t, (b j p)^2)) ∧
        (∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ,ℝ) ∞ (ρ i) ∧ HasCompactSupport (ρ i) ∧
          tsupport (ρ i) ⊆ goodCorePatch d (a i) ∧ ∀ p, 0 ≤ ρ i p ∧ ρ i p ≤ 1) ∧
        (∀ p, ∑ i : ↥t, ρ i p = 1) ∧
        (∀ (i : ↥t) (side : Bool) (θ : ℝ), let p := properSourceBoundaryCurve d side θ
          ∀ v : Fin 2 → TF p,
            properSourceIntrinsicExteriorDerivative d (localizedCorePotential d (a i) (ρ i)) p v = R i p v) ∧
        (∀ (i : ↥t), ActualLocalizedSignedStokes d (a i) (ρ i)) ∧
        (∀ (i j : ↥t) (p : Core), p ∈ goodCorePatch d (a i) → p ∈ goodCorePatch d (a j) →
          ∀ v : TF p, physicalChartCorePotential d (a j) p v = physicalChartCorePotential d (a i) p v + P i j p v) ∧
        (∀ i j : ↥t, tsupport (fun p : Core => Q i j p (V p)) ⊆ tsupport (ρ i) ∩ tsupport (ρ j)) ∧
        (∀ (p : Core) (v : Fin 2 → TF p), (∑ i : ↥t, R i p v) = ∑ i : ↥t, ∑ j : ↥t, Q i j p v) ∧
        Integrable (fun p : Core => ∑ i : ↥t, ∑ j : ↥t, Q i j p (V p)) (properSourceAreaMeasure d) ∧
        (∀ side : Bool, IntegrableOn (fun θ => ∑ i : ↥t, T i side θ) (Icc (-Real.pi) Real.pi) volume) ∧
        properSourceIntrinsicIntegral d α =
          (∫ θ in Icc (-Real.pi) Real.pi, ∑ i : ↥t, T i true θ) -
          (∫ θ in Icc (-Real.pi) Real.pi, ∑ i : ↥t, T i false θ) -
          ∫ p, (∑ i : ↥t, ∑ j : ↥t, Q i j p (V p)) ∂properSourceAreaMeasure d := by
  classical
  intro K d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  obtain ⟨Ωₘ, αₘ, _, hMRead, _, _, _, t, b, ρ, hb, hOne, hNorm, hSmooth, hSum,
    hD, hZ, hL, hCI, hRI, hFlux⟩ := the_original_normal_charts_have_their_actual_finite_partition_flux d
  obtain ⟨Ω, α, c, hRead, hRatio, hInt, hVal, hRim, _, _, hSt⟩ :=
    the_original_core_normal_curvature_has_actual_localized_signed_stokes d
  obtain ⟨_, hα⟩ := actual_curvature_witness_unique d Ωₘ Ω αₘ α hMRead hRead
  let a := fun i : ↥t => Completion.surfaceCore d i.1
  let R := fun i : ↥t => cutoffCorrection d (a i) (ρ i)
  let V := fun p : PuncturedSource d => fun k : Fin 2 => (properSourceInclusionEquiv d p).symm (basis2 k)
  let P := fun (i j : ↥t) (p : PuncturedSource d) (v : TangentSpace I p) =>
    actualRotationOneForm d (a i) (a j) (physicalCoord d (a i) p) (mvfderiv I (physicalCoord d (a i)) p v)
  let Q := fun (i j : ↥t) (p : PuncturedSource d) (v : Fin 2 → TangentSpace I p) => ρ j p *
    (mvfderiv I (ρ i) p (v 1) * P i j p (v 0) - mvfderiv I (ρ i) p (v 0) * P i j p (v 1))
  let Δ := fun (i j : ↥t) (p : PuncturedSource d) (v : Fin 2 → TangentSpace I p) => ρ j p *
    (mvfderiv I (ρ i) p (v 0) *
        (physicalChartCorePotential d (a i) p (v 1) - physicalChartCorePotential d (a j) p (v 1)) -
     mvfderiv I (ρ i) p (v 1) *
        (physicalChartCorePotential d (a i) p (v 0) - physicalChartCorePotential d (a j) p (v 0)))
  have hClosed (i : ↥t) (side : Bool) (θ : ℝ) :
      let p := properSourceBoundaryCurve d side θ
      ∀ v : Fin 2 → TangentSpace I p,
        properSourceIntrinsicExteriorDerivative d (localizedCorePotential d (a i) (ρ i)) p v = R i p v := by
    intro p v
    rw [hL, hα]
    have hz := hRead.2 p v
    change α p v = Ω (Completion.surfaceCore d (properSourceBoundaryCurve d side θ)) _ _ at hz
    rw [hRim] at hz
    simp only [zero_apply] at hz
    rw [hz, mul_zero, zero_add]
  have hPot (i j : ↥t) (p : PuncturedSource d)
      (hi : p ∈ goodCorePatch d (a i)) (hj : p ∈ goodCorePatch d (a j)) (w : TangentSpace I p) :
      physicalChartCorePotential d (a j) p w = physicalChartCorePotential d (a i) p w + P i j p w :=
    actual_positive_rotation_reads_difference d (a i) (a j) p hi hj w
  have hQ (i j : ↥t) (p : PuncturedSource d) (v : Fin 2 → TangentSpace I p) :
      Δ i j p v = Q i j p v := by
    by_cases hi : p ∈ tsupport (ρ i)
    · by_cases hj : p ∈ tsupport (ρ j)
      · have h0 := hPot i j p ((hSmooth i).2.2.1 hi) ((hSmooth j).2.2.1 hj) (v 0)
        have h1 := hPot i j p ((hSmooth i).2.2.1 hi) ((hSmooth j).2.2.1 hj) (v 1)
        dsimp only [Q, Δ]
        rw [h0, h1]
        ring
      · simp [Q, Δ, image_eq_zero_of_notMem_tsupport hj]
    · simp [Q, Δ, (hZ i p hi).1]
  have hSupp (i j : ↥t) :
      tsupport (fun p : PuncturedSource d => Q i j p (V p)) ⊆ tsupport (ρ i) ∩ tsupport (ρ j) := by
    apply closure_minimal _ ((isClosed_tsupport (ρ i)).inter (isClosed_tsupport (ρ j)))
    intro p hp
    change Q i j p (V p) ≠ 0 at hp
    constructor
    · by_contra hi
      exact hp (by simp [Q, (hZ i p hi).1])
    · by_contra hj
      exact hp (by simp [Q, image_eq_zero_of_notMem_tsupport hj])
  have hRewrite (p : PuncturedSource d) (v : Fin 2 → TangentSpace I p) :
      (∑ i : ↥t, R i p v) = ∑ i : ↥t, ∑ j : ↥t, Q i j p v := by
    have h := weighted_pair_sum d ρ a p v (hSum p) (hD p (v 0)) (hD p (v 1))
    change (∑ i : ↥t, R i p v) = ∑ i : ↥t, ∑ j : ↥t, Δ i j p v at h
    simpa only [hQ] using h
  have hRI' : Integrable (fun p : PuncturedSource d => ∑ i : ↥t, ∑ j : ↥t, Q i j p (V p))
      (properSourceAreaMeasure d) := by
    convert hCI using 1
    funext p
    exact (hRewrite p (V p)).symm
  refine ⟨Ω, α, c, hRead, hRatio, hInt, hVal, hRim, t, b, ρ, hb, hOne, hNorm, hSmooth,
    hSum, hClosed, (fun i => (hSt (a i) (ρ i) (hSmooth i).1 (hSmooth i).2.2.1).1),
    hPot, hSupp, hRewrite, hRI', hRI, ?_⟩
  rw [← hα]
  refine hFlux.trans ?_
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => hRewrite p (V p)

end KnotHolonomy.ProofExecution20261113.OriginalFiniteChartFluxReadsItsActualOrientedTransitions
