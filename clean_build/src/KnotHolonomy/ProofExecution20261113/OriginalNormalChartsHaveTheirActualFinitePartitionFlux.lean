import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
import Mathlib.Geometry.Manifold.BumpFunction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6000000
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

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalChartsHaveTheirActualFinitePartitionFlux

local notation "E" => Model 2
local notation "I" => 𝓡∂ 2
local notation "J" => 𝓘(ℝ,ℝ)
local notation "G₀" => CompletionGeometryAssembly.geometryData

section Producer
variable {K : Representative} (d : ImmersedDisk K)
local instance : ChartedSpace (Model 4) (Completion.Ambient d) := (G₀ d).ambientCharts
local instance : IsManifold (𝓡 4) ∞ (Completion.Ambient d) := (G₀ d).ambientManifold
local instance : ChartedSpace E (Completion.Surface d) := (G₀ d).surfaceCharts
local instance : IsManifold (𝓡 2) ∞ (Completion.Surface d) := (G₀ d).surfaceManifold
local notation "C" => PuncturedSource d
local notation "F" => TangentSpace I

/-- Use the genuine center and the original topology, also at either rim. -/
private theorem center_cutoff (p : C) :
    ∃ b : C → ℝ, ContMDiff I J ∞ b ∧
      tsupport b ⊆ goodCorePatch d (Completion.surfaceCore d p) ∧ b =ᶠ[𝓝 p] 1 := by
  let a := Completion.surfaceCore d p
  have hp : p ∈ goodCorePatch d a :=
    (CompletionOrientedNormalFrame.surfaceChart_spec d a).2.1
  have ho : IsOpen (goodCorePatch d a) :=
    (CompletionOrientedNormalFrame.surfaceChart d a).open_target.preimage
      (G₀ d).surfaceCore_smooth.continuous
  obtain ⟨b, -, hb⟩ :=
    ((SmoothBumpFunction.nhds_basis_tsupport («I» := I) p).mem_iff).mp (ho.mem_nhds hp)
  exact ⟨b, b.contMDiff, hb, b.eventuallyEq_one⟩

private theorem finite_chart_bumps :
    ∃ t : Finset C, ∃ b ρ : ↥t → C → ℝ,
      (∀ i, ContMDiff I J ∞ (b i) ∧
        tsupport (b i) ⊆ goodCorePatch d (Completion.surfaceCore d i.1) ∧
        (b i) =ᶠ[𝓝 i.1] 1) ∧
      (∀ p : C, ∃ i : ↥t, b i p = 1) ∧
      (∀ i p, ρ i p = (b i p)^2 / (∑ j : ↥t, (b j p)^2)) ∧
      (∀ i, ContMDiff I J ∞ (ρ i) ∧ HasCompactSupport (ρ i) ∧
        tsupport (ρ i) ⊆ goodCorePatch d (Completion.surfaceCore d i.1) ∧
        ∀ p, 0 ≤ ρ i p ∧ ρ i p ≤ 1) ∧
      (∀ p, ∑ i : ↥t, ρ i p = 1) := by
  classical
  let : CompactSpace C := isCompact_iff_compactSpace.mp
    (puncturedDomain_isCompact (punctureGeometry d).center (punctureGeometry d).radius)
  choose b hb hs hg using center_cutoff d
  let U (p : C) := interior {q : C | b p q = 1}
  have hU (p : C) : p ∈ U p := mem_interior_iff_mem_nhds.mpr (hg p)
  have hc : (univ : Set C) ⊆ ⋃ p, U p := fun p _ => mem_iUnion.mpr ⟨p, hU p⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_interior) hc
  let B : ↥t → C → ℝ := fun i => b i.1
  have hOne (p : C) : ∃ i : ↥t, B i p = 1 := by
    obtain ⟨q, hq, hp⟩ := mem_iUnion₂.mp (ht (mem_univ p))
    have hp' : p ∈ {z : C | b q z = 1} :=
      interior_subset (show p ∈ interior {z : C | b q z = 1} from hp)
    exact ⟨⟨q, hq⟩, hp'⟩
  let S : C → ℝ := fun p => ∑ i : ↥t, (B i p)^2
  have hpS (p : C) : 0 < S p := by
    obtain ⟨i, hi⟩ := hOne p
    apply lt_of_lt_of_le (b := (B i p)^2)
    · rw [hi]
      norm_num
    · exact Finset.single_le_sum (fun j _ => sq_nonneg (B j p)) (Finset.mem_univ i)
  have hmS : ContMDiff I J ∞ S :=
    contMDiff_finsetSum (fun i _ => (hb i.1).pow 2)
  let ρ : ↥t → C → ℝ := fun i p => (B i p)^2 / S p
  refine ⟨t, B, ρ, (fun i => ⟨hb i.1, hs i.1, hg i.1⟩), hOne,
    (fun _ _ => rfl), ?_, ?_⟩
  · intro i
    refine ⟨((hb i.1).pow 2).div₀ hmS (fun p => (hpS p).ne'), (isClosed_tsupport (ρ i)).isCompact,
      ?_, ?_⟩
    · apply Subset.trans (closure_mono ?_) (hs i.1)
      intro p hp
      change (B i p)^2 / S p ≠ 0 at hp
      change B i p ≠ 0
      intro hz
      exact hp (by simp [hz])
    · intro p
      refine ⟨div_nonneg (sq_nonneg _) (hpS p).le, (div_le_iff₀ (hpS p)).mpr ?_⟩
      simpa only [one_mul] using
        (Finset.single_le_sum (fun j _ => sq_nonneg (B j p)) (Finset.mem_univ i) :
          (B i p)^2 ≤ S p)
  · intro p
    change ∑ i : ↥t, (B i p)^2 / S p = 1
    rw [← Finset.sum_div, div_self (hpS p).ne']

private theorem differential_partition {t : Finset C} (ρ : ↥t → C → ℝ)
    (hs : ∀ i, ContMDiff I J ∞ (ρ i)) (h1 : ∀ p, ∑ i, ρ i p = 1)
    (p : C) (v : F p) :
    ∑ i : ↥t, mvfderiv I (ρ i) p v = 0 := by
  classical
  let S : Set E := PuncturedSource d
  let x : E := p
  let τ := properSourceTotalization d p
  let f (i : ↥t) := ρ i ∘ τ
  let w : E := properSourceInclusionEquiv d p v
  let N := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  have hU : UniqueDiffWithinAt ℝ S x := properSourceCarrier_uniqueDiffOn d x p.property
  have hSfun : (∑ i : ↥t, f i) = fun _ : E => (1 : ℝ) := by
    funext y
    simp only [Finset.sum_apply, f, Function.comp_apply]
    exact h1 (τ y)
  have hτ := properSourceTotalization_contMDiffOn d p x p.property
  have hD (i : ↥t) : DifferentiableWithinAt ℝ (f i) S x :=
    ((hs i (τ x)).comp_contMDiffWithinAt x hτ).contDiffWithinAt.differentiableWithinAt (by simp)
  have hDiffSum : (∑ i : ↥t, fderivWithin ℝ (f i) S x) = (0 : E →L[ℝ] ℝ) := by
    have h := fderivWithin_sum (u := Finset.univ) (A := f) hU (fun i _ => hD i)
    rw [hSfun, fderivWithin_const_apply] at h
    exact h.symm
  have hScalar (i : ↥t) :
      fderivWithin ℝ (f i) S x w = mvfderiv I (ρ i) p v := by
    have h := mvfderiv_comp_mfderivWithin x ((hs i (τ x)).mdifferentiableAt (by simp))
      (hτ.mdifferentiableWithinAt (by simp)) hU.uniqueMDiffWithinAt
    rw [mvfderivWithin_eq_fderivWithin] at h
    have hv := congrArg (fun L => L (N.symm w)) h
    change fderivWithin ℝ (f i) S x (N (N.symm w)) =
      mvfderiv I (ρ i) (τ x) (properSourceWithinTangent d p x w) at hv
    rw [N.apply_symm_apply, properSourceWithinTangent_eq_inverse d p x p.property] at hv
    change fderivWithin ℝ (f i) S x w =
      mvfderiv I (ρ i) (properSourceTotalization d p x)
        ((properSourceInclusionEquiv d (properSourceTotalization d p x)).symm w) at hv
    rw [properSourceTotalization_coe d p p] at hv
    change fderivWithin ℝ (f i) S x w =
      mvfderiv I (ρ i) p ((properSourceInclusionEquiv d p).symm (properSourceInclusionEquiv d p v)) at hv
    rwa [ContinuousLinearEquiv.symm_apply_apply] at hv
  have hApply := congrArg (fun A : E →L[ℝ] ℝ => A w) hDiffSum
  simpa only [sum_apply, zero_apply, hScalar] using hApply

/-- Zero extension is checked at the level of actual germs, not by
differentiating an uncut potential outside its chart. -/
private theorem localized_zero_germ (a : Completion.Surface d) (ρ : C → ℝ) (p : C)
    (hp : p ∉ tsupport ρ) :
    ρ p = 0 ∧ mvfderiv I ρ p = 0 ∧
      properSourceIntrinsicExteriorDerivative d (localizedCorePotential d a ρ) p = 0 := by
  have hg : ρ =ᶠ[𝓝 p] (fun _ : C => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hp
  have hρ : ρ p = 0 := hg.self_of_nhds
  have hgD : mvfderiv I ρ p = 0 := by
    simp only [mvfderiv, hg.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  let p₀ := outerSourceCircle d 1
  let S : Set E := PuncturedSource d
  let τ := properSourceTotalization d p₀
  have ht : Tendsto τ (𝓝[S] (p : E)) (𝓝 p) := by
    have h := (properSourceTotalization_contMDiffOn d p₀ p p.property).continuousWithinAt
    simpa only [ContinuousWithinAt, properSourceTotalization_coe] using h
  let β := localizedCorePotential d a ρ
  let A := properSourceCovectorInclusionCoordinate d p₀ β
  have hA : A =ᶠ[𝓝[S] (p : E)] (0 : E → E →L[ℝ] ℝ) := by
    filter_upwards [ht.eventually hg] with x hx
    have hx' : ρ (τ x) = 0 := hx
    change (ρ (τ x) • physicalChartCorePotential d a (τ x)).comp
      (properSourceInclusionEquiv d (τ x)).symm.toContinuousLinearMap = 0
    simp [hx']
  have hD : fderivWithin ℝ A S (p : E) = 0 := by
    rw [hA.fderivWithin_eq_of_mem p.property]
    exact fderivWithin_const_apply 0
  refine ⟨hρ, hgD, ?_⟩
  apply ContinuousAlternatingMap.ext
  intro v
  let w : Fin 2 → E := fun i => properSourceInclusionEquiv d p (v i)
  change realCovectorExteriorDerivativeWithin A S p w = 0
  simp only [realCovectorExteriorDerivativeWithin_apply, hD, zero_apply,
    sub_self]

end Producer

/-- The two rim periods are the genuine cut-chart traces. The bulk correction
is the finite sum of dρ_i wedge A_i, without any assertion that it vanishes. -/
theorem the_original_normal_charts_have_their_actual_finite_partition_flux :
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
      ∃ t : Finset Core, ∃ b ρ : ↥t → Core → ℝ,
        let a := fun i : ↥t => Completion.surfaceCore d i.1
        let D := fun i : ↥t => properSourceIntrinsicExteriorDerivative d (localizedCorePotential d (a i) (ρ i))
        let R := fun i : ↥t => cutoffCorrection d (a i) (ρ i)
        let V := fun p : Core => fun k : Fin 2 => (properSourceInclusionEquiv d p).symm (basis2 k)
        let correction := fun p : Core => ∑ i : ↥t, R i p (V p)
        let rim := fun (i : ↥t) (side : Bool) (θ : ℝ) =>
          ρ i (properSourceBoundaryCurve d side θ) *
            properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d (a i)) side θ
        (∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ,ℝ) ∞ (b i) ∧
          tsupport (b i) ⊆ goodCorePatch d (a i) ∧ b i =ᶠ[𝓝 i.1] 1) ∧
        (∀ p : Core, ∃ i : ↥t, b i p = 1) ∧
        (∀ i p, ρ i p = (b i p)^2 / (∑ j : ↥t, (b j p)^2)) ∧
        (∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ,ℝ) ∞ (ρ i) ∧ HasCompactSupport (ρ i) ∧
          tsupport (ρ i) ⊆ goodCorePatch d (a i) ∧ ∀ p, 0 ≤ ρ i p ∧ ρ i p ≤ 1) ∧
        (∀ p, ∑ i : ↥t, ρ i p = 1) ∧
        (∀ (p : Core) (v : TF p), ∑ i : ↥t, mvfderiv (𝓡∂ 2) (ρ i) p v = 0) ∧
        (∀ (i : ↥t) (p : Core), p ∉ tsupport (ρ i) → mvfderiv (𝓡∂ 2) (ρ i) p = 0 ∧ D i p = 0) ∧
        (∀ (i : ↥t) (p : Core) (v : Fin 2 → TF p), D i p v = ρ i p * α p v + R i p v) ∧
        Integrable correction (properSourceAreaMeasure d) ∧
        (∀ side : Bool, IntegrableOn (fun θ => ∑ i : ↥t, rim i side θ) (Icc (-Real.pi) Real.pi) volume) ∧
        properSourceIntrinsicIntegral d α =
          (∫ θ in Icc (-Real.pi) Real.pi, ∑ i : ↥t, rim i true θ) -
          (∫ θ in Icc (-Real.pi) Real.pi, ∑ i : ↥t, rim i false θ) -
          ∫ p, correction p ∂properSourceAreaMeasure d := by
  classical
  intro K d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  obtain ⟨Ω, α, c, hRead, _, hRatio, hInt, hVal, _, hSm, hCut⟩ :=
    the_original_physical_chart_normal_connection_has_intrinsic_core_curl d
  obtain ⟨t, b, ρ, hb, hOne, hNorm, hρ, hSum⟩ := finite_chart_bumps d
  let a := fun i : ↥t => Completion.surfaceCore d i.1
  let β := fun i : ↥t => localizedCorePotential d (a i) (ρ i)
  let D := fun i : ↥t => properSourceIntrinsicExteriorDerivative d (β i)
  let R := fun i : ↥t => cutoffCorrection d (a i) (ρ i)
  let V := fun p : PuncturedSource d => fun k : Fin 2 => (properSourceInclusionEquiv d p).symm (basis2 k)
  let corr := fun p : PuncturedSource d => ∑ i : ↥t, R i p (V p)
  let T := fun (i : ↥t) (side : Bool) (θ : ℝ) =>
    properSourceIntrinsicBoundaryCovectorDensity d (β i) side θ
  have hT (i : ↥t) (side : Bool) (θ : ℝ) :
      T i side θ = ρ i (properSourceBoundaryCurve d side θ) *
        properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d (a i)) side θ := by
    simp only [T, β, properSourceIntrinsicBoundaryCovectorDensity, localizedCorePotential,
      smul_apply, smul_eq_mul]
  have hG (i : ↥t) := native_proper_source_current_reference_intrinsic_covector_stokes d (β i)
    (hSm (a i) (ρ i) (hρ i).1 (hρ i).2.2.1)
  have hZ (i : ↥t) (p : PuncturedSource d) (hp : p ∉ tsupport (ρ i)) :=
    localized_zero_germ d (a i) (ρ i) p hp
  have hE (i : ↥t) (p : PuncturedSource d) (v : Fin 2 → TangentSpace (𝓡∂ 2) p) :
      D i p v = ρ i p * α p v + R i p v := by
    by_cases hp : p ∈ goodCorePatch d (a i)
    · exact hCut (a i) (ρ i) (hρ i).1 p hp v
    · obtain ⟨h0, h1, h2⟩ := hZ i p (fun h => hp ((hρ i).2.2.1 h))
      change D i p = 0 at h2
      rw [h2]
      simp [R, cutoffCorrection, h0, h1]
  let L (p : PuncturedSource d) := properSourceFormRatio d p (α p)
  let L_i (i : ↥t) (p : PuncturedSource d) := properSourceFormRatio d p (D i p)
  have hL (i : ↥t) (p : PuncturedSource d) : L_i i p = ρ i p * L p + R i p (V p) := by
    simp only [L_i, L, properSourceFormRatio_inclusion_coefficient]
    let w : Fin 2 → TangentSpace (𝓡∂ 2) p :=
      fun k => (properSourceInclusionEquiv d p).symm (![basis2 0, basis2 1] k)
    change D i p w = ρ i p * α p w + R i p (V p)
    have hw : w = V p := by
      funext k
      fin_cases k <;> rfl
    rw [hw]
    exact hE i p (V p)
  have hLsum (p : PuncturedSource d) : ∑ i : ↥t, L_i i p = L p + corr p := by
    simp only [hL, Finset.sum_add_distrib, ← Finset.sum_mul, hSum, one_mul, corr]
  have hLI (i : ↥t) : Integrable (L_i i) (properSourceAreaMeasure d) := (hG i).1
  have hLSI : Integrable (fun p => ∑ i : ↥t, L_i i p) (properSourceAreaMeasure d) :=
    integrable_finsetSum Finset.univ (fun i _ => hLI i)
  have hCI : Integrable corr (properSourceAreaMeasure d) := by
    convert hLSI.sub hInt using 1
    funext p
    change corr p = (∑ i, L_i i p) - L p
    rw [hLsum]
    ring
  have hTI (i : ↥t) (side : Bool) :
      IntegrableOn (T i side) (Icc (-Real.pi) Real.pi) volume := by
    cases side
    · exact (hG i).2.2.1
    · exact (hG i).2.1
  have hTSI (side : Bool) :
      IntegrableOn (fun θ => ∑ i : ↥t, T i side θ) (Icc (-Real.pi) Real.pi) volume :=
    integrable_finsetSum Finset.univ (fun i _ => hTI i side)
  have hSigned :
      (∫ p, L p ∂properSourceAreaMeasure d) + (∫ p, corr p ∂properSourceAreaMeasure d) =
        (∫ θ in Icc (-Real.pi) Real.pi, ∑ i : ↥t, T i true θ) -
        (∫ θ in Icc (-Real.pi) Real.pi, ∑ i : ↥t, T i false θ) := by
    calc
      _ = ∫ p, L p + corr p ∂properSourceAreaMeasure d :=
        (integral_add (show Integrable L (properSourceAreaMeasure d) from hInt) hCI).symm
      _ = ∫ p, ∑ i : ↥t, L_i i p ∂properSourceAreaMeasure d :=
        integral_congr_ae (Filter.Eventually.of_forall fun p => (hLsum p).symm)
      _ = ∑ i : ↥t, ∫ p, L_i i p ∂properSourceAreaMeasure d :=
        integral_finsetSum _ (fun i _ => hLI i)
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => hTI i true),
          integral_finsetSum _ (fun i _ => hTI i false), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => (hG i).2.2.2
  refine ⟨Ω, α, c, hRead, hRatio, hInt, hVal, t, b, ρ, hb, hOne, hNorm, hρ, hSum,
    differential_partition d ρ (fun i => (hρ i).1) hSum,
    (fun i p hp => (hZ i p hp).2), hE, hCI, ?_, ?_⟩
  · intro side
    simpa only [hT] using hTSI side
  · simpa only [properSourceIntrinsicIntegral, L, a, R, V, corr, hT] using (eq_sub_of_add_eq hSigned)

end KnotHolonomy.ProofExecution20261113.OriginalNormalChartsHaveTheirActualFinitePartitionFlux
