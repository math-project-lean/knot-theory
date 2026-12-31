import KnotHolonomy.ProofExecution20261113.OriginalZeroFixedEndsKillTheActualWeakProjectionAboveThree
import KnotHolonomy.ProofExecution20261113.OriginalEveryRegionReadsItsActualSignedChargeAndEnergy

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 2200000
set_option linter.style.haveILetI false

set_option maxHeartbeats 5200000

open OriginalZeroFixedEndsKillTheActualWeakProjectionAboveThree
open OriginalEveryRegionReadsItsActualSignedChargeAndEnergy

open private norm_sq_l1_limit norm_sq_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private mem_nativeEndRegion from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open private two_graph_limits from
  KnotHolonomy.ProofExecution20261113.OriginalZeroFixedEndsKillTheActualWeakProjectionAboveThree

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualZeroTraceControlsAllFarSignedTails

universe u

section RestrictedReads

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] {μ : Measure Y}

/-- Replace the physical representative on a fixed region before taking
a limit. The region need not have finite measure. -/
private theorem read_half_square_on_set
    (f : Lp E 2 μ) (v : Y → E) (hf : (fun q => f q) =ᵐ[μ] v)
    (D : Set Y) :
    (∫ q in D, ‖v q‖^2 / (2 : ℝ) ∂μ) = (∫ q in D, ‖f q‖^2 ∂μ) / 2 := by
  rw [integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hf] with q hq
  change f q = v q at hq
  rw [hq]

/-- Strong convergence in the ambient L² space controls the energy of
each prescribed region, with the physical representatives on both sides. -/
private theorem read_half_square_limit
    (fs : ℕ → Lp E 2 μ) (f : Lp E 2 μ)
    (vs : ℕ → Y → E) (v : Y → E)
    (hl : Tendsto fs atTop (𝓝 f))
    (hs : ∀ n, (fun q => fs n q) =ᵐ[μ] vs n)
    (hf : (fun q => f q) =ᵐ[μ] v)
    (D : Set Y) :
    Tendsto (fun n => ∫ q in D, ‖vs n q‖^2 / (2 : ℝ) ∂μ) atTop
      (𝓝 (∫ q in D, ‖v q‖^2 / (2 : ℝ) ∂μ)) := by
  have h₂ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' fs f).mp hl
  have h₁ := norm_sq_l1_limit (fun n => Lp.memLp (fs n)) (Lp.memLp f) h₂
  have hlim : Tendsto (fun n => ∫ q in D, ‖fs n q‖^2 ∂μ) atTop
      (𝓝 (∫ q in D, ‖f q‖^2 ∂μ)) :=
    tendsto_setIntegral_of_L1' (fun q => ‖f q‖^2)
      (F := fun n q => ‖fs n q‖^2)
      (Eventually.of_forall fun n => norm_sq_integrable (Lp.memLp (fs n))) h₁ D
  rw [read_half_square_on_set f v hf D]
  have hs' (n : ℕ) :
      (∫ q in D, ‖fs n q‖^2 ∂μ) / 2 =
        ∫ q in D, ‖vs n q‖^2 / (2 : ℝ) ∂μ :=
    (read_half_square_on_set (fs n) (vs n) (hs n) D).symm
  exact (hlim.div_const 2).congr hs'

/-- The projection agrees with the equation slot only on the region.
The global bound therefore uses the slot itself on the complement. -/
private theorem projected_charge_error
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (z : Lp E 2 μ) (v : Y → E) (D : Set Y)
    (he : ∀ᵐ q ∂μ.restrict D, z q = v q) :
    2 * (∫ q in D, ‖v q‖^2 / (2 : ℝ) ∂μ) ≤ ‖z‖^2 := by
  have hread : (∫ q in D, ‖v q‖^2 ∂μ) = ∫ q in D, ‖z q‖^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [he] with q hq
    rw [hq]
  have htotal : (∫ q, ‖z q‖^2 ∂μ) = ‖z‖^2 :=
    read_integral_sq z (fun q => z q) (Eventually.of_forall fun _ => rfl)
  have hi : Integrable (fun q => ‖z q‖^2) μ :=
    norm_sq_integrable (Lp.memLp z)
  rw [integral_div, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), hread]
  calc
    (∫ q in D, ‖z q‖^2 ∂μ) ≤ ∫ q, ‖z q‖^2 ∂μ :=
      setIntegral_le_integral hi (Eventually.of_forall fun q => sq_nonneg ‖z q‖)
    _ = ‖z‖^2 := htotal

private theorem upper_regions_antitone
    (h A : Y → ℝ) (hi : Integrable A μ) (hn : ∀ q, 0 ≤ A q) :
    Antitone (fun t : ℝ => ∫ q in {q | t ≤ h q}, A q ∂μ) := by
  intro s t hst
  have hsub : {q | t ≤ h q} ⊆ {q | s ≤ h q} :=
    fun _ hq => hst.trans hq
  exact setIntegral_mono_set hi.integrableOn
    (Eventually.of_forall hn) hsub.eventuallyLE

end RestrictedReads

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- A high point of the completed space belongs to one of the actual
active ends. In particular the argument applies at height exactly three. -/
private theorem high_point_active
    (S : ASDSetup.Raw.{u} disk ν omega) (q : NativeP S)
    (hq : 3 ≤ actualCompletedHeight disk q.val) :
    ActiveEnd S q := by
  have hhigh : 1 < actualCompletedHeight disk q.val :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hq
  obtain ⟨e, p, _, hp⟩ :=
    actual_completed_height_above_core_is_on_an_original_end disk 1 (by norm_num) q.val hhigh
  change ASDGeometry.openEndMap (d := disk) e p = q.val at hp
  have hp' : 1 < p.2.val := by
    rwa [← hp, actualCompletedHeight_openEnd] at hhigh
  have hm : q ∈ nativeEndRegion S.completion e := ⟨p, hp', hp⟩
  obtain ⟨z, hz, htime, heq⟩ := (mem_nativeEndRegion S.completion e q).mp hm
  exact ⟨e, z, htime, hz, heq.symm⟩

/-- The graph equality holds almost everywhere on the whole space with
two pointwise guards. Restricting to the closed height set discharges
both guards without discarding its boundary. -/
private theorem far_projection_bound
    (S : ASDSetup.Raw.{u} disk ν omega)
    (G : ASDClosedGraph.TwoForm S.bundle) (z : PhysicalBodyRead S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    let h := fun q : NativeP S => actualCompletedHeight disk q.val
    let v := readOriginalFullCurvature S
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric G)
    (∀ᵐ q ∂S.measure, ActiveEnd S q → 3 ≤ h q → z q = v q) →
    ∀ s ≥ (3 : ℝ),
      2 * (∫ q in {q | s ≤ h q}, ‖v q‖^2 / (2 : ℝ) ∂S.measure) ≤ ‖z‖^2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  letI : BorelSpace (NativeP S) := ⟨rfl⟩
  intro h v hz s hs
  let D := {q : NativeP S | s ≤ h q}
  have hc : Continuous h :=
    (actualCompletedHeight_continuous disk).comp
      (continuous_subtype_val : Continuous (fun q : NativeP S => q.val))
  have hclosed : IsClosed D :=
    isClosed_le (continuous_const : Continuous (fun _ : NativeP S => s)) hc
  apply projected_charge_error z v D
  filter_upwards [ae_restrict_mem hclosed.measurableSet, ae_restrict_of_ae hz] with q hq he
  have hhigh : 3 ≤ h q := hs.trans hq
  exact he (high_point_active S q hhigh) hhigh

/-- The signed splitting is applied to the actual weak curvature of a
single core. Only the final upper bound requires a cutoff above three. -/
private theorem one_core_signed_tails
    (S : ASDSetup.Raw.{u} disk ν omega)
    (hν : 0 < ν) (hG : S.GeometryConditions)
    (hNormal : ActualFlatNormalConvention S) (hFlat : S.BoundaryIsFlat)
    (hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S)
    (x : S.Configuration) (G : ASDClosedGraph.TwoForm S.bundle)
    (hGx : sameNativeWeakCurvature S x G) (z : PhysicalBodyRead S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    let h := fun q : NativeP S => actualCompletedHeight disk q.val
    let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    let A := fun q => ‖readOriginalFullCurvature S G q‖^2 / (2 : ℝ)
    let κ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric G
    let T := fun t : ℝ => ∫ q in {q | t ≤ h q}, A q ∂S.measure
    let Q := fun t : ℝ => 4 * Real.pi^2 * (∫ q in {q | t ≤ h q}, κ q ∂S.measure)
    (∀ᵐ q ∂S.measure, ActiveEnd S q → 3 ≤ h q →
      z q = readOriginalFullCurvature S (plus G) q) →
    Antitone T ∧ 0 ≤ ‖z‖^2 ∧
      ∀ s ≥ (3 : ℝ), 0 ≤ T s ∧ Q s ≤ T s ∧ T s ≤ Q s + ‖z‖^2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro h plus A κ T Q hz
  obtain ⟨hA, _, _, _, _, hregion⟩ :=
    the_same_original_weak_curvature_has_its_signed_energy_on_every_region
      S hν hG hNormal hFlat hFrames x G hGx
  have ha (q : NativeP S) : 0 ≤ A q :=
    div_nonneg (sq_nonneg _) (by norm_num)
  refine ⟨upper_regions_antitone h A hA ha, sq_nonneg _, ?_⟩
  intro s hs
  let D := {q : NativeP S | s ≤ h q}
  let B := fun q => ‖readOriginalFullCurvature S (plus G) q‖^2 / (2 : ℝ)
  obtain ⟨heq, hcharge, _, _⟩ := hregion D
  have herr : 2 * (∫ q in D, B q ∂S.measure) ≤ ‖z‖^2 :=
    far_projection_bound S G z hz s hs
  refine ⟨integral_nonneg ha, hcharge, ?_⟩
  calc
    T s = Q s + 2 * (∫ q in D, B q ∂S.measure) := heq
    _ ≤ Q s + ‖z‖^2 := add_le_add le_rfl herr

/-- Applying the graph convergence to the raw read gives the actual
curvature limit, while its equation component controls the zeroth slot.
This part does not need the assumptions on the cutoff or the table. -/
private theorem graph_energy_limits
    (S : ASDSetup.Raw.{u} disk ν omega)
    (hν : 0 < ν) (hG : S.GeometryConditions)
    (hNormal : ActualFlatNormalConvention S) (hFlat : S.BoundaryIsFlat)
    (hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S)
    (x : S.Configuration) (a : ℕ → ActualCore S) (y : ℕ → EquationSpace S)
    (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (H : ASDClosedGraph.TwoForm S.bundle)
    (hweak : ∀ n, sameNativeWeakCurvature S (actualCoreOf S (a n)) (F n))
    (hH : sameNativeWeakCurvature S x H)
    (hpair : ∃ z : EquationSpace S, z.val = 0 ∧
      Tendsto (fun n => (actualCoreOf S (a n), y n)) atTop (𝓝 (x, z))) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    let A := fun G q => ‖readOriginalFullCurvature S G q‖^2 / (2 : ℝ)
    Tendsto (fun n => ‖(y n).val.ofLp 0‖^2) atTop (𝓝 0) ∧
    ∀ D : Set (NativeP S), Tendsto (fun n => ∫ q in D, A (F n) q ∂S.measure)
      atTop (𝓝 (∫ q in D, A H q ∂S.measure)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro A
  obtain ⟨raw, _, hraw, _, _, hboth⟩ :=
    actual_continuous_reads S hν hG hNormal hFlat hFrames
  obtain ⟨hslot, hcurv⟩ := two_graph_limits S x a y raw hraw hpair
  have hP : Tendsto (fun n => ‖(y n).val.ofLp 0‖^2) atTop (𝓝 0) := by
    have hp : Tendsto (fun n => ‖(y n).val.ofLp 0‖) atTop
        (𝓝 ‖(0 : PhysicalBodyRead S)‖) := hslot.norm
    rw [norm_zero] at hp
    have hsq := hp.pow 2
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
    exact hsq
  refine ⟨hP, ?_⟩
  intro D
  let fs := fun n => raw (actualCoreOf S (a n))
  let vs := fun n => readOriginalFullCurvature S (F n)
  have hfs (n : ℕ) : (fun q => fs n q) =ᵐ[S.measure] vs n :=
    (hboth (actualCoreOf S (a n)) (F n) (hweak n)).1
  have hlim : (fun q => raw x q) =ᵐ[S.measure] readOriginalFullCurvature S H :=
    (hboth x H hH).1
  exact read_half_square_limit fs (raw x) vs (readOriginalFullCurvature S H)
    hcurv hfs hlim D

/-- The same trace gives all fixed-height limits and one error per row.
The limiting representative is arbitrary among the original weak reads. -/
theorem the_actual_zero_trace_controls_all_far_signed_tails :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S X value further D Ω →
      ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e)),
        P.CutoffConditions → (∀ e, P.fixed e = 0) →
        ∀ (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients)
          (x : S.Configuration) (a : ℕ → ActualCore S)
          (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
          actualFullZeroTrace S P.family V path γ ε C M L B Ω b x a y F W →
          ∀ H, sameNativeWeakCurvature S x H →
            let h := fun q : NativeP S => actualCompletedHeight disk q.val
            let A := fun G q => ‖readOriginalFullCurvature S G q‖^2 / (2 : ℝ)
            let T := fun G (t : ℝ) => ∫ q in {q | t ≤ h q}, A G q ∂S.measure
            let Q := fun G (t : ℝ) => 4 * Real.pi^2 *
              (∫ q in {q | t ≤ h q},
                ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric G q ∂S.measure)
            let P₀ := fun n => ‖(y n).val.ofLp 0‖^2
            Tendsto P₀ atTop (𝓝 0) ∧
            (∀ t : ℝ, Tendsto (fun n => T (F n) t) atTop (𝓝 (T H t))) ∧
            ∀ n, Antitone (T (F n)) ∧ 0 ≤ P₀ n ∧
              ∀ s ≥ (3 : ℝ), 0 ≤ T (F n) s ∧ Q (F n) s ≤ T (F n) s ∧
                T (F n) s ≤ Q (F n) s + P₀ n := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hG hNormal hFlat hFrames X value further D Ω htable
    P V hc hf γ ε C M L B b x a y F W path htrace H hH h A T Q P₀
  have hweak (n : ℕ) : sameNativeWeakCurvature S (actualCoreOf S (a n)) (F n) := by
    obtain ⟨_, _, _, _, hproto, _, _, _, _, _, _⟩ := htrace.2 n
    exact hproto.2.2
  obtain ⟨hP, hregions⟩ :=
    graph_energy_limits S hν hG hNormal hFlat hFrames x a y F H hweak hH htrace.1
  refine ⟨hP, fun t => hregions {q | t ≤ h q}, ?_⟩
  intro n
  have hgraph : ∀ᵐ q ∂S.measure, ActiveEnd S q → 3 ≤ h q →
      (y n).val.ofLp 0 q = readOriginalFullCurvature S
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (F n)) q := by
    exact (zero_fixed_ends_kill_the_actual_weak_projection_above_three
      S hν hG hNormal hFlat hFrames X value further D Ω htable
      P V hc hf γ ε C M L B b x a y F W htrace).1 n
  exact one_core_signed_tails S hν hG hNormal hFlat hFrames
    (actualCoreOf S (a n)) (F n) (hweak n) ((y n).val.ofLp 0) hgraph

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S X value further D Ω →
      ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e)),
        P.CutoffConditions → (∀ e, P.fixed e = 0) →
        ∀ (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients)
          (x : S.Configuration) (a : ℕ → ActualCore S)
          (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
          actualFullZeroTrace S P.family V path γ ε C M L B Ω b x a y F W →
          ∀ H, sameNativeWeakCurvature S x H →
            let h := fun q : NativeP S => actualCompletedHeight disk q.val
            let A := fun G q => ‖readOriginalFullCurvature S G q‖^2 / (2 : ℝ)
            let T := fun G (t : ℝ) => ∫ q in {q | t ≤ h q}, A G q ∂S.measure
            let Q := fun G (t : ℝ) => 4 * Real.pi^2 *
              (∫ q in {q | t ≤ h q},
                ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric G q ∂S.measure)
            let P₀ := fun n => ‖(y n).val.ofLp 0‖^2
            Tendsto P₀ atTop (𝓝 0) ∧
            (∀ t : ℝ, Tendsto (fun n => T (F n) t) atTop (𝓝 (T H t))) ∧
            ∀ n, Antitone (T (F n)) ∧ 0 ≤ P₀ n ∧
              ∀ s ≥ (3 : ℝ), 0 ≤ T (F n) s ∧ Q (F n) s ≤ T (F n) s ∧
                T (F n) s ≤ Q (F n) s + P₀ n := the_actual_zero_trace_controls_all_far_signed_tails.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualZeroTraceControlsAllFarSignedTails
