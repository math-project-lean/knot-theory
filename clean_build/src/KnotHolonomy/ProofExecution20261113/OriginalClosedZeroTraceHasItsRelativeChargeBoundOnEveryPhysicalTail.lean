import KnotHolonomy.ProofExecution20261113.OriginalBoundaryForcingIsRelativeOnEveryWholePhysicalTail
import KnotHolonomy.ProofExecution20261113.OriginalEveryRegionReadsItsActualSignedChargeAndEnergy
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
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
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryForcingIsRelativeOnEveryWholePhysicalTail
open KnotHolonomy.ProofExecution20261113.OriginalEveryRegionReadsItsActualSignedChargeAndEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedZeroTraceHasItsRelativeChargeBoundOnEveryPhysicalTail

universe u

open private norm_sq_l1_limit norm_sq_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private mem_nativeEndRegion from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

private theorem restricted_square_limit {P V : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] {μ : Measure P} {fs : ℕ → Lp V 2 μ} {f : Lp V 2 μ}
    (h : Tendsto fs atTop (𝓝 f)) (E : Set P) :
    Tendsto (fun n => ∫ q in E, ‖fs n q‖^2 ∂μ) atTop (𝓝 (∫ q in E, ‖f q‖^2 ∂μ)) := by
  have h₂ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' fs f).mp h
  have h₁ := norm_sq_l1_limit (fun n => Lp.memLp (fs n)) (Lp.memLp f) h₂
  exact tendsto_setIntegral_of_L1' (fun q => ‖f q‖^2)
    (F := fun n q => ‖fs n q‖^2)
    (Eventually.of_forall fun n => norm_sq_integrable (Lp.memLp (fs n))) h₁ E

theorem the_actual_closed_zero_trace_loses_no_interior_error_on_any_true_end_tail :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further D Ω →
    ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ),
      smallSelection γ path ε C M L B →
      ∀ (b : Coefficients) (x : S.Configuration) (a : ℕ → ActualCore S)
      (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
      actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b x a y F W →
      ∀ H : ASDClosedGraph.TwoForm S.bundle, sameNativeWeakCurvature S x H →
        let h := fun q : NativeP S => actualCompletedHeight disk q.val
        let κ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric H
        let A := fun q => ‖readOriginalFullCurvature S H q‖^2 / (2 : ℝ)
        let T := fun t : ℝ => ∫ q in {q | t ≤ h q}, A q ∂S.measure
        let Q := fun t : ℝ => 4 * Real.pi^2 * (∫ q in {q | t ≤ h q}, κ q ∂S.measure)
        Integrable A S.measure ∧ Integrable κ S.measure ∧
        ∀ f : PhysicalBodyRead S,
          ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S H) →
          ∀ t : ℝ, 1 < t →
            0 ≤ T t ∧ (1 - γ^2) * T t ≤ Q t ∧ Q t ≤ T t ∧ T t ≤ ‖f‖^2 / 2 := by
  intro Knot disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  let _ : BorelSpace (NativeP S) := ⟨rfl⟩
  intro hν hG hN hFlat hFrames Z value further D₀ Ω htable «Π₀» V path γ ε C M L B hsel
    b x a y F W htrace H hH h κ A T Q
  obtain ⟨hA, _, hκ, _, _, hregion⟩ :=
    the_same_original_weak_curvature_has_its_signed_energy_on_every_region
      S hν hG hN hFlat hFrames x H hH
  refine ⟨hA, hκ, ?_⟩
  intro f hf t ht
  let E := {q : NativeP S | t ≤ h q}
  have hc : Continuous h :=
    (actualCompletedHeight_continuous disk).comp
      (continuous_subtype_val : Continuous (fun q : NativeP S => q.val))
  have hClosed : IsClosed E :=
    isClosed_le (continuous_const : Continuous (fun _ : NativeP S => t)) hc
  have hactive (q : NativeP S) (hq : q ∈ E) : ActiveEnd S q := by
    have hhigh : 1 < actualCompletedHeight disk q.val := lt_of_lt_of_le ht hq
    obtain ⟨e, p, _, hp⟩ :=
      actual_completed_height_above_core_is_on_an_original_end disk 1 (by norm_num) q.val hhigh
    change ASDGeometry.openEndMap (d := disk) e p = q.val at hp
    have hp' : 1 < p.2.val := by
      rwa [← hp, actualCompletedHeight_openEnd] at hhigh
    have hm : q ∈ nativeEndRegion S.completion e := ⟨p, hp', hp⟩
    obtain ⟨z, hz, htime, heq⟩ := (mem_nativeEndRegion S.completion e q).mp hm
    exact ⟨e, z, htime, hz, heq.symm⟩
  obtain ⟨⟨y₀,hy₀,hLim⟩,hStage⟩ := htrace
  obtain ⟨raw,proj,hraw,hproj,_,hBoth⟩ := actual_continuous_reads S hν hG hN hFlat hFrames
  obtain ⟨hrawH,hprojH⟩ := hBoth x H hH
  let slot : ASDDomains.JetSpace S.measure 2 (S.order-2) →L[ℝ] PhysicalBodyRead S :=
    PiLp.proj 2 _ 0
  let fn := fun n => raw (actualCoreOf S (a n))
  let pn := fun n => proj (actualCoreOf S (a n))
  let zn := fun n => slot (y n).val - pn n - Ω (a n) b
  let read := readOriginalFullCurvature S
  let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
  have ha : Tendsto (fun n => actualCoreOf S (a n)) atTop (𝓝 x) :=
    (continuous_fst.tendsto _).comp hLim
  have hfn : Tendsto fn atTop (𝓝 (raw x)) := (hraw.tendsto x).comp ha
  have hpn : Tendsto pn atTop (𝓝 (proj x)) := (hproj.tendsto x).comp ha
  have hy : Tendsto (fun n => slot (y n).val) atTop (𝓝 0) := by
    have hy' : Tendsto (fun n => y n) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp hLim
    have ht : Tendsto (fun n => slot (y n).val) atTop (𝓝 (slot y₀.val)) :=
      (slot.continuous.tendsto _).comp ((continuous_subtype_val.tendsto _).comp hy')
    rwa [hy₀,map_zero] at ht
  let total := fun n => slot (y n).val - pn n
  have htotal : Tendsto total atTop (𝓝 (-proj x)) := by
    have hl := hy.sub hpn
    rw [zero_sub] at hl
    exact hl
  have stages (n : ℕ) :
      (∫ q in E, ‖total n q‖^2 ∂S.measure) ≤
        γ^2 * ((∫ q in E, ‖fn n q‖^2 ∂S.measure) / 2) := by
    obtain ⟨Aₙ,R,D,d,hproto,hLift,hSlices,hD,hDread,hjet,heq⟩ := hStage n
    obtain ⟨hfₙ,hpₙ⟩ := hBoth (actualCoreOf S (a n)) (F n) hproto.2.2
    have hslot := high_graph_zero_slot S d (y n) (plus (F n)) (plus (W n)) D hjet heq
    have hz : (fun q => zn n q) =ᵐ[S.measure] read (plus (W n)) := by
      filter_upwards [hslot,hDread,hpₙ,Lp.coeFn_sub (slot (y n).val) (pn n),
        Lp.coeFn_sub (slot (y n).val - pn n) (Ω (a n) b)] with q hs hd hq hsub htot
      change slot (y n).val q = read (plus (F n)) q + read (plus (W n)) q + read D q at hs
      change pn n q = read (plus (F n)) q at hq
      change read D q = Ω (a n) b q at hd
      change (slot (y n).val - pn n) q = slot (y n).val q - pn n q at hsub
      change zn n q = (slot (y n).val - pn n) q - Ω (a n) b q at htot
      rw [htot,hsub,hs,hq,hd]
      abel
    have htail :=
      the_same_actual_boundary_forcing_satisfies_its_relative_energy_bound_on_every_whole_tail
        S hG «Π₀» V path γ ε C M L B hsel (a n) R (F n) (W n) (fn n) (zn n)
          hSlices hfₙ hz t ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hOff⟩ := htable.2.2 (a n)
    have he : (∫ q in E, ‖total n q‖^2 ∂S.measure) =
        ∫ q in E, ‖zn n q‖^2 ∂S.measure := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hClosed.measurableSet, ae_restrict_of_ae (hOff b),
        ae_restrict_of_ae (Lp.coeFn_sub (total n) (Ω (a n) b))] with q hq ho hs
      change zn n q = total n q - Ω (a n) b q at hs
      rw [hs, ho (hactive q hq), sub_zero]
    rw [he, ← integral_div]
    exact htail
  have hbound := le_of_tendsto_of_tendsto (restricted_square_limit htotal E)
    (((restricted_square_limit hfn E).div_const 2).const_mul (γ^2))
    (Eventually.of_forall stages)
  let P := fun q => ‖read (plus H) q‖^2 / (2 : ℝ)
  have hpE : 2 * (∫ q in E, P q ∂S.measure) =
      ∫ q in E, ‖(-proj x) q‖^2 ∂S.measure := by
    unfold P
    rw [integral_div, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hprojH, ae_restrict_of_ae (Lp.coeFn_neg (proj x))]
      with q hp hn
    change (-proj x) q = -(proj x q) at hn
    change proj x q = read (plus H) q at hp
    rw [hn, norm_neg, hp]
  have hrE : T t = (∫ q in E, ‖raw x q‖^2 ∂S.measure) / 2 := by
    change (∫ q in E, ‖read H q‖^2 / (2 : ℝ) ∂S.measure) = _
    rw [integral_div]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hrawH] with q hq
    change raw x q = read H q at hq
    exact (congrArg (fun v => ‖v‖^2) hq).symm
  have hrelative : 2 * (∫ q in E, P q ∂S.measure) ≤ γ^2 * T t + 0 := by
    rw [add_zero, hpE, hrE]
    exact hbound
  obtain ⟨_, hupper, hmono, hlower⟩ := hregion E
  have hfull : (∫ q, A q ∂S.measure) = ‖f‖^2 / 2 := by
    unfold A
    rw [integral_div, read_integral_sq f _ hf]
  refine ⟨?_, ?_, hupper, hmono.trans_eq hfull⟩
  · exact integral_nonneg fun q => div_nonneg (sq_nonneg _) (by norm_num)
  · have hl := hlower γ 0 hrelative
    rw [sub_zero] at hl
    exact hl

end KnotHolonomy.ProofExecution20261113.OriginalClosedZeroTraceHasItsRelativeChargeBoundOnEveryPhysicalTail
