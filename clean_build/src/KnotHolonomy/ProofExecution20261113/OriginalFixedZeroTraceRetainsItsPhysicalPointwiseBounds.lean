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

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedZeroTraceRetainsItsPhysicalPointwiseBounds

universe u

theorem the_same_actual_zero_trace_retains_its_pointwise_projection_bound_for_every_weak_representative :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
      (Ω : ActualCore S → Coefficients → PhysicalBodyRead S)
      (b : Coefficients) (x : S.Configuration) (a : ℕ → ActualCore S)
      (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
      actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b x a y F W →
      ∀ (D E : ℝ),
        (∀ n, ∀ᵐ q ∂S.measure, ‖Ω (a n) b q‖ ≤ D) →
        (∀ (n : ℕ) (f z : PhysicalBodyRead S),
          ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S (F n)) →
          ((fun q => z q) =ᵐ[S.measure] readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (W n))) →
          ∀ᵐ q ∂S.measure, ‖z q‖ ≤ E) →
        ∀ H : ASDClosedGraph.TwoForm S.bundle, sameNativeWeakCurvature S x H →
          ∀ᵐ q ∂S.measure,
            ‖readOriginalFullCurvature S
              (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H) q‖ ≤ D + E := by
  classical
  intro Knot disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : MeasurableSpace (NativeP S) := borel _
  intro hν hG hN hFlat hFrames «Π₀» V path γ ε C M L B Ω b x a y F W htrace
    D E hΩ hW H hH
  obtain ⟨⟨y₀, hy₀, hLim⟩, hStage⟩ := htrace
  obtain ⟨raw, proj, _, hproj, _, hBoth⟩ := actual_continuous_reads S hν hG hN hFlat hFrames
  let slot : ASDDomains.JetSpace S.measure 2 (S.order-2) →L[ℝ] PhysicalBodyRead S :=
    PiLp.proj 2 _ 0
  let fn := fun n => raw (actualCoreOf S (a n))
  let pn := fun n => proj (actualCoreOf S (a n))
  let zn := fun n => slot (y n).val - pn n - Ω (a n) b
  let read := readOriginalFullCurvature S
  let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
  have hstageBound (n : ℕ) : ∀ᵐ q ∂S.measure, ‖zn n q‖ ≤ E := by
    obtain ⟨_, _, T, d, hproto, _, _, _, hTread, hjet, heq⟩ := hStage n
    obtain ⟨hfₙ, hpₙ⟩ := hBoth (actualCoreOf S (a n)) (F n) hproto.2.2
    have hslot := high_graph_zero_slot S d (y n) (plus (F n)) (plus (W n)) T hjet heq
    refine hW n (fn n) (zn n) hfₙ ?_
    filter_upwards [hslot, hTread, hpₙ, Lp.coeFn_sub (slot (y n).val) (pn n),
      Lp.coeFn_sub (slot (y n).val - pn n) (Ω (a n) b)] with q hs hd hq hsub htot
    change slot (y n).val q = read (plus (F n)) q + read (plus (W n)) q + read T q at hs
    change pn n q = read (plus (F n)) q at hq
    change read T q = Ω (a n) b q at hd
    change (slot (y n).val - pn n) q = slot (y n).val q - pn n q at hsub
    change zn n q = (slot (y n).val - pn n) q - Ω (a n) b q at htot
    change zn n q = read (plus (W n)) q
    rw [htot, hsub, hs, hq, hd]
    abel
  have ha : Tendsto (fun n => actualCoreOf S (a n)) atTop (𝓝 x) :=
    (continuous_fst.tendsto _).comp hLim
  have hpn : Tendsto pn atTop (𝓝 (proj x)) := (hproj.tendsto x).comp ha
  have hy : Tendsto (fun n => slot (y n).val) atTop (𝓝 0) := by
    have hy' : Tendsto (fun n => y n) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp hLim
    have ht : Tendsto (fun n => slot (y n).val) atTop (𝓝 (slot y₀.val)) :=
      (slot.continuous.tendsto _).comp ((continuous_subtype_val.tendsto _).comp hy')
    rwa [hy₀, map_zero] at ht
  let total := fun n => Ω (a n) b + zn n
  have hsum : Tendsto total atTop (𝓝 (-proj x)) := by
    have ht := hy.sub hpn
    rw [zero_sub] at ht
    exact ht.congr fun n => by
      change slot (y n).val - pn n = Ω (a n) b + zn n
      unfold zn
      abel
  have htotal (n : ℕ) : ∀ᵐ q ∂S.measure, ‖total n q‖ ≤ D + E := by
    filter_upwards [Lp.coeFn_add (Ω (a n) b) (zn n), hΩ n, hstageBound n] with q he ho hz
    change total n q = Ω (a n) b q + zn n q at he
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add ho hz)
  obtain ⟨s, _, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hsum).exists_seq_tendsto_ae
  filter_upwards [hlim, ae_all_iff.mpr htotal, Lp.coeFn_neg (proj x), (hBoth x H hH).2]
    with q hq hb hneg hr
  have hle : ‖(-proj x) q‖ ≤ D + E :=
    le_of_tendsto hq.norm (Eventually.of_forall fun n => hb (s n))
  change (-proj x) q = -(proj x q) at hneg
  change proj x q = read (plus H) q at hr
  rw [hneg, norm_neg, hr] at hle
  exact hle

end KnotHolonomy.ProofExecution20261113.OriginalFixedZeroTraceRetainsItsPhysicalPointwiseBounds
