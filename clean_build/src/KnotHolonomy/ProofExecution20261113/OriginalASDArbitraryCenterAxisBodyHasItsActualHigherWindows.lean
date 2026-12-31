import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualUniformizingCokernelChartHasItsMeasureAndDeckInputs
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedConnectionDifferenceHasAllItsActualWeakProductJets
import KnotHolonomy.ProofExecution20261113.OriginalASDActualHessianDifferenceUsesItsSmoothRealCoordinateCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDSameInverseRightHandSideHasItsActualHigherWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDExistingFullAxisPairHasItsSameShiftedPrimalEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisInverseHasItsUniformHigherForcingStep
import KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisScalarInverseBootstrapsTheSameSolution
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedInverseSuppliesItsFullAxisReferencePair
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch
import KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyPhysicalCoefficients

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows
universe u

private def recordWindowBoundary (stage : String) : IO Unit := do
  let stderr ← IO.getStderr
  stderr.putStrLn ("B1530:" ++ stage ++ ":NOT_PASS")
  stderr.flush

run_cmd recordWindowBoundary "BEGIN"
private abbrev Coord := EuclideanSpace ℝ (Fin 4)
private abbrev Box : Set Coord := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi}


namespace PhysicalReferenceForcing

open _root_.Topology
open scoped InnerProductSpace
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1530_PhysicalReferenceForcing:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8b15707e3050_B1455_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := Model 4

private theorem off_measure {O B : Set E4} (hO : MeasurableSet O) (hB : MeasurableSet B)
    (hFull : ∀ᵐ x ∂((volume : Measure E4).restrict B), x ∈ O)
    (ρ : E4 → ℝ) (hρ : Continuous ρ) (hPos : ∀ x, 0 < ρ x) :
    let inc : O → E4 := Subtype.val
    let flat := (volume : Measure E4).restrict B
    let flatOff := flat.comap inc
    let physOff := (((volume : Measure E4).comap inc).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' B)
    MeasurePreserving inc flatOff flat ∧ flatOff ≪ physOff := by
  intro inc flat flatOff physOff
  have hI := MeasurableEmbedding.subtype_coe hO
  refine ⟨⟨hI.measurable,?_⟩,?_⟩
  · change Measure.map inc (Measure.comap inc flat) = flat
    rw [map_comap_subtype_coe hO,Measure.restrict_eq_self_of_ae_mem hFull]
  · have hm : physOff = flatOff.withDensity (fun z : O => ENNReal.ofReal (ρ z.val)) := by
      change (((volume : Measure E4).comap inc).withDensity
        (fun z : O => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' B) =
          (((volume : Measure E4).restrict B).comap inc).withDensity
            (fun z : O => ENNReal.ofReal (ρ z.val))
      rw [restrict_withDensity (hB.preimage hI.measurable),hI.comap_restrict]
    rw [hm]
    exact withDensity_absolutelyContinuous'
      (hρ.measurable.comp hI.measurable).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hPos z.val)).ne')

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
private theorem same_chart_off_axis_measure {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    0 < ν → S.GeometryConditions →
    ∀ (s : Completion.Surface disk) (_q₀ : P) (x₀ : E4) (r : ℝ),
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
      let inc : Off → E4 := Subtype.val;
      let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
      let vol := (volume : Measure E4);
      let inner := Metric.ball x₀ r;
      let flat := vol.restrict inner;
      let flatOff := (vol.comap inc).restrict (inc ⁻¹' inner);
      Metric.closedBall x₀ r ⊆ U →
      MeasurableEmbedding inc ∧ MeasurePreserving inc flatOff flat ∧
        Measure.QuasiMeasurePreserving pc flatOff S.measure := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : MeasurableSpace P := borel P
  intro hν hGeom s q₀ x₀ r C U Off inc pc vol inner flat flatOff hClosed
  have hOff : IsOpen Off := C.offAxis_open
  have hi : IsOpen inner := Metric.isOpen_ball
  have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff.measurableSet
  have hOffInner : ∀ᵐ z ∂flat, z ∈ Off := by
    filter_upwards [ae_restrict_mem (μ := vol) hi.measurableSet,
      ae_restrict_of_ae original_normal_axis_ae_nonzero] with z hz hn
    change z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
    rw [original_off_axis_source_eq]
    exact ⟨hClosed (Metric.ball_subset_closedBall hz),hn⟩
  let rho := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
  let physOff := ((vol.comap inc).withDensity
    (fun z : Off => ENNReal.ofReal (rho z.val))).restrict (inc ⁻¹' inner)
  have hDensity :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)
  obtain ⟨hMapRaw,hACRaw⟩ := off_measure hOff.measurableSet hi.measurableSet hOffInner rho
    hDensity.1.continuous hDensity.2.1
  have hInnerOff : flatOff = flat.comap inc := by
    change (vol.comap inc).restrict (inc ⁻¹' inner) = (vol.restrict inner).comap inc
    rw [hInc.comap_restrict]
  have hMap : MeasurePreserving inc flatOff flat := hInnerOff ▸ hMapRaw
  have hAC : flatOff ≪ physOff := hInnerOff ▸ hACRaw
  let ec := originalComplementAdaptedChart G C.chart q₀
  let ChartPush (C' : ASDGeometry.AdaptedNormalChart G) : Prop :=
    let Off' := ASDAdjoint.OffAxisSource (G := G) ν C'
    let inc' : Off' → E4 := Subtype.val
    MeasurePreserving (ASDAdjoint.coverPoint ν C')
      ((vol.comap inc').withDensity (fun z : Off' => ENNReal.ofReal (rho z.val)))
      (S.measure.restrict (originalComplementAdaptedChart G C' q₀).target)
  obtain ⟨_,hMPmetric,_⟩ :=
    OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,0}
      S hGeom s q₀
  have hMPm : ChartPush (S.metricData.normalCharts s) := hMPmetric
  have hMPc : ChartPush C.chart := (hGeom.atlasReduction.1 s).symm ▸ hMPm
  have hPQ : Measure.QuasiMeasurePreserving pc flatOff S.measure := by
    have hP : Measure.QuasiMeasurePreserving pc physOff (S.measure.restrict ec.target) :=
      hMPc.quasiMeasurePreserving.mono_left Measure.restrict_le_self.absolutelyContinuous
    exact (hP.mono_left hAC).mono_right
      (Measure.restrict_le_self : S.measure.restrict ec.target ≤ S.measure).absolutelyContinuous
  exact ⟨hInc,hMap,hPQ⟩

private theorem lp_eq_of_ae_inclusion {I F : Type*} [MeasurableSpace I] [NormedAddCommGroup F]
    {η : Measure I} {μ : Measure E4} {inc : I → E4} (hI : MeasurableEmbedding inc)
    (hMap : MeasurePreserving inc η μ) {f g : Lp F 2 μ}
    (hEq : ∀ᵐ z ∂η, f (inc z) = g (inc z)) : f = g := by
  apply Lp.ext
  apply (congrArg (fun m : Measure E4 => (fun x => f x) =ᵐ[m] (fun x => g x)) hMap.map_eq).mp
  exact hI.ae_map_iff.mpr hEq

run_cmd recordBoundary "MEASURE_PRESERVING_CONULL_INCLUSION_AND_ACTUAL_PHYSICAL_PUSH"

section Pairing

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private abbrev testDerivative (i : Fin 4) (f : E4 → F) (x : E4) : F :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

private abbrev Test (B : Set E4) (v : E4 → F) :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B

private def pairing (μ : Measure E4) (a : Lp F 2 μ) (v : E4 → F) : ℝ :=
  ∫ x, inner ℝ (a x) (v x) ∂μ

private abbrev WeakSlots (B : Set E4) (m : ℕ) (jets : List (Fin 4) → Lp F 2 (volume.restrict B)) :=
  ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m → ∀ v, Test B v →
    pairing (volume.restrict B) (jets (i :: word)) v =
      -pairing (volume.restrict B) (jets word) (testDerivative i v)

private theorem pairing_integrable {μ : Measure E4} (a : Lp F 2 μ) {v : E4 → F}
    (hv : MemLp v 2 μ) : Integrable (fun x => inner ℝ (a x) (v x)) μ :=
  ((Lp.memLp a).norm.integrable_mul hv.norm).mono'
    ((Lp.memLp a).aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_inner_le_norm (a x) (v x))

private theorem pairing_add {μ : Measure E4} {v : E4 → F} (hv : MemLp v 2 μ) (a b : Lp F 2 μ) :
    pairing μ (a + b) v = pairing μ a v + pairing μ b v := by
  unfold pairing
  calc
    _ = ∫ x, inner ℝ (a x) (v x) + inner ℝ (b x) (v x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add a b] with x hx
      rw [show (a + b) x = a x + b x from hx,inner_add_left]
    _ = _ := integral_add (pairing_integrable a hv) (pairing_integrable b hv)

private theorem pairing_sub {μ : Measure E4} {v : E4 → F} (hv : MemLp v 2 μ) (a b : Lp F 2 μ) :
    pairing μ (a - b) v = pairing μ a v - pairing μ b v := by
  unfold pairing
  calc
    _ = ∫ x, inner ℝ (a x) (v x) - inner ℝ (b x) (v x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub a b] with x hx
      rw [show (a - b) x = a x - b x from hx,inner_sub_left]
    _ = _ := integral_sub (pairing_integrable a hv) (pairing_integrable b hv)

private theorem pairing_smul {μ : Measure E4} (v : E4 → F) (c : ℝ) (a : Lp F 2 μ) :
    pairing μ (c • a) v = c * pairing μ a v := by
  unfold pairing
  calc
    _ = ∫ x, c * inner ℝ (a x) (v x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c a] with x hx
      rw [show (c • a) x = c • a x from hx,real_inner_smul_left]
    _ = _ := integral_const_mul c _

private theorem compact_test_and_direction_memLp {B : Set E4} {v : E4 → F}
    (hv : Test B v) (i : Fin 4) :
    MemLp v 2 (volume.restrict B) ∧ MemLp (testDerivative i v) 2 (volume.restrict B) := by
  have hd : ContDiff ℝ ∞ (testDerivative i v) :=
    (hv.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hs : tsupport (testDerivative i v) ⊆ tsupport v := tsupport_fderiv_apply_subset ℝ _
  have hc : HasCompactSupport (testDerivative i v) :=
    hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs
  have h1 : MemLp v 2 (volume : Measure E4) := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  have h2 : MemLp (testDerivative i v) 2 (volume : Measure E4) :=
    hd.continuous.memLp_of_hasCompactSupport hc
  exact ⟨h1.mono_measure Measure.restrict_le_self,h2.mono_measure Measure.restrict_le_self⟩

private theorem same_weak_right_hand_side {B : Set E4} {m : ℕ} (c : ℝ)
    (target cartRef cartDiff pert : List (Fin 4) → Lp F 2 (volume.restrict B))
    (ht : WeakSlots B m target) (hr : WeakSlots B m cartRef)
    (hd : WeakSlots B m cartDiff) (hp : WeakSlots B m pert) :
    WeakSlots B m (fun word => target word - c • (cartRef word + cartDiff word) - pert word) := by
  intro word i hm v hv
  obtain ⟨hvMem,hdMem⟩ := compact_test_and_direction_memLp hv i
  have e1 := ht word i hm v hv
  have e2 := hr word i hm v hv
  have e3 := hd word i hm v hv
  have e4 := hp word i hm v hv
  simp only [pairing_sub hvMem,pairing_sub hdMem,pairing_smul,pairing_add hvMem,pairing_add hdMem]
  rw [e1,e2,e3,e4]
  ring

end Pairing

run_cmd recordBoundary "EXACT_L2_PAIRINGS_KEEP_THE_FOUR_ORIGINAL_WEAK_RIGHT_HAND_SIDE_TERMS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
private theorem the_same_reference_right_hand_side_uses_the_original_cartan_and_closed_perturbation_jets :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  0 < ν → S.GeometryConditions → 4 ≤ S.order →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  S.EndWeightConditions (fun e : Bool => e = false) →
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ region false then Real.smoothTransition (readTime false q-2) else 0;
      let cR : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • ζ q;
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let V := Model 4;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
        let d := Module.finrank ℝ ad;
        let F := EuclideanSpace ℝ (Fin d);
        let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
        let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
        let δ := fun (i : Fin 4) (v : V → F) (x : V) => fderiv ℝ v x (dir i);
        let iter := fun (word : List (Fin 4)) (v : V → F) => word.foldr δ v;
        let vol := (volume : Measure V);
        let openBox : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
        let Test := fun (B : Set V) (v : V → F) =>
          ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B;
        let Weak := fun (B : Set V) (k : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict B)) =>
          ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
          ∀ v, Test B v →
            (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict B)) =
              -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂(vol.restrict B));
        ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
          (∀ z : Off, w z.val = S.weight (pc z)) →
        ∀ (q₀ : P) (x₀ : V) (R r₁ r₂ : ℝ), 0 < r₂ → r₂ < r₁ → r₁ < R →
          let ec := originalComplementAdaptedChart G C.chart q₀;
          Metric.closedBall x₀ R ⊆ U → Metric.closedBall (0 : V) R ⊆ openBox →
          (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) →
          let outer := Metric.ball x₀ R;
          let inner := Metric.ball x₀ r₂;
          let outerFlat := vol.restrict outer;
          let innerFlat := vol.restrict inner;
          let innerOff := (vol.comap (Subtype.val : Off → V)).restrict (Subtype.val ⁻¹' inner);
          let Tensor := fun k => ASDAdjoint.CovariantTensor E k;
          let Sob := fun p k => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k;
          let Native := fun p k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
          let Jet := fun p k => ASDDomains.JetSpace μ p k;
          let Phys := fun (p k : ℕ) (a : Sob p k) (T : Tensor p) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight a T;
          let Core2 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
          ∀ (A1 : Submodule ℝ (Jet 1 S.order)), (A1 : Set (Jet 1 S.order)) = Native 1 S.order →
          ∀ (aH : Sob 1 S.order) (aRef : Tensor 1), Phys 1 S.order aH aRef →
            let Ac := ASDAdjoint.addToConnection E Aref aRef;
            ∀ (Aactual : ASDConfiguration.SmoothSU2Connection E), Aactual.val.val = Ac →
            ∀ (DA : ASDAdjoint.NativeAdjointConnection E J Ac) (_model : ASDAdjoint.ModelIdentification),
            let ΔA := scalarNativeDeltaCore E J g Ac DA;
            let Δref := scalarNativeDeltaCore E J g Aref Dref;
            ∀ (X : Submodule ℝ (Jet 0 2)) (Y : Submodule ℝ (Jet 0 0)),
              (X : Set (Jet 0 2)) = Native 0 2 → (Y : Set (Jet 0 0)) = Native 0 0 →
            ∀ (encX : X ≃ₜ Sob 0 2) (encY : Y ≃ₜ Sob 0 0)
              (L₀ Nref : X →L[ℝ] Y) (readY : Y → Tensor 0),
              (∀ x, (encX x).val = x.val) → (∀ y, (encY y).val = y.val) →
              (∀ y, Phys 0 0 (encY y) (readY y)) →
              let coreIn := fun (a : Core2) => encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a);
              let physical := fun (a : Core2) (q : P) => S.weight q • a.val.val q;
              (∀ a : Core2, ∀ᵐ q ∂μ, readY (L₀ (coreIn a)) q 0 = ΔA (physical a) q 0) →
              (∀ a : Core2, ∀ᵐ q ∂μ, readY (Nref (coreIn a)) q 0 = Δref (physical a) q 0) →
              ∀ (gR gRef : ℝ →L[ℝ] Y)
                (Rfull : WithLp 2 (X × ℝ) ≃L[ℝ] Y),
                (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gR c) q 0 = ΔA (c • cR) q 0) →
                (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gRef c) q 0 = Δref (c • cR) q 0) →
                (∀ d : WithLp 2 (X × ℝ), Rfull d =
                  L₀ (WithLp.ofLp d).1 + gR (WithLp.ofLp d).2) →
                ∃ (RX : List (Fin 4) → X →L[ℝ] Lp F 2 outerFlat)
                  (RY : Y →L[ℝ] Lp F 2 innerFlat),
                  (∀ x, Weak outer 2 (fun word => RX word x)) ∧
                  (∀ (a : Core2) (θ : V → ad), ContDiffOn ℝ ∞ θ U →
                    (∀ z : Off, θ z.val = C.fiberIsometry z (a.val.val (pc z) 0)) →
                    ∀ word, word.length ≤ 2 →
                      (fun z : V => RX word (coreIn a) z) =ᵐ[outerFlat] iter word (e ∘ θ)) ∧
                  (∀ y : Y, (fun z : Off => RY y z.val) =ᵐ[innerOff]
                    fun z => e ((w z.val)⁻¹ • C.fiberIsometry z (readY y (pc z) 0))) ∧
                  ∀ m : ℕ, m + 1 ≤ S.order →
                    ∃ (Dcart Dpert : ℝ)
                      (cartRef cartDiff : List (Fin 4) → Lp F 2 innerFlat),
                      0 < Dcart ∧ 0 < Dpert ∧
                      Weak inner m cartRef ∧ Weak inner m cartDiff ∧
                      cartRef [] = RY (gRef 1) ∧ cartDiff [] = RY ((gR-gRef) 1) ∧
                      (∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ m →
                        ‖cartDiff (List.ofFn i)‖ ≤ Dcart * (‖aH.val‖ + ‖aH.val‖^2)) ∧
                      ∀ (y : Y) (target : List (Fin 4) → Lp F 2 innerFlat),
                        Weak inner m target → target [] = RY y →
                        let d := Rfull.symm y;
                        let x := (WithLp.ofLp d).1;
                        let c := (WithLp.ofLp d).2;
                        ∀ u : List (Fin 4) → Lp F 2 outerFlat,
                          Weak outer (m + 1) u → u [] = RX [] x →
                          ∃ (pert out : List (Fin 4) → Lp F 2 innerFlat),
                            Weak inner m pert ∧ pert [] = RY ((L₀-Nref) x) ∧
                            (∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ m →
                              ‖pert (List.ofFn i)‖ ≤ Dpert * (‖aH.val‖ + ‖aH.val‖^2) *
                                ∑ j : Fin (m + 2), ∑ a : Fin j.val → Fin 4, ‖u (List.ofFn a)‖) ∧
                            Weak inner m out ∧
                            (∀ word, out word =
                              target word - c • (cartRef word + cartDiff word) - pert word) ∧
                            out [] = RY (y - gR c - (L₀-Nref) x) ∧ out [] = RY (Nref x)
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref ad μ hν hGeom hOrder hWeight hWeightPos hEndWeight
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    cyl em off region readTime hOpen hDisj hRegion hTime ζ hζ hζPar χ cR
    s C V U Off pc d F e dir δ iter vol openBox Test Weak
    w hw hwPos hwRead q₀ x₀ R r₁ r₂ hr₂ hr₂₁ hr₁R ec hClosed hBox hChart
    outer inner outerFlat innerFlat innerOff Tensor Sob Native Jet Phys Core2
    A1 hA1 aH aRef hPhysA Ac Aactual hAactual DA model ΔA Δref
    X Y hX hY encX encY L₀ Nref readY hEncX hEncY hPhysY coreIn physical hLCore hNCore
    gR gRef Rfull hgR hgRef hRfull
  have hClosedU : Metric.closedBall x₀ R ⊆ U := hClosed
  have hSmallU : Metric.closedBall x₀ r₂ ⊆ U :=
    (Metric.closedBall_subset_closedBall (hr₂₁.le.trans hr₁R.le)).trans hClosedU
  obtain ⟨hInc,hMap,hPQ⟩ := same_chart_off_axis_measure S hν hGeom s q₀ x₀ r₂ hSmallU
  run_tac liftM (recordBoundary "SAME_OFF_AXIS_FLAT_AND_PHYSICAL_MEASURES_ON_THE_INNER_BALL")
  obtain ⟨RX,RY,hRXWeak,hRXCore,hRY,hPerturb⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyPhysicalCoefficients.ClosedPhysicalDifference.the_actual_closed_weighted_connection_difference_has_the_same_local_higher_jets
      S hν hGeom hOrder hWeight hWeightPos s w hw hwPos hwRead
      q₀ x₀ R r₁ r₂ hr₂ hr₂₁ hr₁R hClosed hBox hChart A1 hA1 aH aRef hPhysA Aactual hAactual DA model
      X Y hX hY encX encY L₀ Nref readY hEncX hEncY hPhysY hLCore hNCore
  refine ⟨RX,RY,hRXWeak,hRXCore,hRY,?_⟩
  run_tac liftM (recordBoundary "SAME_RX_RY_AND_CLOSED_CONNECTION_PERTURBATION")
  obtain ⟨_,_,_,hReference⟩ :=
    OriginalASDReferenceCartanShellHasItsActualSmoothWeightedCoverJets.the_same_reference_cartan_column_has_its_literal_shell_and_all_local_weak_jets
      S hGeom hEndWeight hFrames region readTime hOpen hDisj hRegion hTime ζ hζ hζPar
  obtain ⟨fRef,_,hReferenceRead,hReferenceJets⟩ := hReference s w hw hwPos hwRead
  obtain ⟨cartRef,hCartRefRead,hCartRefWeak,_⟩ := hReferenceJets x₀ r₂ hr₂ hSmallU
  have hRefZero : cartRef [] = RY (gRef 1) := by
    apply lp_eq_of_ae_inclusion hInc hMap
    filter_upwards [hMap.quasiMeasurePreserving.ae (hCartRefRead []),
      hRY (gRef 1),hPQ.ae (hgRef 1)] with z hRef hR hPhys
    change cartRef [] (z : Off).val = fRef z.val at hRef
    change cartRef [] z.val = RY (gRef 1) z.val
    rw [hRef,hReferenceRead z,hR,hPhys,hwRead z]
    simp only [one_smul,map_smul]
    rfl
  intro m hm
  have hRefWeak : Weak inner m cartRef := by
    intro word i _ v hv
    exact hCartRefWeak word i v hv.1 hv.2.1 hv.2.2
  obtain ⟨Dpert,hDpert,hPert⟩ := hPerturb m hm
  obtain ⟨Dcart,hDcart,hCart⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyPhysicalCoefficients.CartanPhysicalDifference.the_actual_cartan_column_difference_has_its_exact_normalized_high_weak_jet
      S hν hGeom hOrder hWeight hWeightPos region readTime hOpen hDisj hRegion hTime ζ hζ hζPar
      s w hw hwPos hwRead q₀ x₀ R r₁ r₂ hr₂ hr₂₁ hr₁R hClosed hBox hChart A1 hA1 m hm
  obtain ⟨cartDiff,hCartWeak,hCartRead,hCartBound⟩ := hCart aH aRef hPhysA DA model
  have hDiffZero : cartDiff [] = RY ((gR-gRef) 1) := by
    have hSub : RY ((gR-gRef) 1) = RY (gR 1) - RY (gRef 1) := by
      change RY (gR 1 - gRef 1) = _
      exact map_sub RY _ _
    rw [hSub]
    apply lp_eq_of_ae_inclusion hInc hMap
    filter_upwards [hCartRead,hMap.quasiMeasurePreserving.ae (Lp.coeFn_sub (RY (gR 1)) (RY (gRef 1))),
      hRY (gR 1),hRY (gRef 1),hPQ.ae (hgR 1),hPQ.ae (hgRef 1)] with z hD hS hA hR hPA hPR
    change cartDiff [] z.val = (RY (gR 1) - RY (gRef 1)) z.val
    change (RY (gR 1) - RY (gRef 1)) z.val = RY (gR 1) z.val - RY (gRef 1) z.val at hS
    rw [hD,hS,hA,hR,hPA,hPR,hwRead z]
    simp only [one_smul,smul_sub,map_sub,map_smul]
    rfl
  refine ⟨Dcart,Dpert,cartRef,cartDiff,hDcart,hDpert,hRefWeak,hCartWeak,
    hRefZero,hDiffZero,hCartBound,?_⟩
  run_tac liftM (recordBoundary "SAME_CARTAN_REFERENCE_AND_DIFFERENCE_ZERO_SLOTS")
  intro y target hTargetWeak hTargetZero dsol x c u hUWeak hU0
  obtain ⟨pert,hPertWeak,hPertZero,hPertBound⟩ := hPert x u hUWeak hU0
  let out : List (Fin 4) → Lp F 2 innerFlat :=
    fun word => target word - c • (cartRef word + cartDiff word) - pert word
  have hOutWeak : Weak inner m out :=
    same_weak_right_hand_side c target cartRef cartDiff pert hTargetWeak hRefWeak hCartWeak hPertWeak
  have hCartSum : cartRef [] + cartDiff [] = RY (gR 1) := calc
    _ = RY (gRef 1) + RY ((gR-gRef) 1) := by rw [hRefZero,hDiffZero]
    _ = RY (gRef 1 + (gR-gRef) 1) := (map_add RY _ _).symm
    _ = _ := congrArg RY (by
      change gRef 1 + (gR 1 - gRef 1) = gR 1
      abel)
  have hCartScale : c • (cartRef [] + cartDiff []) = RY (gR c) := by
    have hg : c • gR 1 = gR c := by rw [← map_smul,smul_eq_mul,mul_one]
    rw [hCartSum,← map_smul,hg]
  have hOut : out [] = RY (y - gR c - (L₀-Nref) x) := by
    change target [] - c • (cartRef [] + cartDiff []) - pert [] = _
    rw [hTargetZero,hCartScale,hPertZero]
    simp only [map_sub]
    rfl
  have hValue : y = L₀ x + gR c :=
    (Rfull.apply_symm_apply y).symm.trans (hRfull dsol)
  have hCollapse : y - gR c - (L₀-Nref) x = Nref x := by
    rw [hValue]
    change L₀ x + gR c - gR c - (L₀ x - Nref x) = Nref x
    abel
  exact ⟨pert,out,hPertWeak,hPertZero,hPertBound,hOutWeak,fun _ => rfl,hOut,
    hOut.trans (congrArg RY hCollapse)⟩

run_cmd recordBoundary "SAME_INVERSE_RIGHT_HAND_SIDE_AND_EVERY_ORDERED_WEAK_SLOT"

run_cmd recordBoundary "SOURCE_EOF"

end PhysicalReferenceForcing

namespace PhysicalForcingStep

open _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1530_PhysicalForcingStep:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8b15707e3050_B1465_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev E4 := Model 4

private theorem off_measure {O B : Set E4} (hO : MeasurableSet O) (hB : MeasurableSet B)
    (hFull : ∀ᵐ x ∂((volume : Measure E4).restrict B), x ∈ O)
    (ρ : E4 → ℝ) (hρ : Continuous ρ) (hPos : ∀ x, 0 < ρ x) :
    let inc : O → E4 := Subtype.val
    let flat := (volume : Measure E4).restrict B
    let flatOff := flat.comap inc
    let physOff := (((volume : Measure E4).comap inc).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' B)
    MeasurePreserving inc flatOff flat ∧ flatOff ≪ physOff := by
  intro inc flat flatOff physOff
  have hI := MeasurableEmbedding.subtype_coe hO
  refine ⟨⟨hI.measurable,?_⟩,?_⟩
  · change Measure.map inc (Measure.comap inc flat) = flat
    rw [map_comap_subtype_coe hO,Measure.restrict_eq_self_of_ae_mem hFull]
  · have hm : physOff = flatOff.withDensity (fun z : O => ENNReal.ofReal (ρ z.val)) := by
      change (((volume : Measure E4).comap inc).withDensity
        (fun z : O => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' B) =
          (((volume : Measure E4).restrict B).comap inc).withDensity
            (fun z : O => ENNReal.ofReal (ρ z.val))
      rw [restrict_withDensity (hB.preimage hI.measurable),hI.comap_restrict]
    rw [hm]
    exact withDensity_absolutelyContinuous'
      (hρ.measurable.comp hI.measurable).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hPos z.val)).ne')

private theorem off_axis_read_measure {O B W : Set E4} (hO : MeasurableSet O)
    (hB : MeasurableSet B) (hBO : ∀ᵐ z ∂((volume : Measure E4).restrict B), z ∈ O)
    (hBW : B ⊆ W) (rho : E4 → ℝ) (hRho : Continuous rho) (hPos : ∀ x, 0 < rho x) :
    let inc : O → E4 := Subtype.val
    let vol := (volume : Measure E4)
    let flatOff := (vol.comap inc).restrict (inc ⁻¹' B)
    let mZ := ((vol.comap inc).withDensity (fun z : O => ENNReal.ofReal (rho z.val))).restrict
      (inc ⁻¹' W)
    MeasurePreserving inc flatOff (vol.restrict B) ∧ flatOff ≪ mZ := by
  intro inc vol flatOff mZ
  have hI : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hO
  have hEq : flatOff = (vol.restrict B).comap inc := by
    change (vol.comap inc).restrict (inc ⁻¹' B) = (vol.restrict B).comap inc
    rw [hI.comap_restrict]
  obtain ⟨hMP,hAC⟩ := off_measure hO hB hBO rho hRho hPos
  have hMono : ((vol.comap inc).withDensity (fun z : O => ENNReal.ofReal (rho z.val))).restrict
      (inc ⁻¹' B) ≤ mZ := Measure.restrict_mono (preimage_mono hBW) le_rfl
  exact ⟨hEq ▸ hMP,(hEq ▸ hAC).trans hMono.absolutelyContinuous⟩

private theorem ae_of_conull_inclusion {A F : Type*} [MeasurableSpace A] {η : Measure A}
    {μ : Measure E4} {inc : A → E4} (hI : MeasurableEmbedding inc)
    (hMP : MeasurePreserving inc η μ) {f g : E4 → F}
    (hEq : ∀ᵐ z ∂η, f (inc z) = g (inc z)) : f =ᵐ[μ] g := by
  apply (congrArg (fun m : Measure E4 => f =ᵐ[m] g) hMP.map_eq).mp
  exact hI.ae_map_iff.mpr hEq

run_cmd recordBoundary "ACTUAL_CONULL_OFF_AXIS_MEASURE_AND_COMMON_CONE_DENSITY"

private theorem finite_word_norm_bound {A : Type*} [SeminormedAddCommGroup A]
    (k : ℕ) (v : List (Fin 4) → A) :
    ∃ K > (0 : ℝ), ∀ word, word.length ≤ k → ‖v word‖ ≤ K := by
  classical
  let bound : ℝ := ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖v (List.ofFn a)‖
  have hBound : 0 ≤ bound :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ => norm_nonneg _
  refine ⟨bound + 1,add_pos_of_nonneg_of_pos hBound zero_lt_one,?_⟩
  intro word hw
  let j : Fin (k+1) := ⟨word.length,Nat.lt_succ_of_le hw⟩
  have hInner : ‖v (List.ofFn word.get)‖ ≤ ∑ a : Fin j.val → Fin 4, ‖v (List.ofFn a)‖ :=
    Finset.single_le_sum (f := fun a : Fin j.val → Fin 4 => ‖v (List.ofFn a)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ word.get)
  have hOuter : (∑ a : Fin j.val → Fin 4, ‖v (List.ofFn a)‖) ≤ bound :=
    Finset.single_le_sum (f := fun j : Fin (k+1) => ∑ a : Fin j.val → Fin 4, ‖v (List.ofFn a)‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  rw [List.ofFn_get] at hInner
  exact hInner.trans (hOuter.trans (le_add_of_nonneg_right zero_le_one))

private theorem norm_of_same_rhs {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (c : ℝ) (target cartRef cartDiff pert : A) :
    ‖target - c • (cartRef + cartDiff) - pert‖ ≤
      ‖target‖ + |c| * (‖cartRef‖ + ‖cartDiff‖) + ‖pert‖ := calc
  _ ≤ ‖target - c • (cartRef + cartDiff)‖ + ‖pert‖ := norm_sub_le _ _
  _ ≤ ‖target‖ + ‖c • (cartRef + cartDiff)‖ + ‖pert‖ :=
    add_le_add (norm_sub_le target (c • (cartRef + cartDiff))) (le_refl _)
  _ ≤ _ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add (add_le_add (le_refl ‖target‖)
      (mul_le_mul_of_nonneg_left (norm_add_le cartRef cartDiff) (abs_nonneg c))) (le_refl ‖pert‖)

run_cmd recordBoundary "FINITE_ORDERED_WORDS_AND_UNIFORM_RHS_NORM"
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
private theorem the_same_original_full_axis_inverse_has_the_actual_base_and_one_higher_forcing_order :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  0 < ν → S.GeometryConditions → 4 ≤ S.order →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  S.EndWeightConditions (fun e : Bool => e = false) →
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ region false then Real.smoothTransition (readTime false q-2) else 0;
      let cR : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • ζ q;
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let V := Model 4;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
        let d := Module.finrank ℝ ad;
        let F := EuclideanSpace ℝ (Fin d);
        let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
        let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
        let δ := fun (i : Fin 4) (v : V → F) (x : V) => fderiv ℝ v x (dir i);
        let vol := (volume : Measure V);
        let openBox : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
        let Test := fun (B : Set V) (v : V → F) =>
          ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B;
        let Weak := fun (B : Set V) (k : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict B)) =>
          ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
          ∀ v, Test B v →
            (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict B)) =
              -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂(vol.restrict B));
        ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
          (∀ z : Off, w z.val = S.weight (pc z)) →
        ∀ (q₀ : P) (x₀ : V) (R r₁ r₂ : ℝ), 0 < r₂ → r₂ < r₁ → r₁ < R →
          let ec := originalComplementAdaptedChart G C.chart q₀;
          Metric.closedBall x₀ R ⊆ U → Metric.closedBall (0 : V) R ⊆ openBox →
          (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) →
          let outer := Metric.ball x₀ R;
          let inner := Metric.ball x₀ r₂;
          let outerFlat := vol.restrict outer;
          let innerFlat := vol.restrict inner;
          let Tensor := fun k => ASDAdjoint.CovariantTensor E k;
          let Sob := fun p k => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k;
          let Native := fun p k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
          let Jet := fun p k => ASDDomains.JetSpace μ p k;
          let Phys := fun (p k : ℕ) (a : Sob p k) (T : Tensor p) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight a T;
          let Core2 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
          ∀ (A1 : Submodule ℝ (Jet 1 S.order)), (A1 : Set (Jet 1 S.order)) = Native 1 S.order →
          ∀ (aH : Sob 1 S.order) (aRef : Tensor 1), Phys 1 S.order aH aRef →
            let Ac := ASDAdjoint.addToConnection E Aref aRef;
            ∀ (Aactual : ASDConfiguration.SmoothSU2Connection E), Aactual.val.val = Ac →
            ∀ (DA : ASDAdjoint.NativeAdjointConnection E J Ac) (_model : ASDAdjoint.ModelIdentification),
            let ΔA := scalarNativeDeltaCore E J g Ac DA;
            let Δref := scalarNativeDeltaCore E J g Aref Dref;
            ∀ (X : Submodule ℝ (Jet 0 2)) (Y : Submodule ℝ (Jet 0 0)),
              (X : Set (Jet 0 2)) = Native 0 2 → (Y : Set (Jet 0 0)) = Native 0 0 →
            ∀ (encX : X ≃ₜ Sob 0 2) (encY : Y ≃ₜ Sob 0 0)
              (L₀ Nref : X →L[ℝ] Y) (readX : X → Tensor 0) (readY : Y → Tensor 0),
              (∀ x, (encX x).val = x.val) → (∀ y, (encY y).val = y.val) →
              (∀ x, Phys 0 2 (encX x) (readX x)) →
              (∀ y, Phys 0 0 (encY y) (readY y)) →
              let coreIn := fun (a : Core2) => encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a);
              let physical := fun (a : Core2) (q : P) => S.weight q • a.val.val q;
              (∀ a : Core2, ∀ᵐ q ∂μ, readY (L₀ (coreIn a)) q 0 = ΔA (physical a) q 0) →
              (∀ a : Core2, ∀ᵐ q ∂μ, readY (Nref (coreIn a)) q 0 = Δref (physical a) q 0) →
              ∀ (gR gRef : ℝ →L[ℝ] Y)
                (Rfull : WithLp 2 (X × ℝ) ≃L[ℝ] Y),
                (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gR c) q 0 = ΔA (c • cR) q 0) →
                (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gRef c) q 0 = Δref (c • cR) q 0) →
                (∀ d : WithLp 2 (X × ℝ), Rfull d =
                  L₀ (WithLp.ofLp d).1 + gR (WithLp.ofLp d).2) →
                let h := S.order - 1;
                ∀ (Yh : Submodule ℝ (Jet 0 h)), (Yh : Set (Jet 0 h)) = Native 0 h →
                ∀ (toLow : Yh →L[ℝ] Y), (∀ y : Yh, (toLow y).val.ofLp 0 = y.val.ofLp 0) →
                ∀ W : Set V, IsOpen W → outer ⊆ W →
                  let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
                  let phys := (vol.restrict W).withDensity (fun z => ENNReal.ofReal (ρ z));
                  let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
                    (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' W);
                  ∀ m : ℕ, m + 1 ≤ S.order →
                    ∃ D > (0 : ℝ), ∀ y : Yh,
                      let low := toLow y;
                      let state := Rfull.symm low;
                      let x := (WithLp.ofLp state).1;
                      let c := (WithLp.ofLp state).2;
                      ∀ u f : Lp ad 2 phys,
                        (fun z : Off => u z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z
                          (((S.weight (pc z))⁻¹) • readX x (pc z) 0)) →
                        (fun z : Off => f z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z
                          (((S.weight (pc z))⁻¹) • readY (Nref x) (pc z) 0)) →
                        (∃ base : List (Fin 4) → Lp F 2 outerFlat,
                          Weak outer 2 base ∧
                          (fun z : V => base [] z) =ᵐ[outerFlat] (e ∘ (fun z => u z)) ∧
                          (∀ word, word.length ≤ 2 → ‖base word‖ ≤ D * ‖x‖)) ∧
                        ∀ current : List (Fin 4) → Lp F 2 outerFlat,
                          Weak outer (m+1) current →
                          (fun z : V => current [] z) =ᵐ[outerFlat] (e ∘ (fun z => u z)) →
                          ∃ src : List (Fin 4) → Lp F 2 innerFlat,
                            Weak inner m src ∧
                            (fun z : V => src [] z) =ᵐ[innerFlat] (e ∘ (fun z => f z)) ∧
                            ∀ word, word.length ≤ m →
                              ‖src word‖ ≤ D * (‖y‖ + |c| +
                                ∑ j : Fin (m+2), ∑ a : Fin j.val → Fin 4, ‖current (List.ofFn a)‖)
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref ad μ hν hGeom hOrder hWeight hWeightPos hEndWeight
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    cyl em off region readTime hOpen hDisj hRegion hTime ζ hζ hζPar χ cR
    s C V U Off pc d F e dir δ vol openBox Test Weak
    w hw hwPos hwRead q₀ x₀ R r₁ r₂ hr₂ hr₂₁ hr₁R ec hClosed hBox hChart
    outer inner outerFlat innerFlat Tensor Sob Native Jet Phys Core2
    A1 hA1 aH aRef hPhysA Ac Aactual hAactual DA model ΔA Δref
    X Y hX hY encX encY L₀ Nref readX readY hEncX hEncY hPhysX hPhysY coreIn physical hLCore hNCore
    gR gRef Rfull hgR hgRef hRfull h Yh hYh toLow hTrunc W _hW hOuterW ρ phys mZ
  have hClosedU : Metric.closedBall x₀ R ⊆ U := hClosed
  have hr₂R : r₂ < R := hr₂₁.trans hr₁R
  have hR : 0 < R := hr₂.trans hr₂R
  have hSmall : Metric.closedBall x₀ r₂ ⊆ Metric.closedBall x₀ R :=
    Metric.closedBall_subset_closedBall hr₂R.le
  have hSmallU : Metric.closedBall x₀ r₂ ⊆ U := hSmall.trans hClosedU
  have hInnerOuter : inner ⊆ outer := Metric.ball_subset_ball hr₂R.le
  have hInnerW : inner ⊆ W := hInnerOuter.trans hOuterW
  have hOuterU : outer ⊆ U := Metric.ball_subset_closedBall.trans hClosedU
  have hInnerU : inner ⊆ U := hInnerOuter.trans hOuterU
  let inc : Off → V := Subtype.val
  let outerOff := (vol.comap inc).restrict (inc ⁻¹' outer)
  let innerOff := (vol.comap inc).restrict (inc ⁻¹' inner)
  have hOff : IsOpen Off := C.offAxis_open
  have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff.measurableSet
  have hConull (B : Set V) (hB : MeasurableSet B) (hBU : B ⊆ U) :
      ∀ᵐ z ∂(vol.restrict B), z ∈ Off := by
    filter_upwards [ae_restrict_mem (μ := vol) hB,
      ae_restrict_of_ae original_normal_axis_ae_nonzero] with z hz hn
    change z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
    rw [original_off_axis_source_eq]
    exact ⟨hBU hz,hn⟩
  have hOuterOpen : IsOpen outer := Metric.isOpen_ball
  have hInnerOpen : IsOpen inner := Metric.isOpen_ball
  obtain ⟨hRho,hPos,_,_⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)
  have hACOuter : outerOff ≪ mZ :=
    (off_axis_read_measure hOff.measurableSet hOuterOpen.measurableSet
      (hConull outer hOuterOpen.measurableSet hOuterU) hOuterW ρ hRho.continuous hPos).2
  obtain ⟨hMPInner,hACInner⟩ := off_axis_read_measure hOff.measurableSet hInnerOpen.measurableSet
    (hConull inner hInnerOpen.measurableSet hInnerU) hInnerW ρ hRho.continuous hPos
  run_tac liftM (recordBoundary "SAME_ORIGINAL_OFF_AXIS_DENSITY_ON_BOTH_NESTED_BALLS")

  obtain ⟨RX,RY,hRXWeak,hRXCore,hRY,hFamily⟩ :=
    PhysicalReferenceForcing.the_same_reference_right_hand_side_uses_the_original_cartan_and_closed_perturbation_jets
      S hν hGeom hOrder hWeight hWeightPos hEndWeight hFrames region readTime hOpen hDisj hRegion hTime ζ hζ hζPar
      s w hw hwPos hwRead q₀ x₀ R r₁ r₂ hr₂ hr₂₁ hr₁R hClosed hBox hChart A1 hA1 aH aRef hPhysA Aactual hAactual DA model
      X Y hX hY encX encY L₀ Nref readY hEncX hEncY hPhysY hLCore hNCore gR gRef Rfull hgR hgRef hRfull
  obtain ⟨_,hBase⟩ :=
    OriginalASDClosedLowSolutionReadMatchesItsSamePhysicalCoverValue.the_same_native_two_order_solution_has_its_actual_normalized_zero_slot_on_every_ball
      S hν hGeom hWeightPos s w hwRead q₀ x₀ R hR hClosedU hChart X hX encX readX hEncX hPhysX (RX [])
      (fun a θ hθ hRead => hRXCore a θ hθ hRead [] (by simp))
  obtain ⟨Dtarget,hDtarget,high,hHighWeak,hHighZero,hHighBound,_⟩ :=
    OriginalASDHigherScalarTargetReadsTheSameLowForcingValue.the_same_high_scalar_target_has_its_original_cover_jets_and_the_low_zero_slot
      S hν hGeom hWeightPos s w hw hwPos hwRead q₀ x₀ r₂ hr₂ hSmallU
      (fun z hz => hChart z (hSmall hz)) h Y Yh hY hYh toLow hTrunc encY readY hEncY hPhysY RY hRY
  obtain ⟨Kbase,hKbase,hBaseBound⟩ := finite_word_norm_bound 2 RX
  run_tac liftM (recordBoundary "SAME_RX_RY_HIGH_TARGET_AND_ACTUAL_LOW_SOLUTION_ZERO")

  intro m hm
  have hmHigh : m ≤ h := by
    change m ≤ S.order - 1
    omega
  obtain ⟨Dcart,Dpert,cartRef,cartDiff,hDcart,hDpert,_,_,_,_,hCartBound,hStep⟩ := hFamily m hm
  obtain ⟨Kref,hKref,hRefBound⟩ := finite_word_norm_bound m cartRef
  let massA : ℝ := ‖aH.val‖ + ‖aH.val‖^2
  have hMassA : 0 ≤ massA := add_nonneg (norm_nonneg _) (sq_nonneg _)
  let Kcart := Kref + Dcart * massA
  let Kpert := Dpert * massA
  have hKcart : 0 ≤ Kcart := add_nonneg hKref.le (mul_nonneg hDcart.le hMassA)
  have hKpert : 0 ≤ Kpert := mul_nonneg hDpert.le hMassA
  let D := Kbase + Dtarget + Kcart + Kpert
  have hD : 0 < D := by dsimp only [D]; linarith
  have hBaseD : Kbase ≤ D := by dsimp only [D]; linarith
  have hTargetD : Dtarget ≤ D := by dsimp only [D]; linarith
  have hCartD : Kcart ≤ D := by dsimp only [D]; linarith
  have hPertD : Kpert ≤ D := by dsimp only [D]; linarith
  refine ⟨D,hD,?_⟩
  intro y low state x c u f hu hf
  have huPhys : (fun z : Off => u z.val) =ᵐ[mZ]
      fun z => (w z.val)⁻¹ • C.fiberIsometry z (readX x (pc z) 0) := by
    filter_upwards [hu] with z hz
    rw [hz,hwRead z,map_smul]
  have hBaseZero : (fun z : V => RX [] x z) =ᵐ[outerFlat] e ∘ (fun z => u z) :=
    (hBase x).2 mZ (fun z => u z) hACOuter huPhys
  refine ⟨⟨fun word => RX word x,hRXWeak x,hBaseZero,?_⟩,?_⟩
  · intro word hw
    exact ((RX word).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((hBaseBound word hw).trans hBaseD) (norm_nonneg x))
  intro current hCurrent hCurrentRead
  have hCurrentZero : current [] = RX [] x := Lp.ext (hCurrentRead.trans hBaseZero.symm)
  let target := fun word => high word y
  have hTargetWeak : Weak inner m target := by
    intro word i hword v hv
    exact hHighWeak y word i (hword.trans_le hmHigh) v hv
  obtain ⟨pert,src,_,_,hPertBound,hSrcWeak,hSrcExpr,_,hSrcZero⟩ :=
    hStep low target hTargetWeak (hHighZero y) current hCurrent hCurrentZero
  have hSrcRead : (fun z : V => src [] z) =ᵐ[innerFlat] e ∘ (fun z => f z) := by
    apply ae_of_conull_inclusion hInc hMPInner
    filter_upwards [hRY (Nref x),hACInner.ae_eq hf] with z hz hF
    change src [] z.val = e (f z.val)
    rw [hSrcZero]
    refine hz.trans (congrArg e ?_)
    calc
      (w z.val)⁻¹ • C.fiberIsometry z (readY (Nref x) (pc z) 0) =
        (S.weight (pc z))⁻¹ • C.fiberIsometry z (readY (Nref x) (pc z) 0) := by rw [hwRead z]
      _ = _ := ((C.fiberIsometry z).map_smul _ _).symm.trans hF.symm
  run_tac liftM (recordBoundary "SAME_AGY57_PHYSICAL_SOLUTION_AND_CORRECTED_FORCING_ZERO_SLOTS")
  refine ⟨src,hSrcWeak,hSrcRead,?_⟩
  intro word hw
  let budget : ℝ := ∑ j : Fin (m+2), ∑ a : Fin j.val → Fin 4, ‖current (List.ofFn a)‖
  have hBudget : 0 ≤ budget := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hDiffNorm : ‖cartDiff word‖ ≤ Dcart * massA := by
    have hh := hCartBound word.length word.get hw
    rw [List.ofFn_get] at hh
    exact hh
  have hPertNorm : ‖pert word‖ ≤ Kpert * budget := by
    have hh := hPertBound word.length word.get hw
    rw [List.ofFn_get] at hh
    exact hh
  change ‖src word‖ ≤ D * (‖y‖ + |c| + budget)
  calc
    ‖src word‖ ≤ ‖target word‖ + |c| * (‖cartRef word‖ + ‖cartDiff word‖) + ‖pert word‖ := by
      rw [hSrcExpr word]
      exact norm_of_same_rhs c (target word) (cartRef word) (cartDiff word) (pert word)
    _ ≤ Dtarget * ‖y‖ + |c| * Kcart + Kpert * budget :=
      add_le_add (add_le_add (hHighBound word (hw.trans hmHigh) y)
        (mul_le_mul_of_nonneg_left (add_le_add (hRefBound word hw) hDiffNorm) (abs_nonneg c))) hPertNorm
    _ ≤ D * ‖y‖ + D * |c| + D * budget :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hTargetD (norm_nonneg y))
        ((mul_comm (|c|) Kcart).le.trans (mul_le_mul_of_nonneg_right hCartD (abs_nonneg c))))
        (mul_le_mul_of_nonneg_right hPertD hBudget)
    _ = D * (‖y‖ + |c| + budget) := by simp only [mul_add]

run_cmd recordBoundary "SAME_FULL_AXIS_INVERSE_HAS_ITS_ORDER_TWO_BASE_AND_UNIFORM_FORCING_STEP"

run_cmd recordBoundary "SOURCE_EOF"

end PhysicalForcingStep

namespace PhysicalBootstrap

open _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1530_PhysicalBootstrap:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8b15707e3050_B1466_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem finite_level_bounds (P : ℕ → ℝ → Prop) (h : ℕ)
    (base : ∃ D > (0 : ℝ), P 0 D)
    (step : ∀ n < h, ∀ D > (0 : ℝ), P n D → ∃ D' > (0 : ℝ), P (n+1) D') :
    ∃ D > (0 : ℝ), P h D := by
  have each (n : ℕ) : n ≤ h → ∃ D > (0 : ℝ), P n D := by
    induction n with
    | zero => exact fun _ => base
    | succ n ih =>
      intro hn
      have hlt : n < h := Nat.lt_of_succ_le hn
      obtain ⟨D,hD,hLevel⟩ := ih hlt.le
      exact step n hlt D hD hLevel
  exact each h le_rfl

private def orderedCount (k : ℕ) : ℝ :=
  ∑ j : Fin (k+1), ∑ _ : Fin j.val → Fin 4, (1 : ℝ)

private theorem orderedCount_nonneg (k : ℕ) : 0 ≤ orderedCount k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one

private theorem ordered_sum_bound {A : Type*} [Norm A]
    (a : List (Fin 4) → A) (k : ℕ) (M : ℝ)
    (h : ∀ word, word.length ≤ k → ‖a word‖ ≤ M) :
    (∑ j : Fin (k+1), ∑ b : Fin j.val → Fin 4, ‖a (List.ofFn b)‖) ≤ orderedCount k * M := by
  calc
    _ ≤ ∑ j : Fin (k+1), ∑ _ : Fin j.val → Fin 4, M :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ =>
        h (List.ofFn b) (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ j.isLt)
    _ = orderedCount k * M := by simp only [orderedCount, Finset.sum_mul, one_mul]

run_cmd recordBoundary "FINITE_LEVEL_AND_ORDERED_WORD_ESTIMATES_READY"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency false in
private theorem the_same_original_weighted_inverse_gains_every_required_order_on_one_smaller_full_axis_ball :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  0 < ν → S.GeometryConditions → 4 ≤ S.order →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  S.EndWeightConditions (fun e : Bool => e = false) →
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ region false then Real.smoothTransition (readTime false q-2) else 0;
      let cR : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • ζ q;
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let V := Model 4;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
        let d := Module.finrank ℝ ad;
        let F := EuclideanSpace ℝ (Fin d);
        let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
        let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
        let δ := fun (i : Fin 4) (v : V → F) (x : V) => fderiv ℝ v x (dir i);
        let vol := (volume : Measure V);
        let openBox : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
        let Test := fun (B : Set V) (v : V → F) =>
          ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B;
        let Weak := fun (B : Set V) (k : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict B)) =>
          ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
          ∀ v, Test B v →
            (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict B)) =
              -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂(vol.restrict B));
        ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
          (∀ z : Off, w z.val = S.weight (pc z)) →
        ∀ (q₀ : P) (x₀ : V) (Rmax : ℝ), 0 < Rmax →
          let ec := originalComplementAdaptedChart G C.chart q₀;
          Metric.closedBall x₀ Rmax ⊆ U → Metric.closedBall (0 : V) Rmax ⊆ openBox →
          (∀ z : Off, z.val ∈ Metric.closedBall x₀ Rmax → pc z ∈ ec.target) →
          let Tensor := fun k => ASDAdjoint.CovariantTensor E k;
          let Sob := fun p k => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k;
          let Native := fun p k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
          let Jet := fun p k => ASDDomains.JetSpace μ p k;
          let Phys := fun (p k : ℕ) (a : Sob p k) (T : Tensor p) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight a T;
          let Core2 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
          ∀ (A1 : Submodule ℝ (Jet 1 S.order)), (A1 : Set (Jet 1 S.order)) = Native 1 S.order →
          ∀ (aH : Sob 1 S.order) (aRef : Tensor 1), Phys 1 S.order aH aRef →
            let Ac := ASDAdjoint.addToConnection E Aref aRef;
            ∀ (Aactual : ASDConfiguration.SmoothSU2Connection E), Aactual.val.val = Ac →
            ∀ (DA : ASDAdjoint.NativeAdjointConnection E J Ac) (_model : ASDAdjoint.ModelIdentification),
            let ΔA := scalarNativeDeltaCore E J g Ac DA;
            let Δref := scalarNativeDeltaCore E J g Aref Dref;
            ∀ (X : Submodule ℝ (Jet 0 2)) (Y : Submodule ℝ (Jet 0 0)),
              (X : Set (Jet 0 2)) = Native 0 2 → (Y : Set (Jet 0 0)) = Native 0 0 →
            ∀ (encX : X ≃ₜ Sob 0 2) (encY : Y ≃ₜ Sob 0 0)
              (L₀ Nref : X →L[ℝ] Y) (readX : X → Tensor 0) (readY : Y → Tensor 0),
              (∀ x, (encX x).val = x.val) → (∀ y, (encY y).val = y.val) →
              (∀ x, Phys 0 2 (encX x) (readX x)) →
              (∀ y, Phys 0 0 (encY y) (readY y)) →
              let coreIn := fun (a : Core2) => encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a);
              let physical := fun (a : Core2) (q : P) => S.weight q • a.val.val q;
              (∀ a : Core2, ∀ᵐ q ∂μ, readY (L₀ (coreIn a)) q 0 = ΔA (physical a) q 0) →
              (∀ a : Core2, ∀ᵐ q ∂μ, readY (Nref (coreIn a)) q 0 = Δref (physical a) q 0) →
              ∀ (gR gRef : ℝ →L[ℝ] Y)
                (Rfull : WithLp 2 (X × ℝ) ≃L[ℝ] Y),
                (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gR c) q 0 = ΔA (c • cR) q 0) →
                (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gRef c) q 0 = Δref (c • cR) q 0) →
                (∀ d : WithLp 2 (X × ℝ), Rfull d =
                  L₀ (WithLp.ofLp d).1 + gR (WithLp.ofLp d).2) →
                let h := S.order - 1;
                ∀ (Yh : Submodule ℝ (Jet 0 h)), (Yh : Set (Jet 0 h)) = Native 0 h →
                ∀ (toLow : Yh →L[ℝ] Y), (∀ y : Yh, (toLow y).val.ofLp 0 = y.val.ofLp 0) →
                ∀ W : Set V, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
                  Metric.closedBall x₀ Rmax ⊆ W →
                  let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
                  let phys := (vol.restrict W).withDensity (fun z => ENNReal.ofReal (ρ z));
                  let ρShift := fun z => ρ z * (w z)^2;
                  let physShift := (vol.restrict W).withDensity (fun z => ENNReal.ofReal (ρShift z));
                  let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
                    (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' W);
                  let Mat := Matrix (Fin 4) (Fin 4) ℝ;
                  ∀ (gram : V → Mat) (lower : Fin 4 → V → ad →L[ℝ] ad)
                    (zero : V → ad →L[ℝ] ad),
                    ContDiffOn ℝ ∞ gram W → (∀ z ∈ W, (gram z).PosDef) →
                    (∀ i, ContDiffOn ℝ ∞ (lower i) W) → ContDiffOn ℝ ∞ zero W →
                    let Pcover := fun (v : V → ad) (z : V) =>
                      -(∑ i : Fin 4, ∑ j : Fin 4,
                        ((@Inv.inv Mat Matrix.inv (gram z)) i j) •
                          fderiv ℝ (fun y => fderiv ℝ v y (dir j)) z (dir i)) +
                      (∑ i : Fin 4, lower i z (fderiv ℝ v z (dir i))) + zero z (v z);
                    let Qstar := fun (v : V → ad) z => (w z)^2 •
                      Pcover (fun q => ((w q)⁻¹)^2 • v q) z;
                    let TestAd := fun v : V → ad =>
                      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W;
                    ∃ (R₀ η : ℝ), 0 < R₀ ∧ R₀ ≤ Rmax ∧ 0 < η ∧ η < 1 ∧
                      let Rfinal := R₀ * (η / 2)^h;
                      let Bfinal := Metric.ball x₀ Rfinal;
                      let flatFinal := vol.restrict Bfinal;
                      0 < Rfinal ∧ Rfinal ≤ R₀ ∧
                      ∃ D > (0 : ℝ), ∀ y : Yh,
                        let low := toLow y;
                        let x := (WithLp.ofLp (Rfull.symm low)).1;
                        ∀ u f : Lp ad 2 phys,
                          (fun z : Off => u z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z
                            (((S.weight (pc z))⁻¹) • readX x (pc z) 0)) →
                          (fun z : Off => f z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z
                            (((S.weight (pc z))⁻¹) • readY (Nref x) (pc z) 0)) →
                          (∀ v : V → ad, TestAd v →
                            Integrable (fun z : V => inner ℝ (u z) (Qstar v z)) phys ∧
                            Integrable (fun z : V => inner ℝ (f z) (v z)) phys ∧
                            (∫ z : V, inner ℝ (u z) (Qstar v z) ∂phys) =
                              ∫ z : V, inner ℝ (f z) (v z) ∂phys) →
                          ∃ jets : List (Fin 4) → Lp F 2 flatFinal,
                            Weak Bfinal (S.order+1) jets ∧
                            (fun z : V => jets [] z) =ᵐ[flatFinal] (e ∘ (fun z => u z)) ∧
                            ∀ word, word.length ≤ S.order+1 →
                              ‖jets word‖ ≤ D * (‖y‖ + ‖u‖ + ‖f‖)
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref ad μ hν hGeom hOrder hWeight hWeightPos hEndWeight
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    cyl em off region readTime hOpen hDisj hRegion hTime ζ hζ hζPar χ cR
    s C V U Off pc d F e dir δ vol openBox Test Weak
    w hw hwPos hwRead q₀ x₀ Rmax hRmax ec hClosed hBox hChart
    Tensor Sob Native Jet Phys Core2 A1 hA1 aH aRef hPhysA
    Ac Aactual hAactual DA model ΔA Δref X Y hX hY encX encY L₀ Nref readX readY
    hEncX hEncY hPhysX hPhysY coreIn physical hLCore hNCore
    gR gRef Rfull hgR hgRef hRfull h Yh hYh toLow hTrunc
    W hW hCompact hClosureW hBallW ρ phys ρShift physShift mZ
    Mat gram lower zero hg hgpos hl hz Pcover Qstar TestAd
  have hWU : W ⊆ U := subset_closure.trans hClosureW
  have hx₀ : x₀ ∈ W := hBallW (Metric.mem_closedBall_self hRmax.le)
  obtain ⟨hShiftSmooth,hShiftPos,_,_,_,_,_,Dshift,hDshift,shiftPair⟩ :=
    OriginalASDExistingFullAxisPairHasItsSameShiftedPrimalEquation.the_same_actual_full_axis_pair_changes_to_the_weight_squared_density
      S s hν W hW hCompact hClosureW w hw hwPos hwRead gram lower zero
  obtain ⟨Rgain,η,hRgain,hη,hηlt,_,gain⟩ :=
    OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls.the_same_original_reference_pair_has_two_more_jet_orders_on_each_shrunken_physical_ball
      W x₀ hW hx₀ gram lower zero ρShift hg hgpos hl hz
      (hShiftSmooth.mono hWU) (fun x hx => hShiftPos x (hWU hx))
  let R₀ := min Rgain Rmax
  have hR₀ : 0 < R₀ := lt_min hRgain hRmax
  have hR₀Max : R₀ ≤ Rmax := min_le_right _ _
  have hR₀Gain : R₀ ≤ Rgain := min_le_left _ _
  let r (n : ℕ) : ℝ := R₀ * (η / 2)^n
  let B (n : ℕ) : Set V := Metric.ball x₀ (r n)
  let mid (n : ℕ) := (r n + r n / 2) / 2
  have hHalfEta : 0 < η / 2 := half_pos hη
  have hHalfEtaLe : η / 2 ≤ 1 := by linarith
  have hrPos (n : ℕ) : 0 < r n := mul_pos hR₀ (pow_pos hHalfEta _)
  have hrLe (n : ℕ) : r n ≤ R₀ :=
    mul_le_of_le_one_right hR₀.le (pow_le_one₀ hHalfEta.le hHalfEtaLe)
  have hHalfPos (n : ℕ) : 0 < r n / 2 := half_pos (hrPos n)
  have hHalfMid (n : ℕ) : r n / 2 < mid n := by dsimp only [mid]; linarith [hrPos n]
  have hMidR (n : ℕ) : mid n < r n := by dsimp only [mid]; linarith [hrPos n]
  have hNext (n : ℕ) : η * (r n / 2) = r (n+1) := by simp only [r, pow_succ]; ring
  have hClosedR (n : ℕ) : Metric.closedBall x₀ (r n) ⊆ Metric.closedBall x₀ Rmax :=
    Metric.closedBall_subset_closedBall ((hrLe n).trans hR₀Max)
  have hB (n : ℕ) : B n ⊆ W := (Metric.ball_subset_closedBall.trans (hClosedR n)).trans hBallW
  have hHalfW (n : ℕ) : Metric.ball x₀ (r n / 2) ⊆ W :=
    (Metric.ball_subset_ball (half_le_self (hrPos n).le)).trans (hB n)
  run_tac liftM (recordBoundary "SAME_SHIFTED_MEASURE_AND_ACTUAL_AGY60_RADII")

  let forcing := fun (n m : ℕ) (hm : m+1 ≤ S.order) =>
    PhysicalForcingStep.the_same_original_full_axis_inverse_has_the_actual_base_and_one_higher_forcing_order
      S hν hGeom hOrder hWeight hWeightPos hEndWeight hFrames region readTime hOpen hDisj hRegion hTime ζ hζ hζPar
      s w hw hwPos hwRead q₀ x₀ (r n) (mid n) (r n / 2) (hHalfPos n) (hHalfMid n) (hMidR n)
      ((hClosedR n).trans hClosed)
      ((Metric.closedBall_subset_closedBall ((hrLe n).trans hR₀Max)).trans hBox)
      (fun z hz => hChart z (hClosedR n hz))
      A1 hA1 aH aRef hPhysA Aactual hAactual DA model X Y hX hY encX encY L₀ Nref readX readY
      hEncX hEncY hPhysX hPhysY hLCore hNCore gR gRef Rfull hgR hgRef hRfull
      Yh hYh toLow hTrunc W hW (hB n) m hm

  let State : Yh →L[ℝ] WithLp 2 (X × ℝ) := Rfull.symm.toContinuousLinearMap.comp toLow
  let xOf (y : Yh) := (WithLp.ofLp (State y)).1
  let cOf (y : Yh) := (WithLp.ofLp (State y)).2
  have hXNorm (y : Yh) : ‖xOf y‖ ≤ ‖State‖ * ‖y‖ :=
    (WithLp.norm_fst_le (α := ↥X) (State y)).trans (State.le_opNorm y)
  have hCNorm (y : Yh) : |cOf y| ≤ ‖State‖ * ‖y‖ := by
    change |(WithLp.ofLp (State y)).2| ≤ ‖State‖ * ‖y‖
    rw [WithLp.ofLp_snd, ← Real.norm_eq_abs]
    exact (WithLp.norm_snd_le (α := ↥X) (State y)).trans (State.le_opNorm y)
  let Data (y : Yh) (u f : Lp ad 2 phys) : Prop :=
    ((fun z : Off => u z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z
      (((S.weight (pc z))⁻¹) • readX (xOf y) (pc z) 0))) ∧
    ((fun z : Off => f z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z
      (((S.weight (pc z))⁻¹) • readY (Nref (xOf y)) (pc z) 0)))
  let Shift (u f : Lp ad 2 phys) (uShift fShift : Lp ad 2 physShift) : Prop :=
    (fun z : V => uShift z) =ᵐ[vol.restrict W] (fun z => u z) ∧
    (fun z : V => fShift z) =ᵐ[vol.restrict W] (fun z => f z) ∧
    ‖uShift‖ ≤ Dshift * ‖u‖ ∧ ‖fShift‖ ≤ Dshift * ‖f‖ ∧
    ∀ v : V → ad, TestAd v →
      (∫ z : V, inner ℝ (uShift z) (Pcover v z) ∂physShift) =
        ∫ z : V, inner ℝ (fShift z) (v z) ∂physShift
  let mass (y : Yh) (u f : Lp ad 2 phys) : ℝ := ‖y‖ + ‖u‖ + ‖f‖
  have hYMass (y : Yh) (u f : Lp ad 2 phys) : ‖y‖ ≤ mass y u f := by
    dsimp only [mass]
    linarith [norm_nonneg u,norm_nonneg f]
  have hUFM (y : Yh) (u f : Lp ad 2 phys) : ‖u‖ + ‖f‖ ≤ mass y u f := by
    dsimp only [mass]
    linarith [norm_nonneg y]
  let Level (n : ℕ) (D : ℝ) : Prop :=
    ∀ (y : Yh) (u f : Lp ad 2 phys), Data y u f →
      ∀ uShift fShift : Lp ad 2 physShift, Shift u f uShift fShift →
      ∃ jets : List (Fin 4) → Lp F 2 (vol.restrict (B n)),
        Weak (B n) (n+2) jets ∧
        (fun z : V => jets [] z) =ᵐ[vol.restrict (B n)] (e ∘ (fun z => u z)) ∧
        ∀ word, word.length ≤ n+2 → ‖jets word‖ ≤ D * mass y u f
  run_tac liftM (recordBoundary "EXACT_ACTUAL_FORCING_SUPPLIER_AND_LEVEL_PROPOSITION")

  have base : ∃ D > (0 : ℝ), Level 0 D := by
    obtain ⟨D,hD,solve⟩ := forcing 0 0 (by omega)
    let D₀ := D * (‖State‖ + 1)
    have hD₀ : 0 < D₀ := mul_pos hD (add_pos_of_nonneg_of_pos (norm_nonneg State) zero_lt_one)
    refine ⟨D₀,hD₀,?_⟩
    intro y u f huv _uShift _fShift _hShift
    obtain ⟨⟨jets,hWeak,hZero,hBound⟩,_⟩ := solve y u f huv.1 huv.2
    refine ⟨jets,hWeak,hZero,?_⟩
    intro word hw
    calc
      ‖jets word‖ ≤ D * ‖xOf y‖ := hBound word hw
      _ ≤ D * (‖State‖ * ‖y‖) := mul_le_mul_of_nonneg_left (hXNorm y) hD.le
      _ ≤ D * ((‖State‖ + 1) * mass y u f) := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg y)).trans
          (mul_le_mul_of_nonneg_left (hYMass y u f) (add_nonneg (norm_nonneg State) zero_le_one))
      _ = D₀ * mass y u f := by simp only [D₀, mul_assoc]
  run_tac liftM (recordBoundary "ACTUAL_ORDER_TWO_BASE_HAS_THE_SAME_PHYSICAL_U")

  have step : ∀ n < h, ∀ D > (0 : ℝ), Level n D → ∃ D' > (0 : ℝ), Level (n+1) D' := by
    intro n hnh D hD prev
    have hmBound : (n+1)+1 ≤ S.order := by
      change n < S.order - 1 at hnh
      omega
    obtain ⟨Dsrc,hDsrc,solve⟩ := forcing n (n+1) hmBound
    have hHalfLe : r n / 2 ≤ Rgain :=
      (half_le_self (hrPos n).le).trans ((hrLe n).trans hR₀Gain)
    obtain ⟨Dgain,hDgain,solveGain⟩ := gain (r n / 2) (hHalfPos n) hHalfLe (n+1)
    let Msrc := Dsrc * (1 + ‖State‖ + orderedCount (n+2) * D)
    have hMsrc : 0 ≤ Msrc := mul_nonneg hDsrc.le (add_nonneg
      (add_nonneg zero_le_one (norm_nonneg State)) (mul_nonneg (orderedCount_nonneg _) hD.le))
    let D' := Dgain * (Dshift + orderedCount (n+1) * Msrc)
    have hD' : 0 < D' :=
      mul_pos hDgain (add_pos_of_pos_of_nonneg hDshift (mul_nonneg (orderedCount_nonneg _) hMsrc))
    refine ⟨D',hD',?_⟩
    intro y u f huv uShift fShift hShift
    obtain ⟨current,hCurrent,hCurrentRead,hCurrentBound⟩ := prev y u f huv uShift fShift hShift
    obtain ⟨huFlat,hfFlat,huBound,hfBound,hPrimal⟩ := hShift
    obtain ⟨_,solveSource⟩ := solve y u f huv.1 huv.2
    obtain ⟨src,hSrcWeak,hSrcRead,hSrcBound⟩ := solveSource current hCurrent hCurrentRead
    have hSourceZero : (fun z : V => src [] z) =ᵐ[vol.restrict (Metric.ball x₀ (r n / 2))]
        fun z => e (fShift z) := by
      filter_upwards [hSrcRead,ae_mono (Measure.restrict_mono (hHalfW n) le_rfl) hfFlat] with z hz hz'
      exact hz.trans (congrArg e hz'.symm)
    have hReturn := solveGain uShift fShift
      (fun v hvs hvc hvW => hPrimal v ⟨hvs,hvc,hvW⟩) src hSourceZero hSrcWeak
    rw [hNext n] at hReturn
    obtain ⟨jets,hJetsRead,hJets,hJetsBound⟩ := hReturn
    have hJetsZero : (fun z : V => jets [] z) =ᵐ[vol.restrict (B (n+1))]
        (e ∘ (fun z => u z)) := by
      filter_upwards [hJetsRead,ae_mono (Measure.restrict_mono (hB (n+1)) le_rfl) huFlat] with z hz hz'
      exact hz.trans (congrArg e hz')
    refine ⟨jets,hJets,hJetsZero,?_⟩
    have hEachSrc (word : List (Fin 4)) (hw : word.length ≤ n+1) : ‖src word‖ ≤ Msrc * mass y u f := by
      have hC : |cOf y| ≤ ‖State‖ * mass y u f :=
        (hCNorm y).trans (mul_le_mul_of_nonneg_left (hYMass y u f) (norm_nonneg State))
      calc
        _ ≤ Dsrc * (‖y‖ + |cOf y| +
            ∑ j : Fin (n+2+1), ∑ a : Fin j.val → Fin 4, ‖current (List.ofFn a)‖) :=
          hSrcBound word hw
        _ ≤ Dsrc * (mass y u f + ‖State‖ * mass y u f + orderedCount (n+2) * (D * mass y u f)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hYMass y u f) hC)
            (ordered_sum_bound current (n+2) (D * mass y u f) hCurrentBound)) hDsrc.le
        _ = Msrc * mass y u f := by dsimp only [Msrc]; ring
    have hShiftBound : ‖uShift‖ + ‖fShift‖ ≤ Dshift * mass y u f := calc
      _ ≤ Dshift * ‖u‖ + Dshift * ‖f‖ := add_le_add huBound hfBound
      _ = Dshift * (‖u‖ + ‖f‖) := (mul_add ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hUFM y u f) hDshift.le
    intro word hw
    have hh := hJetsBound word.length word.get hw
    rw [List.ofFn_get] at hh
    calc
      _ ≤ Dgain * (‖uShift‖ + ‖fShift‖ +
          ∑ j : Fin (n+1+1), ∑ a : Fin j.val → Fin 4, ‖src (List.ofFn a)‖) := hh
      _ ≤ Dgain * (Dshift * mass y u f + orderedCount (n+1) * (Msrc * mass y u f)) :=
        mul_le_mul_of_nonneg_left (add_le_add hShiftBound
          (ordered_sum_bound src (n+1) (Msrc * mass y u f) hEachSrc)) hDgain.le
      _ = D' * mass y u f := by dsimp only [D']; ring
  run_tac liftM (recordBoundary "EACH_ACTUAL_AGY60_RETURN_PRESERVES_U_AND_HAS_A_UNIFORM_NORM")

  obtain ⟨D,hD,final⟩ := finite_level_bounds Level h base step
  refine ⟨R₀,η,hR₀,hR₀Max,hη,hηlt,?_⟩
  intro Rfinal Bfinal flatFinal
  refine ⟨hrPos h,hrLe h,D,hD,?_⟩
  intro y low x u f hu hf heq
  have hFinalOrder : h+2 = S.order+1 := by
    change S.order - 1 + 2 = S.order+1
    omega
  obtain ⟨uShift,fShift,_,_,huFlat,hfFlat,huBound,hfBound,hPrimal⟩ := shiftPair u f heq
  have hShift : Shift u f uShift fShift :=
    ⟨huFlat,hfFlat,huBound,hfBound,fun v hv => (hPrimal v hv).2.2⟩
  simpa only [hFinalOrder] using final y u f ⟨hu,hf⟩ uShift fShift hShift

run_cmd recordBoundary "SAME_PHYSICAL_SOLUTION_HAS_ALL_REQUIRED_ORDERS_ON_THE_LITERAL_FINAL_BALL"

run_cmd recordBoundary "SOURCE_EOF"

end PhysicalBootstrap

private theorem continuous_operator_eq_on_core
    {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y] [T2Space Y]
    {Core : Type*} (core : Core → A)
    (hDense : DenseRange core) {F G : A → Y}
    (hF : Continuous F) (hG : Continuous G)
    (hCore : ∀ a, F (core a) = G (core a)) : F = G := by
  funext x
  have hsubset : closure (range core) ⊆ {x | F x = G x} :=
    closure_minimal (fun _ ⟨a, ha⟩ => ha ▸ hCore a) (isClosed_eq hF hG)
  exact hsubset (hDense x)

private theorem literal_extended_low_operator_eq
    {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F F' : X →L[ℝ] Y) (g g' : ℝ →L[ℝ] Y)
    (R R' : WithLp 2 (X × ℝ) ≃L[ℝ] Y)
    (hF : F = F') (hg : g = g')
    (hR : ∀ d, R d = F (WithLp.ofLp d).1 + g (WithLp.ofLp d).2)
    (hR' : ∀ d, R' d = F' (WithLp.ofLp d).1 + g' (WithLp.ofLp d).2) :
    R = R' := by
  ext d
  rw [hR, hR', hF, hg]

private theorem cover_lp_norm_le
    {Z V P F H : Type*} [MeasurableSpace Z] [MeasurableSpace V] [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedAddCommGroup H]
    {m mFull : Measure Z} {ν : Measure V} {μLoc μ : Measure P}
    (inc : Z → V) (pc : Z → P)
    (hi : MeasurePreserving inc m ν) (hp : MeasurePreserving pc mFull μLoc)
    (hm : m ≤ mFull) (hμ : μLoc ≤ μ) (u : Lp F 2 ν) (v : Lp H 2 μ)
    (h : ∀ᵐ z ∂m, ‖u (inc z)‖ = ‖v (pc z)‖) : ‖u‖ ≤ ‖v‖ := by
  have hu : AEStronglyMeasurable (fun x : V => ‖u x‖) ν := (Lp.aestronglyMeasurable u).norm
  have hv : AEStronglyMeasurable (fun p : P => ‖v p‖) μ := (Lp.aestronglyMeasurable v).norm
  have hNorm :
      eLpNorm (fun x : V => ‖u x‖) 2 ν ≤ eLpNorm (fun p : P => ‖v p‖) 2 μ := calc
    _ = eLpNorm (fun z : Z => ‖u (inc z)‖) 2 m :=
      (eLpNorm_comp_measurePreserving hu hi).symm
    _ = eLpNorm (fun z : Z => ‖v (pc z)‖) 2 m := eLpNorm_congr_ae h
    _ ≤ eLpNorm (fun z : Z => ‖v (pc z)‖) 2 mFull := eLpNorm_mono_measure _ hm
    _ = eLpNorm (fun p : P => ‖v p‖) 2 μLoc :=
      eLpNorm_comp_measurePreserving (hv.mono_measure hμ) hp
    _ ≤ _ := eLpNorm_mono_measure _ hμ
  rw [eLpNorm_norm _ (Lp.aestronglyMeasurable u), eLpNorm_norm _ (Lp.aestronglyMeasurable v)] at hNorm
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) hNorm

@[instance_reducible] private def liftedScalarInner (X : Type)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    InnerProductSpace ℝ (ULift.{u} X) where
  toNormedSpace := ULift.normedSpace
  inner x y := inner ℝ x.down y.down
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℝ) x.down
  conj_inner_symm x y := inner_conj_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y c := inner_smul_left x.down y.down c

private theorem arbitrary_center_ball_has_centered_box
    (W : Set Coord) (x₀ : Coord) (hW : IsOpen W) (hx : x₀ ∈ W) :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall x₀ R ⊆ W ∧ Metric.closedBall (0 : Coord) R ⊆ Box := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hx)
  let R := min (r / 2) (Real.pi / 2)
  have hR : 0 < R := lt_min (half_pos hr) (half_pos Real.pi_pos)
  refine ⟨R, hR, (Metric.closedBall_subset_ball ((min_le_left ..).trans_lt (half_lt_self hr))).trans hball, ?_⟩
  intro z hz i
  have hNorm : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hi : |z.ofLp i| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le z i
  exact abs_lt.mp ((hi.trans hNorm).trans_lt ((min_le_right ..).trans_lt (half_lt_self Real.pi_pos)))

theorem the_original_low_inverse_has_its_same_higher_native_windows_at_every_physical_axis_center :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions → S.BoundaryIsFlat → 4 ≤ S.order →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let P := ASDGeometry.Complement S.completion;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  let W := fun (degree k : ℕ) => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k;
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor S.bundle k;
  let Phys := fun (k j : ℕ) (φ : P → ℝ) (x : W k j) (c : Tensor k) =>
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint k j φ x c;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e (z : cyl) => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    (∀ e, Measurable (r e)) →
    ∀ (A : S.Solution) (aRef : Tensor 1) (aH : W 1 S.order),
      Phys 1 (S.order-1) (fun _ => 1) A.val aRef →
      Phys 1 S.order S.weight aH aRef →
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let Ac := ASDAdjoint.addToConnection S.bundle Aref aRef;
    ∀ (Aactual : ASDConfiguration.SmoothSU2Connection S.bundle), Aactual.val.val = Ac →
    ∀ (DA : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint Ac) (model : ASDAdjoint.ModelIdentification),
    let Jet0 := ASDDomains.JetSpace S.measure 0 0;
    let Native0 := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      g S.measure Aref Dref 0 0;
    let Jet2 := ASDDomains.JetSpace S.measure 0 2;
    let Native2 := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      g S.measure Aref Dref 0 2;
    ∀ (X : Submodule ℝ Jet2) [CompleteSpace X]
      (Y : Submodule ℝ Jet0),
      (X : Set Jet2) = Native2 → (Y : Set Jet0) = Native0 →
    ∀ (encX : X ≃ₜ W 0 2) (encY : Y ≃ₜ W 0 0)
      (readX : X → Tensor 0) (readY : Y → Tensor 0),
      (∀ y : Y, (encY y).val = y.val) →
      (∀ x, Phys 0 2 S.weight (encX x) (readX x)) →
      (∀ y, Phys 0 0 S.weight (encY y) (readY y)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
      (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
      let Δref := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Aref Dref;
      let ΔA := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Ac DA;
      let Core2 := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2;
      let liftCore := fun (a : Core2) =>
        encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2 a);
      let physicalCore := fun (a : Core2) (p : P) => S.weight p • a.val.val p;
      (∀ a : Core2, readX (liftCore a) = physicalCore a ∧
        CovariantSobolev.SmoothTensor ad (physicalCore a)) →
      ∀ (Nref : X →L[ℝ] Y) (Qref : Y →L[ℝ] X),
        (∀ a : Core2, ∀ᵐ p ∂S.measure,
          readY (Nref (liftCore a)) p 0 = Δref (physicalCore a) p 0) →
        IsCompactOperator (ContinuousLinearMap.id ℝ X - Qref.comp Nref : X →L[ℝ] X) →
        IsCompactOperator (ContinuousLinearMap.id ℝ Y - Nref.comp Qref : Y →L[ℝ] Y) →
      ∀ (ζ : ASDAdjoint.CovariantTensor S.bundle 0),
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) (region false) →
        (∀ q ∈ region false, ∀ v : TangentSpace (𝓡 4) q,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val ζ 1 q (fun _ => v) = 0) →
        (∀ q ∈ region false, ‖ζ q 0‖ = 1) →
      let μ := S.measure;
      let b := ASDDomains.coefficientBasis;
      let D := WithLp 2 (X × ℝ);
      (∀ q ∈ region false,
        OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient S.bundle false q
          (ζ q 0) = AdjointModelIdentification.modelIdentification.val.symm FixedCone.referenceColor) →
    ∀ (hν : 0 < (ν : ℝ)) (z₀ : Bool → Circle),
      let Kb := fun e : Bool => ASDGeometry.endKnot (K := K) e;
      let B := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement (Kb e);
      let μb := fun e : Bool => patchedConeMeasure (Kb e) (ν : ℝ);
      let EndR := fun e : Bool => Lp SU2HilbertTrace.HilbertSU2 2 (μb e);
      let EndH := fun e : Bool => FixedCone.H (Kb e) (ν : ℝ);
      let H := fun e : Bool => FixedCone.minimalHessian (Kb e) hν (z₀ e) (S.boundary e).val
        (S.boundary e).property.1 (S.boundary e).property.2;
      let V := lp (fun _ : ℕ => ℂ) 2;
      ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
        (readScalar : ∀ e, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e))
        (ι : ∀ e, EndR e →ₗᵢ[ℝ] EndH e) (TB : Bool → V →ₗ.[ℂ] V),
        (∀ e x, let xy := WithLp.ofLp (readScalar e x);
          readScalar e ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-xy.2,xy.1)) →
        (∀ e (f : EndR e), (fun y : B e => ι e f y) =ᵐ[μb e]
          fun y => FixedCone.zeroFormInclusion (f y)) →
        (∀ e x y, (x,y) ∈ (TB e).graph ↔
          let xx := WithLp.ofLp (readScalar e x);
          let yy := WithLp.ofLp (readScalar e y);
          (∃ z : EndH e, (ι e xx.1,z) ∈ (H e).graph ∧ (z,ι e yy.1) ∈ (H e).graph) ∧
          (∃ z : EndH e, (ι e xx.2,z) ∈ (H e).graph ∧ (z,ι e yy.2) ∈ (H e).graph)) →
        (∀ e x y, (x,y) ∈ (TB e).graph ↔ ∀ j : ℕ,
          b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
        ∀ γ : ℝ, 0 < γ → 0 < S.delta false → S.delta false < γ →
          freq false 0 = 0 →
          (∀ e j, γ ≤ freq e j ∨ e = false ∧ j = 0 ∧ freq e j = 0) →
        let color := FixedCone.referenceColor;
        ∀ hc : MemLp (fun _ : B false => color) 2 (μb false),
          let fR := hc.toLp (fun _ : B false => color);
          0 < ‖fR‖⁻¹ →
          readScalar false (b 0) = WithLp.toLp 2 (‖fR‖⁻¹ • fR,0) →
        let step : Bool → ℝ → P → ℝ := by
          classical
          exact fun e a q =>
            if q ∈ region e then Real.smoothTransition (r e q-a) else 0;
        let cR : Tensor 0 := fun q => step false 2 q • ζ q;
        ∀ (L₀ : X →L[ℝ] Y) (gR gRef : ℝ →L[ℝ] Y) (Rlow : D ≃L[ℝ] Y),
          CovariantSobolev.SmoothTensor ad aRef →
          (∀ c : ℝ, ∀ᵐ p ∂μ, readY (gRef c) p 0 = Δref (c • cR) p 0) →
          (∀ a : Core2, ∀ᵐ p ∂μ, readY (L₀ (liftCore a)) p 0 = ΔA (physicalCore a) p 0) →
          (∀ c : ℝ, ∀ᵐ p ∂μ, readY (gR c) p 0 = ΔA (c • cR) p 0) →
          (∀ x : D, Rlow x = L₀ (WithLp.ofLp x).1 + gR (WithLp.ofLp x).2) →
          (∀ x : X, (encX x).val = x.val) →
          let k := S.order + 1;
          let h := S.order - 1;
          let Jet := fun j : ℕ => ASDDomains.JetSpace μ 0 j;
          let Native := fun j : ℕ => ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ Aref Dref 0 j;
          ∀ (XA : Submodule ℝ (ASDDomains.JetSpace μ 1 S.order)),
            (XA : Set (ASDDomains.JetSpace μ 1 S.order)) =
              ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ Aref Dref 1 S.order →
          ∀ (Yhigh : Submodule ℝ (Jet h)), (Yhigh : Set (Jet h)) = Native h →
            ∀ (loY : Yhigh →L[ℝ] Y), (∀ y : Yhigh, (loY y).val.ofLp 0 = y.val.ofLp 0) →
                ∀ s : Completion.Surface disk,
              let C := S.atlas.charts s;
              let V := Model 4;
              let U := ASDGeometry.uniformizingSource S.completion ν C.chart;
              let φ := ASDGeometry.uniformizingMap S.completion ν C.chart;
              let Off := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart;
              let pc := ASDAdjoint.coverPoint ν C.chart;
              let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
              let nF := Module.finrank ℝ ad;
              let F := EuclideanSpace ℝ (Fin nF);
              let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
              let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
              let δ := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (dir i);
              let vol := (volume : Measure V);
              let box : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
              let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
              ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (finiteΓ : Fintype Gamma)
                (q₀ : P) (R : ℝ), 0 < R ∧
                let ec := originalComplementAdaptedChart S.completion C.chart q₀;
                let isDeck := fun (a : Gamma) (j : ℤ) =>
                  (∀ x : V, a.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
                  (∀ v : ad, a.val.2 v = C.isotropy j v);
                let act := fun (a : Gamma) (f : V → ad) (x : V) => a.val.2 (f (a.val.1.symm x));
                let B := Metric.ball x₀ R;
                let flat := vol.restrict B;
                let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
                let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
                  (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' B);
                (∀ a : Gamma, ∃ j : ℤ, isDeck a j) ∧ (∀ j : ℤ, ∃ a : Gamma, isDeck a j) ∧
                (∀ a : Gamma, a.val.1 x₀ = x₀) ∧
                x₀ ∈ U ∧ φ x₀ = Completion.surfaceMap disk s ∧
                Metric.closedBall x₀ R ⊆ U ∧ Metric.closedBall (0 : V) R ⊆ box ∧
                (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) ∧
                (∀ r : ℝ, 0 < r → r < R →
                  let Q := Metric.closedBall x₀ r;
                  let Ph := {q : P | q.val ∈ φ '' Q};
                  Ph ⊆ ec.target ∧ (∀ z : Off, pc z ∈ Ph ↔ z.val ∈ Q)) ∧
                ∃ A > (0 : ℝ), ∀ y : Yhigh,
                  let x := (WithLp.ofLp (Rlow.symm (loY y))).1;
                  let T := fun q : P => (S.weight q)⁻¹ • readX x q;
                  ∃ (u : Lp ad 2 phys) (jets : List (Fin 4) → Lp F 2 flat),
                    (∀ a : Gamma, act a (fun p : V => u p) =ᵐ[phys] (fun p : V => u p)) ∧
                    ((fun z : Off => u z.val) =ᵐ[mZ] fun z => C.fiberIsometry z (T (pc z) 0)) ∧
                    ((fun p : V => jets [] p) =ᵐ[flat] fun p => e (u p)) ∧
                    (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                      ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ B →
                        (∫ p : V, inner ℝ (jets (i :: word) p) (v p) ∂flat) =
                          -(∫ p : V, inner ℝ (jets word p) (δ i v p) ∂flat)) ∧
                    ∀ word, word.length ≤ k → ‖jets word‖ ≤ A * ‖y‖ := by
  classical
  intro K disk ν omega S hGeom hFlat hOrder hRegular P
  let G := S.completion
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    W Tensor Phys cyl off g ad region time hOpen hDisj hRegion hTime hTimeMeas
    aSol aRef aH hAReal hAWeighted Aref Dref Ac Aactual hAc DA model
    Jet0 Native0 Jet2 Native2 X _ Y hX hY encX encY readX readY
    hEncY hPhysX hPhysY hLinearX hLinearY Δref ΔA Core2 liftCore physicalCore
    hCore Nref Qref hNref hQx hQy ζ hζ hPar hUnit μ coefficientBasis D hζValue
    hν z₀ Kb B μb EndR EndH H spectral b freq readScalar ι TB
    hRot hι hNativeGraph hDiag γ hγ hδ hGap hFreqZero hFreqGap color hc fR hfInv hb
    step cR L₀ gR gRef Rlow hARefSmooth hGRef hL₀ hGR hRlow hEncX k h Jet Native
    XA hXA Yhigh hYhigh loY hLoY
  let E := S.bundle
  let J := S.adjoint
  let V := Model 4
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
  let val (T : Tensor 0) (q : P) : Z :=
    CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
      ad g q coefficientBasis (T q)
  obtain ⟨hWeightEnd, hWeightSmooth, hWeightRange, _⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hRegular
  have hPos (q : P) : 0 < S.weight q := (hWeightRange q).1
  have hReadY (y : Y) : val (readY y) =ᵐ[μ] fun q => S.weight q • y.val.ofLp 0 q := by
    have hy := hPhysY y
    change (fun q => CovariantWeakSobolev.weightedTensor ad g coefficientBasis
      (fun _ => 1) (readY y) q) =ᵐ[μ] fun q => S.weight q • (encY y).val.ofLp 0 q at hy
    rw [hEncY y] at hy
    filter_upwards [hy] with q hq
    change CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
      ad g q coefficientBasis (readY y q) = _
    simpa only [CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using hq
  have hYfaith (v v' : Y)
      (hv : ∀ᵐ q ∂μ, readY v q 0 = readY v' q 0) : v = v' := by
    have hzero : (fun q : P => v.val.ofLp 0 q) =ᵐ[μ] fun q => v'.val.ofLp 0 q := by
      filter_upwards [hv, hReadY v, hReadY v'] with q hq h₁ h₂
      have hTensor : readY v q = readY v' q := by
        apply ContinuousMultilinearMap.ext
        intro p
        have hp : p = 0 := funext fun j => Fin.elim0 j
        rwa [hp]
      have hRead : val (readY v) q = val (readY v') q :=
        congrArg (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
          ad g q coefficientBasis) hTensor
      calc
        _ = (S.weight q)⁻¹ • (S.weight q • v.val.ofLp 0 q) := by
          rw [smul_smul, inv_mul_cancel₀ (hPos q).ne', one_smul]
        _ = (S.weight q)⁻¹ • (S.weight q • v'.val.ofLp 0 q) := by
          rw [← h₁, ← h₂, hRead]
        _ = _ := by rw [smul_smul, inv_mul_cancel₀ (hPos q).ne', one_smul]
    apply Subtype.ext
    apply PiLp.ext
    intro i
    have hi : i = (0 : Fin 1) := Fin.eq_zero _
    subst i
    exact Lp.ext hzero
  have hDenseLift : DenseRange liftCore := by
    have hBase : DenseRange (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2) := by
      rw [DenseRange, Subtype.dense_iff]
      rintro v hv
      change v ∈ closure (range (ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2)) at hv
      apply closure_mono _ hv
      rintro _ ⟨a, rfl⟩
      exact ⟨ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a, ⟨a, rfl⟩, rfl⟩
    exact encX.symm.surjective.denseRange.comp hBase encX.symm.continuous
  have hSameLow (L' : X →L[ℝ] Y) (g' : ℝ →L[ℝ] Y) (R' : D ≃L[ℝ] Y)
      (hL' : ∀ a : Core2, ∀ᵐ p ∂μ, readY (L' (liftCore a)) p 0 = ΔA (physicalCore a) p 0)
      (hg' : ∀ c : ℝ, ∀ᵐ p ∂μ, readY (g' c) p 0 = ΔA (c • cR) p 0)
      (hR' : ∀ d : D, R' d = L' (WithLp.ofLp d).1 + g' (WithLp.ofLp d).2) :
      R' = Rlow := by
    have hClosed : L' = L₀ := by
      apply ContinuousLinearMap.ext
      intro x
      have heq (a : Core2) : L' (liftCore a) = L₀ (liftCore a) := by
        apply hYfaith
        filter_upwards [hL' a, hL₀ a] with q hq hq'
        exact hq.trans hq'.symm
      exact congrFun (continuous_operator_eq_on_core liftCore hDenseLift L'.continuous L₀.continuous heq) x
    have hCartan : g' = gR := by
      apply ContinuousLinearMap.ext
      intro c
      apply hYfaith
      filter_upwards [hg' c, hGR c] with q hq hq'
      exact hq.trans hq'.symm
    exact literal_extended_low_operator_eq L' L₀ g' gR R' Rlow hClosed hCartan hR' hRlow

  have hFramePar (q : P) (hq : q ∈ region false) (i : Fin 4) :
      CovariantSobolev.jetAt ad g Dref.val ζ 1 q ![CovariantSobolev.tangentFrame q i] = 0 := by
    have hvec : ![CovariantSobolev.tangentFrame q i] =
        (fun _ : Fin 1 => CovariantSobolev.tangentFrame q i) := by
      funext j
      fin_cases j
      rfl
    exact (congrArg (fun vs : Fin 1 → TangentSpace (𝓡 4) q =>
      CovariantSobolev.jetAt ad g Dref.val ζ 1 q vs) hvec).trans (hPar q hq _)
  let Ux := ULift.{u} (↥X)
  letI : InnerProductSpace ℝ Ux := liftedScalarInner (↥X)
  let xIso : X ≃ₗᵢ[ℝ] Ux := (LinearIsometryEquiv.ulift ℝ (↥X)).symm
  let xe := xIso.toContinuousLinearEquiv
  let de := (xIso.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ ℝ)).toContinuousLinearEquiv
  let enc : Ux ≃ₜ W 0 2 := Homeomorph.ulift.trans encX
  let read (x : Ux) := readX x.down
  let N := Nref.comp xe.symm.toContinuousLinearMap
  let Q := xe.toContinuousLinearMap.comp Qref
  have hpX (x : Ux) : Phys 0 2 S.weight (enc x) (read x) := hPhysX x.down
  have hAdd (x z : Ux) (c : ℝ) : read (x+c•z) = read x+c•read z :=
    hLinearX x.down z.down c
  have hLiftCore (a : Core2) :
      read (enc.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a)) = physicalCore a ∧
      CovariantSobolev.SmoothTensor ad (physicalCore a) := hCore a
  have hNCore (a : Core2) :
      ∀ᵐ p ∂μ, readY (N (enc.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a))) p 0 =
        Δref (physicalCore a) p 0 := hNref a
  have hDq : (ContinuousLinearMap.id ℝ Ux - Q.comp N : Ux →L[ℝ] Ux) =
      xe.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ X - Qref.comp Nref).comp
        xe.symm.toContinuousLinearMap) := by
    ext x
    simp [N,Q,xe]
  have hDQ : (ContinuousLinearMap.id ℝ Y - N.comp Q : Y →L[ℝ] Y) =
      ContinuousLinearMap.id ℝ Y - Nref.comp Qref := by
    ext y
    simp [N,Q,xe]
  have hCx : IsCompactOperator (ContinuousLinearMap.id ℝ Ux - Q.comp N : Ux →L[ℝ] Ux) :=
    hDq.symm ▸ (hQx.comp_clm xe.symm.toContinuousLinearMap).clm_comp xe.toContinuousLinearMap
  have hCy : IsCompactOperator (ContinuousLinearMap.id ℝ Y - N.comp Q : Y →L[ℝ] Y) :=
    hDQ.symm ▸ hQy
  have hνn : 0 < ν := by exact_mod_cast hν
  obtain ⟨Lax, gAx, gRefAx, opAx, opRefAx, hCartanAx, hLAx, hgAx, hgRefAx,
    hOpAx, hOpRefAx, hCompactAx, hFredAx, hFredRefAx, hCokerAx, hRgAx, hRgRefAx,
    hIdxAx, hIdxRefAx, RrangeAx, Rax, hRrangeAx, hRax, hInvAx,
    hRightAx, hLeftAx, Cax, hCax, hCaxRange, hCaxFull, hWeakAx, toZero, hToZero, hAxis⟩ :=
    OriginalASDActualWeightedInverseSuppliesItsFullAxisReferencePair.the_same_original_inverse_and_its_exact_corrected_forcing_satisfy_the_full_axis_reference_equation
      S hνn hGeom hFlat hRegular hFrames region time hOpen hDisj hRegion hTime hTimeMeas
      aSol aRef aH hAReal hAWeighted Aactual hAc DA model Ux Y hY enc encY read readY
      hEncY hpX hPhysY hAdd hLinearY hLiftCore N Q hNCore hCx hCy
      ζ hζ hFramePar hUnit hζValue hν z₀ b freq readScalar ι TB hRot hι hNativeGraph hDiag
      γ hγ hδ hGap hFreqZero hFreqGap hc hfInv hb
  have hSameAx : de.trans Rax = Rlow := by
    refine hSameLow (Lax.comp xe.toContinuousLinearMap) gAx (de.trans Rax) ?_ hgAx ?_
    · intro a
      exact hLAx a
    · intro d
      exact (hRax (de d)).trans (hOpAx (de d))
  have hStateAx (y : Y) :
      (WithLp.ofLp (Rax.symm y)).1.down = (WithLp.ofLp (Rlow.symm y)).1 := by
    have h := congrArg (fun R : D ≃L[ℝ] Y => (WithLp.ofLp (R.symm y)).1) hSameAx
    exact h
  run_tac liftM (recordWindowBoundary "EXACT_ORIGINAL_LOW_INVERSE_AND_REFERENCE_PAIR")
  let state : Yhigh →L[ℝ] D := Rlow.symm.toContinuousLinearMap.comp loY
  let input (y : Yhigh) := (WithLp.ofLp (state y)).1
  let T (y : Yhigh) : Tensor 0 := fun q => (S.weight q)⁻¹ • readX (input y) q
  let f (y : Yhigh) : Tensor 0 := fun q => (S.weight q)⁻¹ • readY (Nref (input y)) q
  have hInput (y : Yhigh) : ‖input y‖ ≤ ‖state‖ * ‖y‖ :=
    (WithLp.norm_fst_le (α := ↥X) (state y)).trans (state.le_opNorm y)
  have hValNorm (t : Tensor 0) (q : P) : ‖val t q‖ = ‖t q 0‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
      ad g q coefficientBasis (t q)‖ ^ 2 = ‖t q 0‖ ^ 2
    rw [CFCMetricReadout.originalTensorReadout_norm_sq (V := AdjV)
        ad g q coefficientBasis (CFCMetricReadout.originalMetricONB g q) (t q), Fintype.sum_unique]
    rw [PhysicalTangentMetric.PhysicalTangent.physicalTensor_apply]
    apply congrArg (fun u : Fin 0 → TangentSpace (𝓡 4) q => ‖t q u‖ ^ 2)
    exact Subsingleton.elim _ _
  have hNatX (y : Yhigh) :
      val (T y) =ᵐ[μ] fun q => (input y).val.ofLp 0 q := by
    have ht := hPhysX (input y)
    change (fun q => CovariantWeakSobolev.weightedTensor ad g coefficientBasis
      (fun _ => 1) (readX (input y)) q) =ᵐ[μ]
      fun q => S.weight q • (encX (input y)).val.ofLp 0 q at ht
    rw [hEncX (input y)] at ht
    filter_upwards [ht] with q hq
    change CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
      ad g q coefficientBasis ((S.weight q)⁻¹ • readX (input y) q) = _
    have hh :
        CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
          ad g q coefficientBasis (readX (input y) q) =
        S.weight q • (input y).val.ofLp 0 q := by
      simpa only [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout_full_value,
        one_mul] using hq
    rw [map_smul, hh, smul_smul, inv_mul_cancel₀ (hPos q).ne', one_smul]
  have hNatY (y : Yhigh) :
      val (f y) =ᵐ[μ] fun q => (Nref (input y)).val.ofLp 0 q := by
    filter_upwards [hReadY (Nref (input y))] with q hq
    change CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
      ad g q coefficientBasis ((S.weight q)⁻¹ • readY (Nref (input y)) q) = _
    rw [map_smul]
    change (S.weight q)⁻¹ • val (readY (Nref (input y))) q = _
    rw [hq, smul_smul, inv_mul_cancel₀ (hPos q).ne', one_smul]
  intro s C V U cover Off pc x₀ nF F e direction δ vol box ρ
  have hU : IsOpen U := C.uniformizing_open
  obtain ⟨hx₀, hxAxis, hxCover, Γ₀, hFin₀, hDeckFrom₀, hDeckTo₀, hFix₀, _, _⟩ :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
  obtain ⟨offAnchor, hOffAnchorU, hOffAnchorN⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae ((hU.measure_pos (volume : Measure V) ⟨x₀,hx₀⟩).ne')
      (ae_restrict_of_ae original_normal_axis_ae_nonzero)
  have hAnchor : offAnchor ∈ Off := by
    change offAnchor ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
    rw [original_off_axis_source_eq]
    exact ⟨hOffAnchorU, hOffAnchorN⟩
  let q₀ := pc ⟨offAnchor, hAnchor⟩
  let ec := originalComplementAdaptedChart G C.chart q₀
  obtain ⟨w, gram, lower, zero, Γ, hFin, hw, hwPos, hwRead, hGram, hGramPos,
    hLower, hZero, hρSmooth, hρPos, hMoves, hDeckFrom, hDeckTo,
    hDeckFree, hDeckWeight, hNative, hOperator, hWindow⟩ := hAxis q₀ s
  letI : Fintype Γ := hFin
  have hCenterDeck (a : Γ) : a.val.1 x₀ = x₀ := by
    obtain ⟨j, hj, _⟩ := hDeckFrom a
    obtain ⟨a₀, ha₀, _⟩ := hDeckTo₀ j
    rw [hj x₀, ← ha₀ x₀]
    exact (hFix₀ a₀).1
  obtain ⟨Wc, hWc, hxWc, hCompactWc, hWcU, hWcDeck, hWcTarget, hPair⟩ := hWindow x₀ hx₀
  obtain ⟨Rmax, hRmax, hRmaxWc, hRmaxBox⟩ :=
    arbitrary_center_ball_has_centered_box Wc x₀ hWc hxWc
  have hWcSub : Wc ⊆ U := subset_closure.trans hWcU
  have hRmaxU : Metric.closedBall x₀ Rmax ⊆ U := hRmaxWc.trans hWcSub
  have hRmaxChart (z : Off) (hz : z.val ∈ Metric.closedBall x₀ Rmax) : pc z ∈ ec.target :=
    hWcTarget z (subset_closure (hRmaxWc hz))
  let flatWc := vol.restrict Wc
  let physWc := flatWc.withDensity (fun x => ENNReal.ofReal (ρ x))
  let inc : Off → V := Subtype.val
  let mFull := (vol.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val))
  let mWc := mFull.restrict (inc ⁻¹' Wc)
  obtain ⟨R₀, η, hR₀, hR₀Max, hη, hηlt, hFinal, hFinal₀, Cjets, hCjets, hBootstrap⟩ :=
    PhysicalBootstrap.the_same_original_weighted_inverse_gains_every_required_order_on_one_smaller_full_axis_ball
      S hνn hGeom hOrder hWeightSmooth hPos hWeightEnd hFrames region time hOpen hDisj hRegion hTime
      ζ hζ (fun q hq => ⟨hUnit q hq, hPar q hq⟩) s w hw hwPos hwRead q₀ x₀ Rmax hRmax
      hRmaxU hRmaxBox hRmaxChart XA hXA aH aRef hAWeighted Aactual hAc DA model
      X Y hX hY encX encY L₀ Nref readX readY hEncX hEncY hPhysX hPhysY hL₀ hNref
      gR gRef Rlow hGR hGRef hRlow Yhigh hYhigh loY hLoY Wc hWc hCompactWc hWcU hRmaxWc
      gram lower zero (hGram.mono hWcSub) (fun z hz => hGramPos z (hWcSub hz))
      (fun i => (hLower i).mono hWcSub) (hZero.mono hWcSub)
  run_tac liftM (recordWindowBoundary "ACTUAL_CENTERED_RADIUS_AND_REFERENCE_FORCE_BOOTSTRAP")
  let R := R₀ * (η / 2)^h
  have hR : 0 < R := hFinal
  have hRRmax : R ≤ Rmax := hFinal₀.trans hR₀Max
  have hClosed : Metric.closedBall x₀ R ⊆ U := (Metric.closedBall_subset_closedBall hRRmax).trans hRmaxU
  have hBox : Metric.closedBall (0 : V) R ⊆ box :=
    (Metric.closedBall_subset_closedBall hRRmax).trans hRmaxBox
  have hChart (z : Off) (hz : z.val ∈ Metric.closedBall x₀ R) : pc z ∈ ec.target :=
    hRmaxChart z (Metric.closedBall_subset_closedBall hRRmax hz)
  refine ⟨Γ, hFin, q₀, R, hR, hDeckFrom, hDeckTo, hCenterDeck, hx₀, hxCover,
    hClosed, hBox, hChart, ?_, ?_⟩
  · intro r hr hrR
    let Q := Metric.closedBall x₀ r
    let Ph := {q : P | q.val ∈ cover '' Q}
    have hQU : Q ⊆ U := (Metric.closedBall_subset_closedBall hrR.le).trans hClosed
    refine ⟨?_, ?_⟩
    · rintro q ⟨z, hz, hzq⟩
      have hOff : z ∈ Off := ⟨hQU hz, by change cover z ∉ _; rw [hzq]; exact q.property⟩
      let zz : Off := ⟨z, hOff⟩
      have heq : pc zz = q := Subtype.ext hzq
      exact heq ▸ hChart zz (Metric.closedBall_subset_closedBall hrR.le hz)
    · intro z
      constructor
      · rintro ⟨v, hv, hvz⟩
        have hCoord :
            ASDGeometry.normalUniformizingCoordinates ν v =
              ASDGeometry.normalUniformizingCoordinates ν z.val :=
          C.chart.chart.injOn (hQU hv) z.property.1 hvz
        have hEq : dist v x₀ = dist z.val x₀ := by
          rw [← original_normal_uniformizing_dist_from_axis ν x₀ v hxAxis, hCoord,
            original_normal_uniformizing_dist_from_axis ν x₀ z.val hxAxis]
        exact Metric.mem_closedBall.mpr (hEq ▸ Metric.mem_closedBall.mp hv)
      · intro hz
        exact ⟨z.val, hz, rfl⟩
  · let B := Metric.ball x₀ R
    let flatB := vol.restrict B
    let physB := flatB.withDensity (fun z => ENNReal.ofReal (ρ z))
    let mB := mFull.restrict (inc ⁻¹' B)
    let axis : Set V := {z | ASDGeometry.normalProjection z = 0}
    have hBWc : B ⊆ Wc :=
      Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall hRRmax).trans hRmaxWc)
    have hBCompact : IsCompact (closure B) := by
      change IsCompact (closure (Metric.ball x₀ R))
      rw [closure_ball _ hR.ne']
      exact isCompact_closedBall _ _
    have hBDeck (a : Γ) : MapsTo (a.val.1 : V → V) B B := by
      intro z hz
      have hd := a.val.1.dist_map z x₀
      rw [hCenterDeck a] at hd
      exact Metric.mem_ball.mpr (hd.trans_lt (Metric.mem_ball.mp hz))
    obtain ⟨_, _, _, densityFacts⟩ :=
      OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
        ν hνn (S.metricData.surfaceMetrics s)
    have hWhich (a : Γ) : ∃ j : ℤ, ∀ z : V, a.val.1 z = ASDAdjoint.deckCoordinates ν j z := by
      obtain ⟨j, hj, _⟩ := hDeckFrom a
      exact ⟨j, hj⟩
    obtain ⟨_, _, _, _, hIncForW⟩ := densityFacts Γ hWhich Wc hWc hCompactWc hWcDeck
    obtain ⟨_, _, hBDeckMP, _, hIncForB⟩ :=
      densityFacts Γ hWhich B Metric.isOpen_ball hBCompact hBDeck
    have hOffOpen : IsOpen Off := C.offAxis_open
    have hWOff : Wc \ axis ⊆ Off := by
      intro z hz
      change z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
      rw [original_off_axis_source_eq]
      exact ⟨hWcSub hz.1, hz.2⟩
    have hBOff : B \ axis ⊆ Off := fun _ hz => hWOff ⟨hBWc hz.1, hz.2⟩
    have hIncW : MeasurePreserving inc mWc physWc :=
      hIncForW Off hOffOpen.measurableSet hWOff
    have hIncB : MeasurePreserving inc mB physB :=
      hIncForB Off hOffOpen.measurableSet hBOff
    obtain ⟨_, hPc, _, _, _, _⟩ :=
      OriginalASDActualUniformizingCokernelChartHasItsMeasureAndDeckInputs.the_same_actual_cone_cover_preserves_the_native_measure_and_reciprocal_deck_read
        S hGeom s Γ hDeckFrom hDeckTo q₀
    have hMFull : mWc ≤ mFull := Measure.restrict_le_self
    have hMu : μ.restrict ec.target ≤ (μ : Measure P) := Measure.restrict_le_self
    have hPcAE : Measure.QuasiMeasurePreserving pc mWc μ :=
      (hPc.quasiMeasurePreserving.mono_left hMFull.absolutelyContinuous).mono_right hMu.absolutelyContinuous
    have hPhysEq : physWc.restrict B = physB := by
      change (((vol.restrict Wc).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict B) =
        (vol.restrict B).withDensity (fun z => ENNReal.ofReal (ρ z))
      rw [restrict_withDensity Metric.isOpen_ball.measurableSet, Measure.restrict_restrict_of_subset hBWc]
    have hPhysLe : physB ≤ physWc := hPhysEq ▸ Measure.restrict_le_self
    have hMLe : mB ≤ mWc := Measure.restrict_mono_set _ (preimage_mono hBWc)
    have hFlatAbs : flatB ≪ physB :=
      withDensity_absolutelyContinuous' hρSmooth.continuous.measurable.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (hρPos z)).ne')
    have hCoveredNorm (v : Lp ad 2 physWc) (t : Tensor 0) (v₀ : Lp Z 2 μ)
        (hv : (fun z : Off => v z.val) =ᵐ[mWc] fun z => C.fiberIsometry z (t (pc z) 0))
        (hval : val t =ᵐ[μ] fun q => v₀ q) : ‖v‖ ≤ ‖v₀‖ := by
      apply cover_lp_norm_le inc pc hIncW hPc hMFull hMu
      filter_upwards [hv, hPcAE.ae_eq_comp hval] with z hz hc
      change val t (pc z) = v₀ (pc z) at hc
      change ‖v z.val‖ = ‖v₀ (pc z)‖
      rw [hz, (C.fiberIsometry z).norm_map, ← hValNorm t (pc z), hc]
    let A := Cjets * (1 + ‖state‖ + ‖Nref‖ * ‖state‖)
    have hCoeff : 0 < 1 + ‖state‖ + ‖Nref‖ * ‖state‖ :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg state))
        (mul_nonneg (norm_nonneg Nref) (norm_nonneg state))
    refine ⟨A, mul_pos hCjets hCoeff, ?_⟩
    intro y x Tread
    obtain ⟨hfEq, uW, fW, huW, hfW, _, _, hAct, hTests⟩ := hPair (loY y)
    change (fun z : Off => uW z.val) =ᵐ[mWc] fun z => C.fiberIsometry z
      (((S.weight (pc z))⁻¹) • readX (WithLp.ofLp (Rax.symm (loY y))).1.down (pc z) 0) at huW
    rw [hStateAx (loY y)] at huW
    have hUExact : (fun z : Off => uW z.val) =ᵐ[mWc] fun z => C.fiberIsometry z (T y (pc z) 0) := huW
    rw [hfEq] at hfW
    change (fun z : Off => fW z.val) =ᵐ[mWc] fun z => C.fiberIsometry z
      (((S.weight (pc z))⁻¹) • readY (Nref (WithLp.ofLp (Rax.symm (loY y))).1.down) (pc z) 0) at hfW
    rw [hStateAx (loY y)] at hfW
    have hFExact : (fun z : Off => fW z.val) =ᵐ[mWc] fun z => C.fiberIsometry z (f y (pc z) 0) := hfW
    obtain ⟨jets, hWeak, hZero, hJetNorm⟩ :=
      hBootstrap y uW fW hUExact hFExact (fun v hv => (hTests v hv.1 hv.2.1 hv.2.2).2.2)
    have hUNorm : ‖uW‖ ≤ ‖state‖ * ‖y‖ := calc
      _ ≤ ‖(input y).val.ofLp 0‖ := hCoveredNorm uW (T y) _ hUExact (hNatX y)
      _ ≤ ‖input y‖ := PiLp.norm_apply_le (input y).val 0
      _ ≤ _ := hInput y
    have hFNorm : ‖fW‖ ≤ ‖Nref‖ * ‖state‖ * ‖y‖ := calc
      _ ≤ ‖(Nref (input y)).val.ofLp 0‖ := hCoveredNorm fW (f y) _ hFExact (hNatY y)
      _ ≤ ‖Nref (input y)‖ := PiLp.norm_apply_le (Nref (input y)).val 0
      _ ≤ ‖Nref‖ * ‖input y‖ := Nref.le_opNorm _
      _ ≤ ‖Nref‖ * (‖state‖ * ‖y‖) := mul_le_mul_of_nonneg_left (hInput y) (norm_nonneg Nref)
      _ = _ := (mul_assoc ..).symm
    have huMem : MemLp (fun z : V => uW z) 2 physB :=
      (Lp.memLp uW).mono_measure hPhysLe
    let u : Lp ad 2 physB := huMem.toLp _
    have hUae : (fun z : V => u z) =ᵐ[physB] (fun z => uW z) := huMem.coeFn_toLp
    refine ⟨u, jets, ?_, ?_, ?_, ?_, ?_⟩
    · intro a
      have hInverse := (hBDeckMP a⁻¹).2.2.quasiMeasurePreserving.ae_eq_comp hUae
      filter_upwards [hInverse, hUae, (hAct a).1.filter_mono (ae_mono hPhysLe)] with z hz hz' ha
      have hFirst : u (a.val.1.symm z) = uW (a.val.1.symm z) := hz
      change a.val.2 (u (a.val.1.symm z)) = u z
      exact (congrArg a.val.2 hFirst).trans (ha.trans hz'.symm)
    · exact (hIncB.quasiMeasurePreserving.ae_eq_comp hUae).trans
        (hUExact.filter_mono (ae_mono hMLe))
    · filter_upwards [hZero, hFlatAbs.ae_eq hUae] with z hz hu
      exact hz.trans (congrArg e hu.symm)
    · intro word i hw v hv hvc hvt
      exact hWeak word i hw v ⟨hv,hvc,hvt⟩
    · intro word hw
      have hMass : ‖y‖ + ‖uW‖ + ‖fW‖ ≤ (1 + ‖state‖ + ‖Nref‖ * ‖state‖) * ‖y‖ := by
        simp only [add_mul, one_mul]
        exact add_le_add (add_le_add (le_refl ‖y‖) hUNorm) hFNorm
      exact (hJetNorm word hw).trans (by
        simpa only [A, mul_assoc] using mul_le_mul_of_nonneg_left hMass hCjets.le)

run_cmd recordWindowBoundary "SOURCE_EOF"
end KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows
