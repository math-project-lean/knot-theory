import KnotHolonomy.ProofExecution20261113.OriginalASDChosenBoundariesGiveTheClosedNativeWeightedScalarInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedConnectionPerturbationHasItsSameLocalHigherWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart
import KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanColumnDifferenceHasItsActualWeightedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCartanShellHasItsActualSmoothWeightedCoverJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameInverseRightHandSideHasItsActualHigherWeakJets

universe u

open _root_.Topology
open scoped InnerProductSpace
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1455:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d9d7b474590b_B1455_BOUNDARIES.log" .append fun out => do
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
theorem the_same_reference_right_hand_side_uses_the_original_cartan_and_closed_perturbation_jets :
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
          Metric.closedBall x₀ R ⊆ U ∩ openBox →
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
    w hw hwPos hwRead q₀ x₀ R r₁ r₂ hr₂ hr₂₁ hr₁R ec hClosed hChart
    outer inner outerFlat innerFlat innerOff Tensor Sob Native Jet Phys Core2
    A1 hA1 aH aRef hPhysA Ac Aactual hAactual DA model ΔA Δref
    X Y hX hY encX encY L₀ Nref readY hEncX hEncY hPhysY coreIn physical hLCore hNCore
    gR gRef Rfull hgR hgRef hRfull
  have hClosedU : Metric.closedBall x₀ R ⊆ U := hClosed.trans inter_subset_left
  have hSmallU : Metric.closedBall x₀ r₂ ⊆ U :=
    (Metric.closedBall_subset_closedBall (hr₂₁.le.trans hr₁R.le)).trans hClosedU
  obtain ⟨hInc,hMap,hPQ⟩ := same_chart_off_axis_measure S hν hGeom s q₀ x₀ r₂ hSmallU
  run_tac liftM (recordBoundary "SAME_OFF_AXIS_FLAT_AND_PHYSICAL_MEASURES_ON_THE_INNER_BALL")
  obtain ⟨RX,RY,hRXWeak,hRXCore,hRY,hPerturb⟩ :=
    OriginalASDClosedConnectionPerturbationHasItsSameLocalHigherWeakJets.the_actual_closed_weighted_connection_difference_has_the_same_local_higher_jets
      S hν hGeom hOrder hWeight hWeightPos s w hw hwPos hwRead
      q₀ x₀ R r₁ r₂ hr₂ hr₂₁ hr₁R hClosed hChart A1 hA1 aH aRef hPhysA Aactual hAactual DA model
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
    OriginalASDSameCartanColumnDifferenceHasItsActualWeightedWeakJets.the_actual_cartan_column_difference_has_its_exact_normalized_high_weak_jet
      S hν hGeom hOrder hWeight hWeightPos region readTime hOpen hDisj hRegion hTime ζ hζ hζPar
      s w hw hwPos hwRead q₀ x₀ R r₁ r₂ hr₂ hr₂₁ hr₁R hClosed hChart A1 hA1 m hm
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

end KnotHolonomy.ProofExecution20261113.OriginalASDSameInverseRightHandSideHasItsActualHigherWeakJets
