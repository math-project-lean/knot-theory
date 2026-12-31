import KnotHolonomy.ProofExecution20261113.OriginalASDSameFullAxisScalarDescentsEnterTheMeasuredH2Core
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularBodyBumpsHaveTheirActualAmbientAndFullAxisReads
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedJetFramesGiveTheActualDenseTargetInclusion

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1369:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_64d2385d3d0f_B1369_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem profile_smoothOn_cover {A V : Type*} [TopologicalSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → A} {U O : Set V} (hU : IsOpen U) (hF : ContinuousOn F U)
    (hO : IsOpen O) {time : V → ℝ} (hTime : ContDiffOn ℝ ∞ time O)
    {w : A → ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hRead : EqOn (w ∘ F) (f ∘ time) O)
    (hSupported : ∀ x ∈ U, F x ∈ tsupport w → x ∈ O) :
    ContDiffOn ℝ ∞ (w ∘ F) U := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  by_cases hw : F x ∈ tsupport w
  · have hxO := hSupported x hx hw
    have hO' := hO.mem_nhds hxO
    apply (hf.contDiffAt.comp x ((hTime x hxO).contDiffAt hO')).congr_of_eventuallyEq
    filter_upwards [hO'] with y hy using hRead hy
  · have hW : IsOpen (U ∩ F ⁻¹' (tsupport w)ᶜ) :=
      hF.isOpen_inter_preimage hU (isClosed_tsupport w).isOpen_compl
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hW.mem_nhds ⟨hx,hw⟩] with y hy
    exact image_eq_zero_of_notMem_tsupport (f := w) hy.2

open KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullCoverH2ControlsTheActualPhysicalJets

attribute [local instance] originalCoverTensorNormedGroup originalCoverTensorNormedSpace

private theorem cover_ordinary_sum_bounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U D : Set (Model 4)} (hU : IsOpen U) (hD : IsCompact D) (hDU : D ⊆ U)
    {θ : Model 4 → F} (hθ : ContDiffOn ℝ ∞ θ U) :
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    ∃ C : ℝ, ∀ z ∈ D,
      ‖θ z‖ + (∑ i : Fin 4, ‖fderiv ℝ θ z (dir i)‖) +
        ∑ i : Fin 4, ∑ j : Fin 4, ‖fderiv ℝ (fun x => fderiv ℝ θ x (dir j)) z (dir i)‖ ≤ C := by
  intro dir
  let d1 := fun i z => fderiv ℝ θ z (dir i)
  let d2 := fun i j z => fderiv ℝ (d1 j) z (dir i)
  have h1 (i : Fin 4) : ContDiffOn ℝ ∞ (d1 i) U :=
    (hθ.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have h2 (i j : Fin 4) : ContDiffOn ℝ ∞ (d2 i j) U :=
    ((h1 j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  let f := fun z => ‖θ z‖ + (∑ i : Fin 4, ‖d1 i z‖) +
    ∑ i : Fin 4, ∑ j : Fin 4, ‖d2 i j z‖
  have hF : ContinuousOn f U :=
    (hθ.continuousOn.norm.add
      (continuousOn_finsetSum _ fun i _ => (h1 i).continuousOn.norm)).add
      (continuousOn_finsetSum _ fun i _ =>
        continuousOn_finsetSum _ fun j _ => (h2 i j).continuousOn.norm)
  obtain ⟨B,hB⟩ := hD.bddAbove_image (hF.mono hDU)
  exact ⟨B,fun z hz => hB ⟨z,hz,rfl⟩⟩

private theorem actual_cover_image_and_fibers
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (hν : 0 < ν) (C : ASDGeometry.AdaptedNormalChart G) :
    let U := ASDGeometry.uniformizingSource G ν C
    let F := ASDGeometry.uniformizingMap G ν C
    (∀ O : Set (Model 4), IsOpen O → O ⊆ U → IsOpen (F '' O)) ∧
    (∀ x ∈ U, ∀ y ∈ U, F x = F y → ∃ k : ℤ, x = ASDAdjoint.deckCoordinates ν k y) := by
  dsimp only
  let B := ASDGeometry.normalUniformizingCoordinates ν
  obtain ⟨_, _, hOpen, hDeck, _⟩ :=
    OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient.the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient ν hν
  constructor
  · intro O hO hOU
    have hSource : B '' O ⊆ C.chart.source := by
      rintro _ ⟨z, hz, rfl⟩
      exact hOU hz
    have h := C.chart.isOpen_image_of_subset_source (hOpen O hO) hSource
    change IsOpen ((fun x : Model 4 => C.chart (B x)) '' O)
    rw [← Set.image_image]
    exact h
  · intro x hx y hy he
    have hxy : B x = B y := C.chart.injOn hx hy he
    exact (hDeck y x).1 hxy

set_option linter.style.haveILetI false in
private theorem cutoff_mul_is_smooth
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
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
    ∀ (w : P → ℝ) (T : ASDAdjoint.CovariantTensor S.bundle 0),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ w →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (fun p => w p • T p) := by
  intro G P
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
  intro w T hw hT q index
  have hs : ContDiffOn ℝ ∞ (w ∘ (extChartAt (𝓡 4) q).symm) (extChartAt (𝓡 4) q).target :=
    (hw.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn
  apply ((hs.mono inter_subset_left).smul (hT q index)).congr
  intro z hz
  exact ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q).linear ℝ hz.2).2 _ _

run_cmd recordBoundary "ACTUAL_AXIS_PLAQUE_GEOMETRY_AND_SCALAR_SMOOTHNESS_CHECKED"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value :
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  ∀ hGeom : S.GeometryConditions,
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let M := Completion.Ambient disk;
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  ∀ (T : Tensor) (Kc : Set M), IsCompact Kc →
    (∀ q : P, q.val ∉ Kc → T q = 0) →
    CovariantSobolev.SmoothTensor ad T → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T →
    ∃ a : Core, a.val.val = T
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref b ad μ hGeom Adj Tan AdjMap TanMap hAdj hTan M Tensor Core
  let Jt (T : Tensor) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j
  have hCompactCore (T : Tensor) (Kc : Set M) (hKc : IsCompact Kc)
      (hZero : ∀ q : P, q.val ∉ Kc → T q = 0)
      (hSmooth : CovariantSobolev.SmoothTensor ad T)
      (hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T) :
      ∃ a : Core, a.val.val = T := by
    have hM := OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
      S hAdj hTan 0 T hSmooth (fun _ => 1) (measurable_const : Measurable (fun _ : P => (1 : ℝ)))
    letI : IsLocallyFiniteMeasure μ :=
      actual_native_metric_volume_is_locally_finite G g μ hGeom.volume
    have hArg (j : Fin 3) : MemLp (Jt T j.val) 2 μ := by
      let Jet := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val
      letI : MeasurableSpace Jet := borel Jet
      letI : BorelSpace Jet := ⟨rfl⟩
      have hMeas : Measurable (Jt T j.val) := hM j.val
      have hCont : Continuous (fun q : P => ‖Jt T j.val q‖) :=
        actual_original_native_smooth_jet_norm_continuous E J g Aref Dref b T hSmooth j.val
      have hRegular (p : P) : ∃ O : Set M, IsOpen O ∧ p.val ∈ O ∧
          MemLp (Jt T j.val) 2 (μ.restrict ((Subtype.val : P → M) ⁻¹' O)) := by
        obtain ⟨V,hpV,hV,hμV⟩ := μ.exists_isOpen_measure_lt_top p
        let B := ‖Jt T j.val p‖ + 1
        let W : Set P := V ∩ (fun q : P => ‖Jt T j.val q‖) ⁻¹' Iio B
        have hW : IsOpen W := hV.inter (isOpen_Iio.preimage hCont)
        have hpW : p ∈ W := ⟨hpV,by change ‖Jt T j.val p‖ < B; dsimp only [B]; linarith⟩
        have hFin : μ W < ⊤ :=
          (measure_mono (show W ⊆ V from inter_subset_left)).trans_lt hμV
        letI : IsFiniteMeasure (μ.restrict W) :=
          ⟨by simpa only [Measure.restrict_apply_univ] using hFin⟩
        have hLip : MemLp (Jt T j.val) 2 (μ.restrict W) :=
          MemLp.of_bound hMeas.aestronglyMeasurable B (by
            filter_upwards [ae_restrict_mem hW.measurableSet] with q hq
            exact hq.2.le)
        let O : Set M := (Subtype.val : P → M) '' W
        have hOpen : IsOpen O := G.complementOpen.isOpen.isOpenMap_subtype_val W hW
        have hPre : (Subtype.val : P → M) ⁻¹' O = W :=
          Set.preimage_image_eq W Subtype.val_injective
        refine ⟨O,hOpen,⟨p,hpW,rfl⟩,?_⟩
        rwa [hPre]
      have hAxis (s : Completion.Surface disk) : ∃ O : Set M,
          IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧
          MemLp (Jt T j.val) 2 (μ.restrict ((Subtype.val : P → M) ⁻¹' O)) := by
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let F := ASDGeometry.uniformizingMap G ν C.chart
        let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s)
        have hAxisData :=
          @OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck.{u}
            K disk ν omega S s
        have hx₀ : x₀ ∈ U := hAxisData.1
        have hxCenter : F x₀ = Completion.surfaceMap disk s := hAxisData.2.2.1
        obtain ⟨Γ,_,_,hDeck,hCenter,_,hClosedBall⟩ := hAxisData.2.2.2
        have hU : IsOpen U := C.uniformizing_open
        obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀)
        let Q := Metric.closedBall x₀ (R/2)
        let D := Metric.ball x₀ (R/2)
        have hQ : IsCompact Q := isCompact_closedBall _ _
        have hQU : Q ⊆ U :=
          (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRU
        have hDQ : D ⊆ Q := Metric.ball_subset_closedBall
        obtain ⟨hOpenImage,hFiber⟩ := actual_cover_image_and_fibers G ν C.positive_order C.chart
        let O := F '' D
        let W : Set P := (Subtype.val : P → M) ⁻¹' O
        have hO : IsOpen O := hOpenImage D Metric.isOpen_ball (hDQ.trans hQU)
        have hW : IsOpen W := hO.preimage continuous_subtype_val
        refine ⟨O,hO,⟨x₀,Metric.mem_ball_self (half_pos hR),hxCenter⟩,?_⟩
        by_cases hP : Nonempty P
        · let p₀ : P := Classical.choice hP
          have hQD : Q ⊆ ASDGeometry.uniformizingSource G ν (S.metricData.normalCharts s) := by
            rw [← hGeom.atlasReduction.1 s]
            exact hQU
          have hVol := original_same_native_integral_le_compact_cover_integral
            G ν hGeom.metric.1 S.metricData hGeom.metric.2.1 μ hGeom.volume s p₀ Q hQ hQD
          rw [← hGeom.atlasReduction.1 s] at hVol
          obtain ⟨m,_,hVol⟩ := hVol
          let adapted := originalComplementAdaptedChart G C.chart p₀
          have hWTarget : W ⊆ adapted.target := by
            intro p hp
            obtain ⟨x,hx,hxp⟩ := hp
            rw [original_complement_adapted_chart_target]
            change p.val ∈ C.chart.chart.target
            exact hxp ▸ C.chart.chart.map_source (hQU (hDQ hx))
          let f : P → ℝ≥0∞ := W.indicator (fun _ => 1)
          let fc : Model 4 → ℝ≥0∞ := fun x =>
            if hx : x ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart then
              f (ASDAdjoint.coverPoint ν C.chart ⟨x,hx⟩) else 0
          have hf : Measurable f := measurable_const.indicator hW.measurableSet
          have hFc (x : ASDAdjoint.OffAxisSource (G := G) ν C.chart) :
              fc x.val = f (ASDAdjoint.coverPoint ν C.chart x) := by
            simp only [fc,dite_eq_left x.property]
          have hfcOut (x : Model 4) (hx : x ∈ U) (hxQ : x ∉ Q) : fc x = 0 := by
            by_cases hOff : x ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
            · rw [hFc ⟨x,hOff⟩]
              apply Set.indicator_of_notMem
              intro hIn
              obtain ⟨y,hy,hyx⟩ : F x ∈ O := hIn
              obtain ⟨k,hEq⟩ := hFiber x hx y (hQU (hDQ hy)) hyx.symm
              obtain ⟨h,hh,_⟩ := hDeck k
              have hmoved := ((hClosedBall (R/2) (half_pos hR)).2 h).1 (hDQ hy)
              exact hxQ (hEq.symm ▸ (hh y ▸ hmoved))
            · exact dite_eq_right hOff
          have hfcBound (x : Model 4) : fc x ≤ 1 := by
            by_cases hx : x ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
            · rw [hFc ⟨x,hx⟩]
              exact Set.indicator_le_self' (fun _ _ => (zero_le_one : (0 : ℝ≥0∞) ≤ 1)) _
            · simp only [fc,dite_eq_right hx,zero_le]
          have hMass : (∫⁻ p in adapted.target, f p ∂μ) = μ W := by
            rw [lintegral_indicator hW.measurableSet, lintegral_const, one_mul,
              Measure.restrict_apply_univ, Measure.restrict_apply hW.measurableSet,
              Set.inter_eq_left.mpr hWTarget]
          have hCoverInt : (∫⁻ x in Q, fc x) ≤ (volume : Measure (Model 4)) Q := by
            calc
              _ ≤ ∫⁻ _ in Q, (1 : ℝ≥0∞) := lintegral_mono hfcBound
              _ = _ := by rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
          have hFin : μ W < ⊤ := by
            rw [← hMass]
            exact (hVol f hf.aemeasurable fc hFc hfcOut).trans_lt
              ((mul_le_mul_right hCoverInt _).trans_lt
                (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQ.measure_lt_top))
          letI : IsFiniteMeasure (μ.restrict W) :=
            ⟨by simpa only [Measure.restrict_apply_univ] using hFin⟩
          obtain ⟨θ,hθ,hRead,_⟩ := hOrb s
          obtain ⟨A,hA,hPhysical⟩ :=
            actual_full_axis_scalar_cover_controls_the_same_three_physical_jets_on_compacts
              S hGeom s Q hQ hQU
          obtain ⟨B,hOrdinary⟩ := cover_ordinary_sum_bounded hU hQ hQU hθ
          apply MemLp.of_bound hMeas.aestronglyMeasurable (A*B)
          filter_upwards [ae_restrict_mem hW.measurableSet] with p hp
          obtain ⟨z,hz,hzp⟩ : p.val ∈ F '' D := hp
          have hzOff : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart := by
            refine ⟨hQU (hDQ hz),?_⟩
            change F z ∉ Set.range (Completion.surfaceMap disk)
            rw [hzp]
            exact p.property
          let liftPoint : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨z,hzOff⟩
          have hpLift : ASDAdjoint.coverPoint ν C.chart liftPoint = p := Subtype.ext hzp
          have hb := hPhysical T θ hSmooth hθ hRead j liftPoint (hDQ hz)
          have hb' := hb.trans (mul_le_mul_of_nonneg_left (hOrdinary z (hDQ hz)) hA.le)
          change ‖Jt T j.val (ASDAdjoint.coverPoint ν C.chart liftPoint)‖ ≤ A * B at hb'
          rwa [hpLift] at hb'
        · letI : IsEmpty P := not_nonempty_iff.mp hP
          rw [show (μ.restrict W : Measure P) = 0 from Measure.eq_zero_of_isEmpty _]
          exact memLp_measure_zero
      have hLocal (x : M) : ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
          MemLp (Jt T j.val) 2 (μ.restrict ((Subtype.val : P → M) ⁻¹' O)) := by
        by_cases hx : x ∈ Set.range (Completion.surfaceMap disk)
        · obtain ⟨s,rfl⟩ := hx
          exact hAxis s
        · exact hRegular ⟨x,hx⟩
      choose O hO hxO hLip using hLocal
      have hCover : Kc ⊆ ⋃ x : M, O x := fun x _ => Set.mem_iUnion.mpr ⟨x,hxO x⟩
      obtain ⟨t,ht⟩ := hKc.elim_finite_subcover O hO hCover
      let score := fun p : P => ‖Jt T j.val p‖ ^ 2
      have hInt (x : M) : IntegrableOn score ((Subtype.val : P → M) ⁻¹' O x) μ :=
        (memLp_two_iff_integrable_sq_norm (hLip x).aestronglyMeasurable).mp (hLip x)
      have hFinInt : IntegrableOn score
          (⋃ x ∈ t, (Subtype.val : P → M) ⁻¹' O x) μ :=
        integrableOn_finset_iUnion.mpr fun x _ => hInt x
      have hSub : (Subtype.val : P → M) ⁻¹' Kc ⊆
          ⋃ x ∈ t, (Subtype.val : P → M) ⁻¹' O x := by
        intro p hp
        obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (ht hp)
        obtain ⟨hxt,hxp⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hxt,hxp⟩⟩
      have hSupported : Function.support score ⊆ (Subtype.val : P → M) ⁻¹' Kc := by
        intro p hp
        by_contra h
        have hz : Jt T j.val p = 0 :=
          actual_native_weighted_jet_zero_off_closed_support ad g Dref.val b (fun _ => 1)
            T ((Subtype.val : P → M) ⁻¹' Kc) (hKc.isClosed.preimage continuous_subtype_val)
            hZero j.val p h
        exact hp (by simp [score,hz])
      exact (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).mpr
        ((integrableOn_iff_integrable_of_support_subset hSupported).mp (hFinInt.mono_set hSub))
    exact ⟨⟨⟨T,hSmooth,hArg⟩,hOrb⟩,rfl⟩
  run_tac liftM (recordBoundary "SAME_GLOBAL_MEMLP_FROM_FINITE_ACTUAL_AMBIENT_COVER")
  exact hCompactCore

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_full_axis_smooth_scalar_has_its_native_h2_tests_on_every_physical_end_strip :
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  ∀ hGeom : S.GeometryConditions,
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let M := Completion.Ambient disk;
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  (∀ (T : Tensor) (Kc : Set M), IsCompact Kc →
    (∀ q : P, q.val ∉ Kc → T q = 0) →
    CovariantSobolev.SmoothTensor ad T → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T →
    ∃ a : Core, a.val.val = T) ∧
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (time : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val →
      time e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ (e : Bool) (a b : ℝ), 1 < a → a ≤ b →
      ∃ (A B : ℝ) (χA : M → ℝ), 1 < A ∧ A < a ∧ b < B ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χA ∧ HasCompactSupport χA ∧
        tsupport χA ⊆ em e '' {z : cyl | z.2.val ∈ Set.Icc A B} ∧
        (∀ z : cyl, z.2.val ∈ Set.Icc a b → χA (em e z) = 1) ∧
        (∀ s : Completion.Surface disk,
          let C := S.atlas.charts s;
          let U := ASDGeometry.uniformizingSource G ν C.chart;
          let F := ASDGeometry.uniformizingMap G ν C.chart;
          ContDiffOn ℝ ∞ (χA ∘ F) U ∧
          ∀ j : ℤ, Set.EqOn ((χA ∘ F) ∘ ASDAdjoint.deckCoordinates ν j) (χA ∘ F) U) ∧
        ∀ v : Tensor, CovariantSobolev.SmoothTensor ad v →
          ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 v →
          ∃ core : Core,
            core.val.val = (fun q : P => (χA q.val * S.weight q) • v q) ∧
            ∀ (z : cyl) (hz : off e z),
              let q := ASDGeometry.endPoint G e z hz;
              (z.2.val ∉ Set.Icc A B → core.val.val q = 0) ∧
              (z.2.val ∈ Set.Icc a b → core.val.val q = S.weight q • v q)
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref b ad μ hGeom Adj Tan AdjMap TanMap hAdj hTan M Tensor Core
    hInput cyl em off region time hOpen hDisj hRegion hTime e a b' ha hab
  have hReg := hInput.2
  obtain ⟨Λ,_,hΛ,_⟩ :=
    OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column
      S hGeom region time hOpen hDisj hRegion hTime
  let A : ℝ := (1+a)/2
  let B : ℝ := b'+1
  have hA : 1 < A := by dsimp only [A]; linarith
  have hAa : A < a := by dsimp only [A]; linarith
  have hB : b' < B := by dsimp only [B]; linarith
  have hb : 1 < b' := ha.trans_le hab
  let Δ := Real.smoothTransition (a-A)
  have hΔ : 0 < Δ := Real.smoothTransition.pos_of_pos (sub_pos.mpr hAa)
  let χA : M → ℝ := fun x =>
    Real.smoothTransition (Λ e A x / Δ) * (1 - Λ e b' x)
  let D : Set cyl := {z : cyl | z.2.val ∈ Icc A B}
  let Band : Set M := em e '' D
  have hBand : IsCompact Band := by
    let inc : cyl → UnitS3 × ℝ := Prod.map id Subtype.val
    have hInc : Topology.IsEmbedding inc := Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal
    have hIm : inc '' D = (Set.univ : Set UnitS3) ×ˢ Icc A B := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨Set.mem_univ _,hz⟩
      · rintro ⟨_,hx⟩
        exact ⟨(x.1,⟨x.2,(zero_lt_one.trans hA).trans_le hx.1⟩),hx,rfl⟩
    have hD : IsCompact D := hInc.isCompact_iff.mpr (by
      rw [hIm]
      exact isCompact_univ.prod isCompact_Icc)
    have hEnd : Continuous (em e) := by
      cases e
      · exact G.innerOpenEnd_openEmbedding.isEmbedding.continuous
      · exact G.outerOpenEnd_openEmbedding.isEmbedding.continuous
    exact hD.image hEnd
  have hχA : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χA := by
    exact (Real.smoothTransition.contDiff.contMDiff.comp ((hΛ e A hA).1.div_const Δ)).mul
      ((contMDiff_const (c := (1 : ℝ))).sub (hΛ e b' hb).1)
  have hRead (z : cyl) :
      χA (em e z) =
        Real.smoothTransition (Real.smoothTransition (z.2.val-A) / Δ) *
          (1 - Real.smoothTransition (z.2.val-b')) := by
    change Real.smoothTransition (Λ e A (em e z) / Δ) * (1 - Λ e b' (em e z)) = _
    rw [(hΛ e A hA).2.1 z,(hΛ e b' hb).2.1 z]
  have hOn (z : cyl) (hz : z.2.val ∈ Icc a b') : χA (em e z) = 1 := by
    have hFirst : 1 ≤ Real.smoothTransition (z.2.val-A) / Δ :=
      (le_div_iff₀ hΔ).mpr (by simpa only [one_mul,Δ] using
        Real.smoothTransition.monotone (sub_le_sub_right hz.1 A))
    rw [hRead,Real.smoothTransition.one_of_one_le hFirst,
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz.2),sub_zero,mul_one]
  have hOutside (z : cyl) (hz : z.2.val ∉ Icc A B) : χA (em e z) = 0 := by
    rw [hRead]
    by_cases h : A ≤ z.2.val
    · have h' : B < z.2.val := lt_of_not_ge (fun h' => hz ⟨h,h'⟩)
      have hStep : 1 ≤ z.2.val-b' := by dsimp only [B] at h'; linarith
      rw [Real.smoothTransition.one_of_one_le hStep,sub_self,mul_zero]
    · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)),
        zero_div,Real.smoothTransition.zero,zero_mul]
  have hSupport : tsupport χA ⊆ Band := by
    apply closure_minimal _ hBand.isClosed
    intro x hx
    have hLow : x ∈ tsupport (Λ e A) := by
      by_contra h
      have hZero := image_eq_zero_of_notMem_tsupport (f := Λ e A) h
      apply hx
      change Real.smoothTransition (Λ e A x / Δ) * (1 - Λ e b' x) = 0
      rw [hZero,zero_div,Real.smoothTransition.zero,zero_mul]
    obtain ⟨z,_,rfl⟩ := (hΛ e A hA).2.2 hLow
    exact ⟨z,by_contra (fun hz => hx (hOutside z hz)),rfl⟩
  have hχComp : HasCompactSupport χA := hBand.of_isClosed_subset (isClosed_tsupport _) hSupport
  have hLifts (s : Completion.Surface disk) :
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let F := ASDGeometry.uniformizingMap G ν C.chart
      ContDiffOn ℝ ∞ (χA ∘ F) U ∧
      ∀ j : ℤ, EqOn ((χA ∘ F) ∘ ASDAdjoint.deckCoordinates ν j) (χA ∘ F) U := by
    intro C U F
    let O : Set (Model 4) := U ∩ F ⁻¹' (em e '' {p : cyl | 1 < p.2.val})
    let height : Model 4 → ℝ := actualCompletedHeight disk ∘ F
    have hU : IsOpen U := C.uniformizing_open
    have hF : ContinuousOn F U :=
      C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun _ hx => hx)
    have hEndData : IsOpen O ∧ ContDiffOn ℝ ∞ height O := by
      obtain ⟨_,_,hO,hSmooth,_⟩ :=
        OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential.the_same_original_outward_end_time_is_parallel_and_smooth_across_its_axis
          S hGeom s e
      exact ⟨hO,hSmooth⟩
    have hLift (c : ℝ) (hc : 1 < c) : ContDiffOn ℝ ∞ (Λ e c ∘ F) U := by
      have hs : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (t-c)) :=
        Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
      apply profile_smoothOn_cover hU hF hEndData.1 hEndData.2 hs
      · intro x hx
        obtain ⟨p,_,hp⟩ := hx.2
        have htt : height x = p.2.val := by
          change actualCompletedHeight disk (F x) = _
          rw [← hp]
          exact actualCompletedHeight_openEnd disk e p
        change Λ e c (F x) = Real.smoothTransition (height x-c)
        rw [← hp,htt]
        exact (hΛ e c hc).2.1 p
      · intro x hx hw
        obtain ⟨p,hp,he⟩ := (hΛ e c hc).2.2 hw
        exact ⟨hx,⟨p,hc.trans_le hp,he⟩⟩
    refine ⟨?_,?_⟩
    · change ContDiffOn ℝ ∞ (fun x : Model 4 =>
        Real.smoothTransition (Λ e A (F x) / Δ) * (1 - Λ e b' (F x))) U
      exact (Real.smoothTransition.contDiff.comp_contDiffOn ((hLift A hA).div_const Δ)).mul
        ((contDiffOn_const (c := (1 : ℝ))).sub (hLift b' hb))
    · intro j x hx
      exact congrArg χA (C.deck_base j x hx)
  run_tac liftM (recordBoundary "EXACT_TWO_TRANSITIONS_GIVE_CLOSED_PHYSICAL_STRIP_PLATEAU")
  refine ⟨A,B,χA,hA,hAa,hB,hχA,hχComp,hSupport,hOn,hLifts,?_⟩
  obtain ⟨_,hWeight,_,hWeightLift⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e => e = false) hReg
  intro v hv hOrb
  let τ : P → ℝ := fun p => χA p.val * S.weight p
  let T : Tensor := fun p => τ p • v p
  have hχP : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => χA p.val) :=
    hχA.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hTs : CovariantSobolev.SmoothTensor ad T := cutoff_mul_is_smooth S τ v (hχP.mul hWeight) hv
  have hTorb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T := by
    intro s
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let F := ASDGeometry.uniformizingMap G ν C.chart
    obtain ⟨θ,hθ,hθRead,hθDeck⟩ := hOrb s
    obtain ⟨w,hw,hwRead,hwDeck,_,_,_⟩ := hWeightLift s
    obtain ⟨hχLift,hχDeck⟩ := hLifts s
    let wT : Model 4 → ℝ := fun x => χA (F x) * w x
    refine ⟨fun x => wT x • θ x,(hχLift.mul hw).smul hθ,?_,?_⟩
    · intro z y
      let q := ASDAdjoint.coverPoint ν C.chart z
      change wT z.val • θ z.val y = C.fiberIsometry z
        (τ q • v q (fun i => ASDAdjoint.coverTangent ν C.chart z (y i)))
      rw [map_smul, hθRead z y]
      change (χA q.val * w z.val) • _ = (χA q.val * S.weight q) • _
      rw [hwRead z]
    · intro j x hx y
      have hχValue : χA (F (ASDAdjoint.deckCoordinates ν j x)) = χA (F x) := hχDeck j hx
      change wT (ASDAdjoint.deckCoordinates ν j x) •
        θ (ASDAdjoint.deckCoordinates ν j x)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) x (y i)) =
        C.isotropy j (wT x • θ x y)
      simp only [wT,map_smul,hχValue,hwDeck j x hx,hθDeck j x hx y]
      rfl
  have hZero (p : P) (hp : p.val ∉ Band) : T p = 0 := by
    have hz : χA p.val = 0 :=
      image_eq_zero_of_notMem_tsupport (f := χA) (fun h => hp (hSupport h))
    change (χA p.val * S.weight p) • v p = 0
    rw [hz,zero_mul]
    apply ContinuousMultilinearMap.ext
    intro y
    change (0 : ℝ) • v p y = 0
    exact zero_smul ℝ _
  obtain ⟨c,hc⟩ := the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
    S hGeom hAdj hTan T Band hBand hZero hTs hTorb
  refine ⟨c,hc,?_⟩
  intro z hz q
  have hq : q.val = em e z := rfl
  constructor
  · intro hzOut
    rw [hc]
    change (χA q.val * S.weight q) • v q = 0
    rw [hq,hOutside z hzOut,zero_mul]
    apply ContinuousMultilinearMap.ext
    intro y
    change (0 : ℝ) • v q y = 0
    exact zero_smul ℝ _
  · intro hzOn
    rw [hc]
    change (χA q.val * S.weight q) • v q = S.weight q • v q
    rw [hq,hOn z hzOn,one_mul]

run_cmd recordBoundary "EXACT_NATIVE_COMPACT_STRIP_CORE_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
