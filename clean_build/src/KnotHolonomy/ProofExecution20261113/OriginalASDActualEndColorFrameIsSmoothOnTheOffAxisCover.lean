import KnotHolonomy.ProofExecution20261113.OriginalASDEndColorsReadTheSameWeightedFullCoverFibers
import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisEndHasItsActualSmoothTimeFirstChartTransition

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualEndColorFrameIsSmoothOnTheOffAxisCover

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1292:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_aaf437605598_B1292_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev packZero (f : Model 4 → ASDAdjoint.AdjointModel) :
    Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ASDAdjoint.AdjointModel :=
  (sameFreeFrame% "packZero") f

set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_native_end_color_frame_is_a_smooth_operator_on_the_actual_off_axis_cover :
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
  let ad := ASDAdjoint.AdjointModel;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  ∀ hGeom : S.GeometryConditions,
  ∀ (s : Completion.Surface disk) (basePoint : P) (side : Bool),
    let V := Model 4;
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z;
    let e := originalComplementAdaptedChart G C.chart basePoint;
    let ρ := fun x : V => ENNReal.ofReal (originalConeVolumeDensity ν (S.metricData.surfaceMetrics s) x);
    ∀ (R : Set P), IsOpen R →
      (∀ q ∈ R, ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
      let W := {x : V | ∃ z : Z, z.val = x ∧ pc z ∈ R};
      IsOpen W ∧
      ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
        (∀ h : Gamma, MapsTo (h.val.1 : V → V) U U) →
        let Actual := fun (h : Gamma) (k : ℤ) =>
          (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν k x) ∧
          (∀ v : ad, h.val.2 v = C.isotropy k v);
        (∀ h : Gamma, ∃ k : ℤ, Actual h k) →
        (∀ k : ℤ, ∃ h : Gamma, Actual h k) →
        (∀ (z : Z) (h : Gamma), h.val.1 z.val = z.val → h = 1) →
        ∃ A : V → Color →L[ℝ] ad,
          ContDiffOn ℝ ∞ A W ∧
          (∀ x ∈ W, ∃ E : Color ≃ₗᵢ[ℝ] ad, A x = E.toContinuousLinearMap) ∧
          ∀ (z : Z), pc z ∈ R → ∀ (a : ASDAdjoint.Fiber E (pc z)),
            A z.val (idColor (originalActualAdjointEndCoefficient E side (pc z) a)) =
              C.fiberIsometry z a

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
  intro E ad Color idColor hGeom s basePoint side V C U Z pc e ρ R hR hEnd W
  let F := ASDGeometry.uniformizingMap G ν C.chart
  let pcTotal (x : V) : P := if hx : x ∈ Z then pc ⟨x, hx⟩ else basePoint
  have hPCValue (z : Z) : pcTotal z.val = pc z := dite_eq_left z.property
  have hOpenZ : IsOpen Z := original_off_axis_source_isOpen G ν C.chart
  have hPCAt (x : V) (hx : x ∈ Z) :
      ContMDiffAt 𝓘(ℝ,V) (𝓡 4) ∞ pcTotal x := by
    have hn : ASDGeometry.normalProjection x ≠ 0 :=
      ((Set.ext_iff.mp (original_off_axis_source_eq ν C.chart) x).mp hx).2
    have hF : ContMDiffAt 𝓘(ℝ,V) (𝓡 4) ∞ F x :=
      ASDGeometry.uniformizingMap_contMDiffAt G ν C.chart hx.1 hn
    refine (ContMDiffAt.subtypeVal_comp_iff (I := 𝓘(ℝ,V)) (I' := (𝓡 4))
      G.complementOpen pcTotal x).mp (hF.congr_of_eventuallyEq ?_)
    filter_upwards [hOpenZ.mem_nhds hx] with y hy
    exact congrArg (Subtype.val : P → Completion.Ambient disk) (hPCValue ⟨y, hy⟩)
  have hW : W = Z ∩ pcTotal ⁻¹' R := by
    ext x
    constructor
    · rintro ⟨z, rfl, hz⟩
      refine ⟨z.property, ?_⟩
      change pcTotal z.val ∈ R
      exact (hPCValue z).symm ▸ hz
    · rintro ⟨hx, hRx⟩
      refine ⟨⟨x, hx⟩, rfl, ?_⟩
      exact (hPCValue ⟨x, hx⟩) ▸ (show pcTotal x ∈ R from hRx)
  have hPCCont : ContinuousOn pcTotal Z := fun x hx => (hPCAt x hx).continuousAt.continuousWithinAt
  have hOpenW : IsOpen W := by
    rw [hW]
    exact hPCCont.isOpen_inter_preimage hOpenZ hR
  refine ⟨hOpenW, ?_⟩
  intro Gamma instGamma hMaps Actual hFromDeck hToDeck hFree
  let ZR := {z : Z // pc z ∈ R}
  let lift (x : V) (hx : x ∈ W) : ZR :=
    let hz := (hW ▸ hx).1
    ⟨⟨x, hz⟩, (hPCValue ⟨x, hz⟩) ▸ (hW ▸ hx).2⟩
  have hLiftPC (x : V) (hx : x ∈ W) : pc (lift x hx).val = pcTotal x :=
    (hPCValue (lift x hx).val).symm
  have hMeasured :=
    OriginalASDEndColorsReadTheSameWeightedFullCoverFibers.the_same_actual_end_colors_pull_back_with_the_original_cover_density
      S hGeom s basePoint side R hR hEnd
  have hBuild := hMeasured.2
  obtain ⟨L, hExact, _, _⟩ := @hBuild Gamma instGamma hMaps hFromDeck hToDeck hFree
  let A (x : V) : Color →L[ℝ] ad :=
    if hx : x ∈ W then (L (lift x hx)).toContinuousLinearMap else 0
  let inv (x : V) : ad →L[ℝ] Color :=
    if hx : x ∈ W then (L (lift x hx)).symm.toContinuousLinearMap else 0
  run_tac liftM (recordBoundary "SAME_ACTUAL_OFF_AXIS_OPEN_SET_AND_B1278_SELECTED_FIBER_READ")
  have hBase (q : P) (hq : q ∈ R) :
      q.val ∈ (if side then E.outer else E.inner).baseSet := by
    obtain ⟨z, hz, _, rfl⟩ := hEnd q hq
    let ep : UnitS3 × Completion.EndTime := (z.1, Completion.positiveTimeToEndTime z.2)
    cases side
    · exact E.inner_end ⟨ep, rfl⟩
    · exact E.outer_end ⟨ep, rfl⟩
  have hInvColumns (v : ad) : ContDiffOn ℝ ∞ (fun x => inv x v) W := by
    intro x hx
    let z := lift x hx
    have hxZ : x ∈ Z := (hW ▸ hx).1
    obtain ⟨θ, hθ, hθC, hθU, hFixed, hGerm⟩ :=
      (sameFreeFrame% "free_germ_test") U C.uniformizing_open hMaps
        (fun _ : V => v) contDiff_const x hxZ.1 (hFree z.val)
    have hPackedDeck (k : ℤ) (y : V) (vs : Fin 0 → V) :
        packZero θ (ASDAdjoint.deckCoordinates ν k y)
            (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) y (vs o)) =
          C.isotropy k (packZero θ y vs) := by
      obtain ⟨g, hgBase, hgFiber⟩ := hToDeck k
      have he := congrFun (hFixed g) (g.val.1 y)
      change g.val.2 (θ (g.val.1.symm (g.val.1 y))) = θ (g.val.1 y) at he
      rw [g.val.1.symm_apply_apply, hgBase, hgFiber] at he
      exact he.symm
    have hPackS : tsupport (packZero θ) ⊆ tsupport θ := (sameFreeFrame% "pack_support") θ
    have hPackedC : HasCompactSupport (packZero θ) :=
      hθC.of_isClosed_subset (isClosed_tsupport _) hPackS
    let T := actualOriginalCoverTensorDescend S hGeom s 0 (packZero θ)
    obtain ⟨_, _, hTS, _, hTValue⟩ :=
      OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas.the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas
        S hGeom s (packZero θ) ((sameFreeFrame% "pack_smooth") hθ) hPackedC
          (hPackS.trans hθU) hPackedDeck
    let σ : ASDAdjoint.Section E := fun q => T q 0
    have hσ : ASDAdjoint.SmoothSection E S.adjoint σ :=
      original_smooth_scalar_tensor_has_smooth_native_section E S.adjoint T hTS
    have hThetaRead (y : Z) : C.fiberIsometry y (σ (pc y)) = θ y.val := by
      have h := hTValue y (0 : Fin 0 → V)
      have he : (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart y ((0 : Fin 0 → V) i)) = 0 :=
        Subsingleton.elim _ _
      rw [he] at h
      exact h
    let readCoef (q : P) : Color := idColor (originalActualAdjointEndCoefficient E side q (σ q))
    let cRead : V → Color := readCoef ∘ pcTotal
    have hCoef := original_actual_adjoint_end_coefficient_smooth
      E S.adjoint side σ hσ (pcTotal x) (hBase (pcTotal x) (hW ▸ hx).2)
    have hCRead : ContDiffAt ℝ ∞ cRead x := by
      let convert : ad →L[ℝ] Color := idColor.toContinuousLinearMap
      exact (convert.contDiff.contMDiff.contMDiffAt.comp x (hCoef.comp x (hPCAt x hxZ))).contDiffAt
    refine (hCRead.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hGerm, hOpenW.mem_nhds hx] with y hy hyW
    rw [show inv y = (L (lift y hyW)).symm.toContinuousLinearMap from dite_eq_left hyW]
    apply (L (lift y hyW)).injective
    change L (lift y hyW) ((L (lift y hyW)).symm v) = L (lift y hyW) (cRead y)
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hRead : L (lift y hyW) (readCoef (pc (lift y hyW).val)) = θ y :=
      (hExact (lift y hyW) (σ (pc (lift y hyW).val))).trans (hThetaRead (lift y hyW).val)
    have hCoefEq : readCoef (pc (lift y hyW).val) = cRead y :=
      congrArg readCoef (hLiftPC y hyW)
    exact (hRead.trans hy).symm.trans (congrArg (L (lift y hyW)) hCoefEq)
  run_tac liftM (recordBoundary "INVERSE_FIBER_COLUMNS_SMOOTH_FROM_THE_SAME_ACTUAL_DECK_GERMS")
  have hForwardAdjoint (x : V) (hx : x ∈ W) : A x = (inv x).adjoint := by
    rw [show inv x = (L (lift x hx)).symm.toContinuousLinearMap from dite_eq_left hx]
    exact (show A x = (L (lift x hx)).toContinuousLinearMap from dite_eq_left hx).trans
      ((L (lift x hx)).symm.adjoint_eq_symm).symm
  have hForward : ContDiffOn ℝ ∞ A W := contDiffOn_clm_apply.mpr fun c => by
    let b := stdOrthonormalBasis ℝ ad
    have hSum : ContDiffOn ℝ ∞ (fun x => ∑ i, inner ℝ (inv x (b i)) c • b i) W :=
      ContDiffOn.sum fun i _ => ((hInvColumns (b i)).inner ℝ contDiffOn_const).smul contDiffOn_const
    refine hSum.congr fun x hx => ?_
    calc
      A x c = ∑ i, inner ℝ (b i) (A x c) • b i := (b.sum_repr' _).symm
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hForwardAdjoint x hx, ContinuousLinearMap.adjoint_inner_right]
  refine ⟨A, hForward, ?_, ?_⟩
  · intro x hx
    exact ⟨L (lift x hx), dite_eq_left hx⟩
  · intro z hz a
    have hx : z.val ∈ W := ⟨z, rfl, hz⟩
    have hl : lift z.val hx = (⟨z, hz⟩ : ZR) := Subtype.ext (Subtype.ext rfl)
    rw [show A z.val = (L (lift z.val hx)).toContinuousLinearMap from dite_eq_left hx, hl]
    exact hExact ⟨z, hz⟩ a
  run_tac liftM (recordBoundary "SAME_FORWARD_NATIVE_FIBER_VALUE_FROM_THE_REAL_ADJOINT")

run_cmd recordBoundary "DECLARATION_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualEndColorFrameIsSmoothOnTheOffAxisCover

set_option linter.unusedVariables false
