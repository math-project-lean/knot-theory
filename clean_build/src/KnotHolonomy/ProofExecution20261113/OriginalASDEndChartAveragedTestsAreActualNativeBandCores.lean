import KnotHolonomy.ProofExecution20261113.OriginalASDSameFullAxisScalarDescentsEnterTheMeasuredH2Core
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndChartAveragedTestsAreActualNativeBandCores

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1277:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_fb8fde3afb68_B1277_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


private abbrev CoverModel := Model 4
private abbrev AdjointModel := ASDAdjoint.AdjointModel
private abbrev ScalarTensor :=
  ContinuousMultilinearMap ℝ (fun _ : Fin 0 => CoverModel) AdjointModel
private abbrev DeckGroup :=
  (CoverModel ≃ₗᵢ[ℝ] CoverModel) × (AdjointModel ≃ₗᵢ[ℝ] AdjointModel)

private abbrev packScalar (ψ : CoverModel → AdjointModel) (x : CoverModel) : ScalarTensor :=
  ContinuousMultilinearMap.uncurry0 ℝ CoverModel (ψ x)

private theorem packed_scalar_is_smooth {ψ : CoverModel → AdjointModel}
    (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (packScalar ψ) := by
  let uncurry := ContinuousMultilinearMap.uncurry0 ℝ CoverModel (G' := AdjointModel)
  have hUncurry : IsBoundedLinearMap ℝ uncurry := by
    refine ⟨⟨?_, ?_⟩, ⟨1, zero_lt_one, ?_⟩⟩
    · intro a b
      exact ContinuousMultilinearMap.ext (fun _ => rfl)
    · intro c a
      exact ContinuousMultilinearMap.ext (fun _ => rfl)
    · intro a
      change ‖ContinuousMultilinearMap.uncurry0 ℝ CoverModel a‖ ≤ 1 * ‖a‖
      simp only [ContinuousMultilinearMap.uncurry0_norm, one_mul, le_refl]
  exact hUncurry.contDiff.comp hψ

private theorem packed_scalar_tsupport_subset (ψ : CoverModel → AdjointModel) :
    tsupport (packScalar ψ) ⊆ tsupport ψ := by
  apply closure_minimal ?_ (isClosed_tsupport ψ)
  intro x hx
  by_contra h
  apply hx
  apply ContinuousMultilinearMap.ext
  intro v
  change ψ x = (0 : AdjointModel)
  exact image_eq_zero_of_notMem_tsupport h

private theorem same_average_on_rank_zero_arguments
    (Gamma : Subgroup DeckGroup) [Fintype Gamma]
    (ψ : CoverModel → AdjointModel) (x : CoverModel) (v : Fin 0 → CoverModel) :
    fullCoverTensorDeckAverage 0 Gamma (packScalar ψ) x v =
      (Fintype.card Gamma : ℝ)⁻¹ •
        ∑ h : Gamma, h.val.2 (ψ (h.val.1.symm x)) := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => CoverModel) AdjointModel v
  change ev ((Fintype.card Gamma : ℝ)⁻¹ •
    ∑ h : Gamma, fullCoverTensorDeckTransform 0 h.val (packScalar ψ) x) = _
  rw [map_smul, map_sum]
  congr 1

private theorem actual_average_preserves_compact_support
    (Gamma : Subgroup DeckGroup) [Fintype Gamma] {Q : Set CoverModel}
    (hQ : ∀ h : Gamma, MapsTo (h.val.1 : CoverModel → CoverModel) Q Q)
    (ψ : CoverModel → AdjointModel) (hSupp : tsupport ψ ⊆ Q) :
    tsupport (fullCoverTensorDeckAverage 0 Gamma (packScalar ψ)) ⊆ Q := by
  intro x hx
  obtain ⟨h,z,hz,hzx⟩ := Set.mem_iUnion.mp
    (full_cover_tensor_deck_average_tsupport_subset 0 Gamma (packScalar ψ) hx)
  rw [← hzx]
  exact hQ h (hSupp (packed_scalar_tsupport_subset ψ hz))

run_cmd recordBoundary "SAME_RANK_ZERO_DECK_AVERAGE_VALUE_AND_SUPPORT_CHECKED"

private theorem choose_compact_positive_height_band {X : Type*} [TopologicalSpace X]
    {Q : Set X} (hQ : IsCompact Q) (height : X → ℝ) (hCont : ContinuousOn height Q)
    (hAbove : ∀ x ∈ Q, 1 < height x) :
    ∃ lo hi : ℝ, 1 < lo ∧ lo ≤ hi ∧ (∀ x ∈ Q, height x ∈ Icc lo hi) := by
  by_cases hn : Q.Nonempty
  · obtain ⟨a, ha, hMin⟩ := hQ.exists_isMinOn hn hCont
    obtain ⟨b, hb, hMax⟩ := hQ.exists_isMaxOn hn hCont
    exact ⟨height a, height b, hAbove a ha, hMin hb, fun _ hx => ⟨hMin hx, hMax hx⟩⟩
  · refine ⟨2, 2, by norm_num, le_rfl, ?_⟩
    exact fun x hx => (hn ⟨x, hx⟩).elim

run_cmd recordBoundary "ACTUAL_COMPACT_HEIGHT_EXTREMA_CHECKED"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_averaged_end_chart_tests_descend_to_the_actual_native_band_cores :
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
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
    let V := Model 4;
    let F := ASDGeometry.uniformizingMap G ν C.chart;
    let height := actualCompletedHeight disk;
    let Cf := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ad;
    let off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    ∀ (Q : Set V), IsCompact Q → Q ⊆ U → (∀ x ∈ Q, 1 < height (F x)) →
      IsCompact (F '' Q) ∧
      ∃ lo hi : ℝ, 1 < lo ∧ lo ≤ hi ∧
        (∀ x ∈ Q, height (F x) ∈ Icc lo hi) ∧
        ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
          (∀ h : Gamma, MapsTo (h.val.1 : V → V) Q Q) →
          (∀ k : ℤ, ∃ h : Gamma,
            (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν k x) ∧
            (∀ v : ad, h.val.2 v = C.isotropy k v)) →
          let muQ := (volume : Measure V).restrict Q;
          ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
            ∀ (ψ : V → ad), ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Q →
              let θ := fullCoverTensorDeckAverage 0 Gamma
                (fun x : V => ContinuousMultilinearMap.uncurry0 ℝ V (ψ x));
              ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Q ∧
              (∀ x : V, θ x (0 : Fin 0 → V) =
                (Fintype.card Gamma : ℝ)⁻¹ •
                  ∑ h : Gamma, h.val.2 (ψ (h.val.1.symm x))) ∧
              (∀ (k : ℤ) (x : V) (v : Fin 0 → V),
                θ (ASDAdjoint.deckCoordinates ν k x)
                  (fun j => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) x (v j)) =
                C.isotropy k (θ x v)) ∧
              ∃ a : Core,
                a.val.val = actualOriginalCoverTensorDescend S hGeom s 0 θ ∧
                (∀ q : P, q.val ∉ F '' Q → a.val.val q = 0) ∧
                (∀ q : P, height q.val ∉ Icc lo hi → a.val.val q = 0) ∧
                (∀ z : off, C.fiberIsometry z
                  (a.val.val (ASDAdjoint.coverPoint ν C.chart z) (0 : Fin 0 →
                    TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν C.chart z))) =
                    θ z.val (0 : Fin 0 → V)) ∧
                ∀ j : Fin 3,
                  eLpNorm (CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) a.val.val j.val) 2 μ ≤
                    A * (eLpNorm θ 2 muQ +
                      (∑ i : Fin 4, eLpNorm (fun x => fderiv ℝ θ x (dir i)) 2 muQ) +
                      ∑ i : Fin 4, ∑ k : Fin 4,
                        eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ θ y (dir k)) x (dir i)) 2 muQ)
:= by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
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
  dsimp only
  intro hGeom hAdj hTan s Q hQ hQU hAbove
  let C := S.atlas.charts s
  let F := ASDGeometry.uniformizingMap G ν C.chart
  let height := actualCompletedHeight disk
  have hF : ContinuousOn F Q := fun x hx =>
    (actual_original_uniformizing_map_continuousAt G ν C.chart x (hQU hx)).continuousWithinAt
  have hFQ : IsCompact (F '' Q) := hQ.image_of_continuousOn hF
  obtain ⟨lo,hi,hLo,hLe,hHeight⟩ :=
    choose_compact_positive_height_band hQ (height ∘ F)
      ((actualCompletedHeight_continuous disk).comp_continuousOn hF) hAbove
  run_tac liftM (recordBoundary "SAME_COMPACT_COVER_IMAGE_AND_POSITIVE_PHYSICAL_HEIGHT_BAND")
  obtain ⟨A,hA,hCore⟩ :=
    OriginalASDSameFullAxisScalarDescentsEnterTheMeasuredH2Core.the_actual_smooth_full_axis_scalar_value_has_its_same_native_H2_core_and_norm_bound
      S hGeom hAdj hTan s Q hQ hQU
  run_tac liftM (recordBoundary "SAME_UNIFORM_NATIVE_CORE_BOUND_ON_THE_FIXED_COMPACT")
  refine ⟨hFQ,lo,hi,hLo,hLe,hHeight,?_⟩
  intro Gamma _ hQDeck hDeck
  refine ⟨A,hA,?_⟩
  intro ψ hψ hSupp
  let θ := fullCoverTensorDeckAverage 0 Gamma (packScalar ψ)
  have hSmooth : ContDiff ℝ ∞ θ :=
    full_cover_tensor_deck_average_smooth 0 Gamma (packScalar ψ) (packed_scalar_is_smooth hψ)
  have hQθ : tsupport θ ⊆ Q := actual_average_preserves_compact_support Gamma hQDeck ψ hSupp
  have hComp : HasCompactSupport θ := hQ.of_isClosed_subset (isClosed_tsupport θ) hQθ
  have hScalar (x : CoverModel) :
      θ x (0 : Fin 0 → CoverModel) = (Fintype.card Gamma : ℝ)⁻¹ •
        ∑ h : Gamma, h.val.2 (ψ (h.val.1.symm x)) :=
    same_average_on_rank_zero_arguments Gamma ψ x 0
  have hEquiv (k : ℤ) (x : CoverModel) (v : Fin 0 → CoverModel) :
      θ (ASDAdjoint.deckCoordinates ν k x)
        (fun j => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) x (v j)) =
        C.isotropy k (θ x v) := by
    obtain ⟨d,hBase,hFiber⟩ := hDeck k
    have hArgs : (fun j => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) x (v j)) =
        (fun j => d.val.1 (v j)) := by
      funext j
      exact Fin.elim0 j
    calc
      θ (ASDAdjoint.deckCoordinates ν k x) (fun j => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) x (v j)) =
          θ (d.val.1 x) (fun j => d.val.1 (v j)) := by rw [hBase x, hArgs]
      _ = d.val.2 (θ x v) := full_cover_tensor_deck_average_covariance 0 Gamma (packScalar ψ) d x v
      _ = C.isotropy k (θ x v) := hFiber _
  run_tac liftM (recordBoundary "ACTUAL_AVERAGE_SMOOTH_COMPACT_AND_INTEGER_DECK_EQUIVARIANT")
  obtain ⟨a,ha,hJets⟩ := hCore θ hSmooth hQθ hEquiv
  obtain ⟨_,hZero,_,_,hRead⟩ :=
    OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas.the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas
      S hGeom s θ hSmooth hComp (hQθ.trans hQU) hEquiv
  have hZeroQ (q : P) (hq : q.val ∉ F '' Q) : a.val.val q = 0 := by
    rw [ha]
    exact hZero q (fun hIn => hq (Set.image_mono hQθ hIn))
  have hZeroH (q : P) (hq : height q.val ∉ Icc lo hi) : a.val.val q = 0 := by
    apply hZeroQ q
    rintro ⟨x,hx,hxq⟩
    apply hq
    rw [← hxq]
    exact hHeight x hx
  refine ⟨hSmooth,hComp,hQθ,hScalar,hEquiv,a,ha,hZeroQ,hZeroH,?_,?_⟩
  · intro z
    rw [ha]
    have hArgs : (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart z ((0 : Fin 0 → CoverModel) i)) =
        (0 : Fin 0 → TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν C.chart z)) := by
      funext i
      exact Fin.elim0 i
    have hActual := hRead z (0 : Fin 0 → CoverModel)
    change C.fiberIsometry z
        (actualOriginalCoverTensorDescend S hGeom s 0 θ (ASDAdjoint.coverPoint ν C.chart z)
          (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart z ((0 : Fin 0 → CoverModel) i))) =
      θ z.val (0 : Fin 0 → CoverModel) at hActual
    rw [hArgs] at hActual
    exact hActual
  · intro j
    rw [ha]
    exact hJets j

run_cmd recordBoundary "ORIGINAL_AVERAGED_END_BAND_CORE_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndChartAveragedTestsAreActualNativeBandCores
