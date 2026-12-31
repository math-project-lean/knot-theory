import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndCutoffHasItsExactUniformTranslatedStrips
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1470:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9e4d99ebc5f5_B1470_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev EndSource := UnitS3 × Completion.PositiveTime

private theorem smooth_supported_profile {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] {R Q : Set M} {w height : M → ℝ} {f : ℝ → ℝ}
    (hR : IsOpen R) (hQ : IsClosed Q) (hQR : Q ⊆ R)
    (hf : ContDiff ℝ ∞ f) (hHeight : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ height R)
    (hValue : EqOn w (f ∘ height) R) (hZero : ∀ x ∉ Q, w x = 0) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w := by
  intro x
  by_cases hx : x ∈ Q
  · have hr := hQR hx
    apply ((hf.contMDiff.contMDiffAt : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f (height x)).comp x
      ((hHeight x hr).contMDiffAt (hR.mem_nhds hr))).congr_of_eventuallyEq
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ R := hR.mem_nhds hr
    exact hNear.mono (fun y hy => hValue hy)
  · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ Qᶜ := hQ.isOpen_compl.mem_nhds hx
    exact hNear.mono (fun y hy => hZero y hy)

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Time := Completion.PositiveTime;
  let A := fun m : ℕ => Icc ((3 / 2 : ℝ) + m) (3 + m);
  let B := fun m : ℕ => Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m);
  let Am := fun e m => E e '' {z : UnitS3 × Time | z.2.val ∈ A m};
  let Bm := fun e m => E e '' {z : UnitS3 × Time | z.2.val ∈ B m};
  let height := actualCompletedHeight disk;
  let tr := Real.smoothTransition;
  let cut := fun t : ℝ => Real.sin ((Real.pi / 2) * tr (t - 2));
  let residual := fun t : ℝ => Real.cos ((Real.pi / 2) * tr (t - 2));
  let step := fun t : ℝ => tr (2 * (t - 3 / 2));
  let b := fun (m : ℕ) (t : ℝ) => step (t-m) - step (t-(m+1 : ℕ));
  let c := fun (p : Fin 2) (m : ℕ) (t : ℝ) => cut t ^ (p.val+1) * b m t;
  S.GeometryConditions →
  (∀ e m, IsCompact (Am e m) ∧ IsOpen (Bm e m) ∧ Am e m ⊆ Bm e m) ∧
  ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ) (localCut : Bool → Fin 2 → ℕ → M → ℝ),
    (∀ e, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (endWeight e)) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ bodyWeight ∧ HasCompactSupport bodyWeight ∧
    (∀ e (z : UnitS3 × Time), endWeight e (E e z) = cut z.2.val ∧
      endWeight (!e) (E e z) = 0 ∧ bodyWeight (E e z) = residual z.2.val) ∧
    (∀ x ∉ Set.range (E false) ∪ Set.range (E true), bodyWeight x = 1 ∧ ∀ e, endWeight e x = 0) ∧
    (∀ e p m, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (localCut e p m) ∧
      HasCompactSupport (localCut e p m) ∧ tsupport (localCut e p m) ⊆ Am e m ∧
      (∀ x : M, 0 ≤ localCut e p m x ∧ localCut e p m x ≤ 1) ∧
      (∀ z : UnitS3 × Time, localCut e p m (E e z) = c p m z.2.val) ∧
      (∀ x ∉ Am e m, localCut e p m x = 0)) ∧
    (∀ e p x, HasSum (fun m : ℕ => localCut e p m x) (endWeight e x ^ (p.val+1))) ∧
    (∀ x : M, bodyWeight x ^ 2 +
      (∑' m, localCut false (1 : Fin 2) m x) + (∑' m, localCut true (1 : Fin 2) m x) = 1) ∧
    ∀ (s : Completion.Surface disk) e p m,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let F := ASDGeometry.uniformizingMap G ν C.chart;
      let O := U ∩ F ⁻¹' (E e '' {z : UnitS3 × Time | 1 < z.2.val});
      let lift := (localCut e p m) ∘ F;
      IsOpen O ∧ ContDiffOn ℝ ∞ (height ∘ F) O ∧ ContDiffOn ℝ ∞ lift U ∧
      EqOn lift (c p m ∘ height ∘ F) O ∧
      (∀ z ∈ U, F z ∉ Am e m → lift z = 0) ∧
      ∀ j : ℤ, Set.EqOn (lift ∘ ASDAdjoint.deckCoordinates ν j) lift U := by
  classical
  intro K disk ν omega S G M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E Time A B Am Bm height tr cut residual step b c hGeom
  obtain ⟨hBand,_oldPlateaus⟩ :=
    OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus.the_actual_original_reference_and_translated_end_slabs_have_compact_full_axis_plateaus
      S hGeom
  obtain ⟨hBandTime,_hTranslate,_hTel,hBump,hProfile,hSeries,_hRemaining⟩ :=
    OriginalASDNativeEndCutoffHasItsExactUniformTranslatedStrips.the_same_original_end_cutoff_and_square_have_uniform_translated_strip_partition.{u}
  obtain ⟨_hCut,_hResidual,hCutRange,_hResidualRange,_hLow,_hHigh,_hSupp,_hDerivSupp,_hDerivCompact,
    endWeight,bodyWeight,hEndSmooth,hBodySmooth,hBodyCompact,_hEndRange,_hBodyRange,hAtEnd,
    hOutside,hSquares,_hBodySupp,_hEndSupp,_hOldLift⟩ :=
    OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets.the_same_original_end_and_body_cutoffs_have_actual_full_axis_covariant_jets
      S hGeom
  let R (e : Bool) := Set.range (E e)
  have hEmbed (e : Bool) : Topology.IsOpenEmbedding (E e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have hR (e : Bool) : IsOpen (R e) := (hEmbed e).isOpen_range
  have hHeight (e : Bool) : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ height (R e) :=
    originalSmoothEndHeight% G e
  have hHeightValue (e : Bool) (z : EndSource) : height (E e z) = z.2.val :=
    actualCompletedHeight_openEnd disk e z
  let w (e : Bool) (p : Fin 2) (m : ℕ) (x : M) : ℝ :=
    if x ∈ R e then c p m (height x) else 0
  have hValue (e : Bool) (p : Fin 2) (m : ℕ) (x : M) (hx : x ∈ R e) :
      w e p m x = c p m (height x) := ite_eq_left hx
  have hOnEnd (e : Bool) (p : Fin 2) (m : ℕ) (z : EndSource) :
      w e p m (E e z) = c p m z.2.val := by
    rw [hValue e p m _ (mem_range_self z),hHeightValue]
  have hZero (e : Bool) (p : Fin 2) (m : ℕ) (x : M) (hx : x ∉ Am e m) :
      w e p m x = 0 := by
    by_cases hr : x ∈ R e
    · obtain ⟨z,rfl⟩ := hr
      rw [hOnEnd]
      have hIn : z.2.val ∉ A m := fun hz => hx ⟨z,hz,rfl⟩
      exact image_eq_zero_of_notMem_tsupport
        (fun hz => hIn ((hProfile p m).2.1 hz))
    · exact ite_eq_right hr
  have hSupport (e : Bool) (p : Fin 2) (m : ℕ) : tsupport (w e p m) ⊆ Am e m :=
    closure_minimal (fun x hx => by by_contra hn; exact hx (hZero e p m x hn))
      (hBand e m).1.isClosed
  have hSmooth (e : Bool) (p : Fin 2) (m : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (w e p m) :=
    smooth_supported_profile (hR e) (hBand e m).1.isClosed (image_subset_range _ _)
      (hProfile p m).1 (hHeight e) (fun x hx => hValue e p m x hx) (hZero e p m)
  have hRange (e : Bool) (p : Fin 2) (m : ℕ) (x : M) : 0 ≤ w e p m x ∧ w e p m x ≤ 1 := by
    by_cases hx : x ∈ R e
    · rw [hValue e p m x hx]
      have hc := hCutRange (height x)
      have hb := (hBump m (height x)).2
      change 0 ≤ cut (height x) ^ (p.val+1) * b m (height x) ∧
        cut (height x) ^ (p.val+1) * b m (height x) ≤ 1
      exact ⟨mul_nonneg (pow_nonneg hc.1 _) hb.1,
        (mul_le_of_le_one_left hb.1 (pow_le_one₀ hc.1 hc.2)).trans hb.2⟩
    · change 0 ≤ (if x ∈ R e then c p m (height x) else 0) ∧
        (if x ∈ R e then c p m (height x) else 0) ≤ 1
      rw [ite_eq_right hx]
      exact ⟨le_rfl,zero_le_one⟩
  run_tac liftM (recordBoundary "SAME_COMPACT_AM_AND_LITERAL_SMOOTH_STRIP_PROFILES")

  have hEndZero (e : Bool) (x : M) (hx : x ∉ R e) : endWeight e x = 0 := by
    by_cases ho : x ∈ R (!e)
    · obtain ⟨z,rfl⟩ := ho
      simpa only [Bool.not_not] using (hAtEnd (!e) z).2.1
    · have hUnion : x ∉ Set.range (E false) ∪ Set.range (E true) := by
        intro hm
        rcases hm with hf | ht
        · cases e
          · exact hx hf
          · exact ho hf
        · cases e
          · exact ho ht
          · exact hx ht
      exact (hOutside x hUnion).2 e
  have hSum (e : Bool) (p : Fin 2) (x : M) :
      HasSum (fun m : ℕ => w e p m x) (endWeight e x ^ (p.val+1)) := by
    by_cases hx : x ∈ R e
    · obtain ⟨z,rfl⟩ := hx
      have hEnd : endWeight e (E e z) = cut z.2.val := (hAtEnd e z).1
      rw [hEnd]
      have hFun : (fun m : ℕ => w e p m (E e z)) = (fun m => c p m z.2.val) :=
        funext (fun m => hOnEnd e p m z)
      rw [hFun]
      exact hSeries p z.2.val
    · have hw (m : ℕ) : w e p m x = 0 := ite_eq_right hx
      simpa only [hw,hEndZero e x hx,zero_pow (Nat.succ_ne_zero _)] using
        (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  have hSumSq (x : M) : bodyWeight x ^ 2 +
      (∑' m, w false (1 : Fin 2) m x) + (∑' m, w true (1 : Fin 2) m x) = 1 := by
    rw [(hSum false 1 x).tsum_eq,(hSum true 1 x).tsum_eq]
    exact hSquares x
  run_tac liftM (recordBoundary "EXACT_POINTWISE_SUMS_OF_THE_SAME_END_AND_BODY_WEIGHTS")

  refine ⟨hBand,endWeight,bodyWeight,w,hEndSmooth,hBodySmooth,hBodyCompact,hAtEnd,hOutside,
    ?_,hSum,hSumSq,?_⟩
  · intro e p m
    exact ⟨hSmooth e p m,(hBand e m).1.of_isClosed_subset (isClosed_tsupport _) (hSupport e p m),
      hSupport e p m,hRange e p m,hOnEnd e p m,hZero e p m⟩
  · intro s e p m C U F O lift
    have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
    have hF : ContinuousOn F U :=
      C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun _ hx => hx)
    obtain ⟨_gc,_hMetric,hO,hTime,_hDeck,_hTimeJets⟩ :=
      OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential.the_same_original_outward_end_time_is_parallel_and_smooth_across_its_axis
        S hGeom s e
    have hOpenO : IsOpen O := hO
    have hTimeO : ContDiffOn ℝ ∞ (height ∘ F) O := hTime
    have hEq : EqOn lift (c p m ∘ height ∘ F) O := by
      intro x hx
      obtain ⟨z,_,hz⟩ := hx.2
      exact hValue e p m (F x) ⟨z,hz⟩
    have hNear (x : Model 4) (hx : x ∈ U) (hq : F x ∈ Am e m) : x ∈ O := by
      obtain ⟨z,hz,he⟩ := hq
      exact ⟨hx,z,(hBandTime m).2.2 ((hBandTime m).2.1 hz),he⟩
    refine ⟨hOpenO,hTimeO,?_,hEq,fun z _ hz => hZero e p m (F z) hz,?_⟩
    · intro x hx
      apply ContDiffAt.contDiffWithinAt
      by_cases hq : F x ∈ Am e m
      · have hxo := hNear x hx hq
        apply (((hProfile p m).1.comp_contDiffOn hTimeO x hxo).contDiffAt
          (hOpenO.mem_nhds hxo)).congr_of_eventuallyEq
        have hGerm : ∀ᶠ y in 𝓝 x, y ∈ O := hOpenO.mem_nhds hxo
        exact hGerm.mono (fun y hy => hEq hy)
      · have hW : IsOpen (U ∩ F ⁻¹' (Am e m)ᶜ) :=
          hF.isOpen_inter_preimage hU (hBand e m).1.isClosed.isOpen_compl
        apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        filter_upwards [hW.mem_nhds ⟨hx,hq⟩] with y hy
        exact hZero e p m (F y) hy.2
    · intro j x hx
      exact congrArg (w e p m) (C.deck_base j x hx)

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs
