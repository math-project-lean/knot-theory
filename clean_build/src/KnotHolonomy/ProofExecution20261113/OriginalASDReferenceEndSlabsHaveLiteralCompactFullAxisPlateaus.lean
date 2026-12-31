import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndCutoffHasItsExactUniformTranslatedStrips
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1330:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0f404867199a_B1330_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev EndSource := UnitS3 × Completion.PositiveTime

private abbrev profile (t : ℝ) : ℝ :=
  Real.smoothTransition (8 * (t - 11 / 8)) *
    Real.smoothTransition (8 * (25 / 8 - t))

private theorem profile_smooth : ContDiff ℝ ∞ profile := by
  unfold profile
  fun_prop

private theorem profile_range (t : ℝ) : profile t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

private theorem profile_one {t : ℝ} (ht : t ∈ Icc (3 / 2 : ℝ) 3) : profile t = 1 := by
  have h₁ : 1 ≤ 8 * (t - 11 / 8) := by linarith [ht.1]
  have h₂ : 1 ≤ 8 * (25 / 8 - t) := by linarith [ht.2]
  simp only [profile, Real.smoothTransition.one_of_one_le h₁,
    Real.smoothTransition.one_of_one_le h₂, one_mul]

private theorem profile_zero {t : ℝ} (ht : t ∉ Icc (11 / 8 : ℝ) (25 / 8)) : profile t = 0 := by
  by_cases h : (11 / 8 : ℝ) ≤ t
  · have h₂ : 8 * (25 / 8 - t) ≤ 0 := by linarith [lt_of_not_ge (fun k => ht ⟨h, k⟩)]
    simp only [profile, Real.smoothTransition.zero_of_nonpos h₂, mul_zero]
  · have h₁ : 8 * (t - 11 / 8) ≤ 0 := by linarith [lt_of_not_ge h]
    simp only [profile, Real.smoothTransition.zero_of_nonpos h₁, zero_mul]

private theorem compact_end_band {a b : ℝ} (ha : 0 < a) :
    IsCompact {z : EndSource | z.2.val ∈ Icc a b} := by
  have hSphere : IsCompact (univ : Set UnitS3) := by
    rw [Subtype.isCompact_iff, Set.image_univ, Subtype.range_coe]
    exact isCompact_sphere _ _
  have hIcc : Icc a b ⊆ Set.range (Subtype.val : Completion.PositiveTime → ℝ) := by
    intro t ht
    exact ⟨⟨t, ha.trans_le ht.1⟩, rfl⟩
  have hTime : IsCompact {t : Completion.PositiveTime | t.val ∈ Icc a b} :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' isCompact_Icc hIcc
  change IsCompact (Prod.snd ⁻¹' {t : Completion.PositiveTime | t.val ∈ Icc a b} : Set EndSource)
  rw [← Set.univ_prod]
  exact hSphere.prod hTime

run_cmd recordBoundary "PROFILE_AND_COMPACT_TIME_BANDS"

-- The pinned B1198 proof establishes smoothness of this literal ambient height
-- by the inverse of the original positive-end immersion.
elab "originalSmoothEndHeight%" : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str "completed_height_smooth_on_original_end")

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

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_original_reference_and_translated_end_slabs_have_compact_full_axis_plateaus :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let P := ASDGeometry.Complement G;
  let Time := Completion.PositiveTime;
  let A := fun m : ℕ => Icc ((3 / 2 : ℝ) + m) (3 + m);
  let B := fun m : ℕ => Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m);
  let Am := fun e m => E e '' {z : UnitS3 × Time | z.2.val ∈ A m};
  let Bm := fun e m => E e '' {z : UnitS3 × Time | z.2.val ∈ B m};
  let σ := fun t : ℝ => Real.smoothTransition (8 * (t - 11 / 8)) *
    Real.smoothTransition (8 * (25 / 8 - t));
  S.GeometryConditions →
  (∀ e m, IsCompact (Am e m) ∧ IsOpen (Bm e m) ∧ Am e m ⊆ Bm e m) ∧
  ∃ χ : Bool → ℕ → M → ℝ,
    (∀ e m, Continuous (χ e m) ∧ HasCompactSupport (χ e m) ∧
      tsupport (χ e m) ⊆ Bm e m ∧ (∀ x : M, χ e m x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Am e m, χ e m x = 1) ∧
      (∀ z : UnitS3 × Time, χ e m (E e z) = σ (z.2.val - m)) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => χ e m q.val)) ∧
    ∀ (s : Completion.Surface disk) e m,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let F := ASDGeometry.uniformizingMap G ν C.chart;
      ContDiffOn ℝ ∞ ((χ e m) ∘ F) U ∧
      ∀ j : ℤ, Set.EqOn (((χ e m) ∘ F) ∘ ASDAdjoint.deckCoordinates ν j)
        ((χ e m) ∘ F) U := by
  classical
  intro K disk ν omega S G M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E P Time A B Am Bm σ hGeom
  let R (e : Bool) := Set.range (E e)
  let height : M → ℝ := actualCompletedHeight disk
  have hEmbed (e : Bool) : Topology.IsOpenEmbedding (E e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have hR (e : Bool) : IsOpen (R e) := (hEmbed e).isOpen_range
  have hHeight (e : Bool) : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ height (R e) :=
    originalSmoothEndHeight% G e
  have hHeightValue (e : Bool) (z : EndSource) : height (E e z) = z.2.val :=
    actualCompletedHeight_openEnd disk e z
  have hBand := OriginalASDNativeEndCutoffHasItsExactUniformTranslatedStrips.the_same_original_end_cutoff_and_square_have_uniform_translated_strip_partition.{u}
  have hBandSubset (m : ℕ) : A m ⊆ B m ∧ B m ⊆ Ioi 1 := (hBand.1 m).2
  have hMainBand (e : Bool) (m : ℕ) : IsCompact (Am e m) ∧ IsOpen (Bm e m) ∧ Am e m ⊆ Bm e m := by
    refine ⟨?_, ?_, Set.image_mono (fun _ hz => (hBandSubset m).1 hz)⟩
    · exact (compact_end_band (by
        linarith [Nat.cast_nonneg (α := ℝ) m] : (0 : ℝ) < 3 / 2 + m)).image (hEmbed e).continuous
    · exact (hEmbed e).isOpenMap _
        (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))
  refine ⟨hMainBand, ?_⟩
  let Q (e : Bool) (m : ℕ) : Set M :=
    E e '' {z : EndSource | z.2.val ∈ Icc ((11 / 8 : ℝ) + m) (25 / 8 + m)}
  have hQ (e : Bool) (m : ℕ) : IsCompact (Q e m) :=
    (compact_end_band (by
      linarith [Nat.cast_nonneg (α := ℝ) m] : (0 : ℝ) < 11 / 8 + m)).image (hEmbed e).continuous
  have hQR (e : Bool) (m : ℕ) : Q e m ⊆ R e := image_subset_range _ _
  have hQB (e : Bool) (m : ℕ) : Q e m ⊆ Bm e m := by
    apply Set.image_mono
    intro z hz
    change ((11 / 8 : ℝ) + m ≤ z.2.val ∧ z.2.val ≤ 25 / 8 + m) at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let w (e : Bool) (m : ℕ) (x : M) : ℝ :=
    if x ∈ R e then σ (height x - m) else 0
  have hValue (e : Bool) (m : ℕ) (x : M) (hx : x ∈ R e) :
      w e m x = σ (height x - m) := ite_eq_left hx
  have hOnEnd (e : Bool) (m : ℕ) (z : EndSource) : w e m (E e z) = σ (z.2.val - m) := by
    rw [hValue e m _ (mem_range_self z), hHeightValue]
  have hZero (e : Bool) (m : ℕ) (x : M) (hx : x ∉ Q e m) : w e m x = 0 := by
    by_cases hr : x ∈ R e
    · obtain ⟨z, rfl⟩ := hr
      rw [hOnEnd]
      apply profile_zero
      intro hz
      exact hx ⟨z, ⟨by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩
    · exact ite_eq_right hr
  have hSupp (e : Bool) (m : ℕ) : tsupport (w e m) ⊆ Q e m :=
    closure_minimal (fun x hx => by by_contra hn; exact hx (hZero e m x hn)) (hQ e m).isClosed
  have hProfile (m : ℕ) : ContDiff ℝ ∞ (fun t => σ (t - m)) :=
    profile_smooth.comp (contDiff_id.sub contDiff_const)
  have hSmooth (e : Bool) (m : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (w e m) :=
    smooth_supported_profile (hR e) (hQ e m).isClosed (hQR e m)
      (hProfile m) (hHeight e) (fun _ hx => hValue e m _ hx) (hZero e m)
  have hRange (e : Bool) (m : ℕ) (x : M) : w e m x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ R e
    · rw [hValue e m x hx]
      exact profile_range _
    · change (if x ∈ R e then σ (height x - m) else 0) ∈ _
      rw [ite_eq_right hx]
      exact ⟨le_rfl, zero_le_one⟩
  have hOne (e : Bool) (m : ℕ) (x : M) (hx : x ∈ Am e m) : w e m x = 1 := by
    obtain ⟨z, hz, rfl⟩ := hx
    rw [hOnEnd]
    exact profile_one ⟨by linarith [hz.1], by linarith [hz.2]⟩
  run_tac liftM (recordBoundary "ACTUAL_COMPACT_PHYSICAL_PLATEAUS")
  refine ⟨w, fun e m => ⟨(hSmooth e m).continuous,
    (hQ e m).of_isClosed_subset (isClosed_tsupport _) (hSupp e m),
    (hSupp e m).trans (hQB e m), hRange e m, hOne e m, hOnEnd e m,
    (hSmooth e m).comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))⟩, ?_⟩
  intro s e m C U F
  let O : Set (Model 4) := U ∩ F ⁻¹' (E e '' {p : EndSource | 1 < p.2.val})
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  have hF : ContinuousOn F U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hx => hx)
  obtain ⟨_, _, hO, hTime, _, _⟩ :=
    OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential.the_same_original_outward_end_time_is_parallel_and_smooth_across_its_axis S hGeom s e
  have hOpenO : IsOpen O := hO
  have hTimeO : ContDiffOn ℝ ∞ (height ∘ F) O := hTime
  have hEq : EqOn (w e m ∘ F) ((fun t => σ (t - m)) ∘ (height ∘ F)) O := by
    intro x hx
    obtain ⟨z, _, hz⟩ := hx.2
    exact hValue e m (F x) ⟨z, hz⟩
  have hNear (x : Model 4) (hx : x ∈ U) (hq : F x ∈ Q e m) : x ∈ O := by
    obtain ⟨z, hz, heq⟩ := hQB e m hq
    exact ⟨hx, z, (hBandSubset m).2 hz, heq⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    by_cases hq : F x ∈ Q e m
    · have hxo := hNear x hx hq
      apply ((hProfile m).comp_contDiffOn hTimeO x hxo).contDiffAt
        (hOpenO.mem_nhds hxo) |>.congr_of_eventuallyEq
      have hGerm : ∀ᶠ y in 𝓝 x, y ∈ O := hOpenO.mem_nhds hxo
      exact hGerm.mono (fun y hy => hEq hy)
    · have hW : IsOpen (U ∩ F ⁻¹' (Q e m)ᶜ) :=
        hF.isOpen_inter_preimage hU (hQ e m).isClosed.isOpen_compl
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hW.mem_nhds ⟨hx, hq⟩] with y hy
      exact hZero e m (F y) hy.2
  · intro j x hx
    exact congrArg (w e m) (C.deck_base j x hx)
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus
