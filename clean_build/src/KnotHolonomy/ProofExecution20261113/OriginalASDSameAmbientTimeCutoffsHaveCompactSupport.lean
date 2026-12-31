import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameAmbientTimeCutoffsHaveCompactSupport

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1061:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6e48d670d5fe_B1061_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

private def boundaryOnSide {K : Representative} (disk : ImmersedDisk K) (e : Bool)
    (x : UnitS3) : Completion.AmbientBoundary disk :=
  if e then Completion.outerBoundary disk x else Completion.innerBoundary disk x

private def positiveEndPair {K : Representative} (disk : ImmersedDisk K) (e : Bool)
    (z : UnitS3 × Completion.PositiveTime) :
      Completion.AmbientBoundary disk × Completion.EndTime :=
  (boundaryOnSide disk e z.1, Completion.positiveTimeToEndTime z.2)

private theorem openEndMap_eq_endPair {K : Representative} (disk : ImmersedDisk K)
    (e : Bool) (z : UnitS3 × Completion.PositiveTime) :
    ASDGeometry.openEndMap (d := disk) e z = Completion.ambientEnd disk (positiveEndPair disk e z) := by
  cases e <;> rfl

private theorem ambientBoundary_has_side {K : Representative} (disk : ImmersedDisk K)
    (p : Completion.AmbientBoundary disk) : ∃ e x, boundaryOnSide disk e x = p := by
  have hp : p.val ∈ (𝓡∂ 4).boundary (GlobalBlowup disk) := p.property
  rw [global_boundary_collar_ends disk] at hp
  obtain ⟨x, hx⟩ | ⟨x, hx⟩ := hp
  · exact ⟨true, x, Subtype.ext hx⟩
  · exact ⟨false, x, Subtype.ext hx⟩

private theorem opposite_positive_end_maps_ne {K : Representative} (disk : ImmersedDisk K)
    (z w : UnitS3 × Completion.PositiveTime) :
    ASDGeometry.openEndMap (d := disk) true z ≠ ASDGeometry.openEndMap (d := disk) false w := by
  intro heq
  rw [openEndMap_eq_endPair, openEndMap_eq_endPair] at heq
  have hp := positiveEnd_class_unique (Completion.AmbientBoundary disk)
    (positiveEndPair disk true z) (show 0 < z.2.val from z.2.property)
    (Sum.inr (positiveEndPair disk false w)) heq
  have hCollar := congrArg (fun p : Completion.AmbientBoundary disk × Completion.EndTime => p.1.val)
    (Sum.inr.inj hp)
  exact Set.disjoint_left.mp (global_collar_ranges_disjoint disk)
    ⟨(z.1, globalCollarTimeZero disk), rfl⟩
    ⟨(w.1, globalCollarTimeZero disk), hCollar⟩

private theorem compact_actual_end_band {K : Representative} (disk : ImmersedDisk K) (b : ℝ) :
    IsCompact (range (Completion.ambientCore disk) ∪
      Completion.ambientEnd disk '' {p : Completion.AmbientBoundary disk × Completion.EndTime |
        p.2.val ≤ b}) := by
  let _ : CompactSpace (GlobalBlowup disk) := globalBlowup_compactSpace disk
  have hCore : IsCompact (range (Completion.ambientCore disk)) :=
    isCompact_range (Completion.core_continuous (Completion.AmbientBoundary disk))
  have hClosed : IsClosed (Completion.AmbientBoundary disk) :=
    (𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)
  let _ : CompactSpace (Completion.AmbientBoundary disk) := isCompact_iff_compactSpace.mp hClosed.isCompact
  have hTime : IsCompact {t : Completion.EndTime | t.val ≤ b} := by
    have ht := (isClosed_Ici (a := (0 : ℝ))).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_Icc (a := (0 : ℝ)) (b := b))
    convert ht using 1
    ext t
    exact ⟨fun h => ⟨t.property, h⟩, fun h => h.2⟩
  apply hCore.union
  have hProd : IsCompact {p : Completion.AmbientBoundary disk × Completion.EndTime | p.2.val ≤ b} := by
    change IsCompact
      ((Prod.snd : Completion.AmbientBoundary disk × Completion.EndTime → Completion.EndTime) ⁻¹'
        {t : Completion.EndTime | t.val ≤ b})
    rw [← Set.univ_prod]
    exact isCompact_univ.prod hTime
  exact hProd.image (Completion.endMap_continuous (Completion.AmbientBoundary disk))

run_cmd recordBoundary "ORIGINAL_POSITIVE_END_GEOMETRY_AND_COMPACTNESS"

theorem the_same_two_original_ambient_time_profiles_give_a_smooth_compact_cutoff :
∀ {K : Representative} (disk : ImmersedDisk K) (G : Completion.Geometry disk),
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let P := Completion.Ambient disk;
  let Z := UnitS3 × Completion.PositiveTime;
  let endMap := ASDGeometry.openEndMap (d := disk);
  ∀ (a : ℝ), 1 < a →
    ∀ Λ : Bool → P → ℝ,
      (∀ e, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (Λ e) ∧
        (∀ (z : Z), Λ e (endMap e z) = Real.smoothTransition (z.2.val - a)) ∧
        tsupport (Λ e) ⊆ endMap e '' {z : Z | a ≤ z.2.val}) →
      let χA : P → ℝ := fun q => 1 - Λ false q - Λ true q;
      let C : Set P := range (Completion.ambientCore disk) ∪
        Completion.ambientEnd disk '' {z : Completion.AmbientBoundary disk × Completion.EndTime |
          z.2.val ≤ a + 1};
      IsCompact C ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χA ∧
        HasCompactSupport χA ∧ tsupport χA ⊆ C ∧
        (∀ e (z : Z), endMap e z ∈ C ↔ z.2.val ≤ a + 1)
:= by
  intro K disk G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  dsimp only
  intro a ha Λ hΛ
  let P := Completion.Ambient disk
  let Z := UnitS3 × Completion.PositiveTime
  let endMap := ASDGeometry.openEndMap (d := disk)
  let χA : P → ℝ := fun q => 1 - Λ false q - Λ true q
  let C : Set P := range (Completion.ambientCore disk) ∪
    Completion.ambientEnd disk '' {z : Completion.AmbientBoundary disk × Completion.EndTime |
      z.2.val ≤ a + 1}
  have hCompact : IsCompact C := compact_actual_end_band disk (a + 1)
  have hSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χA := by
    change ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => 1 - Λ false q - Λ true q)
    exact ((contMDiff_const (c := (1 : ℝ))).sub (hΛ false).1).sub (hΛ true).1
  have hBand (e : Bool) (z : Z) : endMap e z ∈ C ↔ z.2.val ≤ a + 1 := by
    rw [show endMap e z = Completion.ambientEnd disk (positiveEndPair disk e z)
      from openEndMap_eq_endPair disk e z]
    constructor
    · rintro (⟨p, hp⟩ | ⟨p, hp, heq⟩)
      · have h := positiveEnd_class_unique (Completion.AmbientBoundary disk)
          (positiveEndPair disk e z) (show 0 < z.2.val from z.2.property) (Sum.inl p) hp.symm
        cases h
      · have h := positiveEnd_class_unique (Completion.AmbientBoundary disk)
          (positiveEndPair disk e z) (show 0 < z.2.val from z.2.property) (Sum.inr p) heq.symm
        have ht := congrArg (fun q : Completion.AmbientBoundary disk × Completion.EndTime => q.2.val)
          (Sum.inr.inj h)
        exact ht ▸ hp
    · intro hz
      exact Or.inr ⟨positiveEndPair disk e z, hz, rfl⟩
  have hOutside (q : P) (hq : q ∉ C) : ∃ (e : Bool) (z : Z), endMap e z = q ∧ a + 1 < z.2.val := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    cases p with
    | inl p => exact False.elim (hq (Or.inl ⟨p, rfl⟩))
    | inr p =>
      have hp : a + 1 < p.2.val := lt_of_not_ge (fun ht => hq (Or.inr ⟨p, ht, rfl⟩))
      let t : Completion.PositiveTime := ⟨p.2.val, by change 0 < p.2.val; linarith⟩
      obtain ⟨e, x, hx⟩ := ambientBoundary_has_side disk p.1
      refine ⟨e, (x,t), ?_, hp⟩
      change ASDGeometry.openEndMap (d := disk) e (x,t) = Completion.ambientEnd disk p
      rw [openEndMap_eq_endPair]
      exact congrArg (Completion.ambientEnd disk) (Prod.ext hx (Subtype.ext rfl))
  have hχOutside (q : P) (hq : q ∉ C) : χA q = 0 := by
    obtain ⟨e,z,rfl,hz⟩ := hOutside q hq
    have hOne : Λ e (endMap e z) = 1 := by
      rw [(hΛ e).2.1 z]
      exact Real.smoothTransition.one_of_one_le (by linarith)
    have hZero : Λ (!e) (endMap e z) = 0 := by
      by_contra h
      have hs : endMap e z ∈ tsupport (Λ (!e)) := subset_closure h
      obtain ⟨w, _, hw⟩ := (hΛ (!e)).2.2 hs
      cases e
      · exact opposite_positive_end_maps_ne disk w z hw
      · exact opposite_positive_end_maps_ne disk z w hw.symm
    change 1 - Λ false (endMap e z) - Λ true (endMap e z) = 0
    cases e
    · rw [hOne, show Λ true (endMap false z) = 0 from hZero]
      norm_num
    · rw [hOne, show Λ false (endMap true z) = 0 from hZero]
      norm_num
  have hSupport : tsupport χA ⊆ C := by
    apply closure_minimal _ hCompact.isClosed
    intro q hq
    by_contra h
    exact hq (hχOutside q h)
  exact ⟨hCompact, hSmooth, hCompact.of_isClosed_subset isClosed_closure hSupport, hSupport, hBand⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameAmbientTimeCutoffsHaveCompactSupport
