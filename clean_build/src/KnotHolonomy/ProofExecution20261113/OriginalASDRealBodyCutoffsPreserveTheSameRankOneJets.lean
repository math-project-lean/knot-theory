import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRealBodyCutoffsPreserveTheSameRankOneJets
universe u

set_option linter.style.haveILetI false

def ExpectedWholeB2276 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  let h := actualCompletedHeight disk;
  let cutoff := fun (n : ℕ) (x : M) =>
    1 - Real.smoothTransition (h x - ((n : ℝ) + 2));
  let band := fun (n : ℕ) => {x : M | h x ≤ (n : ℝ) + 3};
  let Tensor := ASDAdjoint.CovariantTensor S.bundle 1;
  let row := fun (T : Tensor) (j : ℕ) =>
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j;
  S.GeometryConditions →
  (∀ n, IsCompact (band n) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (cutoff n) ∧
    tsupport (cutoff n) ⊆ band n ∧
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν C;
      let lift := cutoff n ∘ ASDGeometry.uniformizingMap G ν C;
      ContDiffOn ℝ ∞ lift U ∧
        ∀ i : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν i) lift U)) ∧
  ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ (n : ℕ) (T : Tensor),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T →
    let V : Tensor := fun q => cutoff n q.val • T q;
    ∀ (j : Fin (k+1)) (q : P),
      ‖row V j.val q‖ ≤ C * ∑ i : Fin (k+1), ‖row T i.val q‖ ∧
      (q.val ∉ band n → row V j.val q = 0) ∧
      (h q.val < (n : ℝ) + 2 → row V j.val q = row T j.val q)

open private compact_one_form_cutoff_bound one_form_cutoff_jet_of_open_constant
  translated_cutoff_and_input_have_same_native_jet_norms
  from KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection
open private completed_height_smooth_on_original_end
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles
open private actual_end_point_off_surface_iff
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

/-- The original ambient body cutoffs have their actual full-axis lifts and
uniform bounds on the unchanged unit rank-one CFC jets. -/
theorem the_same_original_real_body_cutoffs_preserve_the_same_rank_one_jets :
    ExpectedWholeB2276.{u} := by
  classical
  intro K disk ν omega S G P M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := fun q => S.bundle.normedFiber q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := fun q => S.bundle.hermitianFiber q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := fun q => S.bundle.realNormedFiber q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := fun q => S.bundle.scalarTower q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  intro h cutoff band Tensor row hGeom
  let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e
  let Time := Completion.PositiveTime
  let profile (n : ℕ) (t : ℝ) := 1 - Real.smoothTransition (t - ((n : ℝ) + 2))
  have hProfile (n : ℕ) : ContDiff ℝ ∞ (profile n) := by
    dsimp [profile]
    fun_prop
  have hHeight : Continuous h := actualCompletedHeight_continuous disk
  have hEmbed (e : Bool) : Topology.IsOpenEmbedding (E e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have hAtEnd (e : Bool) (z : UnitS3 × Time) : h (E e z) = z.2.val :=
    actualCompletedHeight_openEnd disk e z
  have hCompact (n : ℕ) : IsCompact (band n) :=
    actualCompletedHeight_sublevel_isCompact disk ((n : ℝ) + 3) (by positivity)
  have hOne (n : ℕ) (x : M) (hx : h x < (n : ℝ) + 2) : cutoff n x = 1 := by
    change 1 - Real.smoothTransition (h x - ((n : ℝ) + 2)) = 1
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.le), sub_zero]
  have hZero (n : ℕ) (x : M) (hx : x ∉ band n) : cutoff n x = 0 := by
    change ¬h x ≤ (n : ℝ) + 3 at hx
    change 1 - Real.smoothTransition (h x - ((n : ℝ) + 2)) = 0
    rw [Real.smoothTransition.one_of_one_le (by linarith [lt_of_not_ge hx]), sub_self]
  have hSupport (n : ℕ) : tsupport (cutoff n) ⊆ band n :=
    closure_minimal (fun x hx => by by_contra h; exact hx (hZero n x h))
      (hCompact n).isClosed
  have hSmooth (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (cutoff n) := by
    intro x
    by_cases hx : h x < (n : ℝ) + 2
    · have hLow : IsOpen {y : M | h y < (n : ℝ) + 2} :=
        isOpen_lt hHeight continuous_const
      have hgerm : ∀ᶠ y in 𝓝 x, h y < (n : ℝ) + 2 := hLow.mem_nhds hx
      exact (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (hgerm.mono (hOne n))
    · have hHigh : (1 : ℝ) < h x := by linarith [le_of_not_gt hx, Nat.cast_nonneg (α := ℝ) n]
      obtain ⟨e, z, _, hz⟩ := actual_completed_height_above_core_is_on_an_original_end
        disk 1 (by norm_num) x hHigh
      have hEnd : x ∈ range (E e) := ⟨z, hz⟩
      have hOn : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ (cutoff n) (range (E e)) :=
        (hProfile n).contMDiff.comp_contMDiffOn (completed_height_smooth_on_original_end G e)
      exact (hOn x hEnd).contMDiffAt ((hEmbed e).isOpen_range.mem_nhds hEnd)
  have hCover (n : ℕ) (s : Completion.Surface disk) :
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      let lift := cutoff n ∘ ASDGeometry.uniformizingMap G ν C
      ContDiffOn ℝ ∞ lift U ∧ ∀ i : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν i) lift U := by
    intro C U lift
    let F := ASDGeometry.uniformizingMap G ν C
    have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
    have hF : ContinuousOn F U :=
      C.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun _ hx => hx)
    refine ⟨?_, fun i x hx => congrArg (cutoff n) ((S.atlas.charts s).deck_base i x hx)⟩
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    by_cases hLow : h (F x) < (n : ℝ) + 2
    · have hO : IsOpen (U ∩ F ⁻¹' {y : M | h y < (n : ℝ) + 2}) :=
        hF.isOpen_inter_preimage hU (isOpen_lt hHeight continuous_const)
      have hgerm : ∀ᶠ y in 𝓝 x, y ∈ U ∩ F ⁻¹' {y : M | h y < (n : ℝ) + 2} :=
        hO.mem_nhds ⟨hx, hLow⟩
      exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
        (hgerm.mono (fun y hy => hOne n (F y) hy.2))
    · have hHigh : (1 : ℝ) < h (F x) := by
        linarith [le_of_not_gt hLow, Nat.cast_nonneg (α := ℝ) n]
      obtain ⟨e, z, hzTime, hzEq⟩ := actual_completed_height_above_core_is_on_an_original_end
        disk 1 (by norm_num) (F x) hHigh
      let O := U ∩ F ⁻¹' (E e '' {z : UnitS3 × Time | 1 < z.2.val})
      obtain ⟨_, _, hOpen, hTime, _, _⟩ :=
        OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential.the_same_original_outward_end_time_is_parallel_and_smooth_across_its_axis
          S hGeom s e
      have hxo : x ∈ O := ⟨hx, z, hzTime, hzEq⟩
      have hTimeO : ContDiffOn ℝ ∞ (h ∘ F) O := hTime
      have hLift : ContDiffOn ℝ ∞ lift O := (hProfile n).comp_contDiffOn hTimeO
      exact (hLift x hxo).contDiffAt ((show IsOpen O from hOpen).mem_nhds hxo)
  refine ⟨fun n => ⟨hCompact n, hSmooth n, hSupport n, hCover n⟩, ?_⟩
  let region (e : Bool) : Set P :=
    (Subtype.val : P → M) ⁻¹' (E e '' {z : UnitS3 × Time | 1 < z.2.val})
  have hRegionOpen (e : Bool) : IsOpen (region e) :=
    ((hEmbed e).isOpenMap _ (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))).preimage
      continuous_subtype_val
  have hRegion (e : Bool) (q : P) : q ∈ region e ↔
      ∃ (z : UnitS3 × Time) (hz : E e z ∉ range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q := by
    constructor
    · rintro ⟨z, ht, hp⟩
      have hz : E e z ∉ range (Completion.surfaceMap disk) := hp.symm ▸ q.property
      exact ⟨z, hz, ht, Subtype.ext hp⟩
    · rintro ⟨z, hz, ht, rfl⟩
      exact ⟨z, ht, rfl⟩
  intro k
  obtain ⟨D, hD, hReference⟩ :=
    compact_one_form_cutoff_bound S hGeom (cutoff 0) (hSmooth 0) (hCover 0) (band 0) (hCompact 0) k
  let B := D + 1
  have hB : 0 < B := by dsimp [B]; linarith
  have hB₁ : 1 ≤ B := by dsimp [B]; linarith
  have hDB : D ≤ B := by dsimp [B]; linarith
  refine ⟨B, hB, ?_⟩
  intro n T hT hOrb V j q
  have hJetZero (hq : q.val ∉ band n) : row V j.val q = 0 := by
    let O : Set P := {y | y.val ∉ band n}
    have hO : IsOpen O := (hCompact n).isClosed.isOpen_compl.preimage continuous_subtype_val
    have hEq := one_form_cutoff_jet_of_open_constant S hGeom O hO (cutoff n) (hSmooth n)
      (hCover n) 0 (fun y hy => hZero n y.val hy) T hT hOrb q hq j.val
    exact hEq.trans (zero_smul ℝ _)
  have hJetOne (hq : h q.val < (n : ℝ) + 2) : row V j.val q = row T j.val q := by
    let O : Set P := {y | h y.val < (n : ℝ) + 2}
    have hO : IsOpen O := isOpen_lt (hHeight.comp continuous_subtype_val) continuous_const
    have hEq := one_form_cutoff_jet_of_open_constant S hGeom O hO (cutoff n) (hSmooth n)
      (hCover n) 1 (fun y hy => hOne n y.val hy) T hT hOrb q hq j.val
    exact hEq.trans (one_smul ℝ _)
  refine ⟨?_, hJetZero, hJetOne⟩
  have hSumNonneg : 0 ≤ ∑ i : Fin (k + 1), ‖row T i.val q‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  by_cases hOut : q.val ∉ band n
  · rw [hJetZero hOut, norm_zero]
    exact mul_nonneg hB.le hSumNonneg
  by_cases hLow : h q.val < (n : ℝ) + 2
  · rw [hJetOne hLow]
    calc
      _ ≤ ∑ i : Fin (k + 1), ‖row T i.val q‖ :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      _ ≤ B * ∑ i : Fin (k + 1), ‖row T i.val q‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hB₁ hSumNonneg
  have hLower : (n : ℝ) + 2 ≤ h q.val := le_of_not_gt hLow
  have hUpper : h q.val ≤ (n : ℝ) + 3 := not_not.mp hOut
  have hHigh : (1 : ℝ) < h q.val := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨e, z₁, _, hz₁q⟩ :=
    actual_completed_height_above_core_is_on_an_original_end disk 1 (by norm_num) q.val hHigh
  change E e z₁ = q.val at hz₁q
  have hz₁ : E e z₁ ∉ range (Completion.surfaceMap disk) := by
    rw [hz₁q]
    exact q.property
  have hHeight₁ : h q.val = z₁.2.val := by
    rw [← hz₁q]
    exact hAtEnd e z₁
  let a : ℝ := (n : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  let t := z₁.2.val - a
  have ht₂ : 2 ≤ t := by dsimp [t, a]; linarith
  have ht₃ : t ≤ 3 := by dsimp [t, a]; linarith
  have ht : 1 < t := by linarith
  let z₀ : UnitS3 × Time := ⟨z₁.1, ⟨t, lt_trans zero_lt_one ht⟩⟩
  have hz₀ : E e z₀ ∉ range (Completion.surfaceMap disk) :=
    (actual_end_point_off_surface_iff G e z₀).mpr ((actual_end_point_off_surface_iff G e z₁).mp hz₁)
  have hzShift : originalCylinderTimeShift a ha z₀ = z₁ := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change t + a = z₁.2.val
    dsimp [t]
    ring
  let q₀ := ASDGeometry.endPoint G e z₀ hz₀
  have hq₀ : q₀ ∈ region e := (hRegion e q₀).mpr ⟨z₀, hz₀, ht, rfl⟩
  have hq₀Band : q₀.val ∈ band 0 := by
    change h (E e z₀) ≤ ((0 : ℕ) : ℝ) + 3
    rw [hAtEnd, Nat.cast_zero, zero_add]
    exact ht₃
  let hExists := same_original_raw_end_smooth_tensor_time_pullback_supplies_all_native_jets
    S hGeom e (region e) (hRegionOpen e) (hRegion e) z₀ hz₀ a ha
  let f := Classical.choose hExists
  have hF := Classical.choose_spec hExists
  have hLaw (z : UnitS3 × Time) (htz : 1 < z.2.val)
      (hz : E e z ∉ range (Completion.surfaceMap disk)) :
      (f (ASDGeometry.endPoint G e z hz)).val = E e (originalCylinderTimeShift a ha z) :=
    congrArg Subtype.val (hF.2.2.2.2.2.1 z htz hz)
  have hqF : f q₀ = ASDGeometry.endPoint G e z₁ hz₁ := by
    apply Subtype.ext
    change (f q₀).val = E e z₁
    rw [hLaw z₀ ht hz₀, hzShift]
  have hq₁ : ASDGeometry.endPoint G e z₁ hz₁ = q := Subtype.ext hz₁q
  let wp (which : Bool) := if which then cutoff n else cutoff 0
  have hSame (y : P) (hy : y ∈ region e) : wp false y.val = wp true (f y).val := by
    obtain ⟨z, hz, hzTime, rfl⟩ := (hRegion e y).mp hy
    change cutoff 0 (E e z) = cutoff n (f (ASDGeometry.endPoint G e z hz)).val
    rw [hLaw z hzTime hz]
    change 1 - Real.smoothTransition (h (E e z) - (((0 : ℕ) : ℝ) + 2)) =
      1 - Real.smoothTransition (h (E e (originalCylinderTimeShift a ha z)) - ((n : ℝ) + 2))
    rw [hAtEnd, hAtEnd]
    apply congrArg (fun x : ℝ => 1 - Real.smoothTransition x)
    change z.2.val - (((0 : ℕ) : ℝ) + 2) = z.2.val + a - ((n : ℝ) + 2)
    simp only [Nat.cast_zero, zero_add]
    dsimp [a]
    ring
  obtain ⟨R, hR, hROrb, hJets⟩ :=
    translated_cutoff_and_input_have_same_native_jet_norms S hGeom e (region e)
      (hRegionOpen e) (hRegion e) a ha f hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2.1 hLaw
      z₀ z₁ hz₀ hz₁ hq₀ hqF wp
      (fun which => by cases which <;> first | exact hSmooth 0 | exact hSmooth n)
      (fun which => by cases which <;> first | exact hCover 0 | exact hCover n)
      hSame T hT hOrb
  have hHere := hReference R hR hROrb j q₀ hq₀Band
  change ‖row (fun y => cutoff 0 y.val • R y) j.val q₀‖ ≤
    D * ∑ i : Fin (k + 1), ‖row R i.val q₀‖ at hHere
  have hSum : (∑ i : Fin (k + 1), ‖row R i.val q₀‖) =
      ∑ i : Fin (k + 1), ‖row T i.val q‖ := by
    apply Finset.sum_congr rfl
    intro i _
    exact (hJets i.val).1.trans (congrArg (fun q' : P => ‖row T i.val q'‖) hq₁)
  have hJet : ‖row (fun y => cutoff 0 y.val • R y) j.val q₀‖ = ‖row V j.val q‖ :=
    (hJets j.val).2.trans (congrArg (fun q' : P => ‖row V j.val q'‖) hq₁)
  rw [hJet, hSum] at hHere
  exact hHere.trans (mul_le_mul_of_nonneg_right hDB hSumNonneg)

end KnotHolonomy.ProofExecution20261113.OriginalASDRealBodyCutoffsPreserveTheSameRankOneJets
