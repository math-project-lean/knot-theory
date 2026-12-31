import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndColorFrameIsSmoothOnTheOffAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeArclengthCoverPullsBackTheSameBoundaryMetric
import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndCoverHasItsActualLocalInverse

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

open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualEndCoverHasBoundedSheetMultiplicity

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1305:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1305_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_d9b6df95e3a1_B1305_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem finite_count_from_injection {X Y : Type*} {A : Set X} [Finite Y]
    (read : A → Y) (hRead : Injective read) : A.Finite ∧ A.ncard ≤ Nat.card Y := by
  let : Finite A := Finite.of_injective read hRead
  exact ⟨A.toFinite,Nat.card_le_card_of_injective read hRead⟩

private theorem measurable_original_branch_image (e : OpenPartialHomeomorph (Model 4) (Model 4))
    {P : Set (Model 4)} (hP : MeasurableSet P) (hSource : P ⊆ e.source) :
    MeasurableSet ((e : Model 4 → Model 4) '' P) := by
  let i : e.source → Model 4 := (Subtype.val : e.target → Model 4) ∘ e.toHomeomorphSourceTarget
  have hi : MeasurableEmbedding i :=
    (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).comp
      e.toHomeomorphSourceTarget.measurableEmbedding
  have hImage : i '' ((Subtype.val : e.source → Model 4) ⁻¹' P) =
      (e : Model 4 → Model 4) '' P := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hSource hx⟩,hx,rfl⟩
  rw [← hImage]
  exact hi.measurableSet_image' (measurable_subtype_coe hP)

private theorem indicator_tsum_is_actual_count {X : Type*} (Q : ℕ → Set X) (y : X)
    (hFin : {k : ℕ | y ∈ Q k}.Finite) :
    (∑' k : ℕ, (Q k).indicator (fun _ => (1 : ℝ≥0∞)) y) =
      ({k : ℕ | y ∈ Q k}.ncard : ℝ≥0∞) := by
  rw [Set.ncard_eq_toFinset_card _ hFin]
  rw [tsum_eq_sum (s := hFin.toFinset)]
  · calc
      _ = ∑ k ∈ hFin.toFinset, (1 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun k hk =>
          indicator_of_mem (show y ∈ Q k from hFin.mem_toFinset.mp hk) _
      _ = _ := by simp
  · intro k hk
    have hy : y ∉ Q k := fun hy => hk (hFin.mem_toFinset.mpr hy)
    exact indicator_of_notMem hy _

private theorem sum_of_restrictions_le_of_actual_count {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : ℕ → Set X) (hQ : ∀ k, MeasurableSet (Q k)) (degree : ℕ)
    (hCount : ∀ y : X, {k : ℕ | y ∈ Q k}.Finite ∧ {k : ℕ | y ∈ Q k}.ncard ≤ degree) :
    Measure.sum (fun k => μ.restrict (Q k)) ≤ (degree : ℝ≥0∞) • μ := by
  let indicator := fun (k : ℕ) => (Q k).indicator (fun _ => (1 : ℝ≥0∞))
  have hMeas (k : ℕ) : Measurable (indicator k) := measurable_const.indicator (hQ k)
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.sum_apply _ hA,Measure.smul_apply,smul_eq_mul]
  calc
    (∑' k : ℕ, (μ.restrict (Q k)) A) = ∑' k : ℕ, ∫⁻ y in A, indicator k y ∂μ := by
      congr 1
      funext k
      change μ.restrict (Q k) A = ∫⁻ y, (Q k).indicator (fun _ => (1 : ℝ≥0∞)) y ∂(μ.restrict A)
      rw [lintegral_indicator_const (hQ k),one_mul,Measure.restrict_apply hA,
        Measure.restrict_apply (hQ k),inter_comm]
    _ = ∫⁻ y in A, (∑' k : ℕ, indicator k y) ∂μ :=
      (lintegral_tsum (fun k => (hMeas k).aemeasurable)).symm
    _ ≤ ∫⁻ _ in A, (degree : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro y
      change (∑' k : ℕ, indicator k y) ≤ (degree : ℝ≥0∞)
      rw [show (∑' k, indicator k y) = ({k : ℕ | y ∈ Q k}.ncard : ℝ≥0∞) from
        indicator_tsum_is_actual_count Q y (hCount y).1]
      exact_mod_cast (hCount y).2
    _ = (degree : ℝ≥0∞) * μ A := by rw [lintegral_const,Measure.restrict_apply_univ]

run_cmd recordBoundary "EXACT_FINITE_INDICATOR_COUNT_GIVES_MEASURE_BOUND"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_actual_uniformizing_end_branches_have_the_native_finite_multiplicity :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk),
  let G := S.completion;
  let C := S.atlas.charts s;
  let V := Model 4;
  let W := Model 3;
  let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
  let F := ASDGeometry.uniformizingMap G ν C.chart;
  let sp := fun x : V => (WithLp.toLp 2 (fun j : Fin 3 => x.ofLp j.succ) : W);
  let degree := Nat.card (CompatibleCover.deckSubgroup ν);
  0 < degree ∧
  (∀ a : Completion.Ambient disk,
    let pre := {x : V | x ∈ Z ∧ F x = a};
    pre.Finite ∧ pre.ncard ≤ degree) ∧
  ∀ (side : Bool),
    let Kb := ASDGeometry.endKnot (K := K) side;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let em := ASDGeometry.openEndMap (d := disk) side;
    ∀ (base : B) (c : Circle) (r : ℝ),
      let arc := tubeArclengthSpatialChart Kb c;
      let p := fun y : W => regularCoveredParam Kb ν base (arc.symm y);
      ∀ (e : ℕ → OpenPartialHomeomorph V V) (τ : ℕ → V → Completion.PositiveTime)
        (P : ℕ → Set V),
        (∀ k, MeasurableSet (P k) ∧ P k ⊆ (e k).source ∧ P k ⊆ Z) →
        (∀ k l, k ≠ l → Disjoint (P k) (P l)) →
        (∀ k x, x ∈ P k → (e k x).ofLp 0 = (τ k x).val ∧
          F x = em ((p (sp (e k x))).val,τ k x)) →
        let Q := fun k => (e k : V → V) '' (P k);
        (∀ k, MeasurableSet (Q k)) ∧
        (∀ y : V, let ids := {k : ℕ | y ∈ Q k}; ids.Finite ∧ ids.ncard ≤ degree) ∧
        Measure.sum (fun k => (volume : Measure V).restrict (Q k)) ≤
          (degree : ℝ≥0∞) • (volume : Measure V) := by
  classical
  intro K disk ν omega S s G C V W Z F sp degree
  letI : Finite (CompatibleCover.deckSubgroup ν) :=
    CompatibleCover.deckSubgroup_finite (Nat.ne_of_gt C.positive_order)
  have hOff (x : V) (hx : x ∈ Z) :
      ASDGeometry.normalUniformizingCoordinates ν x ∈ C.chart.chart.source ∧
        ASDGeometry.normalProjection x ≠ 0 := by
    change x ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart at hx
    rw [original_off_axis_source_eq] at hx
    exact hx
  have hFiber (a : Completion.Ambient disk) :
      let pre := {x : V | x ∈ Z ∧ F x = a}
      pre.Finite ∧ pre.ncard ≤ degree := by
    intro pre
    by_cases hExists : pre.Nonempty
    · obtain ⟨x,hx⟩ := hExists
      have hCoord (y : pre) :
          ASDGeometry.normalUniformizingCoordinates ν y.val =
            ASDGeometry.normalUniformizingCoordinates ν x :=
        C.chart.chart.injOn (hOff y.val y.property.1).1 (hOff x hx.1).1
          (y.property.2.trans hx.2.symm)
      have hBase (y : pre) : ASDGeometry.baseCoordinates y.val = ASDGeometry.baseCoordinates x := by
        have h := congrArg ASDGeometry.baseCoordinates (hCoord y)
        rw [(original_normal_uniformizing_base_and_normal ν y.val).1,
          (original_normal_uniformizing_base_and_normal ν x).1] at h
        exact h
      have hNormal (y : pre) :
          NormalCone.coverMap ν (ASDGeometry.normalProjection y.val) =
            NormalCone.coverMap ν (ASDGeometry.normalProjection x) := by
        have h := congrArg ASDGeometry.normalProjection (hCoord y)
        rw [(original_normal_uniformizing_base_and_normal ν y.val).2,
          (original_normal_uniformizing_base_and_normal ν x).2] at h
        exact h
      have hOrbit (y : pre) :
          ∃ c : Circle, c^ν = 1 ∧
            ASDGeometry.normalProjection y.val =
              CompatibleCover.normalRotation c (ASDGeometry.normalProjection x) :=
        (CompatibleCover.coverMap_fiber_iff ν (hOff x hx.1).2
          (ASDGeometry.normalProjection y.val)).mp (hNormal y)
      choose phase hPhase hPhaseValue using hOrbit
      let sheet (y : pre) : CompatibleCover.deckSubgroup ν := ⟨phase y,hPhase y⟩
      refine finite_count_from_injection sheet ?_
      intro y z hSame
      have hSamePhase : phase y = phase z :=
        congrArg (fun c : CompatibleCover.deckSubgroup ν => c.val) hSame
      apply Subtype.ext
      apply original_base_and_normal_joint_injective ((hBase y).trans (hBase z).symm)
      rw [hPhaseValue y,hPhaseValue z,hSamePhase]
    · have hEmpty : pre = ∅ := Set.not_nonempty_iff_eq_empty.mp hExists
      simp [hEmpty]
  run_tac liftM (recordBoundary "SAME_ACTUAL_PUNCTURED_PHYSICAL_FIBER_EMBEDS_IN_DECK_GROUP")
  refine ⟨Nat.card_pos,hFiber,?_⟩
  intro side Kb B em base c _radius arc p e τ P hP hDisjoint hRead Q
  have hQ (k : ℕ) : MeasurableSet (Q k) :=
    measurable_original_branch_image (e k) (hP k).1 (hP k).2.1
  have hCount (y : V) :
      let ids := {k : ℕ | y ∈ Q k}
      ids.Finite ∧ ids.ncard ≤ degree := by
    intro ids
    by_cases hExists : ids.Nonempty
    · obtain ⟨k₀,hk₀⟩ := hExists
      let lift (k : ids) : V := (e k.val).symm y
      have hLift (k : ids) : lift k ∈ P k.val ∧ e k.val (lift k) = y := by
        obtain ⟨x,hx,he⟩ := k.property
        have hInv : lift k = x := by
          change (e k.val).symm y = x
          rw [← he,(e k.val).left_inv ((hP k.val).2.1 hx)]
        exact ⟨hInv.symm ▸ hx,(congrArg (e k.val : V → V) hInv).trans he⟩
      let i₀ : ids := ⟨k₀,hk₀⟩
      let τ₀ := τ i₀.val (lift i₀)
      let a := em ((p (sp y)).val,τ₀)
      let pre := {x : V | x ∈ Z ∧ F x = a}
      have hActual (k : ids) : lift k ∈ pre := by
        have hk := hRead k.val (lift k) (hLift k).1
        have hk0 := hRead i₀.val (lift i₀) (hLift i₀).1
        have htk : y.ofLp 0 = (τ k.val (lift k)).val := by
          rw [← (hLift k).2]
          exact hk.1
        have ht0 : y.ofLp 0 = τ₀.val := by
          rw [← (hLift i₀).2]
          exact hk0.1
        have hTime : τ k.val (lift k) = τ₀ := Subtype.ext (htk.symm.trans ht0)
        refine ⟨(hP k.val).2.2 (hLift k).1,?_⟩
        change F (lift k) = em ((p (sp y)).val,τ₀)
        have he := hk.2
        rw [(hLift k).2,hTime] at he
        exact he
      let read (k : ids) : pre := ⟨lift k,hActual k⟩
      have hInj : Injective read := by
        intro k l h
        apply Subtype.ext
        by_contra hNe
        have hSame : lift k = lift l := congrArg (fun x : pre => x.val) h
        exact Set.disjoint_left.mp (hDisjoint k.val l.val hNe) (hLift k).1
          (hSame.symm ▸ (hLift l).1)
      have hCountPre : pre.Finite ∧ pre.ncard ≤ degree := hFiber a
      letI : Finite pre := hCountPre.1
      obtain ⟨hFin,hBound⟩ := finite_count_from_injection read hInj
      exact ⟨hFin,hBound.trans hCountPre.2⟩
    · have hEmpty : ids = ∅ := Set.not_nonempty_iff_eq_empty.mp hExists
      simp [hEmpty]
  run_tac liftM (recordBoundary "SAME_DISJOINT_TIME_FIRST_BRANCHES_INJECT_INTO_PHYSICAL_FIBER")
  exact ⟨hQ,hCount,sum_of_restrictions_le_of_actual_count volume Q hQ degree hCount⟩

run_cmd recordBoundary "ORIGINAL_FINITE_SHEET_MULTIPLICITY_MEASURE_BOUND"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualEndCoverHasBoundedSheetMultiplicity
