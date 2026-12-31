import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values

noncomputable section
open Filter Set Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry Bundle KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm MeasureTheory Function KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 26000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter

universe u

open _root_.Topology
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1204:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c7823b1928cd_B1204_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk),
  let G := S.completion;
  let C := S.atlas.charts s;
  let V := Model 4;
  let A := ASDAdjoint.AdjointModel;
  let U := ASDGeometry.uniformizingSource G ν C.chart;
  let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
  let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
  x₀ ∈ U ∧ ASDGeometry.normalProjection x₀ = 0 ∧
    ASDGeometry.uniformizingMap G ν C.chart x₀ = Completion.surfaceMap disk s ∧
    ∃ (Γ : Subgroup ((V ≃ₗᵢ[ℝ] V) × (A ≃ₗᵢ[ℝ] A))) (_ : Fintype Γ),
      let IsActual := fun (h : Γ) (j : ℤ) =>
        (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
        (∀ a : A, h.val.2 a = C.isotropy j a);
      (∀ h : Γ, ∃ j : ℤ, IsActual h j) ∧
      (∀ j : ℤ, ∃ h : Γ, IsActual h j) ∧
      (∀ h : Γ, h.val.1 x₀ = x₀ ∧ MapsTo (h.val.1 : V → V) U U) ∧
      (∀ (z : Z) (h : Γ), h.val.1 z.val = z.val → h = 1) ∧
      ∀ r : ℝ, 0 < r →
        let Q := Metric.closedBall x₀ r;
        IsCompact Q ∧
        ∀ h : Γ, MapsTo (h.val.1 : V → V) Q Q ∧
          MeasurePreserving (h.val.1.symm : V → V)
            ((volume : Measure V).restrict Q) ((volume : Measure V).restrict Q)


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

private theorem projected_components (z : Model 4) (n : Model 2) :
    ASDGeometry.baseCoordinates
        (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion n) =
      ASDGeometry.baseCoordinates z ∧
    ASDGeometry.normalProjection
        (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion n) = n := by
  constructor
  · ext i
    fin_cases i <;>
      simp [ASDGeometry.baseCoordinates, ASDGeometry.tangentialProjection,
        ASDGeometry.normalInclusion, EuclideanSpace.inner_single_left]
  · ext i
    fin_cases i <;>
      simp [ASDGeometry.normalProjection, ASDGeometry.tangentialProjection,
        ASDGeometry.normalInclusion, EuclideanSpace.inner_single_left]

private def motionCL (c : Circle) : Model 4 ≃L[ℝ] Model 4 :=
  let mid := ContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ (Model 2)) (normalRotation c).toContinuousLinearEquiv
  (originalBaseNormalSplit.trans mid).trans originalBaseNormalSplit.symm

private theorem motionCL_components (c : Circle) (z : Model 4) :
    ASDGeometry.baseCoordinates (motionCL c z) = ASDGeometry.baseCoordinates z ∧
    ASDGeometry.normalProjection (motionCL c z) =
      normalRotation c (ASDGeometry.normalProjection z) := by
  have h : originalBaseNormalSplit (motionCL c z) =
      (ASDGeometry.baseCoordinates z, normalRotation c (ASDGeometry.normalProjection z)) := by
    simp only [motionCL, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.apply_symm_apply, original_base_normal_split_value]
    rfl
  rw [original_base_normal_split_value] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

private def motion (c : Circle) : Model 4 ≃ₗᵢ[ℝ] Model 4 where
  toLinearEquiv := (motionCL c).toLinearEquiv
  norm_map' z := by
    change ‖motionCL c z‖ = ‖z‖
    have hh := original_base_normal_norm_square (motionCL c z)
    rw [(motionCL_components c z).1, (motionCL_components c z).2, normalRotation_norm,
      ← original_base_normal_norm_square] at hh
    nlinarith [norm_nonneg (motionCL c z), norm_nonneg z]

private theorem motion_components (c : Circle) (z : Model 4) :
    ASDGeometry.baseCoordinates (motion c z) = ASDGeometry.baseCoordinates z ∧
    ASDGeometry.normalProjection (motion c z) =
      normalRotation c (ASDGeometry.normalProjection z) :=
  motionCL_components c z

private theorem motion_deck_value (ν : ℕ) (k : ℤ) (z : Model 4) :
    motion (ASDAdjoint.deckCircle ν k) z = ASDAdjoint.deckCoordinates ν k z := by
  have h := motion_components (ASDAdjoint.deckCircle ν k) z
  have h' := projected_components z
    (normalRotation (ASDAdjoint.deckCircle ν k) (ASDGeometry.normalProjection z))
  exact original_base_and_normal_joint_injective (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)

private theorem motion_one : motion 1 = 1 := by
  apply LinearIsometryEquiv.ext
  intro z
  change motion 1 z = z
  exact original_base_and_normal_joint_injective (motion_components 1 z).1
    ((motion_components 1 z).2.trans (normalRotation_one _))

private theorem motion_mul (c d : Circle) : motion (c * d) = motion c * motion d := by
  apply LinearIsometryEquiv.ext
  intro z
  change motion (c * d) z = motion c (motion d z)
  apply original_base_and_normal_joint_injective
  · rw [(motion_components (c * d) z).1, (motion_components c (motion d z)).1,
      (motion_components d z).1]
  · rw [(motion_components (c * d) z).2, (motion_components c (motion d z)).2,
      (motion_components d z).2, normalRotation_mul]

private theorem motion_fixes_axis (c : Circle) {z : Model 4}
    (hz : ASDGeometry.normalProjection z = 0) : motion c z = z := by
  apply original_base_and_normal_joint_injective (motion_components c z).1
  rw [(motion_components c z).2, hz, map_zero]

private theorem uniformizing_eq_at_axis (ν : ℕ) {z : Model 4}
    (hz : ASDGeometry.normalProjection z = 0) :
    ASDGeometry.normalUniformizingCoordinates ν z = z := by
  have h := original_normal_uniformizing_base_and_normal ν z
  apply original_base_and_normal_joint_injective h.1
  rw [h.2, hz]
  simp [KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap]

private theorem deckCircle_zero (ν : ℕ) : ASDAdjoint.deckCircle ν 0 = 1 := by
  simp [ASDAdjoint.deckCircle]

private theorem deckCircle_add (ν : ℕ) (j k : ℤ) :
    ASDAdjoint.deckCircle ν (j + k) = ASDAdjoint.deckCircle ν j * ASDAdjoint.deckCircle ν k := by
  unfold ASDAdjoint.deckCircle
  push_cast
  rw [show 2 * Real.pi * ((j : ℝ) + (k : ℝ)) / (ν : ℝ) =
    2 * Real.pi * (j : ℝ) / (ν : ℝ) + 2 * Real.pi * (k : ℝ) / (ν : ℝ) by ring,
    Circle.exp_add]

private theorem deckCircle_period (ν : ℕ) (hν : 0 < ν) :
    ASDAdjoint.deckCircle ν (ν : ℤ) = 1 := by
  unfold ASDAdjoint.deckCircle
  rw [Int.cast_natCast, mul_div_cancel_right₀ _ (by exact_mod_cast hν.ne'),
    Circle.exp_two_pi]

private theorem deckCircle_one_multiple (ν : ℕ) (hν : 0 < ν) {j : ℤ}
    (hj : ASDAdjoint.deckCircle ν j = 1) : ∃ k : ℤ, j = k * (ν : ℤ) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hj
  have hνR : (ν : ℝ) ≠ 0 := by exact_mod_cast hν.ne'
  have hm := (div_eq_iff hνR).mp hk
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have he : (j : ℝ) = (k : ℝ) * (ν : ℝ) := by
    apply mul_left_cancel₀ hpi
    calc
      2 * Real.pi * (j : ℝ) = (k : ℝ) * (2 * Real.pi) * (ν : ℝ) := hm
      _ = (2 * Real.pi) * ((k : ℝ) * (ν : ℝ)) := by ring
  exact ⟨k, by exact_mod_cast he⟩

run_cmd recordBoundary "COORDINATE_ISOMETRIES_AND_PHASE"

private theorem integer_range_finite {H : Type*} [Group H]
    (ν : ℕ) (hν : 0 < ν) (φ : Multiplicative ℤ →* H)
    (hKill : ∀ k : ℤ, φ (Multiplicative.ofAdd (k * (ν : ℤ))) = 1) :
    Finite φ.range := by
  let inc (i : Fin ν) : φ.range :=
    ⟨φ (Multiplicative.ofAdd (i.val : ℤ)), ⟨Multiplicative.ofAdd (i.val : ℤ), rfl⟩⟩
  apply Finite.of_surjective inc
  intro h
  obtain ⟨k, hk⟩ := h.property
  let m := k.toAdd % (ν : ℤ)
  have hνZ : (0 : ℤ) < (ν : ℤ) := by exact_mod_cast hν
  have hm0 : 0 ≤ m := Int.emod_nonneg _ hνZ.ne'
  have hmlt : m < (ν : ℤ) := Int.emod_lt_of_pos _ hνZ
  have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
  have hI : m.toNat < ν := by
    rw [← hcast] at hmlt
    exact_mod_cast hmlt
  refine ⟨⟨m.toNat, hI⟩, Subtype.ext ?_⟩
  change φ (Multiplicative.ofAdd (m.toNat : ℤ)) = h.val
  rw [hcast, ← hk]
  have hSplit : k = Multiplicative.ofAdd m *
      Multiplicative.ofAdd ((k.toAdd / (ν : ℤ)) * (ν : ℤ)) := by
    change k.toAdd = k.toAdd % (ν : ℤ) + k.toAdd / (ν : ℤ) * (ν : ℤ)
    exact (Int.emod_add_ediv_mul k.toAdd (ν : ℤ)).symm
  calc
    φ (Multiplicative.ofAdd m) = φ (Multiplicative.ofAdd m *
        Multiplicative.ofAdd ((k.toAdd / (ν : ℤ)) * (ν : ℤ))) := by
      rw [map_mul, hKill, mul_one]
    _ = φ k := congrArg φ hSplit.symm

private theorem motion_closed_ball_and_volume (e : Model 4 ≃ₗᵢ[ℝ] Model 4)
    (x₀ : Model 4) (h : e x₀ = x₀) (r : ℝ) :
    MapsTo (e : Model 4 → Model 4) (Metric.closedBall x₀ r) (Metric.closedBall x₀ r) ∧
    MeasurePreserving (e.symm : Model 4 → Model 4)
      ((volume : Measure (Model 4)).restrict (Metric.closedBall x₀ r))
      ((volume : Measure (Model 4)).restrict (Metric.closedBall x₀ r)) := by
  have hf := e.isometry.mapsTo_closedBall x₀ r
  rw [h] at hf
  have hinv : e.symm x₀ = x₀ := by
    have hh := congrArg e.symm h
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hh.symm
  have hpre := e.symm.isometry.preimage_closedBall x₀ r
  rw [hinv] at hpre
  have hp : MeasurePreserving (e.symm : Model 4 → Model 4) volume volume :=
    e.symm.measurePreserving
  have hpQ := hp.restrict_preimage
    (s := Metric.closedBall x₀ r) Metric.isClosed_closedBall.measurableSet
  rw [hpre] at hpQ
  exact ⟨hf, hpQ⟩

run_cmd recordBoundary "FINITE_IMAGE_AND_ACTUAL_BALL_VOLUME"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem same_original_axis_chart_has_its_actual_finite_free_punctured_deck : literalOriginalJudgment.{u} := by
  classical
  intro K disk ν omega S s
  dsimp only
  let G := S.completion
  let C := S.atlas.charts s
  let V := Model 4
  let A := ASDAdjoint.AdjointModel
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let q := Completion.surfaceMap disk s
  let x₀ := C.chart.chart.symm q
  have hq : q ∈ C.chart.chart.target := S.atlas.covers_surface s
  have hx : x₀ ∈ C.chart.chart.source := C.chart.chart.map_target hq
  have hqx : C.chart.chart x₀ = q := C.chart.chart.right_inv hq
  have hn : ASDGeometry.normalProjection x₀ = 0 := by
    apply (original_normal_projection_zero_iff x₀).2
    exact (C.chart.surface_iff x₀ hx).1 ⟨s, hqx.symm⟩
  have hCoords : ASDGeometry.normalUniformizingCoordinates ν x₀ = x₀ :=
    uniformizing_eq_at_axis ν hn
  have hxU : x₀ ∈ U := by
    change ASDGeometry.normalUniformizingCoordinates ν x₀ ∈ C.chart.chart.source
    rw [hCoords]
    exact hx
  have hqU : ASDGeometry.uniformizingMap G ν C.chart x₀ = q := by
    change C.chart.chart (ASDGeometry.normalUniformizingCoordinates ν x₀) = q
    rw [hCoords, hqx]
  have hnZ (z : Z) : ASDGeometry.normalProjection z.val ≠ 0 := by
    intro hzero
    have hc := uniformizing_eq_at_axis ν hzero
    have hsource : z.val ∈ C.chart.chart.source := by
      have ht := z.property.1
      change ASDGeometry.normalUniformizingCoordinates ν z.val ∈ C.chart.chart.source at ht
      rw [hc] at ht
      exact ht
    apply z.property.2
    change C.chart.chart (ASDGeometry.normalUniformizingCoordinates ν z.val) ∈
      Set.range (Completion.surfaceMap disk)
    rw [hc]
    exact (C.chart.surface_iff z.val hsource).2
      ((original_normal_projection_zero_iff z.val).1 hzero)
  refine ⟨hxU, hn, hqU, ?_⟩
  let Pair := (V ≃ₗᵢ[ℝ] V) × (A ≃ₗᵢ[ℝ] A)
  let actual (j : ℤ) : Pair := (motion (ASDAdjoint.deckCircle ν j), C.isotropy j)
  have hν : 0 < ν := C.positive_order
  have ha0 : actual 0 = 1 := by
    apply Prod.ext
    · change motion (ASDAdjoint.deckCircle ν 0) = 1
      rw [deckCircle_zero, motion_one]
    · exact C.isotropy_zero
  have haAdd (j k : ℤ) : actual (j + k) = actual j * actual k := by
    apply Prod.ext
    · change motion (ASDAdjoint.deckCircle ν (j + k)) =
        motion (ASDAdjoint.deckCircle ν j) * motion (ASDAdjoint.deckCircle ν k)
      rw [deckCircle_add, motion_mul]
    · apply LinearIsometryEquiv.ext
      intro a
      exact C.isotropy_add j k a
  have haOrder : actual (ν : ℤ) = 1 := by
    apply Prod.ext
    · change motion (ASDAdjoint.deckCircle ν (ν : ℤ)) = 1
      rw [deckCircle_period ν hν, motion_one]
    · apply LinearIsometryEquiv.ext
      intro a
      exact C.isotropy_order a
  let φ : Multiplicative ℤ →* Pair :=
    { toFun := fun j => actual j.toAdd
      map_one' := ha0
      map_mul' := fun j k => haAdd j.toAdd k.toAdd }
  have hPeriod : φ (Multiplicative.ofAdd (ν : ℤ)) = 1 := haOrder
  have hKill (k : ℤ) : φ (Multiplicative.ofAdd (k * (ν : ℤ))) = 1 := by
    have hcast : k * (ν : ℤ) = k • (ν : ℤ) := (Int.zsmul_eq_mul k (ν : ℤ)).symm
    rw [hcast, ofAdd_zsmul, map_zpow, hPeriod, one_zpow]
  let Γ := φ.range
  letI : Finite Γ := integer_range_finite ν hν φ hKill
  let pack (j : ℤ) : Γ := ⟨φ (Multiplicative.ofAdd j), ⟨Multiplicative.ofAdd j, rfl⟩⟩
  let IsActual (h : Γ) (j : ℤ) :=
    (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
    (∀ a : A, h.val.2 a = C.isotropy j a)
  have hValue {h : Γ} {j : Multiplicative ℤ} (hj : φ j = h.val) :
      IsActual h j.toAdd := by
    constructor
    · intro x
      change h.val.1 x = ASDAdjoint.deckCoordinates ν j.toAdd x
      rw [← hj]
      exact motion_deck_value ν j.toAdd x
    · intro a
      change h.val.2 a = C.isotropy j.toAdd a
      rw [← hj]
      rfl
  have hEvery (h : Γ) : ∃ j : ℤ, IsActual h j := by
    obtain ⟨j, hj⟩ := h.property
    exact ⟨j.toAdd, hValue hj⟩
  have hMoves (h : Γ) : h.val.1 x₀ = x₀ ∧ MapsTo (h.val.1 : V → V) U U := by
    obtain ⟨j, hj⟩ := h.property
    constructor
    · rw [← hj]
      exact motion_fixes_axis (ASDAdjoint.deckCircle ν j.toAdd) hn
    · intro z hz
      rw [(hValue hj).1 z]
      exact C.deck_source j.toAdd z hz
  refine ⟨Γ, Fintype.ofFinite Γ, hEvery, ?_, hMoves, ?_, ?_⟩
  · intro j
    exact ⟨pack j, hValue (j := Multiplicative.ofAdd j) rfl⟩
  · intro z h hfix
    obtain ⟨j, hj⟩ := h.property
    rw [← hj] at hfix
    have hnormal := congrArg ASDGeometry.normalProjection hfix
    change ASDGeometry.normalProjection (motion (ASDAdjoint.deckCircle ν j.toAdd) z.val) =
      ASDGeometry.normalProjection z.val at hnormal
    rw [(motion_components (ASDAdjoint.deckCircle ν j.toAdd) z.val).2] at hnormal
    have hPhase : ASDAdjoint.deckCircle ν j.toAdd = 1 :=
      normalRotation_orbit_injective (hnZ z)
        (hnormal.trans (normalRotation_one _).symm)
    obtain ⟨k, hk⟩ := deckCircle_one_multiple ν hν hPhase
    apply Subtype.ext
    change h.val = 1
    rw [← hj, show j = Multiplicative.ofAdd (k * (ν : ℤ)) from hk]
    exact hKill k
  · intro r _hr
    exact ⟨isCompact_closedBall x₀ r, fun h =>
      motion_closed_ball_and_volume h.val.1 x₀ (hMoves h).1 r⟩

run_cmd recordBoundary "SOURCE_EOF"
#print axioms same_original_axis_chart_has_its_actual_finite_free_punctured_deck

end KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
