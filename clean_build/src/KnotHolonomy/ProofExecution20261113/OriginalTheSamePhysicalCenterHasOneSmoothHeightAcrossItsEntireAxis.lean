import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000
set_option linter.style.haveILetI false

open Set Filter Function Bundle Manifold
open scoped _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm

open private completed_height_smooth_on_open_end openEnd_isOpenEmbedding tangential_add_normal from KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalCenterHasOneSmoothHeightAcrossItsEntireAxis

universe u

/-- On an ordinary chart the inverse followed by the open inclusion supplies
the ambient point. Keep the chart target in the domain of the composition. -/
private theorem ordinary_height_domain
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) (a : ASDGeometry.Complement G)
    (ha : a.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e)) :
    let c := extChartAt (𝓡 4) a
    let F := fun z => (c.symm z).val
    let D := c.target ∩ F ⁻¹' Set.range (ASDGeometry.openEndMap (d := disk) e)
    IsOpen D ∧ c a ∈ D ∧ F (c a) = a.val ∧
      ContDiffOn ℝ ∞ (actualCompletedHeight disk ∘ F) D := by
  intro c F D
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let R := Set.range (ASDGeometry.openEndMap (d := disk) e)
  have hR : IsOpen R := (openEnd_isOpenEmbedding G e).isOpen_range
  have hleft : c.symm (c a) = a := c.left_inv (mem_extChartAt_source a)
  have hcenter : F (c a) = a.val :=
    congrArg (fun q : ASDGeometry.Complement G => q.val) hleft
  have htarget : c a ∈ c.target := mem_extChartAt_target a
  have hbase : F (c a) ∈ R := by rw [hcenter]; exact ha
  have hval : ContMDiff (𝓡 4) (𝓡 4) ∞
      (fun q : ASDGeometry.Complement G => q.val) :=
    contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)
  have hF : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ F c.target := by
    intro z hz
    have hinv : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ c.symm z :=
      (contMDiffOn_extChartAt_symm a z hz).contMDiffAt
        ((isOpen_extChartAt_target a).mem_nhds hz)
    exact (hval.contMDiffAt.comp z hinv).contMDiffWithinAt
  have hD : IsOpen D :=
    hF.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_target a) hR
  have hmaps : MapsTo F D R := fun _ hz => hz.2
  have hsub : D ⊆ c.target := fun _ hz => hz.1
  refine ⟨hD, ⟨htarget, hbase⟩, hcenter, ?_⟩
  exact ((completed_height_smooth_on_open_end G e).comp (hF.mono hsub) hmaps).contDiffOn

/-- The normal chart fixes its axis point. Smoothness of time there uses
the original parallel time theorem for this very atlas. The branched map
itself has no asserted derivative at the axis. -/
private theorem normal_height_domain
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (e : Bool) (b : Completion.Surface disk) :
    let G := S.completion
    let C := (S.atlas.charts b).chart
    let x := Completion.surfaceMap disk b
    let y := C.chart.symm x
    let em := ASDGeometry.openEndMap (d := disk) e
    let F := ASDGeometry.uniformizingMap G ν C
    let D := ASDGeometry.uniformizingSource G ν C ∩
      F ⁻¹' (em '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val})
    ASDGeometry.normalProjection y = 0 →
    x ∈ Set.range em →
    actualCompletedHeight disk x ∈ Icc (3 : ℝ) 4 →
    x ∈ C.chart.target →
    IsOpen D ∧ y ∈ D ∧ F y = x ∧
      ContDiffOn ℝ ∞ (actualCompletedHeight disk ∘ F) D := by
  intro G C x y em F D hnormal hx hxTime htarget
  have hfix : ASDGeometry.normalUniformizingCoordinates ν y = y := by
    have hzero : NormalCone.coverMap ν (0 : Model 2) = 0 :=
      norm_eq_zero.mp (by rw [NormalCone.coverMap_norm, norm_zero])
    have hsplit := tangential_add_normal y
    rw [hnormal] at hsplit
    rw [ASDGeometry.normalUniformizingCoordinates, hnormal, hzero]
    exact hsplit
  have hy : y ∈ C.chart.source := C.chart.map_target htarget
  have hsource : y ∈ ASDGeometry.uniformizingSource G ν C := by
    change ASDGeometry.normalUniformizingCoordinates ν y ∈ C.chart.source
    rwa [hfix]
  have hcenter : F y = x := by
    change C.chart (ASDGeometry.normalUniformizingCoordinates ν y) = x
    rw [hfix]
    exact C.chart.right_inv htarget
  have hfar : F y ∈ em '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val} := by
    obtain ⟨p, hp⟩ := hx
    have ht : actualCompletedHeight disk x = p.2.val := by
      rw [← hp]
      exact actualCompletedHeight_openEnd disk e p
    have hgt : 1 < p.2.val := by
      rw [← ht]
      exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hxTime.1
    exact ⟨p, hgt, hp.trans hcenter.symm⟩
  obtain ⟨_, _, hOpen, hTime, _, _⟩ :=
    OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential.the_same_original_outward_end_time_is_parallel_and_smooth_across_its_axis
      S hGeom b e
  exact ⟨hOpen, ⟨hsource, hfar⟩, hcenter, hTime⟩

/-- Rescale the chart once, then intersect its open domain with the strict
time strip and a small ball. This leaves a single choice for every shift. -/
private theorem rescaled_time_window
    (y : Model 4) (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ)
    (α : Model 4 ≃ₜ Model 4) (hα : ∀ z, α z = L (L.symm y + t • z))
    (D : Set (Model 4)) (hD : IsOpen D) (hy : y ∈ D)
    (f : Model 4 → ℝ) (hf : ContDiffOn ℝ ∞ f D)
    (hb : f y ∈ Icc (3 : ℝ) 4) :
    ∃ O : Set (Model 4),
      IsOpen O ∧ 0 ∈ O ∧ O ⊆ Metric.closedBall 0 (1 / 4) ∧
      ContDiffOn ℝ ∞ (f ∘ α) O ∧
      MapsTo (f ∘ α) O (Ioo (5 / 2 : ℝ) (129 / 32)) ∧
      (f ∘ α) 0 = f y := by
  have hzero : α 0 = y := by
    rw [hα, smul_zero, add_zero, L.apply_symm_apply]
  have hαdiff : ContDiff ℝ ∞ (α : Model 4 → Model 4) := by
    have heq : (α : Model 4 → Model 4) =
        (L : Model 4 → Model 4) ∘ (fun z => L.symm y + t • z) := funext hα
    rw [heq]
    exact L.contDiff.comp (contDiff_const.add (contDiff_id.const_smul t))
  let U := α ⁻¹' D
  let s := f ∘ α
  let J := Ioo (5 / 2 : ℝ) (129 / 32)
  have hopen : IsOpen U := hD.preimage α.continuous
  have hmem : (0 : Model 4) ∈ U := by
    change α 0 ∈ D
    rwa [hzero]
  have hmaps : MapsTo α U D := fun _ h => h
  have hs : ContDiffOn ℝ ∞ s U := hf.comp hαdiff.contDiffOn hmaps
  have hs0 : s 0 = f y := congrArg f hzero
  have hband : s 0 ∈ J := by
    rw [hs0]
    exact ⟨lt_of_lt_of_le (by norm_num : (5 / 2 : ℝ) < 3) hb.1,
      lt_of_le_of_lt hb.2 (by norm_num : (4 : ℝ) < 129 / 32)⟩
  let O := (U ∩ s ⁻¹' J) ∩ Metric.ball 0 (1 / 4)
  have hstrip : IsOpen (U ∩ s ⁻¹' J) :=
    hs.continuousOn.isOpen_inter_preimage hopen isOpen_Ioo
  have hO : IsOpen O := hstrip.inter Metric.isOpen_ball
  have hO0 : (0 : Model 4) ∈ O :=
    ⟨⟨hmem, hband⟩, Metric.mem_ball_self (by norm_num)⟩
  have hsize : O ⊆ Metric.closedBall 0 (1 / 4) :=
    fun _ hz => Metric.ball_subset_closedBall hz.2
  exact ⟨O, hO, hO0, hsize, hs.mono (fun _ hz => hz.1.1), fun _ hz => hz.1.2, hs0⟩

theorem the_same_physical_center_has_one_smooth_height_across_its_entire_axis :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions → 1 < ν →
    ∀ e : Bool,
    let G := S.completion
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let chartAt := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (chartAt s).chart.symm (Completion.surfaceMap disk s)) i
    let coord := fun a : P => extChartAt (𝓡 4) a
    let above := fun (j : I) (z : Model 4) (q : P) =>
      Sum.elim (fun a : P => (coord a).symm z = q)
        (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (chartAt s),
          ASDAdjoint.coverPoint ν (chartAt s) ⟨z, hz⟩ = q) j
    ∀ (i : I) (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4),
      (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      base i ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) →
      actualCompletedHeight disk (base i) ∈ Icc (3 : ℝ) 4 →
      (∀ s, i = .inr s → base i ∈ (chartAt s).chart.target) →
      ∃ O : Set (Model 4), ∃ s : Model 4 → ℝ,
        IsOpen O ∧ 0 ∈ O ∧ O ⊆ Metric.closedBall 0 (1 / 4) ∧
        ContDiffOn ℝ ∞ s O ∧ MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) ∧
        s 0 = actualCompletedHeight disk (base i) ∧
        ∀ z ∈ O, ∀ p, above i (α z) p → s z = actualCompletedHeight disk p.val := by
  intro K disk ν omega S hGeom _hν e G P I chartAt base ctr coord above
    i L t α hα hnormal hend htime htarget
  -- The domain includes the centre even for the ramified chart. Only
  -- identification with a point of the complement uses the relation above.
  have hdomain :
      ∃ (D : Set (Model 4)) (F : Model 4 → Completion.Ambient disk),
        IsOpen D ∧ ctr i ∈ D ∧ F (ctr i) = base i ∧
        ContDiffOn ℝ ∞ (actualCompletedHeight disk ∘ F) D ∧
        ∀ z p, above i z p → F z = p.val := by
    cases i with
    | inl a =>
      let c := coord a
      let F := fun z => (c.symm z).val
      let D := c.target ∩ F ⁻¹' Set.range (ASDGeometry.openEndMap (d := disk) e)
      obtain ⟨hD, hc, hv, hf⟩ := ordinary_height_domain G e a hend
      refine ⟨D, F, hD, hc, hv, hf, ?_⟩
      intro z p hp
      change c.symm z = p at hp
      exact congrArg (fun q : P => q.val) hp
    | inr b =>
      let C := chartAt b
      let F := ASDGeometry.uniformizingMap G ν C
      let em := ASDGeometry.openEndMap (d := disk) e
      let D := ASDGeometry.uniformizingSource G ν C ∩
        F ⁻¹' (em '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val})
      obtain ⟨hD, hc, hv, hf⟩ :=
        normal_height_domain S hGeom e b (hnormal b rfl) hend htime (htarget b rfl)
      refine ⟨D, F, hD, hc, hv, hf, ?_⟩
      intro z p hp
      change ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C,
        ASDAdjoint.coverPoint ν C ⟨z, hz⟩ = p at hp
      obtain ⟨hz, heq⟩ := hp
      exact congrArg (fun q : P => q.val) heq
  obtain ⟨D, F, hD, hc, hv, hf, hread⟩ := hdomain
  let f := actualCompletedHeight disk ∘ F
  have hcenter : f (ctr i) = actualCompletedHeight disk (base i) :=
    congrArg (actualCompletedHeight disk) hv
  have hband : f (ctr i) ∈ Icc (3 : ℝ) 4 := by
    rwa [hcenter]
  obtain ⟨O, hO, hzero, hsmall, hs, hmaps, hs0⟩ :=
    rescaled_time_window (ctr i) L t α hα D hD hc f hf hband
  refine ⟨O, f ∘ α, hO, hzero, hsmall, hs, hmaps, hs0.trans hcenter, ?_⟩
  intro z _ p hp
  exact congrArg (actualCompletedHeight disk) (hread (α z) p hp)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions → 1 < ν →
    ∀ e : Bool,
    let G := S.completion
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let chartAt := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (chartAt s).chart.symm (Completion.surfaceMap disk s)) i
    let coord := fun a : P => extChartAt (𝓡 4) a
    let above := fun (j : I) (z : Model 4) (q : P) =>
      Sum.elim (fun a : P => (coord a).symm z = q)
        (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (chartAt s),
          ASDAdjoint.coverPoint ν (chartAt s) ⟨z, hz⟩ = q) j
    ∀ (i : I) (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4),
      (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      base i ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) →
      actualCompletedHeight disk (base i) ∈ Icc (3 : ℝ) 4 →
      (∀ s, i = .inr s → base i ∈ (chartAt s).chart.target) →
      ∃ O : Set (Model 4), ∃ s : Model 4 → ℝ,
        IsOpen O ∧ 0 ∈ O ∧ O ⊆ Metric.closedBall 0 (1 / 4) ∧
        ContDiffOn ℝ ∞ s O ∧ MapsTo s O (Ioo (5 / 2 : ℝ) (129 / 32)) ∧
        s 0 = actualCompletedHeight disk (base i) ∧
        ∀ z ∈ O, ∀ p, above i (α z) p → s z = actualCompletedHeight disk p.val := the_same_physical_center_has_one_smooth_height_across_its_entire_axis.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalCenterHasOneSmoothHeightAcrossItsEntireAxis
