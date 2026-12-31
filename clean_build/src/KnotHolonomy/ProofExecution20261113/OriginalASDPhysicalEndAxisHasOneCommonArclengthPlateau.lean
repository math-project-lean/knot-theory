import KnotHolonomy.ProofExecution20261113.OriginalASDActualTimeFirstArclengthTransitionIsALocalMetricIsometry
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeArclengthCoverPullsBackTheSameBoundaryMetric
import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndCoverHasItsActualLocalInverse

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Family.KnotTubeMap
open scoped InnerProductSpace

open scoped SchwartzMap

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAxisHasOneCommonArclengthPlateau

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1306:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5aeae44e3603_B1306_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open _root_.Topology KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis

private theorem arclength_pair (K : Representative) (c : Circle) (r : ℝ) (z : E2) :
    (tubeArclengthSpatialChart K c).symm (arclengthSpatialCoordinates (r,z)) =
      ((tubeArclengthChart K c).symm r,z) :=
  congrArg (tubeArclengthSourceParam K c)
    (arclengthSpatialCoordinates.symm_apply_apply (r,z))

run_cmd recordBoundary "ACTUAL_ARCLENGTH_PAIR"

private theorem actual_end_open {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool) :
    IsOpenEmbedding (ASDGeometry.openEndMap (d := disk) side) := by
  cases side
  · exact G.innerOpenEnd_openEmbedding
  · exact G.outerOpenEnd_openEmbedding

private theorem actual_end_surface {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool)
    (z : UnitS3 × Completion.PositiveTime) :
    ASDGeometry.openEndMap (d := disk) side z ∈ range (Completion.surfaceMap disk) ↔
      z.1 ∈ range (ASDGeometry.endKnot (K := K) side) := by
  cases side
  · change z ∈ Completion.innerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk) ↔
      z.1 ∈ range unknotRepresentative
    exact Set.ext_iff.mp G.innerOpenEnd_surface_preimage z
  · change z ∈ Completion.outerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk) ↔
      z.1 ∈ range K
    exact Set.ext_iff.mp G.outerOpenEnd_surface_preimage z

run_cmd recordBoundary "ACTUAL_END_EMBEDDING_AND_SURFACE"

private theorem deck_fixes_axis (ν : ℕ) (j : ℤ) (x : Model 4)
    (hx : ASDGeometry.normalProjection x = 0) : ASDAdjoint.deckCoordinates ν j x = x := by
  have h2 : x 2 = 0 := by
    have h := congrArg (fun z : Model 2 => z 0) hx
    simpa [ASDGeometry.normalProjection, innerSL_apply_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.basisFun_apply] using h
  have h3 : x 3 = 0 := by
    have h := congrArg (fun z : Model 2 => z 1) hx
    simpa [ASDGeometry.normalProjection, innerSL_apply_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.basisFun_apply] using h
  rw [ASDAdjoint.deckCoordinates, hx, map_zero, map_zero, add_zero]
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [ASDGeometry.tangentialProjection, innerSL_apply_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.basisFun_apply, h2, h3]

run_cmd recordBoundary "ARCLENGTH_PRODUCT_AND_ACTUAL_DECK_GEOMETRY"

set_option backward.isDefEq.respectTransparency false in
theorem the_original_end_axis_neighborhood_uses_one_genuine_arclength_plateau_on_every_branch :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk),
  let G := S.completion;
  let C := S.atlas.charts s;
  let V := Model 4;
  let W := Model 3;
  let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
  let U := ASDGeometry.uniformizingSource G ν C.chart;
  let F := ASDGeometry.uniformizingMap G ν C.chart;
  ∀ (side : Bool),
    let Kb := ASDGeometry.endKnot (K := K) side;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let em := ASDGeometry.openEndMap (d := disk) side;
    ∀ (base : B) (c k : Circle) (R : ℝ), k ∈ tubeLongitudeArc c →
      0 < R → R ≤ KnotHolonomy.Dots.Development.ReferenceConnection.innerRadius Kb →
      let Ωall := tubeArclengthSpatialRegion Kb c R;
      let Ω := Ωall ∩ {y : W | (arclengthSpatialCoordinates.symm y).2 ≠ 0};
      let arc := tubeArclengthSpatialChart Kb c;
      let p := fun y : W => regularCoveredParam Kb ν base (arc.symm y);
      ∀ (x₀ : V) (t₀ : Completion.PositiveTime) (a b : ℝ), 1 < a →
        a < t₀.val → t₀.val < b →
        x₀ ∈ U → ASDGeometry.normalProjection x₀ = 0 →
        F x₀ = em (Kb k,t₀) →
        ∃ (δ : ℝ) (Ksp : Set W) (χ : 𝓢(W, ℝ)),
          let O := Metric.ball x₀ δ;
          0 < δ ∧ IsCompact (closure O) ∧ closure O ⊆ U ∧
          IsCompact Ksp ∧ Ksp ⊆ Ωall ∧
          HasCompactSupport (χ : W → ℝ) ∧ tsupport χ ⊆ Ωall ∧ Set.EqOn χ 1 Ksp ∧
          (∀ (L : V ≃ₗᵢ[ℝ] V) (j : ℤ),
            (∀ x : V, L x = ASDAdjoint.deckCoordinates ν j x) → MapsTo L O O) ∧
          (∀ x ∈ closure O, ∃ (y : W) (t : Completion.PositiveTime),
            y ∈ Ksp ∧ t.val ∈ Icc a b ∧ F x = em (tubeMap Kb (arc.symm y),t)) ∧
          ∀ x ∈ closure O, x ∈ Z → ∃ (y : W) (t : Completion.PositiveTime),
            y ∈ Ksp ∩ Ω ∧ t.val ∈ Icc a b ∧ F x = em ((p y).val,t)

:= by
  classical
  intro K disk ν omega S s G C V W Z U F side Kb B em base c k R hk hRpos hR
  intro Ωall Ω arc p x₀ t₀ a b ha ht₀a ht₀b hx₀ hNormal hCenter
  let longChart := tubeArclengthChart Kb c
  let lon : ℝ := longChart k
  let center : ℝ × E2 := (lon, 0)
  let coord := arclengthSpatialCoordinates
  let y₀ : W := coord center
  have hkSource : k ∈ longChart.source := by
    rw [show longChart.source = tubeLongitudeArc c from tubeArclengthChart_source Kb c]
    exact hk
  have hlon : lon ∈ longChart.target := longChart.map_source hkSource
  have hY₀ : y₀ ∈ Ωall := by
    change coord.symm (coord center) ∈ longChart.target ×ˢ Metric.ball (0 : E2) R
    rw [coord.symm_apply_apply]
    exact ⟨hlon, Metric.mem_ball_self hRpos⟩
  obtain ⟨d, hd, hdΩ⟩ := Metric.mem_nhds_iff.mp
    ((tubeArclengthSpatialRegion_isOpen Kb c R).mem_nhds hY₀)
  let bump : ContDiffBump y₀ := {
    rIn := d / 4
    rOut := d / 2
    rIn_pos := by positivity
    rIn_lt_rOut := by linarith }
  let χ : 𝓢(W,ℝ) := bump.hasCompactSupport.toSchwartzMap bump.contDiff
  have hbump : tsupport χ ⊆ Ωall := by
    change tsupport bump ⊆ Ωall
    rw [bump.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show d / 2 < d by linarith)).trans hdΩ
  have hPreOpen : IsOpen (coord ⁻¹' Metric.ball y₀ (d / 4)) :=
    Metric.isOpen_ball.preimage coord.continuous
  have hPreCenter : center ∈ coord ⁻¹' Metric.ball y₀ (d / 4) :=
    Metric.mem_ball_self (by positivity)
  obtain ⟨ε, hε, hεFit⟩ := Metric.mem_nhds_iff.mp (hPreOpen.mem_nhds hPreCenter)
  let ρ : ℝ := ε / 2
  have hρ : 0 < ρ := half_pos hε
  have hρε : ρ < ε := half_lt_self hε
  let T : Set (ℝ × E2) := Metric.ball lon ρ ×ˢ Metric.ball 0 ρ
  let Kprod : Set (ℝ × E2) := Metric.closedBall lon ρ ×ˢ Metric.closedBall 0 ρ
  let Ksp : Set W := coord '' Kprod
  let Tsp : Set W := coord '' T
  have hTprod : T ⊆ Kprod := fun _ hx => ⟨Metric.ball_subset_closedBall hx.1,
    Metric.ball_subset_closedBall hx.2⟩
  have hTsp : Tsp ⊆ Ksp := image_mono hTprod
  have hFit (z : ℝ × E2) (hz : z ∈ Kprod) : coord z ∈ Metric.ball y₀ (d / 4) := by
    apply hεFit
    change dist z center < ε
    rw [show dist z center = max (dist z.1 lon) (dist z.2 0) from Prod.dist_eq ..]
    exact max_lt ((show dist z.1 lon ≤ ρ from hz.1).trans_lt hρε)
      ((show dist z.2 0 ≤ ρ from hz.2).trans_lt hρε)
  have hKcomp : IsCompact Ksp :=
    ((isCompact_closedBall lon ρ).prod (isCompact_closedBall (0 : E2) ρ)).image coord.continuous
  have hKΩ : Ksp ⊆ Ωall := by
    rintro _ ⟨z, hz, rfl⟩
    apply hdΩ
    exact Metric.ball_subset_ball (show d / 4 ≤ d by linarith) (hFit z hz)
  have hPlateau : EqOn χ 1 Ksp := by
    rintro _ ⟨z,hz,rfl⟩
    change bump (coord z) = 1
    exact bump.one_of_mem_closedBall (Metric.ball_subset_closedBall (hFit z hz))
  have hTOpen : IsOpen Tsp :=
    coord.toHomeomorph.isOpenMap T (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hArcTarget : Tsp ⊆ arc.target := by
    intro y hy
    rw [show arc.target = _ from tubeArclengthSpatialChart_target Kb c]
    have ht : (coord.symm y).1 ∈ longChart.target := (hKΩ (hTsp hy)).1
    change y 0 ∈ longChart.target
    simpa only [coord, arclengthSpatialCoordinates_symm_apply] using ht
  let Src : Set Source := arc.symm '' Tsp
  have hSrcOpen : IsOpen Src := arc.symm.isOpen_image_of_subset_source hTOpen hArcTarget
  have hTubeR : R ≤ tubeRadius Kb :=
    hR.trans ((innerRadius_lt_outerRadius Kb).trans (outerRadius_lt_tubeRadius Kb)).le
  have hRadius {y : W} (hy : y ∈ Ωall) : ‖(arc.symm y).2‖ < tubeRadius Kb := by
    have hn : (coord.symm y).2 ∈ Metric.ball (0 : E2) R := hy.2
    have hEq : (arc.symm y).2 = (coord.symm y).2 := by
      change ((tubeArclengthSpatialChart Kb c).symm y).2 = _
      rw [tubeArclengthSpatialChart_symm_apply, arclengthSpatialCoordinates_symm_apply]
    rw [hEq]
    exact (show ‖(coord.symm y).2‖ < R by
      simpa only [Metric.mem_ball, dist_zero_right] using hn).trans_le hTubeR
  have hTubeDomain : Src ⊆ (tubularHomeomorph Kb).source := by
    rintro _ ⟨y,hy,rfl⟩
    exact hRadius (hKΩ (hTsp hy))
  let Sp : Set UnitS3 := tubeMap Kb '' Src
  have hSpOpen : IsOpen Sp := (tubularHomeomorph Kb).isOpen_image_of_subset_source hSrcOpen hTubeDomain
  have hSpCenter : Kb k ∈ Sp := by
    have hTcenter : center ∈ T := ⟨Metric.mem_ball_self hρ,Metric.mem_ball_self hρ⟩
    refine ⟨arc.symm y₀, ⟨y₀,⟨center,hTcenter,rfl⟩,rfl⟩,?_⟩
    change tubeMap Kb (arc.symm (coord (lon,(0 : E2)))) = Kb k
    rw [arclength_pair, longChart.left_inv hkSource, tubeMap_zero]
  let It : Set Completion.PositiveTime := (Subtype.val : Completion.PositiveTime → ℝ) ⁻¹' Ioo a b
  have hItOpen : IsOpen It := isOpen_Ioo.preimage continuous_subtype_val
  let Physical : Set (Completion.Ambient disk) := em '' (Sp ×ˢ It)
  have hPhysicalOpen : IsOpen Physical :=
    (actual_end_open G side).isOpenMap _ (hSpOpen.prod hItOpen)
  have hPhysicalCenter : F x₀ ∈ Physical :=
    ⟨(Kb k,t₀), ⟨hSpCenter,ht₀a,ht₀b⟩, hCenter.symm⟩
  have hUOpen : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  have hFcont : ContinuousOn F U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun x hx => hx)
  have hGoodOpen : IsOpen (U ∩ F ⁻¹' Physical) :=
    hFcont.isOpen_inter_preimage hUOpen hPhysicalOpen
  obtain ⟨d₀,hd₀,hSmall⟩ := Metric.mem_nhds_iff.mp
    (hGoodOpen.mem_nhds (show x₀ ∈ U ∩ F ⁻¹' Physical from ⟨hx₀,hPhysicalCenter⟩))
  let δ := d₀ / 2
  let O := Metric.ball x₀ δ
  have hδ : 0 < δ := half_pos hd₀
  have hclBall : closure O ⊆ Metric.closedBall x₀ δ := Metric.closure_ball_subset_closedBall
  have hclGood : closure O ⊆ U ∩ F ⁻¹' Physical :=
    hclBall.trans ((Metric.closedBall_subset_ball (half_lt_self hd₀)).trans hSmall)
  have hclCompact : IsCompact (closure O) :=
    (isCompact_closedBall x₀ δ).of_isClosed_subset isClosed_closure hclBall
  have hLocal (x : V) (hx : x ∈ closure O) :
      ∃ z ∈ T, ∃ t : Completion.PositiveTime, t.val ∈ Ioo a b ∧
        F x = em (tubeMap Kb (arc.symm (coord z)),t) := by
    have hxI : F x ∈ Physical := (hclGood hx).2
    rcases hxI with ⟨⟨q,t⟩,⟨⟨w,⟨y,⟨z,hz,rfl⟩,rfl⟩,rfl⟩,ht⟩,he⟩
    exact ⟨z,hz,t,ht,he.symm⟩
  run_tac liftM (recordBoundary "ONE_COMPACT_PLATEAU_AND_OPEN_PHYSICAL_END_IMAGE")
  refine ⟨δ,Ksp,χ,hδ,hclCompact,fun _ hx => (hclGood hx).1,hKcomp,hKΩ,
    bump.hasCompactSupport,hbump,hPlateau,?_,?_,?_⟩
  · intro L j hL x hx
    have hLx : L x₀ = x₀ := (hL x₀).trans (deck_fixes_axis ν j x₀ hNormal)
    change dist (L x) x₀ < δ
    rw [← hLx,L.isometry.dist_eq]
    exact hx
  · intro x hx
    obtain ⟨z,hz,t,ht,he⟩ := hLocal x hx
    exact ⟨coord z,t,⟨z,hTprod hz,rfl⟩,⟨ht.1.le,ht.2.le⟩,he⟩
  · intro x hx hxZ
    obtain ⟨z,hz,t,ht,he⟩ := hLocal x hx
    have hzNe : z.2 ≠ 0 := by
      intro hzZero
      have htube : tubeMap Kb (arc.symm (coord z)) ∈ range Kb := by
        rcases z with ⟨l,w⟩
        change w = 0 at hzZero
        subst w
        rw [arclength_pair, tubeMap_zero]
        exact mem_range_self _
      have hxNon : F x ∉ range (Completion.surfaceMap disk) := hxZ.2
      apply hxNon
      rw [he]
      exact (actual_end_surface G side (tubeMap Kb (arc.symm (coord z)),t)).mpr htube
    have hn : ν ≠ 0 := Nat.ne_of_gt C.positive_order
    obtain ⟨w,hw⟩ := NormalCone.coverMap_surjective hn z.2
    have hNorm : ‖w‖ = ‖z.2‖ := by rw [← NormalCone.coverMap_norm ν w, hw]
    have hwNe : w ≠ 0 := by
      intro hz₀
      apply hzNe
      apply norm_eq_zero.mp
      rw [← hNorm, hz₀, norm_zero]
    let z' : ℝ × E2 := (z.1,w)
    have hz' : z' ∈ T := by
      refine ⟨hz.1,?_⟩
      change dist w 0 < ρ
      rw [dist_zero_right,hNorm,← dist_zero_right]
      exact hz.2
    let y := coord z'
    have hy : y ∈ Ksp := ⟨z',hTprod hz',rfl⟩
    have hyN : (coord.symm y).2 ≠ 0 := by
      change (coord.symm (coord z')).2 ≠ 0
      rw [coord.symm_apply_apply]
      exact hwNe
    have hArcN : (arc.symm y).2 ≠ 0 := by
      change ((tubeArclengthSpatialChart Kb c).symm (coord (z.1,w))).2 ≠ 0
      rw [arclength_pair]
      exact hwNe
    let lifted : nativeTubeSourceOpen Kb := ⟨arc.symm y, hRadius (hKΩ hy), hArcN⟩
    have hCover : tubeSourceCover ν (lifted : Source) = arc.symm (coord z) := by
      rcases z with ⟨l,u⟩
      change tubeSourceCover ν (arc.symm (coord (l,w))) = arc.symm (coord (l,u))
      rw [arclength_pair, arclength_pair]
      exact congrArg (fun v : E2 => (longChart.symm l,v)) hw
    have hp : (p y).val = tubeMap Kb (arc.symm (coord z)) := by
      change (regularCoveredParam Kb ν base (lifted : Source)).val = _
      rw [regularCoveredParam_apply]
      change tubeMap Kb (tubeSourceCover ν (lifted : Source)) = _
      rw [hCover]
    refine ⟨y, t, ⟨hy,hKΩ hy,hyN⟩, ⟨ht.1.le,ht.2.le⟩, ?_⟩
    rw [hp]
    exact he
  run_tac liftM (recordBoundary "EXACT_OFF_AXIS_PREIMAGE_AT_UNCHANGED_LONGITUDE_RADIUS_AND_TIME")

run_cmd recordBoundary "DECLARATION_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAxisHasOneCommonArclengthPlateau
