import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAxisHasOneCommonArclengthPlateau
import KnotHolonomy.ProofExecution20261113.OriginalASDActualTimeFirstArclengthTransitionIsALocalMetricIsometry
import KnotHolonomy.ProofExecution20261113.OriginalASDEndChartMetricControlsTheSameOffAxisTransition
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndCoverHasBoundedSheetMultiplicity
import KnotHolonomy.ProofExecution20261113.OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets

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

open KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualEndAxisChartHasOneBoundedCountableBranchCover

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1307:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7d07f972f9db_B1307_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open _root_.Topology
open KnotHolonomy.Dots.Development.ReferenceConnection

private abbrev Space := Model 4
private abbrev Spatial := Model 3
private abbrev Bil := Space →L[ℝ] Space →L[ℝ] ℝ

private def readSpatial (z : Space) : Spatial :=
  WithLp.toLp 2 (fun j : Fin 3 => z.ofLp j.succ)

private def packTimeSpatial (z : ℝ × Spatial) : Space :=
  WithLp.toLp 2 (Fin.cases z.1 z.2.ofLp)

private theorem continuous_readSpatial : Continuous readSpatial :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun j => PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j.succ)

private theorem continuous_packTimeSpatial : Continuous packTimeSpatial := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_snd

private theorem pack_read (z : Space) : packTimeSpatial (z.ofLp 0,readSpatial z) = z := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

private theorem compact_schwartz_plateau {K U : Set Spatial} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (O : Set Spatial) (χ : 𝓢(Spatial,ℝ)), IsOpen O ∧ K ⊆ O ∧
      IsCompact (closure O) ∧ closure O ⊆ U ∧
      HasCompactSupport (χ : Spatial → ℝ) ∧ tsupport χ ⊆ U ∧ EqOn χ 1 (closure O) := by
  obtain ⟨O,ho,hKO,hOU,hO⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨T,hTopen,hOT,hTU,hT⟩ := exists_open_between_and_isCompact_closure hO hU hOU
  obtain ⟨f,h1,h0,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ,Spatial)) (n := ⊤) (s := closure O) (t := T) isClosed_closure
    (by rwa [hTopen.interior_eq])
  have hSupport : Function.support (f : Spatial → ℝ) ⊆ T := by
    intro x hx
    by_contra hn
    exact hx (h0 x hn)
  have hts : tsupport (f : Spatial → ℝ) ⊆ closure T := closure_mono hSupport
  have hcf : HasCompactSupport (f : Spatial → ℝ) :=
    hT.of_isClosed_subset isClosed_closure hts
  refine ⟨O,hcf.toSchwartzMap f.contMDiff.contDiff,ho,hKO,hO,hOU,hcf,hts.trans hTU,?_⟩
  intro x hx
  exact h1.self_of_nhdsSet x hx

run_cmd recordBoundary "COMPACT_COMMON_SCHWARTZ_PLATEAU_AND_TIME_COORDINATES"

private def metricRead (g : SmoothMetric (n := 4) Space) (x : Space) : Bil := g.tensor x

private theorem metricRead_continuous (g : SmoothMetric (n := 4) Space) :
    Continuous (metricRead g) := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hChart : extChartAt (𝓡 4) (0 : Space) = PartialEquiv.refl Space :=
    extChartAt_model_space_eq_id ℝ (0 : Space)
  have hInv (x : Space) : (extChartAt (𝓡 4) (0 : Space)).symm x = x := by
    rw [hChart]
    rfl
  have hFrame (x : Space) (i : Fin 4) :
      (chartFrame (0 : Space) x i : Space) = b i := by
    unfold chartFrame
    rw [hChart]
    change (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) (id : Space → Space) x) _ = _
    rw [mfderiv_id]
    rfl
  have hCoeff (i j : Fin 4) : Continuous (fun x => metricRead g x (b i) (b j)) := by
    have h := g.coefficients_smooth (0 : Space) i j
    have ht : (extChartAt (𝓡 4) (0 : Space)).target = (univ : Set Space) := by
      rw [hChart]
      rfl
    rw [ht] at h
    apply continuousOn_univ.mp
    refine h.continuousOn.congr ?_
    intro x _
    change metricRead g x (b i) (b j) =
      g.tensor ((extChartAt (𝓡 4) (0 : Space)).symm x)
        (chartFrame (0 : Space) x i) (chartFrame (0 : Space) x j)
    rw [hFrame x i,hFrame x j,hInv x]
    rfl
  refine continuous_clm_apply.mpr fun v => continuous_clm_apply.mpr fun w => ?_
  have hRepr (a : Space) : ∑ i : Fin 4, a.ofLp i • b i = a := by
    simpa only [b,EuclideanSpace.basisFun_repr] using b.sum_repr a
  have hSum (x : Space) : metricRead g x v w =
      ∑ i : Fin 4, ∑ j : Fin 4, v.ofLp i * (w.ofLp j * metricRead g x (b i) (b j)) := by
    calc
      _ = metricRead g x (∑ i : Fin 4, v.ofLp i • b i) (∑ j : Fin 4, w.ofLp j • b j) :=
        congrArg₂ (fun a d => metricRead g x a d) (hRepr v).symm (hRepr w).symm
      _ = _ := by
        simp only [map_sum, map_smul, sum_apply, smul_apply,
          smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
  simp_rw [hSum]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_const.mul (hCoeff i j))

private theorem normal_ball_nonempty (x : Space) {r : ℝ} (hr : 0 < r)
    (hx : ASDGeometry.normalProjection x = 0) :
    (Metric.ball x r \ {v : Space | ASDGeometry.normalProjection v = 0}).Nonempty := by
  let e : Space := EuclideanSpace.basisFun (Fin 4) ℝ 2
  have heNorm : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one 2
  have he : ASDGeometry.normalProjection e ≠ 0 := by
    intro h
    have hs := congrArg (fun a : Model 2 => a.ofLp 0) h
    simp [e, ASDGeometry.normalProjection, innerSL_apply_apply,
      EuclideanSpace.inner_single_left] at hs
  refine ⟨x + (r / 2) • e, ?_, ?_⟩
  · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (half_pos hr),heNorm,mul_one]
    exact half_lt_self hr
  · intro heq
    apply he
    change ASDGeometry.normalProjection (x + (r / 2) • e) = 0 at heq
    rw [map_add,map_smul,hx,zero_add] at heq
    exact (smul_eq_zero.mp heq).resolve_left (ne_of_gt (half_pos hr))

run_cmd recordBoundary "ONE_CONTINUOUS_POSITIVE_COVER_METRIC_AND_NONEMPTY_PUNCTURED_BALL"

private theorem restrict_original_jacobian
    (e : OpenPartialHomeomorph Space Space) {W P : Set Space}
    (hW : IsOpen W) (hP : MeasurableSet P) (hPW : P ⊆ W) (hWS : W ⊆ e.source)
    (hQ : MeasurableSet ((e : Space → Space) '' P)) (d : Space → ℝ≥0∞)
    (hMP : MeasurePreserving (W.indicator (fun x => e x))
      (((volume : Measure Space).restrict W).withDensity d)
      ((volume : Measure Space).restrict ((e : Space → Space) '' W))) :
    MeasurePreserving (P.indicator (fun x => e x))
      (((volume : Measure Space).restrict P).withDensity d)
      ((volume : Measure Space).restrict ((e : Space → Space) '' P)) := by
  classical
  let f := W.indicator (fun x => e x)
  let Q := (e : Space → Space) '' P
  have hPre : f ⁻¹' Q ∩ W = P := by
    ext x
    constructor
    · rintro ⟨hx,hxW⟩
      change f x ∈ Q at hx
      rw [show f x = e x from indicator_of_mem hxW _] at hx
      obtain ⟨y,hy,he⟩ := hx
      exact (e.injOn (hWS (hPW hy)) (hWS hxW) he) ▸ hy
    · intro hx
      refine ⟨?_,hPW hx⟩
      change f x ∈ Q
      rw [show f x = e x from indicator_of_mem (hPW hx) _]
      exact ⟨x,hx,rfl⟩
  have hQW : Q ⊆ (e : Space → Space) '' W := image_mono hPW
  have hMP' := hMP.restrict_preimage hQ
  have hPreMeas : MeasurableSet (f ⁻¹' Q) := hMP.measurable hQ
  change MeasurePreserving f
    ((((volume : Measure Space).restrict W).withDensity d).restrict (f ⁻¹' Q))
    (((volume : Measure Space).restrict ((e : Space → Space) '' W)).restrict Q) at hMP'
  rw [restrict_withDensity hPreMeas,Measure.restrict_restrict hPreMeas,hPre,
    Measure.restrict_restrict hQ,inter_eq_left.mpr hQW] at hMP'
  have hMeas : Measurable (P.indicator (fun x => e x)) :=
    ((e.continuousOn.mono (hPW.trans hWS)).measurable_piecewise
      continuous_zero.continuousOn hP)
  refine hMP'.congr hMeas ?_
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem hP] with x hx
  rw [indicator_of_mem hx]
  exact indicator_of_mem (hPW hx) _

run_cmd recordBoundary "ACTUAL_CHANGE_OF_VARIABLES_RESTRICTS_TO_MEASURABLE_BRANCH_PIECES"

set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedTactic false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
theorem the_native_axis_neighborhood_has_countably_many_true_metric_branches_with_one_uniform_bound :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk),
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
          (∀ x ∈ closure O, x ∈ Z → ∃ (y : W) (t : Completion.PositiveTime),
            y ∈ Ksp ∩ Ω ∧ t.val ∈ Icc a b ∧ F x = em ((p y).val,t)) ∧
          let sp := fun x : V => (WithLp.toLp 2 (fun j : Fin 3 => x.ofLp j.succ) : W);
          let AX := {x : V | ASDGeometry.normalProjection x = 0};
          let degree := Nat.card (CompatibleCover.deckSubgroup ν);
          ∃ (Ωp : Set W) (χp : 𝓢(W, ℝ)) (L : Set V)
            (Uj : ℕ → Set V) (Pj : ℕ → Set V)
            (e : ℕ → OpenPartialHomeomorph V V) (τ : ℕ → V → Completion.PositiveTime)
            (M lo hi : ℝ),
            IsOpen Ωp ∧ Ksp ⊆ Ωp ∧ IsCompact (closure Ωp) ∧ closure Ωp ⊆ Ωall ∧
            HasCompactSupport (χp : W → ℝ) ∧ tsupport χp ⊆ Ωall ∧
            Set.EqOn χp 1 (closure Ωp) ∧ IsCompact L ∧
            0 < M ∧ 0 < lo ∧ lo ≤ hi ∧ 0 < degree ∧
            (⋃ k, Uj k) = O \ AX ∧ (⋃ k, Pj k) = O \ AX ∧
            (∀ k l, k ≠ l → Disjoint (Pj k) (Pj l)) ∧
            (∀ k, MeasurableSet (Pj k) ∧ Pj k ⊆ Uj k) ∧
            (∀ k, IsOpen (Uj k) ∧ IsCompact (closure (Uj k)) ∧
              closure (Uj k) ⊆ (e k).source ∩ (O \ AX) ∧
              (e k).source ⊆ Z ∧
              ContDiffOn ℝ ∞ (e k) (e k).source ∧
              ContDiffOn ℝ ∞ (e k).symm (e k).target ∧
              (∀ z ∈ (e k).source,
                sp (e k z) ∈ Ω ∧ F z = em ((p (sp (e k z))).val,τ k z) ∧
                (e k z).ofLp 0 = (τ k z).val ∧ 1 < (τ k z).val) ∧
              (∀ z ∈ closure (Uj k), e k z ∈ L ∧ sp (e k z) ∈ Ωp)) ∧
            let Jac := fun (k : ℕ) (x : V) =>
              |LinearMap.det (fderiv ℝ (fun z : V => e k z) x).toLinearMap|;
            (∀ k x, x ∈ Uj k →
              ‖fderiv ℝ (fun z : V => e k z) x‖ ≤ M ∧
              ‖fderiv ℝ (fun z : V => (e k).symm z) (e k x)‖ ≤ M ∧
              lo ≤ Jac k x ∧ Jac k x ≤ hi) ∧
            (∀ k, MeasurePreserving ((Pj k).indicator (fun x : V => e k x))
              (((volume : Measure V).restrict (Pj k)).withDensity
                (fun x => ENNReal.ofReal (Jac k x)))
              ((volume : Measure V).restrict ((e k : V → V) '' (Pj k)))) ∧
            Measure.sum (fun k => (volume : Measure V).restrict ((e k : V → V) '' (Pj k))) ≤
              (degree : ℝ≥0∞) • (volume : Measure V)

:= by
  classical
  intro K disk ν omega S hGeom s G C V W Z U F side Kb B em base c k R hk hRpos hR
  intro Ωall Ω arc p x₀ t₀ a b ha ht₀a ht₀b hx₀ hxAxis hCenter
  obtain ⟨δ,Ksp,χ,hδ,hOcomp,hOU,hKcomp,hKΩ,hχcomp,hχsup,hχone,hDeck,hEvery,hOff⟩ :=
    OriginalASDPhysicalEndAxisHasOneCommonArclengthPlateau.the_original_end_axis_neighborhood_uses_one_genuine_arclength_plateau_on_every_branch
      S s side base c k R hk hRpos hR x₀ t₀ a b ha ht₀a ht₀b hx₀ hxAxis hCenter
  refine ⟨δ,Ksp,χ,hδ,hOcomp,hOU,hKcomp,hKΩ,hχcomp,hχsup,hχone,hDeck,hEvery,hOff,?_⟩
  intro sp AX degree
  let O : Set V := Metric.ball x₀ δ
  let D : Set V := O \ AX
  have hAX : IsClosed AX := isClosed_singleton.preimage ASDGeometry.normalProjection.continuous
  have hDO : IsOpen D := (Metric.isOpen_ball : IsOpen O).sdiff hAX
  have hDZ : D ⊆ Z := by
    intro x hx
    have hxU : x ∈ U := hOU (subset_closure hx.1)
    have hAxis : ASDGeometry.normalProjection x ≠ 0 := hx.2
    change x ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
    rw [original_off_axis_source_eq]
    exact ⟨hxU,hAxis⟩
  obtain ⟨Ωp,χp,ho,hKp,hOpc,hOpΩ,hχpc,hχps,hχp1⟩ :=
    compact_schwartz_plateau hKcomp (tubeArclengthSpatialRegion_isOpen Kb c R) hKΩ
  let a' := (1 + a) / 2
  let b' := b + 1
  have ha' : a' < a := by dsimp [a']; linarith
  have hb' : b < b' := by dsimp [b']; linarith
  let L : Set V := packTimeSpatial '' (Icc a' b' ×ˢ closure Ωp)
  have hLc : IsCompact L := (isCompact_Icc.prod hOpc).image continuous_packTimeSpatial
  let Target : Set V := (fun z : V => z.ofLp 0) ⁻¹' Ioo a' b' ∩ sp ⁻¹' Ωp
  have hTargetOpen : IsOpen Target :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0)).inter
      (ho.preimage continuous_readSpatial)
  have hTarget (z : V) (hz : z ∈ Target) : z ∈ L ∧ sp z ∈ Ωp := by
    refine ⟨⟨(z.ofLp 0,sp z),⟨⟨hz.1.1.le,hz.1.2.le⟩,subset_closure hz.2⟩,?_⟩,hz.2⟩
    exact pack_read z
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨gc, _, hB1296⟩ :=
    OriginalASDActualTimeFirstArclengthTransitionIsALocalMetricIsometry.the_real_time_first_arclength_branch_pulls_back_the_same_full_cover_metric
      S hGeom s
  let Reads (e : OpenPartialHomeomorph V V) (τ : V → Completion.PositiveTime) : Prop :=
    ∀ z ∈ e.source, sp (e z) ∈ Ω ∧ F z = em ((p (sp (e z))).val,τ z) ∧
      (e z).ofLp 0 = (τ z).val ∧ 1 < (τ z).val
  let Metrics (e : OpenPartialHomeomorph V V) : Prop :=
    ∀ z ∈ e.source, ∀ v w : V, metricRead gc z v w =
      inner ℝ (fderiv ℝ (fun q : V => e q) z v) (fderiv ℝ (fun q : V => e q) z w)
  let Good (e : OpenPartialHomeomorph V V) (τ : V → Completion.PositiveTime) : Prop :=
    e.source ⊆ Z ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      Reads e τ ∧ Metrics e
  let Fits (Q : Set V) (e : OpenPartialHomeomorph V V) : Prop :=
    IsOpen Q ∧ IsCompact (closure Q) ∧ closure Q ⊆ e.source ∩ D ∧
      ∀ z ∈ closure Q, e z ∈ L ∧ sp (e z) ∈ Ωp
  have hChoice (x : D) : ∃ (Q : Set V) (e : OpenPartialHomeomorph V V)
      (τ : V → Completion.PositiveTime), x.val ∈ Q ∧ Good e τ ∧ Fits Q e := by
    have hxZ : x.val ∈ Z := hDZ x.property
    obtain ⟨y,t,hy,ht,hF⟩ := hOff x.val (subset_closure x.property.1) hxZ
    obtain ⟨e,τ,hxe,hSource,hY,hT,hCD,hCDi,hRead,hMet⟩ :=
      hB1296 side base c R hR x.val y t hxZ hy.2 (ha.trans_le ht.1) hF
    have hXTarget : e x.val ∈ Target := by
      refine ⟨?_,?_⟩
      · change (e x.val).ofLp 0 ∈ Ioo a' b'
        rw [(hRead x.val hxe).2.2.1,hT]
        exact ⟨ha'.trans_le ht.1,ht.2.trans_lt hb'⟩
      · change sp (e x.val) ∈ Ωp
        have hY' : sp (e x.val) = y := hY
        rw [hY']
        exact hKp hy.1
    let Neighborhood := (e.source ∩ e ⁻¹' Target) ∩ D
    have hNopen : IsOpen Neighborhood :=
      (e.continuousOn.isOpen_inter_preimage e.open_source hTargetOpen).inter hDO
    obtain ⟨Q,hQo,hxQ,hQcl,hQc⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton (x := x.val)) hNopen
      (singleton_subset_iff.mpr ⟨⟨hxe,hXTarget⟩,x.property⟩)
    have hRead' : Reads e τ := by
      intro z hz
      obtain ⟨hsp,hTime,hValue,_,he⟩ := hRead z hz
      exact ⟨hsp,he,hValue,hTime⟩
    refine ⟨Q,e,τ,hxQ (mem_singleton _),⟨hSource,hCD,hCDi,hRead',hMet⟩,
      ⟨hQo,hQc,fun z hz => ⟨(hQcl hz).1.1,(hQcl hz).2⟩,?_⟩⟩
    exact fun z hz => hTarget (e z) (hQcl hz).1.2
  choose Q σ t hAt hGood hFit using hChoice
  have hCover : D ⊆ ⋃ x : D, Q x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hAt ⟨x,hx⟩⟩
  letI : Nonempty D := (normal_ball_nonempty x₀ hδ hxAxis).to_subtype
  obtain ⟨ix,hIx⟩ := (HereditarilyLindelofSpace.isLindelof D).indexed_countable_subcover
    Q (fun x => (hFit x).1) hCover
  let Uj : ℕ → Set V := Q ∘ ix
  let Pj : ℕ → Set V := disjointed Uj
  let e : ℕ → OpenPartialHomeomorph V V := σ ∘ ix
  let τ : ℕ → V → Completion.PositiveTime := t ∘ ix
  have hu (j : ℕ) : Fits (Uj j) (e j) := hFit (ix j)
  have he (j : ℕ) : Good (e j) (τ j) := hGood (ix j)
  have hUjEq : (⋃ j, Uj j) = D := Set.Subset.antisymm
    (iUnion_subset fun j x hx => ((hu j).2.2.1 (subset_closure hx)).2) hIx
  have hPjEq : (⋃ j, Pj j) = D := (iSup_disjointed Uj).trans hUjEq
  have hPjDisj (j l : ℕ) (hjl : j ≠ l) : Disjoint (Pj j) (Pj l) :=
    disjoint_disjointed Uj hjl
  have hp (j : ℕ) : MeasurableSet (Pj j) ∧ Pj j ⊆ Uj j :=
    ⟨MeasurableSet.disjointed (fun l => (hu l).1.measurableSet) j,disjointed_le Uj j⟩
  have hUS (j : ℕ) : Uj j ⊆ (e j).source :=
    fun _ hx => ((hu j).2.2.1 (subset_closure hx)).1
  have hMetricPos (x : V) (v : V) (hv : v ≠ 0) : 0 < metricRead gc x v v :=
    gc.positive x v hv
  obtain ⟨M,lo,hi,hM,hlo,hhi,hBound⟩ :=
    OriginalASDEndChartMetricControlsTheSameOffAxisTransition.the_same_end_metric_identity_controls_the_original_chart_jacobian_uniformly
      (closure O) L hOcomp hLc (metricRead gc) (fun _ => innerSL ℝ)
      (metricRead_continuous gc).continuousOn continuousOn_const
      (fun x _ v hv => hMetricPos x v hv) (fun _ _ _ hv => real_inner_self_pos.mpr hv)
  have hB (j : ℕ) := hBound (e j) (Uj j) (hu j).1
    (fun x hx => subset_closure ((hu j).2.2.1 (subset_closure hx)).2.1)
    (hUS j) (fun x hx => ((hu j).2.2.2 x (subset_closure hx)).1)
    (he j).2.1 (he j).2.2.1
    (fun x hx => (he j).2.2.2.2 x (hUS j hx))
  run_tac liftM (recordBoundary "COUNTABLE_ACTUAL_BRANCHES_AND_ONE_UNIFORM_DERIVATIVE_BOUND")
  obtain ⟨hDegree,_,hOverlap⟩ :=
    OriginalASDActualEndCoverHasBoundedSheetMultiplicity.the_same_actual_uniformizing_end_branches_have_the_native_finite_multiplicity
      S s
  obtain ⟨hQMeas,_,hSum⟩ := hOverlap side base c R e τ Pj
    (fun j => ⟨(hp j).1,(hp j).2.trans (hUS j),((hp j).2.trans (hUS j)).trans (he j).1⟩)
    hPjDisj (fun j x hx => by
      have hr := (he j).2.2.2.1 x (hUS j ((hp j).2 hx))
      exact ⟨hr.2.2.1,hr.2.1⟩)
  let Jac := fun (j : ℕ) (x : V) => |LinearMap.det (fderiv ℝ (fun z : V => e j z) x).toLinearMap|
  have hMP (j : ℕ) : MeasurePreserving ((Pj j).indicator (fun x : V => e j x))
      (((volume : Measure V).restrict (Pj j)).withDensity (fun x => ENNReal.ofReal (Jac j x)))
      ((volume : Measure V).restrict ((e j : V → V) '' (Pj j))) := by
    obtain ⟨_,_,_,hMap,_⟩ :=
      OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets.the_actual_nonlinear_chart_and_frame_transport_the_same_four_weak_jets
        ℝ ℝ (e j) (Uj j) (hu j).1 (hu j).2.1
        (fun _ hx => ((hu j).2.2.1 hx).1) (he j).2.1 (he j).2.2.1
        (fun _ => 0) contDiffOn_const
    exact restrict_original_jacobian (e j) (hu j).1 (hp j).1 (hp j).2 (hUS j) (hQMeas j)
      (fun x => ENNReal.ofReal (Jac j x)) hMap
  refine ⟨Ωp,χp,L,Uj,Pj,e,τ,M,lo,hi,ho,hKp,hOpc,hOpΩ,hχpc,hχps,hχp1,hLc,
    hM,hlo,hhi,hDegree,hUjEq,hPjEq,hPjDisj,hp,?_,hB,hMP,hSum⟩
  exact fun j => ⟨(hu j).1,(hu j).2.1,(hu j).2.2.1,(he j).1,(he j).2.1,
    (he j).2.2.1,(he j).2.2.2.1,(hu j).2.2.2⟩

run_cmd recordBoundary "DECLARATION_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualEndAxisChartHasOneBoundedCountableBranchCover
