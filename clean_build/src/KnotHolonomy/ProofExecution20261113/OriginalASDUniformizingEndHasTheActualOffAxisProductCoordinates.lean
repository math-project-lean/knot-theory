import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDProductEndTimeHasParallelDifferentialInTheSameCover
import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDUniformizingEndHasTheActualOffAxisProductCoordinates

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1207:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e82104abb146_B1207_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev V4 := Model 4
private abbrev V3 := Model 3
private abbrev EndSource := UnitS3 × Completion.PositiveTime

set_option linter.style.haveILetI false in
private theorem genuine_end_inverse {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (side : Bool) (seed : EndSource) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let em := ASDGeometry.openEndMap (d := d) side;
    IsOpen (range em) ∧ ContMDiff Completion.ambientEndModel (𝓡 4) ∞ em ∧
    ∃ inv : Completion.Ambient d → EndSource,
      (∀ p, inv (em p) = p) ∧
      (∀ x ∈ range em, em (inv x) = x ∧ ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ inv x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro em
  have he : Topology.IsOpenEmbedding em := by
    cases side
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have hi : IsImmersion Completion.ambientEndModel (𝓡 4) ∞ em := by
    cases side
    · exact G.innerOpenEnd_immersion
    · exact G.outerOpenEnd_immersion
  letI : Nonempty EndSource := ⟨seed⟩
  let chart := he.toOpenPartialHomeomorph em
  let inv := chart.symm
  have hRight (x : Completion.Ambient d) (hx : x ∈ range em) : em (inv x) = x :=
    he.toOpenPartialHomeomorph_right_inv em hx
  refine ⟨he.isOpen_range, fun p => (hi.isImmersionAt p).contMDiffAt,
    inv, fun _ => he.toOpenPartialHomeomorph_left_inv em, ?_⟩
  intro x hx
  have hCont : ContinuousAt inv x := by
    apply chart.continuousOn_symm.continuousAt
    rw [show chart.target = range em from he.toOpenPartialHomeomorph_target em]
    exact he.isOpen_range.mem_nhds hx
  have hGerm : em ∘ inv =ᶠ[𝓝 x] id := by
    filter_upwards [he.isOpen_range.mem_nhds hx] with y hy using hRight y hy
  have hComp : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (em ∘ inv) x :=
    contMDiffAt_id.congr_of_eventuallyEq hGerm
  exact ⟨hRight x hx, (ContMDiffAt.iff_comp_isImmersionAtOfComplement
    ((hi.isImmersionAt (inv x)).isImmersionAtOfComplement_complement)).mpr ⟨hCont,hComp⟩⟩

private theorem native_tangent_transport {M : Type u} [TopologicalSpace M]
    [ChartedSpace V4 M] {p q : M} (h : p = q) (v : TangentSpace (𝓡 4) p) :
    Eq.mp (congrArg (fun y : M => TangentSpace (𝓡 4) y) h) v =
      tangentSpaceCast (𝓡 4) p q v := by
  subst q
  rfl

set_option linter.style.haveILetI false in
private theorem genuine_cover_injective_derivative {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ x : ASDAdjoint.OffAxisSource (G := G) ν C,
      Function.Injective (ASDGeometry.uniformizingDerivative G ν C x.val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro x
  have hn : ASDGeometry.normalProjection x.val ≠ 0 :=
    ((Set.ext_iff.mp (original_off_axis_source_eq ν C) x.val).mp x.property).2
  obtain ⟨j,hjx,hj,hji⟩ := original_uniformizing_map_smooth_local_inverse G hν C x
  have he : (j : V4 → Completion.Ambient d) = ASDGeometry.uniformizingMap G ν C := funext hj
  have hjc : ContMDiffAt (𝓡 4) (𝓡 4) ∞ j x.val :=
    he ▸ ASDGeometry.uniformizingMap_contMDiffAt G ν C x.property.1 hn
  have hji' : ContMDiffAt (𝓡 4) (𝓡 4) ∞ j.symm (j x.val) := by
    rw [hj]
    exact hji
  obtain ⟨D,hD⟩ := original_smooth_local_coordinate_mfderiv_invertible j x.val hjx hjc hji'
  have hd : Function.Injective (mfderiv (𝓡 4) (𝓡 4) j x.val) := by
    rw [← hD]
    exact D.injective
  change Function.Injective (mfderiv (𝓡 4) (𝓡 4) (ASDGeometry.uniformizingMap G ν C) x.val)
  exact he ▸ hd

run_cmd recordBoundary "ACTUAL_END_INVERSE_AND_COVER_DERIVATIVE_INJECTIVITY"

private theorem model_split_bijective (D : V4 →L[ℝ] V3 × ℝ)
    (h : Function.Injective D) : Function.Bijective D := by
  have hdim : Module.finrank ℝ V4 = Module.finrank ℝ (V3 × ℝ) := by
    simp [Module.finrank_prod]
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp h⟩

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem same_actual_off_axis_end_uses_the_literal_boundary_chart_and_outward_time :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk),
  let G := S.completion;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let C := S.atlas.charts s;
  let V := Model 4;
  let W := Model 3;
  let Ω := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
  let F := ASDGeometry.uniformizingMap G ν C.chart;
  let height := actualCompletedHeight disk ∘ F;
  ∀ (e : Bool) (z : V), z ∈ Ω →
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
    let em := ASDGeometry.openEndMap (d := disk) e;
    ∀ (p : B × Completion.PositiveTime), 1 < p.2.val →
      F z = em (p.1.val,p.2) →
      ∃ (O : Set V) (b : V → B) (t : V → Completion.PositiveTime) (a : B),
        let c := extChartAt (𝓡 3) a;
        let split := fun x : V => (c (b x),(t x).val);
        let ep := fun x : V => ((b x).val,t x);
        IsOpen O ∧ z ∈ O ∧ O ⊆ Ω ∧ b z = p.1 ∧ t z = p.2 ∧
        (∀ x ∈ O, 1 < (t x).val ∧ em (ep x) = F x ∧ b x ∈ c.source ∧ height x = (t x).val) ∧
        ContMDiffOn 𝓘(ℝ,V) (𝓡 3) ∞ b O ∧
        ContDiffOn ℝ ∞ split O ∧
        (∀ x ∈ O, Function.Bijective (fderiv ℝ split x)) ∧
        ∀ x ∈ O, ∀ v : V,
          let v₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v;
          let sb := mfderiv 𝓘(ℝ,V) (𝓡 3) b x v₀;
          let st := fderiv ℝ height x v;
          let u : TangentSpace Completion.ambientEndModel (ep x) :=
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : B → UnitS3) (b x) sb,st);
          (fderiv ℝ split x v).1 = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (b x)))
            (mfderiv (𝓡 3) 𝓘(ℝ,W) c (b x) sb) ∧
          (fderiv ℝ split x v).2 = st ∧
          ∃ h : em (ep x) = F x,
            Eq.mp (congrArg (fun q : Completion.Ambient disk => TangentSpace (𝓡 4) q) h)
              (mfderiv Completion.ambientEndModel (𝓡 4) em (ep x) u) =
            ASDGeometry.uniformizingDerivative G ν C.chart x v₀ := by
  classical
  intro K disk ν omega S s G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro C V W Ω F height e z hz B em p hpt hp
  have hΩ : IsOpen Ω := original_off_axis_source_isOpen G ν C.chart
  have hFAt (x : V) (hx : x ∈ Ω) : ContMDiffAt 𝓘(ℝ,V) (𝓡 4) ∞ F x := by
    have hn : ASDGeometry.normalProjection x ≠ 0 := by
      change x ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart at hx
      rw [original_off_axis_source_eq ν C.chart] at hx
      exact hx.2
    exact ASDGeometry.uniformizingMap_contMDiffAt G ν C.chart hx.1 hn
  obtain ⟨hEndOpen,hEm,inv,hLeft,hInv⟩ := genuine_end_inverse G e (p.1.val,p.2)
  let O₀ := Ω ∩ F ⁻¹' range em
  have hO₀ : IsOpen O₀ := (show ContinuousOn F Ω from fun x hx =>
    (hFAt x hx).continuousAt.continuousWithinAt).isOpen_inter_preimage hΩ hEndOpen
  have hz₀ : z ∈ O₀ := ⟨hz,⟨(p.1.val,p.2),hp.symm⟩⟩
  let r : V → EndSource := inv ∘ F
  have hr (x : V) (hx : x ∈ O₀) : em (r x) = F x := (hInv (F x) hx.2).1
  have hrAt (x : V) (hx : x ∈ O₀) :
      ContMDiffAt 𝓘(ℝ,V) Completion.ambientEndModel ∞ r x :=
    ((hInv (F x) hx.2).2).comp x (hFAt x hx.1)
  have hrz : r z = (p.1.val,p.2) := by
    change inv (F z) = _
    rw [hp]
    exact hLeft _
  let b : V → B := fun x =>
    if h : em (r x) ∉ range (Completion.surfaceMap disk) then ASDGeometry.endBoundaryPoint G e (r x) h
    else p.1
  let t : V → Completion.PositiveTime := fun x => (r x).2
  have hbVal (x : V) (hx : x ∈ O₀) : (b x).val = (r x).1 := by
    have hm : em (r x) ∉ range (Completion.surfaceMap disk) := (hr x hx).symm ▸ hx.1.2
    change (if h : em (r x) ∉ range (Completion.surfaceMap disk) then
      ASDGeometry.endBoundaryPoint G e (r x) h else p.1).val = _
    rw [dite_eq_left hm]
    rfl
  have hbAt (x : V) (hx : x ∈ O₀) : ContMDiffAt 𝓘(ℝ,V) (𝓡 3) ∞ b x := by
    apply (ContMDiffAt.subtypeVal_comp_iff
      (KnotHolonomy.Family.KnotComplement.complementOpen (ASDGeometry.endKnot (K := K) e)) b x).mp
    apply (hrAt x hx).fst.congr_of_eventuallyEq
    filter_upwards [hO₀.mem_nhds hx] with y hy using hbVal y hy
  have htAt (x : V) (hx : x ∈ O₀) : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ t x :=
    (hrAt x hx).snd
  have hbz : b z = p.1 := Subtype.ext ((hbVal z hz₀).trans (congrArg Prod.fst hrz))
  have htz : t z = p.2 := congrArg Prod.snd hrz
  let a : B := p.1
  let c := extChartAt (𝓡 3) a
  let ep : V → EndSource := fun x => ((b x).val,t x)
  let split : V → W × ℝ := fun x => (c (b x),(t x).val)
  let O₁ := O₀ ∩ b ⁻¹' c.source
  let O := O₁ ∩ t ⁻¹' ((Subtype.val : Completion.PositiveTime → ℝ) ⁻¹' Ioi 1)
  have hbC : ContinuousOn b O₀ := fun x hx => (hbAt x hx).continuousAt.continuousWithinAt
  have htC : ContinuousOn t O₁ := fun x hx => (htAt x hx.1).continuousAt.continuousWithinAt
  have hO₁ : IsOpen O₁ := hbC.isOpen_inter_preimage hO₀ (isOpen_extChartAt_source a)
  have hO : IsOpen O := htC.isOpen_inter_preimage hO₁ (isOpen_Ioi.preimage continuous_subtype_val)
  have hzO : z ∈ O := by
    refine ⟨⟨hz₀, ?_⟩, ?_⟩
    · change b z ∈ c.source
      rw [hbz]
      exact mem_extChartAt_source a
    · change 1 < (t z).val
      rw [htz]
      exact hpt
  have hE (x : V) (hx : x ∈ O) : em (ep x) = F x := by
    have he : ep x = r x := Prod.ext (hbVal x hx.1.1) rfl
    rw [he, hr x hx.1.1]
  have hTime (x : V) (hx : x ∈ O) : height x = (t x).val := by
    have hh := actualCompletedHeight_openEnd disk e (ep x)
    change actualCompletedHeight disk (em (ep x)) = (t x).val at hh
    rw [hE x hx] at hh
    exact hh
  run_tac liftM (recordBoundary "ACTUAL_PUNCTURED_END_CHART_AND_LITERAL_TIME_SELECTED")
  let inc : B → UnitS3 := Subtype.val
  have hInc : ContMDiff (𝓡 3) (𝓡 3) ∞ inc :=
    contMDiff_subtype_val (I := 𝓡 3)
      (U := KnotHolonomy.Family.KnotComplement.complementOpen (ASDGeometry.endKnot (K := K) e))
  have hCoordAt (x : V) (hx : x ∈ O) : ContMDiffAt (𝓡 3) 𝓘(ℝ,W) ∞ c (b x) := by
    apply contMDiffAt_extChartAt'
    have h : b x ∈ c.source := hx.1.2
    simpa only [c, extChartAt_source] using h
  have hSpatial (x : V) (hx : x ∈ O) : ContDiffAt ℝ ∞ (c ∘ b) x :=
    ((hCoordAt x hx).comp x (hbAt x hx.1.1)).contDiffAt
  have hTemporal (x : V) (hx : x ∈ O) : ContDiffAt ℝ ∞ (fun y => (t y).val) x :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := Completion.positiveTimeOpen)).contMDiffAt.comp x
      (htAt x hx.1.1)).contDiffAt
  have hSplit : ContDiffOn ℝ ∞ split O := fun x hx =>
    ((hSpatial x hx).prodMk (hTemporal x hx)).contDiffWithinAt
  let sourceVector (x : V) (v : V) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
  let sb (x : V) (v : V) := mfderiv 𝓘(ℝ,V) (𝓡 3) b x (sourceVector x v)
  let st (x : V) (v : V) := fderiv ℝ height x v
  let out (x : V) (v : V) : TangentSpace Completion.ambientEndModel (ep x) :=
    (mfderiv (𝓡 3) (𝓡 3) inc (b x) (sb x v), st x v)
  have hFirst (x : V) (hx : x ∈ O) (v : V) :
      (fderiv ℝ split x v).1 = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (b x)))
        (mfderiv (𝓡 3) 𝓘(ℝ,W) c (b x) (sb x v)) := by
    have hp := ((hSpatial x hx).differentiableAt (by simp)).hasFDerivAt.prodMk
      ((hTemporal x hx).differentiableAt (by simp)).hasFDerivAt
    rw [show fderiv ℝ split x = _ from hp.fderiv]
    change fderiv ℝ (c ∘ b) x v = _
    have hs := mfderiv_comp x ((hCoordAt x hx).mdifferentiableAt (by simp))
      ((hbAt x hx.1.1).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hs
    exact congrArg (fun (D : V →L[ℝ] W) => D v) hs
  have hSecond (x : V) (hx : x ∈ O) (v : V) : (fderiv ℝ split x v).2 = st x v := by
    have hp := ((hSpatial x hx).differentiableAt (by simp)).hasFDerivAt.prodMk
      ((hTemporal x hx).differentiableAt (by simp)).hasFDerivAt
    rw [show fderiv ℝ split x = _ from hp.fderiv]
    change fderiv ℝ (fun y => (t y).val) x v = fderiv ℝ height x v
    have htG : height =ᶠ[𝓝 x] (fun y => (t y).val) := by
      filter_upwards [hO.mem_nhds hx] with y hy using hTime y hy
    rw [htG.fderiv_eq (𝕜 := ℝ)]
  have hTimeNative (x : V) (hx : x ∈ O) (v : V) :
      mfderiv 𝓘(ℝ,V) 𝓘(ℝ,ℝ) t x (sourceVector x v) = st x v := by
    have hi := original_open_real_inclusion_has_native_derivative Completion.positiveTimeOpen (t x)
    have ht := mfderiv_comp x hi.mdifferentiableAt
      ((htAt x hx.1.1).mdifferentiableAt (by simp))
    rw [hi.mfderiv, mfderiv_eq_fderiv] at ht
    have htG : height =ᶠ[𝓝 x] (Subtype.val ∘ t : V → ℝ) := by
      filter_upwards [hO.mem_nhds hx] with y hy using hTime y hy
    rw [← htG.fderiv_eq (𝕜 := ℝ)] at ht
    exact (congrArg (fun (D : V →L[ℝ] ℝ) => D v) ht).symm
  have hEpMd (x : V) (hx : x ∈ O) :
      MDifferentiableAt 𝓘(ℝ,V) Completion.ambientEndModel ep x :=
    ((hInc.contMDiffAt.comp x (hbAt x hx.1.1)).mdifferentiableAt (by simp)).prodMk
      ((htAt x hx.1.1).mdifferentiableAt (by simp))
  have hEpD (x : V) (hx : x ∈ O) (v : V) :
      mfderiv 𝓘(ℝ,V) Completion.ambientEndModel ep x (sourceVector x v) = out x v := by
    change mfderiv 𝓘(ℝ,V) Completion.ambientEndModel
      (fun y => ((inc ∘ b) y,t y)) x (sourceVector x v) = out x v
    rw [mfderiv_prodMk
      ((hInc.contMDiffAt.comp x (hbAt x hx.1.1)).mdifferentiableAt (by simp))
      ((htAt x hx.1.1).mdifferentiableAt (by simp))]
    apply Prod.ext
    · exact congrArg (fun L => L (sourceVector x v)) (mfderiv_comp x
        (hInc.contMDiffAt.mdifferentiableAt (by simp)) ((hbAt x hx.1.1).mdifferentiableAt (by simp)))
    · exact hTimeNative x hx v
  have hNative (x : V) (hx : x ∈ O) (v : V) :
      Eq.mp (congrArg (fun q : Completion.Ambient disk => TangentSpace (𝓡 4) q) (hE x hx))
        (mfderiv Completion.ambientEndModel (𝓡 4) em (ep x) (out x v)) =
      ASDGeometry.uniformizingDerivative G ν C.chart x (sourceVector x v) := by
    have hG : em ∘ ep =ᶠ[𝓝 x] F := by
      filter_upwards [hO.mem_nhds hx] with y hy using hE y hy
    have hd := hG.symm.mfderiv_eq (I := 𝓘(ℝ,V)) (I' := 𝓡 4)
    rw [mfderiv_comp x ((hEm (ep x)).mdifferentiableAt (by simp)) (hEpMd x hx)] at hd
    have hv := congrArg (fun L => L (sourceVector x v)) hd
    change ASDGeometry.uniformizingDerivative G ν C.chart x (sourceVector x v) =
      tangentSpaceCast (𝓡 4) (em (ep x)) (F x)
        (mfderiv Completion.ambientEndModel (𝓡 4) em (ep x)
          (mfderiv 𝓘(ℝ,V) Completion.ambientEndModel ep x (sourceVector x v))) at hv
    rw [hEpD x hx v] at hv
    exact (native_tangent_transport (hE x hx) _).trans hv.symm
  run_tac liftM (recordBoundary "EXACT_TWO_DERIVATIVE_COMPONENTS_AND_AMBIENT_TANGENT_TRANSPORT")
  have hBij (x : V) (hx : x ∈ O) : Function.Bijective (fderiv ℝ split x) := by
    apply model_split_bijective
    intro u v he
    have h1 := congrArg Prod.fst he
    rw [hFirst x hx u, hFirst x hx v] at h1
    have hs0 := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (b x))).injective h1
    have hCoordinateInv : (mfderiv (𝓡 3) 𝓘(ℝ,W) c (b x)).IsInvertible :=
      isInvertible_mfderiv_extChartAt hx.1.2
    obtain ⟨D,hD⟩ := hCoordinateInv
    have hs : sb x u = sb x v := by
      apply D.injective
      change D.toContinuousLinearMap (sb x u) = D.toContinuousLinearMap (sb x v)
      rw [hD]
      exact hs0
    have ht := congrArg Prod.snd he
    rw [hSecond x hx u, hSecond x hx v] at ht
    have hOut : out x u = out x v := Prod.ext (congrArg (mfderiv (𝓡 3) (𝓡 3) inc (b x)) hs) ht
    have hD' : ASDGeometry.uniformizingDerivative G ν C.chart x (sourceVector x u) =
        ASDGeometry.uniformizingDerivative G ν C.chart x (sourceVector x v) := by
      rw [← hNative x hx u, ← hNative x hx v, hOut]
    have hn := genuine_cover_injective_derivative G (Nat.ne_of_gt C.positive_order) C.chart
      ⟨x,hx.1.1.1⟩
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.injective (hn hD')
  refine ⟨O,b,t,a,hO,hzO,fun x hx => hx.1.1.1,hbz,htz,?_,
    fun x hx => (hbAt x hx.1.1).contMDiffWithinAt,hSplit,hBij,?_⟩
  · intro x hx
    exact ⟨hx.2,hE x hx,hx.1.2,hTime x hx⟩
  · intro x hx v
    exact ⟨hFirst x hx v,hSecond x hx v,hE x hx,hNative x hx v⟩
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDUniformizingEndHasTheActualOffAxisProductCoordinates
