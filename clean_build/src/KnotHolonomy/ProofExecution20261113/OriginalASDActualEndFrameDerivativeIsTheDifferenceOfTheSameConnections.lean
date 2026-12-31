import KnotHolonomy.ProofExecution20261113.OriginalASDActualTimeFirstArclengthTransitionIsALocalMetricIsometry
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndColorFrameIsSmoothOnTheOffAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthScalarFrameHasItsActualSmoothLongitudeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection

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

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Analysis.SU2AngularConnection

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualEndFrameDerivativeIsTheDifferenceOfTheSameConnections

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1301:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d93b1c0b8003_B1301_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections

private abbrev V4 := Model 4
private abbrev V3 := Model 3
private abbrev EndProduct := UnitS3 × Completion.PositiveTime
private abbrev Adj := ASDAdjoint.AdjointModel
private abbrev Color := SU2HilbertTrace.HilbertSU2

private def spatialPart : V4 →L[ℝ] V3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 => PiLp.proj 2 (fun _ : Fin 4 => ℝ) i.succ)

private theorem spatial_inclusion_invertible (K : Representative) (p : Complement K) :
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → UnitS3) p).IsInvertible := by
  classical
  let U := complementOpen K
  let inc : U → UnitS3 := Subtype.val
  let q : U := p
  let lift : UnitS3 → U := fun y => if hy : y ∈ U then ⟨y,hy⟩ else q
  have hNear : inc ∘ lift =ᶠ[𝓝 q.val] id := by
    filter_upwards [U.isOpen.mem_nhds q.property] with y hy
    change inc (if hy' : y ∈ U then ⟨y,hy'⟩ else q) = y
    have hyU : y ∈ U := hy
    rw [dite_eq_left hyU]
  have hL : ContMDiffAt (𝓡 3) (𝓡 3) ∞ lift q.val :=
    (ContMDiffAt.subtypeVal_comp_iff U lift q.val).mp
      (contMDiffAt_id.congr_of_eventuallyEq hNear)
  have hIncSm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ inc q :=
    (contMDiff_subtype_val (I := 𝓡 3) (U := U)).contMDiffAt
  have hInc : MDifferentiableAt (𝓡 3) (𝓡 3) inc q := hIncSm.mdifferentiableAt (by simp)
  have hLeft : lift ∘ inc = id := by
    funext y
    change (if hy : y.val ∈ U then ⟨y.val,hy⟩ else q) = y
    rw [dite_eq_left y.property]
  have hComp := mfderiv_comp q (hL.mdifferentiableAt (by simp)) hInc
  rw [hLeft, mfderiv_id] at hComp
  have hInjective : Function.Injective (mfderiv (𝓡 3) (𝓡 3) inc q) := by
    intro v w heq
    have hv := congrArg (fun L => L v) hComp
    have hw := congrArg (fun L => L w) hComp
    change v = mfderiv (𝓡 3) (𝓡 3) lift q.val (mfderiv (𝓡 3) (𝓡 3) inc q v) at hv
    change w = mfderiv (𝓡 3) (𝓡 3) lift q.val (mfderiv (𝓡 3) (𝓡 3) inc q w) at hw
    exact hv.trans ((congrArg (fun t : V3 => mfderiv (𝓡 3) (𝓡 3) lift q.val t) heq).trans hw.symm)
  exact ⟨(LinearMap.linearEquivOfInjective (mfderiv (𝓡 3) (𝓡 3) inc q).toLinearMap
    hInjective rfl).toContinuousLinearEquiv, rfl⟩

set_option linter.style.haveILetI false in
private theorem endMap_smooth {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool) :
    letI := G.ambientCharts
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ (ASDGeometry.openEndMap (d := disk) side) := by
  letI := G.ambientCharts
  cases side
  · exact G.innerOpenEnd_immersion.contMDiff
  · exact G.outerOpenEnd_immersion.contMDiff

set_option linter.style.haveILetI false in
private theorem exact_branch_tangents {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (ν : ℕ) (Cl : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (z : ASDAdjoint.OffAxisSource (G := G) ν Cl)
    (b : V4 → Complement (ASDGeometry.endKnot (K := K) side))
    (t : V4 → Completion.PositiveTime) :
    letI := G.ambientCharts; letI := G.ambientManifold
    let ep := fun x : V4 => ((b x).val,t x)
    let em := ASDGeometry.openEndMap (d := disk) side
    let F := ASDGeometry.uniformizingMap G ν Cl
    ∀ _hb : MDifferentiableAt 𝓘(ℝ,V4) (𝓡 3) b z.val,
      MDifferentiableAt 𝓘(ℝ,V4) 𝓘(ℝ,ℝ) t z.val →
      F =ᶠ[𝓝 z.val] em ∘ ep →
      ∀ hp : em (ep z.val) ∉ Set.range (Completion.surfaceMap disk),
      let q := ASDGeometry.endPoint G side (ep z.val) hp
      let q' := ASDAdjoint.coverPoint ν Cl z
      q = q' ∧
      ∀ v : V4,
        let u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v
        let w := mfderiv 𝓘(ℝ,V4) Completion.ambientEndModel ep z.val u
        (show V4 from ASDGeometry.endVector G side (ep z.val) hp w) =
          (show V4 from ASDAdjoint.coverTangent ν Cl z v) ∧
        ASDGeometry.endBoundaryPoint G side (ep z.val) hp = b z.val ∧
        (show V3 from ASDGeometry.endSpatialVector G side (ep z.val) hp w) =
          (show V3 from mfderiv 𝓘(ℝ,V4) (𝓡 3) b z.val u) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro ep em F hb ht hEq hp q q'
  let inc : Complement (ASDGeometry.endKnot (K := K) side) → UnitS3 := Subtype.val
  have hIncSm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ inc (b z.val) :=
    (contMDiff_subtype_val (I := 𝓡 3)
      (U := complementOpen (ASDGeometry.endKnot (K := K) side))).contMDiffAt
  have hInc : MDifferentiableAt (𝓡 3) (𝓡 3) inc (b z.val) :=
    hIncSm.mdifferentiableAt (by simp)
  have hIb : MDifferentiableAt 𝓘(ℝ,V4) (𝓡 3) (inc ∘ b) z.val := hInc.comp z.val hb
  have hEp : MDifferentiableAt 𝓘(ℝ,V4) Completion.ambientEndModel ep z.val := hIb.prodMk ht
  have hEm : MDifferentiableAt Completion.ambientEndModel (𝓡 4) em (ep z.val) :=
    (endMap_smooth G side).mdifferentiable (by simp) _
  have hq : q = q' := Subtype.ext hEq.eq_of_nhds.symm
  refine ⟨hq,?_⟩
  intro v u w
  have hFd := hEq.mfderiv_eq (I := 𝓘(ℝ,V4)) (I' := (𝓡 4))
  have hNative : (show V4 from mfderiv Completion.ambientEndModel (𝓡 4) em (ep z.val) w) =
      (show V4 from ASDGeometry.uniformizingDerivative G ν Cl z.val u) := by
    rw [show ASDGeometry.uniformizingDerivative G ν Cl z.val =
        mfderiv 𝓘(ℝ,V4) (𝓡 4) F z.val from rfl, hFd]
    exact (mfderiv_comp_apply z.val hEm hEp u).symm
  have hVec : (show V4 from ASDGeometry.endVector G side (ep z.val) hp w) =
      (show V4 from ASDAdjoint.coverTangent ν Cl z v) := by
    let a : V4 := ASDGeometry.uniformizingDerivative G ν Cl z.val u
    calc
      _ = (show V4 from ASDGeometry.inclusionDerivativeInverse G q a) :=
        congrArg (fun x : V4 => (show V4 from ASDGeometry.inclusionDerivativeInverse G q x)) hNative
      _ = _ := congrArg (fun y : ASDGeometry.Complement G =>
        (show V4 from ASDGeometry.inclusionDerivativeInverse G y a)) hq
  have hBoundary : ASDGeometry.endBoundaryPoint G side (ep z.val) hp = b z.val := Subtype.ext rfl
  let w₁ : V3 := w.1
  have hW : w₁ =
      mfderiv (𝓡 3) (𝓡 3) inc (b z.val) (mfderiv 𝓘(ℝ,V4) (𝓡 3) b z.val u) := by
    have hProd := mfderiv_prodMk hIb ht
    change mfderiv 𝓘(ℝ,V4) Completion.ambientEndModel ep z.val = _ at hProd
    have hProd₁ := congrArg (fun L : V4 →L[ℝ] (V3 × ℝ) => (L u).1) hProd
    exact hProd₁.trans (mfderiv_comp_apply z.val hInc hb u)
  refine ⟨hVec,hBoundary,?_⟩
  change (mfderiv (𝓡 3) (𝓡 3) inc
    (ASDGeometry.endBoundaryPoint G side (ep z.val) hp)).inverse w₁ = _
  rw [hBoundary,hW]
  obtain ⟨L,hL⟩ := spatial_inclusion_invertible (ASDGeometry.endKnot (K := K) side) (b z.val)
  change L.toContinuousLinearMap = mfderiv (𝓡 3) (𝓡 3) inc (b z.val) at hL
  rw [← hL,ContinuousLinearMap.inverse_equiv]
  exact L.symm_apply_apply _

run_cmd recordBoundary "LITERAL_BRANCH_BASE_AND_BOTH_NATIVE_TANGENTS"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_true_arclength_and_physical_frames_intertwine_the_same_reference_derivative :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let E := S.bundle;
  let J := S.adjoint;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let Cl := S.atlas.charts s;
  let V := Model 4;
  let W := Model 3;
  let Z := ASDAdjoint.OffAxisSource (G := G) ν Cl.chart;
  let U := ASDGeometry.uniformizingSource G ν Cl.chart;
  let F := ASDGeometry.uniformizingMap G ν Cl.chart;
  let pc := fun z : Z => ASDAdjoint.coverPoint ν Cl.chart z;
  let sp := fun x : V => (WithLp.toLp 2 (fun i : Fin 3 => x.ofLp i.succ) : W);
  let ad := ASDAdjoint.AdjointModel;
  let Color := SU2HilbertTrace.HilbertSU2;
  let I := AdjointModelIdentification.modelIdentification.val;
  ∃ B : V → V →L[ℝ] ad →L[ℝ] ad,
    ASDAdjoint.CoverConnectionCondition E Cl J S.reference.val.val S.nativeAdjoint B ∧
    ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
      (∀ h : Gamma, MapsTo (h.val.1 : V → V) U U) →
      let Deck := fun (h : Gamma) (k : ℤ) =>
        (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν k x) ∧
        (∀ a : ad, h.val.2 a = Cl.isotropy k a);
      (∀ h : Gamma, ∃ k : ℤ, Deck h k) → (∀ k : ℤ, ∃ h : Gamma, Deck h k) →
      (∀ (z : Z) (h : Gamma), h.val.1 z.val = z.val → h = 1) →
      ∀ (side : Bool),
        let Kb := ASDGeometry.endKnot (K := K) side;
        let Base := KnotHolonomy.Family.KnotComplement.Complement Kb;
        let em := ASDGeometry.openEndMap (d := disk) side;
        let D := (S.boundary side).val;
        ∀ Rphys : Set P, IsOpen Rphys →
          (∀ z ∈ Rphys, ∃ (p : UnitS3 × Completion.PositiveTime)
            (hp : em p ∉ Set.range (Completion.surfaceMap disk)),
            1 < p.2.val ∧ ASDGeometry.endPoint G side p hp = z) →
          let Wphys := {x : V | ∃ z : Z, z.val = x ∧ pc z ∈ Rphys};
          ∃ Aphys : V → Color →L[ℝ] ad,
            ContDiffOn ℝ ∞ Aphys Wphys ∧
            (∀ x ∈ Wphys, ∃ L : Color ≃ₗᵢ[ℝ] ad, Aphys x = L.toContinuousLinearMap) ∧
            (∀ (z : Z), pc z ∈ Rphys → ∀ a : ASDAdjoint.Fiber E (pc z),
              Aphys z.val (I (originalActualAdjointEndCoefficient E side (pc z) a)) =
                Cl.fiberIsometry z a) ∧
            ∀ (ell : ℕ) (q : ℝ), (ν : ℝ) * q = (ell : ℝ) →
              ∀ (β : (c : Circle) → TangentSpace (𝓡 1) c →L[ℝ] ℝ),
                ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
                  (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) →
                ∀ (S₀ : ℝ), NativeCollarNormalForm Kb D q β S₀ →
                ∀ (base : Base) (c z₀ : Circle) (R : ℝ), R ≤ innerRadius Kb → R ≤ S₀ →
                  let Ω := tubeArclengthSpatialRegion Kb c R ∩
                    {y : W | (arclengthSpatialCoordinates.symm y).2 ≠ 0};
                  let arc := tubeArclengthSpatialChart Kb c;
                  let p := fun y : W => regularCoveredParam Kb ν base (arc.symm y);
                  ∃ (Garc : W → Color →L[ℝ] Color) (C : W → W →L[ℝ] Color →L[ℝ] Color),
                    ContDiffOn ℝ ∞ Garc Ω ∧ ContDiff ℝ ∞ C ∧
                    (∃ M : ℝ, 0 < M ∧ ∀ y, ‖C y‖ ≤ M) ∧
                    (∀ (y v : W), C y v =
                      (v.ofLp 0 * regularLongitudeCoefficient Kb β (arc.symm y).1) •
                        SU2HilbertTrace.adjoint (angularConnection 1)) ∧
                    (∀ y ∈ Ω, ∀ (hy : arc.symm y ∈ nativeTubeSourceOpen Kb) (v : Color),
                      Garc y v = SU2HilbertTrace.gaugeIsometry
                        (nativeRegularGauge Kb ell ⟨arc.symm y,hy⟩) v ∧
                      regularCoverFiberMap Kb ν ell z₀ ⟨arc.symm y,hy⟩ (FixedCone.zeroFormInclusion v) =
                        FixedCone.zeroFormInclusion (Garc y v)) ∧
                    ∀ (e : OpenPartialHomeomorph V V) (τ : V → Completion.PositiveTime),
                      e.source ⊆ Wphys → ContDiffOn ℝ ∞ e e.source →
                      (∀ x ∈ e.source, sp (e x) ∈ Ω ∧ 1 < (τ x).val ∧
                        (e x).ofLp 0 = (τ x).val ∧ F x = em ((p (sp (e x))).val,τ x)) →
                      let A := fun x : V => (Aphys x).comp (Garc (sp (e x))).adjoint;
                      ContDiffOn ℝ ∞ A e.source ∧
                      (∀ x ∈ e.source, ‖A x‖ ≤ 1) ∧
                      (∀ (z : Z), z.val ∈ e.source → ∀ a : ASDAdjoint.Fiber E (pc z),
                        A z.val (Garc (sp (e z.val)) (I (originalActualAdjointEndCoefficient E side (pc z) a))) =
                          Cl.fiberIsometry z a) ∧
                      ∀ x ∈ e.source, ∀ v : V,
                        fderiv ℝ A x v =
                          (A x).comp (C (sp (e x)) (sp (fderiv ℝ (fun y : V => e y) x v))) -
                          (B x v).comp (A x)
:= by
  classical
  intro K disk ν omega S hGeom s G P E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro Cl V W Z U F pc sp ad Color I
  obtain ⟨B,hB⟩ := hGeom.coverConnection s
  refine ⟨B,hB,?_⟩
  intro Γ instΓ hΓmaps Deck hΓhas hΓall hΓfree side Kb Base em D Rphys hOpenPhys hEndPhys Wphys
  let pb : P := by
    have hb : Nonempty Base := KnotHolonomy.Family.KnotComplement.complement_nonempty Kb
    let b := Classical.choice hb
    let t : Completion.PositiveTime := ⟨2,by norm_num [Completion.positiveTimeOpen]⟩
    refine ASDGeometry.endPoint G side (b.val,t) ?_
    intro h
    cases side
    · change (b.val,t) ∈ (Completion.innerOpenEnd disk) ⁻¹' Set.range (Completion.surfaceMap disk) at h
      rw [G.innerOpenEnd_surface_preimage] at h
      exact b.property h
    · change (b.val,t) ∈ (Completion.outerOpenEnd disk) ⁻¹' Set.range (Completion.surfaceMap disk) at h
      rw [G.outerOpenEnd_surface_preimage] at h
      exact b.property h
  obtain ⟨_,hPhys⟩ :=
    OriginalASDActualEndColorFrameIsSmoothOnTheOffAxisCover.the_same_native_end_color_frame_is_a_smooth_operator_on_the_actual_off_axis_cover
      S hGeom s pb side Rphys hOpenPhys hEndPhys
  obtain ⟨Aphys,hAphys,hIsoPhys,hReadPhys⟩ := hPhys Γ hΓmaps hΓhas hΓall hΓfree
  refine ⟨Aphys,hAphys,hIsoPhys,hReadPhys,?_⟩
  run_tac liftM (recordBoundary "SAME_PHYSICAL_COVER_CONNECTION_AND_FRAME")
  intro ell q hEll β hβ S₀ hCollar base c z₀ R hR hRS Ω arc p
  have hν : ν ≠ 0 := Nat.ne_of_gt hGeom.metric.1
  let hD := (S.boundary side).property.1
  obtain ⟨Garc,C,hGarc,hC,hCbound,hCval,hGval,hArcEq⟩ :=
    OriginalASDArclengthScalarFrameHasItsActualSmoothLongitudeConnection.the_actual_regular_scalar_end_frame_intertwines_the_boundary_connection_with_its_smooth_longitude_part
      Kb ν hν ell z₀ base c R S₀ hR hRS D hD q hEll β hβ hCollar
  refine ⟨Garc,C,hGarc,hC,hCbound,hCval,hGval,?_⟩
  obtain ⟨hΩ,hP,_⟩ :=
    OriginalASDNativeArclengthCoverPullsBackTheSameBoundaryMetric.the_actual_arclength_cover_pulls_back_the_patched_end_metric_to_the_euclidean_metric
      Kb ν hν base c R hR
  obtain ⟨_,hDomain,_⟩ :=
    OriginalASDArclengthEndFrameRecoversItsPhysicalColor.the_actual_arclength_cover_frame_has_a_smooth_contracting_physical_color_recovery
      Kb ν hν ell z₀ c R hR
  let iso (y : W) (hy : y ∈ Ω) : Color ≃ₗᵢ[ℝ] Color :=
    SU2HilbertTrace.gaugeIsometry (nativeRegularGauge Kb ell ⟨arc.symm y,hDomain y hy⟩)
  have hIso (y : W) (hy : y ∈ Ω) : Garc y = (iso y hy).toContinuousLinearMap :=
    ContinuousLinearMap.ext (fun a => (hGval y hy (hDomain y hy) a).1)
  have hInverse (y : W) (hy : y ∈ Ω) (a : Color) : (Garc y).adjoint (Garc y a) = a := by
    rw [hIso y hy]
    exact congrArg (fun L : Color →L[ℝ] Color => L a) (iso y hy).toLinearIsometry.adjoint_comp_self
  intro e τ hIn he hBranch A
  let g : V → W := fun x => sp (e x)
  let b : V → Base := p ∘ g
  let ep : V → EndProduct := fun x => ((b x).val,τ x)
  let Q : V → Color →L[ℝ] Color := Garc ∘ g
  have hGc : ContDiffOn ℝ ∞ g e.source := spatialPart.contDiff.comp_contDiffOn he
  have hgMap : MapsTo g e.source Ω := fun x hx => (hBranch x hx).1
  have hQ : ContDiffOn ℝ ∞ Q e.source := hGarc.comp hGc hgMap
  have hAdjSmooth : ContDiff ℝ ∞ (fun L : Color →L[ℝ] Color => L.adjoint) :=
    (ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap :
      (Color →L[ℝ] Color) →L[ℝ] Color →L[ℝ] Color).contDiff
  have hAsmooth : ContDiffOn ℝ ∞ A e.source :=
    (hAphys.mono hIn).clm_comp (hAdjSmooth.comp_contDiffOn hQ)
  have hNorm (x : V) (hx : x ∈ e.source) : ‖A x‖ ≤ 1 := by
    have hElem (a : Color) : ‖Aphys x a‖ ≤ ‖a‖ := by
      obtain ⟨L,hL⟩ := hIsoPhys x (hIn hx)
      rw [hL]
      exact le_of_eq (L.norm_map a)
    have hNormG : ‖Garc (g x)‖ ≤ 1 := by
      rw [hIso _ (hgMap hx)]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
      change ‖iso (g x) (hgMap hx) a‖ ≤ 1 * ‖a‖
      rw [one_mul,(iso (g x) (hgMap hx)).norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
    rw [one_mul]
    change ‖Aphys x ((Garc (g x)).adjoint a)‖ ≤ ‖a‖
    calc
      _ ≤ ‖(Garc (g x)).adjoint a‖ := hElem _
      _ ≤ ‖(Garc (g x)).adjoint‖ * ‖a‖ := (Garc (g x)).adjoint.le_opNorm a
      _ ≤ ‖a‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hNormG (norm_nonneg a)
  have hFrame (x : V) (hx : x ∈ e.source) (a : Color) :
      A x (Garc (g x) a) = Aphys x a := by
    change Aphys x ((Garc (g x)).adjoint (Garc (g x) a)) = _
    rw [hInverse _ (hgMap hx)]
  refine ⟨hAsmooth,hNorm,?_,?_⟩
  · intro z hz a
    obtain ⟨z',hz',hz'b⟩ := hIn hz
    have hzz : z' = z := Subtype.ext hz'
    have hzP : pc z ∈ Rphys := by rwa [hzz] at hz'b
    exact (hFrame z.val hz _).trans (hReadPhys z hzP a)
  run_tac liftM (recordBoundary "LITERAL_GAUGED_FRAME_SMOOTH_CONTRACTIVE_AND_READS_SAME_FIBER")
  intro x hx v
  obtain ⟨zOld,hzx,hzR⟩ := hIn hx
  have hxZ : x ∈ Z := hzx ▸ zOld.property
  let zx : Z := ⟨x,hxZ⟩
  have hxR : pc zx ∈ Rphys := by
    have hzPoint : (⟨x,hxZ⟩ : Z) = zOld := Subtype.ext hzx.symm
    change pc (⟨x,hxZ⟩ : Z) ∈ Rphys
    rw [hzPoint]
    exact hzR
  let y₀ := g x
  let dx := sp (fderiv ℝ (fun r : V => e r) x v)
  have hy₀ : y₀ ∈ Ω := hgMap hx
  have hn := e.open_source.mem_nhds hx
  have heAt := he.contDiffAt hn
  have hGderiv : HasFDerivAt g (spatialPart.comp (fderiv ℝ (fun r : V => e r) x)) x :=
    spatialPart.hasFDerivAt.comp x (heAt.differentiableAt (by simp)).hasFDerivAt
  have hPAt : MDifferentiableAt 𝓘(ℝ,W) (𝓡 3) p y₀ :=
    (hP.contMDiffAt (hΩ.mem_nhds hy₀)).mdifferentiableAt (by simp)
  have hbAt : MDifferentiableAt 𝓘(ℝ,V) (𝓡 3) b x :=
    hPAt.comp x hGderiv.hasMFDerivAt.mdifferentiableAt
  have htVal : ContDiffAt ℝ ∞ (fun r : V => (e r).ofLp 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt.comp x heAt
  have hτAt : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ τ x := by
    apply (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen τ x).mp
    refine htVal.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hn] with r hr
    exact (hBranch r hr).2.2.1.symm
  have hBaseGerm : F =ᶠ[𝓝 x] em ∘ ep := by
    filter_upwards [hn] with r hr
    exact (hBranch r hr).2.2.2
  have hp₀ : em (ep x) ∉ Set.range (Completion.surfaceMap disk) :=
    (hBranch x hx).2.2.2 ▸ zx.property.2
  let z₀' := ASDGeometry.endPoint G side (ep x) hp₀
  let w := mfderiv 𝓘(ℝ,V) Completion.ambientEndModel ep x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  let dp := mfderiv 𝓘(ℝ,W) (𝓡 3) p y₀
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm dx)
  obtain ⟨hZeq,hTangents⟩ :=
    exact_branch_tangents G ν Cl.chart side zx b τ hbAt (hτAt.mdifferentiableAt (by simp)) hBaseGerm hp₀
  obtain ⟨hw,hy,hv⟩ := hTangents v
  have hdBase : (show W from mfderiv 𝓘(ℝ,V) (𝓡 3) b x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) = (show W from dp) := by
    change mfderiv 𝓘(ℝ,V) (𝓡 3) (p ∘ g) x v = _
    rw [mfderiv_comp x hPAt hGderiv.hasMFDerivAt.mdifferentiableAt,hGderiv.hasMFDerivAt.mfderiv]
    rfl
  have hSpatial : (show W from ASDGeometry.endSpatialVector G side (ep x) hp₀ w) =
      (show W from dp) := hv.trans hdBase
  run_tac liftM (recordBoundary "EXACT_SAME_END_AND_COVER_TANGENT_ON_THE_OVERLAP")
  apply ContinuousLinearMap.ext
  intro a
  simp only [sub_apply,ContinuousLinearMap.comp_apply]
  obtain ⟨a₀,ha₀⟩ := (iso y₀ hy₀).surjective a
  have ha : Garc y₀ a₀ = a := (hGval y₀ hy₀ (hDomain y₀ hy₀) a₀).1.trans ha₀
  rw [← ha]
  change fderiv ℝ A x v (Garc y₀ a₀) =
    A x (C y₀ dx (Garc y₀ a₀)) - B x v (A x (Garc y₀ a₀))
  obtain ⟨T,hT,hTgerm⟩ := original_actual_smooth_end_coefficient_has_global_section_germ E J side
    (ep x) hp₀ Set.univ isOpen_univ (Set.mem_univ _) (fun _ : P => I.symm a₀) contMDiffOn_const
  let lift (M : Type) (m : M → Completion.Ambient disk) (r : M) : P :=
    if hr : m r ∉ Set.range (Completion.surfaceMap disk) then ⟨m r,hr⟩ else z₀'
  have liftAt (M : Type) [TopologicalSpace M] (m : M → Completion.Ambient disk) (r : M)
      (hm : ContinuousAt m r) (hr : m r ∉ Set.range (Completion.surfaceMap disk)) :
      ContinuousAt (lift M m) r := by
    have hOff : ∀ᶠ p in 𝓝 r, m p ∉ Set.range (Completion.surfaceMap disk) :=
      hm (G.complementOpen.isOpen.mem_nhds hr)
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    refine hm.congr ?_
    filter_upwards [hOff] with p hp
    change m p = ((if hp' : m p ∉ Set.range (Completion.surfaceMap disk) then
      (⟨m p,hp'⟩ : P) else z₀') : P).val
    rw [dite_eq_left hp]
  have hem := endMap_smooth G side
  have hLiftEnd : lift EndProduct em (ep x) = z₀' := dite_eq_left hp₀
  have hEndTendsto : Tendsto (lift EndProduct em) (𝓝 (ep x)) (𝓝 z₀') := by
    simpa only [hLiftEnd] using (liftAt EndProduct em (ep x) hem.continuous.continuousAt hp₀).tendsto
  have hEEnd := hTgerm.comp_tendsto hEndTendsto
  let f : EndProduct → Color := fun r => I (originalModelAdjointCoefficientRetraction
    ((originalActualAdjointEndSection E side T r).restrictScalars ℝ))
  have hEndOff : ∀ᶠ r in 𝓝 (ep x), em r ∉ Set.range (Completion.surfaceMap disk) :=
    (hem.continuous.continuousAt : ContinuousAt em (ep x)) (G.complementOpen.isOpen.mem_nhds hp₀)
  have hTimeCont : ContinuousAt (fun r : EndProduct => r.2.val) (ep x) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  have hEndTime : ∀ᶠ r in 𝓝 (ep x), 1 < r.2.val :=
    hTimeCont.tendsto.eventually (isOpen_Ioi.mem_nhds (hBranch x hx).2.1)
  have hB1299 :=
    OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection.the_native_adjoint_reference_derivative_is_the_literal_boundary_hilbert_connection_on_the_same_end
      S hGeom side T hT
  have hfGerm : f =ᶠ[𝓝 (ep x)] fun _ => a₀ := by
    filter_upwards [hEEnd,hEndOff,hEndTime] with r hCoeff hOff hTime
    have hLift : lift EndProduct em r = ASDGeometry.endPoint G side r hOff := dite_eq_left hOff
    change originalActualAdjointEndCoefficient E side (lift EndProduct em r)
      (T (lift EndProduct em r)) = I.symm a₀ at hCoeff
    rw [hLift] at hCoeff
    calc
      f r = I (originalActualAdjointEndCoefficient E side (ASDGeometry.endPoint G side r hOff)
        (T (ASDGeometry.endPoint G side r hOff))) := (hB1299 r hTime hOff 0).1
      _ = I (I.symm a₀) := congrArg (fun a : ad => I a) hCoeff
      _ = a₀ := I.apply_symm_apply a₀
  have hfValue : f (ep x) = a₀ := hfGerm.eq_of_nhds
  have hfGermD : mvfderiv Completion.ambientEndModel f (ep x) =
      mvfderiv Completion.ambientEndModel (fun _ : EndProduct => a₀) (ep x) :=
    KnotHolonomy.Dots.Development.FlatCorrespondence.mvfderiv_eq_of_eventuallyEq
      Completion.ambientEndModel hfGerm
  have hfConstD : mvfderiv Completion.ambientEndModel (fun _ : EndProduct => a₀) (ep x) = 0 :=
    mvfderiv_const a₀
  have hfZero : mvfderiv Completion.ambientEndModel f (ep x) w = 0 :=
    congrArg (fun L : TangentSpace Completion.ambientEndModel (ep x) →L[ℝ] Color => L w)
      (hfGermD.trans hfConstD)
  let act : Color := SU2HilbertTrace.adjoint (tangentFormToSU2 (𝓡 3) D hD (p y₀) dp) a₀
  have hNative : I (originalActualAdjointEndCoefficient E side (pc zx)
      (S.nativeAdjoint.val T (pc zx) (ASDAdjoint.coverTangent ν Cl.chart zx v))) = act := by
    have hOld := (hB1299 (ep x) (hBranch x hx).2.1 hp₀ w).2
    change I (originalActualAdjointEndCoefficient E side z₀'
      (S.nativeAdjoint.val T z₀' (ASDGeometry.endVector G side (ep x) hp₀ w))) =
      mvfderiv Completion.ambientEndModel f (ep x) w +
        SU2HilbertTrace.adjoint (tangentFormToSU2 (𝓡 3) D hD
          (ASDGeometry.endBoundaryPoint G side (ep x) hp₀)
          (ASDGeometry.endSpatialVector G side (ep x) hp₀ w)) (f (ep x)) at hOld
    rw [hfZero,zero_add,hfValue] at hOld
    calc
      _ = I (originalActualAdjointEndCoefficient E side z₀'
          (S.nativeAdjoint.val T z₀' (ASDAdjoint.coverTangent ν Cl.chart zx v))) :=
        congrArg (fun r : P => I (originalActualAdjointEndCoefficient E side r
          (S.nativeAdjoint.val T r (show V from ASDAdjoint.coverTangent ν Cl.chart zx v)))) hZeq.symm
      _ = I (originalActualAdjointEndCoefficient E side z₀'
          (S.nativeAdjoint.val T z₀' (ASDGeometry.endVector G side (ep x) hp₀ w))) :=
        congrArg (fun d : V => I (originalActualAdjointEndCoefficient E side z₀'
          (S.nativeAdjoint.val T z₀' d))) hw.symm
      _ = _ := hOld.trans (congrArg₂ (fun (r : Base) (d : W) =>
        SU2HilbertTrace.adjoint (tangentFormToSU2 (𝓡 3) D hD r d) a₀) hy hSpatial)
  run_tac liftM (recordBoundary "CONSTANT_COLOR_GERM_IN_A_GLOBAL_SMOOTH_NATIVE_SECTION")
  have hSpatialConstD : mvfderiv (𝓡 3) (fun _ : Base => a₀) (p y₀) = 0 := mvfderiv_const a₀
  have hSpatialZero : mvfderiv (𝓡 3) (fun _ : Base => a₀) (p y₀) dp = 0 :=
    congrArg (fun L : W →L[ℝ] Color => L dp) hSpatialConstD
  have hArcConnection :
      hilbertNativeAdjointConnection (𝓡 3) D hD (fun _ : Base => a₀) (p y₀) dp = act :=
    (hilbertNativeAdjointConnection_apply (𝓡 3) D hD (fun _ : Base => a₀) (p y₀) dp).trans
      ((congrArg (fun b : Color => b + act) hSpatialZero).trans (zero_add act))
  have hArcOriginal : fderiv ℝ (fun y : W => Garc y a₀) y₀ dx + C y₀ dx (Garc y₀ a₀) =
      Garc y₀ (hilbertNativeAdjointConnection (𝓡 3) D hD (fun _ : Base => a₀) (p y₀) dp) :=
    hArcEq (fun _ : Base => a₀) contMDiff_const y₀ hy₀ dx
  have hArc : fderiv ℝ (fun y : W => Garc y a₀) y₀ dx + C y₀ dx (Garc y₀ a₀) =
      Garc y₀ act := hArcOriginal.trans (congrArg (Garc y₀) hArcConnection)
  run_tac liftM (recordBoundary "SAME_ARCLENGTH_CONNECTION_ON_THE_CONSTANT_COLOR")
  let L := ASDAdjoint.localLift E Cl T
  have hNormOff : ASDGeometry.normalProjection x ≠ 0 :=
    ((Set.ext_iff.mp (original_off_axis_source_eq ν Cl.chart) x).mp hxZ).2
  have hFSmooth := ASDGeometry.uniformizingMap_contMDiffAt G ν Cl.chart zx.property.1 hNormOff
  have hLiftCover : lift V F x = z₀' := (dite_eq_left zx.property.2).trans hZeq.symm
  have hCoverTendsto : Tendsto (lift V F) (𝓝 x) (𝓝 z₀') := by
    simpa only [hLiftCover] using (liftAt V F x hFSmooth.continuousAt zx.property.2).tendsto
  have hECover := hTgerm.comp_tendsto hCoverTendsto
  run_tac liftM (recordBoundary "SHARED_CONSTANT_COLOR_GERM_PULLED_BACK_TO_THE_COVER")
  have hLiftEq : L =ᶠ[𝓝 x] fun r => A r (Garc (g r) a₀) := by
    filter_upwards [hECover,hn] with r hCoeff hr
    obtain ⟨rz,hrz,hrP⟩ := hIn hr
    have hrZ : r ∈ Z := hrz ▸ rz.property
    let zr : Z := ⟨r,hrZ⟩
    have hrSub : zr = rz := Subtype.ext hrz.symm
    have hrPhys : pc zr ∈ Rphys := Eq.mpr (congrArg (fun z : Z => pc z ∈ Rphys) hrSub) hrP
    have hrOff : F r ∉ Set.range (Completion.surfaceMap disk) := hrZ.2
    have hrC : lift V F r = pc zr := dite_eq_left hrOff
    run_tac liftM (recordBoundary "SAME_LOCAL_LIFT_COVER_BASEPOINT")
    let coef : P → ad := fun q => originalActualAdjointEndCoefficient E side q (T q)
    have hCoeffAt : coef (lift V F r) = I.symm a₀ := hCoeff
    have hAt : coef (pc zr) = I.symm a₀ := (congrArg coef hrC).symm.trans hCoeffAt
    have hColorAt : I (coef (pc zr)) = a₀ :=
      (congrArg (fun d : ad => I d) hAt).trans (I.apply_symm_apply a₀)
    run_tac liftM (recordBoundary "SAME_CONSTANT_COLOR_AT_COVER_BASEPOINT")
    have hNativeRead : L r = Cl.fiberIsometry zr (T (pc zr)) := dite_eq_left hrZ
    calc
      L r = Cl.fiberIsometry zr (T (pc zr)) := hNativeRead
      _ = Aphys r (I (coef (pc zr))) := (hReadPhys zr hrPhys (T (pc zr))).symm
      _ = Aphys r a₀ := congrArg (Aphys r) hColorAt
      _ = A r (Garc (g r) a₀) := (hFrame r hr a₀).symm
  run_tac liftM (recordBoundary "ACTUAL_LOCAL_LIFT_EQUALS_THE_MOVING_FRAME_READ")
  have hCover := hB.2.2 T hT zx v
  have hFD : fderivWithin ℝ L Z x = fderiv ℝ L x := by
    rw [fderivWithin_of_isOpen (original_off_axis_source_isOpen G ν Cl.chart) hxZ]
  change fderivWithin ℝ L Z x v + B x v (L x) =
    Cl.fiberIsometry zx (S.nativeAdjoint.val T (pc zx) (ASDAdjoint.coverTangent ν Cl.chart zx v)) at hCover
  let read := fun r : V => A r (Garc (g r) a₀)
  have hEvalDiff : fderivWithin ℝ L Z x v = fderiv ℝ read x v :=
    congrArg (fun C : V →L[ℝ] ad => C v) (hFD.trans hLiftEq.fderiv_eq)
  have hEval : L x = read x := hLiftEq.eq_of_nhds
  have hCoverRead :
      Cl.fiberIsometry zx (S.nativeAdjoint.val T (pc zx) (ASDAdjoint.coverTangent ν Cl.chart zx v)) =
        A x (Garc y₀ act) :=
    (hReadPhys zx hxR _).symm.trans ((congrArg (Aphys x) hNative).trans (hFrame x hx act).symm)
  have hCov : fderiv ℝ read x v + B x v (read x) = A x (Garc y₀ act) :=
    (congrArg₂ (· + ·) hEvalDiff.symm (congrArg (B x v) hEval.symm)).trans (hCover.trans hCoverRead)
  run_tac liftM (recordBoundary "THE_ORIGINAL_COVER_CONNECTION_ON_THE_SAME_TEST_SECTION")
  have hADiff := ((hAsmooth.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hGcolor : ContDiffAt ℝ ∞ (fun y : W => Garc y a₀) y₀ :=
    (hGarc.contDiffAt (hΩ.mem_nhds hy₀)).clm_apply contDiffAt_const
  have hGD : HasFDerivAt (fun y : W => Garc y a₀) (fderiv ℝ (fun y : W => Garc y a₀) y₀) y₀ :=
    (hGcolor.differentiableAt (by simp)).hasFDerivAt
  have hProd := (hADiff.clm_apply (hGD.comp x hGderiv)).fderiv
  have hProdV : fderiv ℝ (fun r : V => A r (Garc (g r) a₀)) x v =
      fderiv ℝ A x v (Garc y₀ a₀) + A x (fderiv ℝ (fun y : W => Garc y a₀) y₀ dx) :=
    (DFunLike.congr_fun hProd v).trans (add_comm _ _)
  have hLeftExact : fderiv ℝ A x v (Garc y₀ a₀) +
        A x (fderiv ℝ (fun y : W => Garc y a₀) y₀ dx) + B x v (A x (Garc y₀ a₀)) =
      A x (fderiv ℝ (fun y : W => Garc y a₀) y₀ dx) + A x (C y₀ dx (Garc y₀ a₀)) := by
    calc
      _ = fderiv ℝ read x v + B x v (read x) := congrArg (fun a => a + B x v (read x)) hProdV.symm
      _ = _ := hCov
      _ = _ := (congrArg (A x) hArc.symm).trans (map_add _ _ _)
  run_tac liftM (recordBoundary "SAME_FRAMED_PRODUCT_RULE_AND_GAUGE_DERIVATIVE_CANCELLATION")
  apply eq_sub_of_add_eq
  apply add_right_cancel (b := A x (fderiv ℝ (fun y : W => Garc y a₀) y₀ dx))
  calc
    _ = fderiv ℝ A x v (Garc y₀ a₀) + A x (fderiv ℝ (fun y : W => Garc y a₀) y₀ dx) +
        B x v (A x (Garc y₀ a₀)) := add_right_comm _ _ _
    _ = _ := hLeftExact.trans (add_comm _ _)

run_cmd recordBoundary "SAME_DERIVATIVE_CONNECTION_DIFFERENCE_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualEndFrameDerivativeIsTheDifferenceOfTheSameConnections
