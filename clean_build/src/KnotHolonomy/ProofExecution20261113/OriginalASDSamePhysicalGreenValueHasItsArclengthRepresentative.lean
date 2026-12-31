import KnotHolonomy.ProofExecution20261113.OriginalASDSameSpectralColorsSatisfyTheActualFlatEndAdjointLaw
import KnotHolonomy.ProofExecution20261113.OriginalASDSameSpectralColorsHaveRealEndJetsOnEveryTimePlateau
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndFrameDerivativeIsTheDifferenceOfTheSameConnections
import KnotHolonomy.ProofExecution20261113.OriginalASDActualArclengthEndBranchesPreserveCylinderNullSets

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

open scoped Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

open KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.SphereIntegration
open scoped SchwartzMap

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalGreenValueHasItsArclengthRepresentative

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1312:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4e2cf6ed0cd8_B1312_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis

private abbrev RealColor := SU2HilbertTrace.HilbertSU2
private abbrev V4 := Model 4
private abbrev Sp := Model 3

private def spatialPart (x : V4) : Sp :=
  WithLp.toLp 2 (fun i : Fin 3 => x.ofLp i.succ)

private def actualTime (t : ℝ) : ↥(Ioi (1 : ℝ)) :=
  if ht : 1 < t then ⟨t,ht⟩ else ⟨2,by norm_num⟩

private theorem ae_cover_to_flat
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (dv : Measure X) (pos : Z → X) (hpos : MeasurableEmbedding pos)
    (ρ : X → ℝ≥0∞) (hρ : Measurable ρ) {W O : Set X}
    (hW : MeasurableSet W) (hO : MeasurableSet O) (hOW : O ⊆ W)
    (hOpos : O ⊆ Set.range pos) (hPositive : ∀ x ∈ O, ρ x ≠ 0)
    (read : Z → Prop)
    (hread : ∀ᵐ z ∂(((dv.comap pos).withDensity (ρ ∘ pos)).restrict (pos ⁻¹' W)), read z) :
    ∀ᵐ x ∂dv.restrict O, ∀ z : Z, pos z = x → read z := by
  have hR : ∀ᵐ z ∂(dv.comap pos).withDensity (ρ ∘ pos), pos z ∈ W → read z :=
    (ae_restrict_iff' (hW.preimage hpos.measurable)).mp hread
  have hR' : ∀ᵐ z ∂dv.comap pos, ρ (pos z) ≠ 0 → pos z ∈ W → read z :=
    (ae_withDensity_iff (hρ.comp hpos.measurable)).mp hR
  have hR'' : ∀ᵐ z ∂dv.comap pos,
      ∀ z' : Z, pos z' = pos z → ρ (pos z) ≠ 0 → pos z ∈ W → read z' := by
    filter_upwards [hR'] with z hz z' heq hρz hWz
    have h := hpos.injective heq
    exact h.symm ▸ (hz hρz hWz)
  have hF : ∀ᵐ x ∂dv.restrict (Set.range pos),
      ∀ z' : Z, pos z' = x → ρ x ≠ 0 → x ∈ W → read z' := by
    rw [← hpos.map_comap]
    exact hpos.ae_map_iff.mpr hR''
  filter_upwards [hF.filter_mono (ae_mono (Measure.restrict_mono_set _ hOpos)),
    ae_restrict_mem hO] with x hx hxo z hz
  exact hx z hz (hPositive x hxo) (hOW hxo)

private theorem joint_arclength_read
    {Ω : Set Sp} (hΩ : IsOpen Ω)
    (E : WithLp 2 (ℝ × Sp) ≃ₗᵢ[ℝ] V4)
    (hCoord : ∀ (t : ℝ) (y : Sp),
      (E (WithLp.toLp 2 (t,y))).ofLp 0 = t ∧
      spatialPart (E (WithLp.toLp 2 (t,y))) = y)
    (hPres : MeasurePreserving (fun z : ℝ × Sp => E (WithLp.toLp 2 z))
      ((volume : Measure ℝ).prod (volume : Measure Sp)) (volume : Measure V4))
    {u v : V4 → RealColor} (hu : Measurable u) (hv : Measurable v)
    (h : ∀ᵐ t : ℝ ∂volume, ∀ᵐ y : Sp ∂(volume : Measure Sp).restrict Ω,
      u (E (WithLp.toLp 2 (t,y))) = v (E (WithLp.toLp 2 (t,y)))) :
    u =ᵐ[(volume : Measure V4).restrict {x | 1 < x.ofLp 0 ∧ spatialPart x ∈ Ω}] v := by
  let D : Set V4 := {x | 1 < x.ofLp 0 ∧ spatialPart x ∈ Ω}
  let coord (z : ℝ × Sp) := E (WithLp.toLp 2 z)
  have hSp : Continuous spatialPart :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i.succ)
  have hD : MeasurableSet D :=
    ((isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0)).inter
      (hΩ.preimage hSp)).measurableSet
  have hPre : coord ⁻¹' D = Ioi (1 : ℝ) ×ˢ Ω := by
    ext z
    change (1 < (coord z).ofLp 0 ∧ spatialPart (coord z) ∈ Ω) ↔ 1 < z.1 ∧ z.2 ∈ Ω
    rw [(hCoord z.1 z.2).1,(hCoord z.1 z.2).2]
  have hMap : Measure.map coord
      (((volume : Measure ℝ).restrict (Ioi 1)).prod ((volume : Measure Sp).restrict Ω)) =
      (volume : Measure V4).restrict D := by
    rw [Measure.prod_restrict,← hPre]
    exact (hPres.restrict_preimage hD).map_eq
  have hNested : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 1),
      ∀ᵐ y ∂(volume : Measure Sp).restrict Ω,
        u (coord (t,y)) = v (coord (t,y)) :=
    h.filter_mono (ae_mono Measure.restrict_le_self)
  have hEq : MeasurableSet {z : ℝ × Sp | u (coord z) = v (coord z)} :=
    measurableSet_eq_fun (hu.comp hPres.measurable) (hv.comp hPres.measurable)
  have hProduct : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Ioi 1)).prod
      ((volume : Measure Sp).restrict Ω)), u (coord z) = v (coord z) :=
    (Measure.ae_prod_iff_ae_ae hEq).mpr hNested
  change ∀ᵐ x ∂(volume : Measure V4).restrict D, u x = v x
  rw [← hMap]
  exact (ae_map_iff hPres.measurable.aemeasurable (measurableSet_eq_fun hu hv)).mpr hProduct

run_cmd recordBoundary "JOINT_AE_AND_POSITIVE_COVER_DENSITY_TRANSPORT"

private abbrev Modes := lp (fun _ : ℕ => ℂ) 2
private abbrev ModeL2 := Lp Modes 2 (volume : Measure ℝ)

private theorem arclength_weak_values_from_same_multiplier
    (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ))
    (ell : ℕ) (z₀ : Circle) (base : Complement K) (c : Circle) (R S₀ : ℝ)
    (hR0 : 0 < R) (hR : R ≤ innerRadius K) (hRS : R ≤ S₀)
    (conn : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K)
    (q₀ : ℚ) (hq : (ν : ℝ) * (q₀ : ℝ) = (ell : ℝ))
    (β : (z : Circle) → TangentSpace (𝓡 1) z →L[ℝ] ℝ)
    (hβ : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun v : TangentBundle (𝓡 1) Circle => β v.proj v.2))
    (hCollar : NativeCollarNormalForm K conn.val (q₀ : ℝ) β S₀)
    (χ : 𝓢(Sp,ℝ)) (hχ : HasCompactSupport (χ : Sp → ℝ))
    (hχΩ : tsupport χ ⊆ tubeArclengthSpatialRegion K c R) :
    let μ := patchedConeMeasure K (ν : ℝ)
    let EndR := Lp RealColor 2 μ
    let H := FixedCone.H K (ν : ℝ)
    let T := FixedCone.minimalHessian K hν z₀ conn.val conn.property.1 conn.property.2
    let Ω := tubeArclengthSpatialRegion K c R ∩
      {x : Sp | (arclengthSpatialCoordinates.symm x).2 ≠ 0}
    let arc := tubeArclengthSpatialChart K c
    ∀ (basis : HilbertBasis ℕ ℂ Modes) (freq : Bool → ℕ → ℝ) (e : Bool)
      (C : Modes ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR)) (ι : EndR →ₗᵢ[ℝ] H),
      (∀ f : EndR, (fun y : Complement K => ι f y) =ᵐ[μ] fun y => FixedCone.zeroFormInclusion (f y)) →
      (∀ i : ℕ, 0 ≤ freq e i) →
      (∀ x : Modes, C ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-(C x).snd,(C x).fst)) →
      let IP : Modes → WithLp 2 (H × H) := fun x => WithLp.toLp 2 (ι (C x).fst,ι (C x).snd)
      let pairGraph : WithLp 2 (H × H) → WithLp 2 (H × H) → Prop :=
        fun x y => (x.fst,y.fst) ∈ T.graph ∧ (x.snd,y.snd) ∈ T.graph
      (∀ j : ℕ, ∃ h, pairGraph (IP (basis j)) h ∧
        pairGraph h (IP (((freq e j : ℂ)^2) • basis j))) →
      ∀ (TB : Modes →ₗ.[ℂ] Modes),
        (∀ x y : Modes, (x,y) ∈ TB.graph ↔
          ∀ i : ℕ, basis.repr y i = ((freq e i : ℂ)^2) * basis.repr x i) →
        ∀ (T0 : ModeL2 →L[ℂ] ModeL2),
          (∀ f : ModeL2, (fun a => scalarFourierModes basis (T0 f) a) =ᵐ[ScalarModeMeasure]
            fun a => (normalWeight freq e a : ℂ)⁻¹ * scalarFourierModes basis f a) →
          ∀ (f : ModeL2) (pick : Bool) (Garc : Sp → RealColor →L[ℝ] RealColor),
            (∀ y ∈ Ω, ∀ (hy : arc.symm y ∈ nativeTubeSourceOpen K) (a : RealColor),
              regularCoverFiberMap K ν ell z₀ ⟨arc.symm y,hy⟩ (FixedCone.zeroFormInclusion a) =
                FixedCone.zeroFormInclusion (Garc y a)) →
            ∃ (E : WithLp 2 (ℝ × Sp) ≃ₗᵢ[ℝ] V4)
              (Uarc : V4 → RealColor) (Darc : Fin 4 → V4 → RealColor),
              let dv := (volume : Measure V4)
              let coord := fun tx : ℝ × Sp => E (WithLp.toLp 2 tx)
              let fj := fun t : ℝ => if pick then (C (T0 f t)).snd else (C (T0 f t)).fst
              (∀ (t : ℝ) (x : Sp), (coord (t,x)).ofLp 0 = t ∧ spatialPart (coord (t,x)) = x) ∧
              MeasurePreserving coord ((volume : Measure ℝ).prod (volume : Measure Sp)) dv ∧
              Measurable Uarc ∧ MemLp Uarc 2 dv ∧ (∀ i, MemLp (Darc i) 2 dv) ∧
              (∀ (ψ : V4 → RealColor), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ i : Fin 4,
                (∫ x : V4, inner ℝ (Darc i x) (ψ x) ∂dv) =
                  -(∫ x : V4, inner ℝ (Uarc x)
                    (fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ))) ∂dv)) ∧
              ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : Sp ∂(volume : Measure Sp).restrict Ω,
                ∀ hx : arc.symm x ∈ nativeTubeSourceOpen K,
                  Uarc (coord (t,x)) = χ x •
                    Garc x (fj t (nativeTubeCoveredParam K ν ⟨arc.symm x,hx⟩)) := by
  classical
  intro μ EndR H T Ω arc basis freq e C ι hι hFreq hRot IP pairGraph hMode TB hTB T0 hT0
    f pick Garc hGFrame
  have hn : ν ≠ 0 := Nat.ne_of_gt (by exact_mod_cast hν)
  obtain ⟨_,_,_,_,_,_,hChart⟩ :=
    OriginalASDSameSpectralColorsHaveRealEndJetsOnEveryTimePlateau.the_same_two_real_native_spectral_colors_have_four_weak_jets_for_any_bounded_time_cut
      K ν hn ell z₀ base c R S₀ hR0 hR hRS conn q₀ hq β hβ hCollar χ hχ hχΩ
  obtain ⟨_,E,hCoord,hPres,_,hSpec⟩ := hChart
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hTimeLift⟩ :=
    hSpec Modes basis freq e C ι hι hFreq hRot hMode TB hTB T0 hT0
  obtain ⟨_,_,_,_,_,_,hPick⟩ := hTimeLift
  obtain ⟨_,_,_,_,_,_,hCutChoice⟩ := hPick
  obtain ⟨_,_,_,_,_,_,_,_,hCut⟩ := hCutChoice f pick
  have hOneBound : ∃ Cθ : ℝ, 0 ≤ Cθ ∧
      ∀ t : ℝ, |(fun _ : ℝ => (1 : ℝ)) t| ≤ Cθ ∧ |deriv (fun _ : ℝ => 1) t| ≤ Cθ :=
    ⟨1,by norm_num,fun _ => by simp⟩
  obtain ⟨_,_,_,_,_,_,hA⟩ := hCut (fun _ : ℝ => 1) contDiff_const hOneBound
  obtain ⟨Ucmp,Dcmp,_,_,_,_,hRest⟩ := hA
  obtain ⟨hUm,hDm,hNested,hWeak⟩ := hRest
  let projectZero : SU2OneForm.ComplexForm →L[ℝ] RealColor :=
    FixedCone.zeroFormInclusion.adjoint.comp SU2OneForm.realRecovery
  let Uarc : V4 → RealColor := fun x => projectZero (Ucmp x)
  let Darc : Fin 4 → V4 → RealColor := fun i x => projectZero (Dcmp i x)
  have hmeas : Measurable Uarc := projectZero.continuous.measurable.comp (Lp.stronglyMeasurable Ucmp).measurable
  refine ⟨E,Uarc,Darc,?_,hPres,hmeas,hUm,hDm,?_,?_⟩
  · intro t y
    refine ⟨(hCoord t y).1,?_⟩
    apply PiLp.ext
    exact (hCoord t y).2
  · intro ψ hψ hψK i
    exact (hWeak ψ hψ hψK i).2.2
  · filter_upwards [hNested] with t ht
    filter_upwards [ht,ae_restrict_mem
      ((OriginalASDArclengthEndCoverHasItsActualLocalInverse.the_actual_punctured_arclength_cover_has_the_local_inverse_in_each_original_chart
        K ν hn base c R hR).1.measurableSet)] with y hy hyΩ
    intro hNative
    let a := (if pick then (C (T0 f t)).snd else (C (T0 f t)).fst)
      (nativeTubeCoveredParam K ν ⟨arc.symm y,hNative⟩)
    let coord := fun z : ℝ × Sp => E (WithLp.toLp 2 z)
    change Uarc (coord (t,y)) = χ y • Garc y a
    have hZero (v : RealColor) :
        projectZero (SU2OneForm.realEmbedding (FixedCone.zeroFormInclusion v)) = v := by
      change FixedCone.zeroFormInclusion.adjoint
        (SU2OneForm.realRecovery (SU2OneForm.realEmbedding (FixedCone.zeroFormInclusion v))) = _
      rw [SU2OneForm.realRecovery_realEmbedding]
      let incl : RealColor →ₗᵢ[ℝ] SU2OneForm.RealForm :=
        { toLinearMap := FixedCone.zeroFormInclusion.toLinearMap
          norm_map' := FixedCone.zeroFormInclusion_norm }
      exact congrArg (fun L : RealColor →L[ℝ] RealColor => L v) incl.adjoint_comp_self
    have hVal := hy hNative
    change Uarc (coord (t,y)) = (1 * χ y) •
      projectZero (SU2OneForm.realEmbedding
        (regularCoverFiberMap K ν ell z₀ ⟨arc.symm y,hNative⟩ (FixedCone.zeroFormInclusion a))) at hVal
    rw [one_mul,hGFrame y hyΩ hNative,hZero] at hVal
    exact hVal

run_cmd recordBoundary "SAME_B1308_UNCUT_FOUR_WEAK_JETS_AND_LITERAL_COLOR"

set_option linter.style.haveILetI false in
private theorem end_color_surjective
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (e : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) e p ∉ Set.range (Completion.surfaceMap disk)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    let z := ASDGeometry.endPoint G e p hp
    Function.Surjective (fun a : ASDAdjoint.Fiber E z =>
      AdjointModelIdentification.modelIdentification.val (originalActualAdjointEndCoefficient E e z a)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z v
  let I := AdjointModelIdentification.modelIdentification.val
  obtain ⟨L,hL⟩ := original_actual_adjoint_end_coefficient_linear_isInvertible E e p hp
  obtain ⟨a,ha⟩ := L.surjective (I.symm v)
  have hlit : originalActualAdjointEndCoefficient E e z a = I.symm v :=
    (original_actual_adjoint_end_coefficient_linear_full_value E e z a).symm.trans
      ((congrArg (fun D => D a) hL).symm.trans ha)
  exact ⟨a,(congrArg (fun w : ASDAdjoint.AdjointModel => I w) hlit).trans (I.apply_symm_apply v)⟩

run_cmd recordBoundary "ACTUAL_PHYSICAL_END_COLOR_READING_SURJECTIVE"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_two_Green_values_match_the_physical_arclength_jets_on_every_branch :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let Δ := scalarNativeDeltaCore S.bundle J g Aref Dref;
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore S.bundle J S.atlas g S.measure Aref Dref 0 2;
  let ad0 := ASDAdjoint.AdjointModel;
  let adjFib := ASDAdjoint.Fiber S.bundle;
  let tanFib := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad0 →L[ℝ] ad0;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad0 adjFib q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad0 adjFib a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) tanFib a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) tanFib q).symmL ℝ q))) →
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) → S.BoundaryIsFlat →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let physVol := fun e : Bool => Measure.comap (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∀ (e : Bool) (hν : 0 < (ν : ℝ)) (z₀ : Circle),
          let Kb := ASDGeometry.endKnot (K := K) e;
          let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
          let μ := patchedConeMeasure Kb (ν : ℝ);
          let EndR := Lp Color 2 μ;
          let EndH := FixedCone.H Kb (ν : ℝ);
          let A := (S.boundary e).val;
          let hA := (S.boundary e).property.1;
          let hreg := (S.boundary e).property.2;
          let T := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
          let V := lp (fun _ : ℕ => ℂ) 2;
          let dt := (volume : Measure ℝ);
          let L := Lp V 2 dt;
          let paired := fun (x₀ x₁ y₀ y₁ : Color) =>
            ((inner ℝ x₀ y₀ + inner ℝ x₁ y₁ : ℝ) : ℂ) +
              Complex.I * ((inner ℝ x₀ y₁ - inner ℝ x₁ y₀ : ℝ) : ℂ);
          ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
            (C : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR)) (ι : EndR →ₗᵢ[ℝ] EndH),
            (∀ f : EndR, (fun y : B => ι f y) =ᵐ[μ] fun y => FixedCone.zeroFormInclusion (f y)) →
            (∀ j : ℕ, 0 ≤ freq e j) →
            (∀ x : V, C ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-(C x).snd,(C x).fst)) →
            IsClosed (T.graph : Set (EndH × EndH)) →
            (∀ x a y z : EndH, (x,a) ∈ T.graph → (y,z) ∈ T.graph →
              inner ℝ a y = inner ℝ x z) →
            let W := WithLp 2 (EndH × EndH);
            let includePair : V → W := fun v => WithLp.toLp 2 (ι (C v).fst, ι (C v).snd);
            let pairGraph : W → W → Prop := fun x y =>
              (x.fst,y.fst) ∈ T.graph ∧ (x.snd,y.snd) ∈ T.graph;
            (∀ j : ℕ, ∃ h : W, pairGraph (includePair (b j)) h ∧
              pairGraph h (includePair (((freq e j : ℂ)^2) • b j))) →
            ∀ (TB : V →ₗ.[ℂ] V),
              (∀ x y : V, (x,y) ∈ TB.graph ↔
                ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
              (∀ R : ℝ, Set.Finite {j : ℕ | freq e j ≤ R}) →
              let F := scalarFourierModes b;
              let q := normalWeight freq e;
              let τ := normalTimeFrequency;
              let ang := fun a : ℝ × ℕ => freq e a.2;
              let δ := S.delta false;
              ∀ (T0 Tt Ttt Tww Bop : L →L[ℂ] L),
                (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (q a : ℂ)⁻¹ * F f a) →
                (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
                  fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Bop f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
                ∃ (Full : Fin 2 → L →L[ℝ] Lp Color 2 (μ.prod dt))
                  (Local : Fin 2 → L →L[ℝ] Lp Color 2 (physVol e)),
                  (∀ (j : Fin 2) (f : L), ‖Local j f‖ ≤ ‖Full j f‖ ∧ ‖Full j f‖ ≤ ‖f‖) ∧
                  (∀ f : L, ∀ᵐ t : ℝ ∂dt,
                    ((fun y : B => (C (f t)).fst y) =ᵐ[μ] fun y => Full 0 f (y,t)) ∧
                    ((fun y : B => (C (f t)).snd y) =ᵐ[μ] fun y => Full 1 f (y,t))) ∧
                  (∀ (j : Fin 2) (f : L),
                    (fun z : Cyl e => Local j f (cyl e z)) =ᵐ[cylVol e]
                      fun z => Full j f (z.1,z.2.val)) ∧
                  let read := fun (q : P) (x : ASDAdjoint.Fiber S.bundle q) =>
                    (idColor (originalActualAdjointEndCoefficient S.bundle e q x) : Color);
                  let u := fun (s : Core) (q : region e) => read q.val (s.val.val q.val 0);
                  let ustar := fun (s : Core) (q : region e) =>
                    read q.val (φ q.val • Δ (fun p : P => (φ p)⁻¹ • s.val.val p) q.val 0);
                  (∀ (a b : ℝ), 1 < a → a ≤ b →
                    ∀ (s₀ s₁ : Core),
                      (∀ q : region e, readTime e q.val ∉ Set.Icc a b →
                        s₀.val.val q.val 0 = 0 ∧ s₁.val.val q.val 0 = 0) →
                    MemLp (u s₀) 2 (physVol e) ∧ MemLp (u s₁) 2 (physVol e) ∧
                    MemLp (ustar s₀) 2 (physVol e) ∧ MemLp (ustar s₁) 2 (physVol e) ∧
                    ∀ f : L,
                      let left := fun q : region e =>
                        paired (Local 0 (Bop f) q) (Local 1 (Bop f) q) (u s₀ q) (u s₁ q);
                      let right := fun q : region e =>
                        paired (Local 0 (T0 f) q) (Local 1 (T0 f) q) (ustar s₀ q) (ustar s₁ q);
                      Integrable left (physVol e) ∧ Integrable right (physVol e) ∧
                      (∫ q : region e, left q ∂(physVol e)) =
                        ∫ q : region e, right q ∂(physVol e)) ∧
                  (∀ (Kphys : Set P), IsClosed Kphys →
                    ∀ (a b : ℝ), 1 < a → a ≤ b →
                    ∀ s : Core,
                      (∀ p : P, p ∉ Kphys → s.val.val p = 0) →
                      (∀ q : region e, readTime e q.val ∉ Icc a b → s.val.val q.val 0 = 0) →
                      (∀ q : region e, q.val ∉ Kphys → u s q = 0 ∧ ustar s q = 0) ∧
                      MemLp (u s) 2 (physVol e) ∧ MemLp (ustar s) 2 (physVol e) ∧
                      ∀ (D : Set (region e : Set P)), MeasurableSet D →
                        (∀ q : region e, q.val ∈ Kphys → q ∈ D) →
                        ∀ (f : L) (j : Fin 2),
                          let left := fun q : region e =>
                            inner ℝ (Local j (Bop f) q) (u s q);
                          let right := fun q : region e =>
                            inner ℝ (Local j (T0 f) q) (ustar s q);
                          Integrable left (physVol e) ∧ Integrable right (physVol e) ∧
                          (∫ q : region e, left q ∂((physVol e).restrict D)) =
                            ∫ q : region e, right q ∂((physVol e).restrict D)) ∧
                  (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q : P, 0 < φ q) →
                  ∀ (s : Completion.Surface disk) (basePoint : P),
                    let V4 := Model 4;
                    let Mat := Matrix (Fin 4) (Fin 4) ℝ;
                    let ad := ASDAdjoint.AdjointModel;
                    let Cb := S.atlas.charts s;
                    let U := ASDGeometry.uniformizingSource G ν Cb.chart;
                    let F := ASDGeometry.uniformizingMap G ν Cb.chart;
                    let off := ASDAdjoint.OffAxisSource (G := G) ν Cb.chart;
                    let pc := fun z : off => ASDAdjoint.coverPoint ν Cb.chart z;
                    let ec := originalComplementAdaptedChart G Cb.chart basePoint;
                    let ht := actualCompletedHeight disk;
                    ∀ (W : Set V4), IsOpen W → IsCompact (closure W) → closure W ⊆ U →
                      (∀ x ∈ closure W, 1 < ht (F x)) →
                      (∀ z : off, z.val ∈ closure W → pc z ∈ region e ∧ pc z ∈ ec.target) →
                      ∀ (w : V4 → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
                        (∀ z : off, w z.val = φ (pc z)) →
                      ∀ (Gamma : Subgroup ((V4 ≃ₗᵢ[ℝ] V4) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
                        (∀ h : Gamma, MapsTo (h.val.1 : V4 → V4) U U ∧
                          MapsTo (h.val.1 : V4 → V4) W W) →
                        let IsActual := fun (h : Gamma) (k : ℤ) =>
                          (∀ x : V4, h.val.1 x = ASDAdjoint.deckCoordinates ν k x) ∧
                          (∀ v : ad, h.val.2 v = Cb.isotropy k v);
                        (∀ h : Gamma, ∃ k : ℤ, IsActual h k) →
                        (∀ k : ℤ, ∃ h : Gamma, IsActual h k) →
                        (∀ (z : off) (h : Gamma), h.val.1 z.val = z.val → h = 1) →
                        let ρ := fun x : V4 => ENNReal.ofReal
                          (originalConeVolumeDensity ν (S.metricData.surfaceMetrics s) x);
                        let μW := ((volume : Measure V4).restrict W).withDensity ρ;
                        let ZR := {z : off // pc z ∈ region e};
                        let p := fun z : ZR => (⟨pc z.val,z.property⟩ : region e);
                        let pos := fun z : ZR => z.val.val;
                        let μZ := ((volume : Measure V4).comap pos).withDensity (ρ ∘ pos);
                        let avg := fun (v : V4 → ad) x =>
                          (Fintype.card Gamma : ℝ)⁻¹ •
                            ∑ h : Gamma, h.val.2 (v (h.val.1.symm x));
                        let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
                        let EndA := ad →L[ℝ] ad;
                        let mi := fun (M : Mat) => @Inv.inv Mat Matrix.inv M;
                        ∃ (Read : ZR → Color ≃ₗᵢ[ℝ] ad)
                          (gram : V4 → Mat) (lower : Fin 4 → V4 → EndA) (zero : V4 → EndA),
                          (∀ (z : ZR) (a : ASDAdjoint.Fiber S.bundle (pc z.val)),
                            Read z (read (pc z.val) a) = Cb.fiberIsometry z.val a) ∧
                          ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U, Matrix.PosDef (gram x)) ∧
                          (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
                          let Pcover := fun (v : V4 → ad) (x : V4) =>
                            -(∑ i : Fin 4, ∑ j : Fin 4, mi (gram x) i j •
                              fderiv ℝ (fun y => fderiv ℝ v y (dir j)) x (dir i)) +
                            (∑ i : Fin 4, lower i x (fderiv ℝ v x (dir i))) + zero x (v x);
                          (∀ (T : ASDAdjoint.CovariantTensor S.bundle 0) (v : V4 → ad),
                            CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ v U →
                            (∀ z : off, v z.val = Cb.fiberIsometry z (T (pc z) 0)) →
                            ∀ z : off, Cb.fiberIsometry z ((φ (pc z))⁻¹ •
                              Δ (fun q => φ q • T q) (pc z) 0) = Pcover v z.val) ∧
                          let Qstar := fun (v : V4 → ad) (x : V4) =>
                            (w x)^2 • Pcover (fun y => ((w y)⁻¹)^2 • v y) x;
                          ∀ (f : L) (j : Fin 2), ∃ uG yG : Lp ad 2 μW,
                            (fun z : ZR => uG (pos z)) =ᵐ[μZ.restrict (pos ⁻¹' W)]
                              (fun z : ZR => Read z (Local j (T0 f) (p z))) ∧
                            (fun z : ZR => yG (pos z)) =ᵐ[μZ.restrict (pos ⁻¹' W)]
                              (fun z : ZR => Read z (Local j (Bop f) (p z))) ∧
                            (∀ v : V4 → ad, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                              HasCompactSupport (avg v) ∧ tsupport (avg v) ⊆ W ∧
                              (∫ x : V4, inner ℝ (uG x) (Qstar (avg v) x) ∂μW) =
                                ∫ x : V4, inner ℝ (yG x) (avg v x) ∂μW) ∧
                            let act := fun (h : Gamma) (v : V4 → ad) x =>
                              h.val.2 (v (h.val.1.symm x));
                            (∀ h : Gamma,
                              act h (fun x => uG x) =ᵐ[μW] (fun x => uG x) ∧
                              act h (fun x => yG x) =ᵐ[μW] (fun x => yG x)) ∧
                            (∀ v : V4 → ad, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                              ContinuousOn (Qstar v) W ∧ tsupport (Qstar v) ⊆ tsupport v ∧
                              Integrable (fun x => inner ℝ (uG x) (Qstar v x)) μW ∧
                              Integrable (fun x => inner ℝ (yG x) (v x)) μW ∧
                              (∫ x : V4, inner ℝ (uG x) (Qstar v x) ∂μW) =
                                ∫ x : V4, inner ℝ (yG x) (v x) ∂μW) ∧
                            let flat := (volume : Measure V4).restrict W;
                            let Test := fun (v : V4 → ad) =>
                              ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W;
                            let delta := fun (i : Fin 4) (v : V4 → ad) x => fderiv ℝ v x (dir i);
                            let Qflat := fun (v : V4 → ad) (x : V4) =>
                              -(∑ j : Fin 4, ∑ i : Fin 4,
                                delta j (delta i (fun y => (mi (gram y) i j) • v y)) x) -
                              (∑ i : Fin 4, delta i (fun y => (lower i y).adjoint (v y)) x) +
                              (zero x).adjoint (v x);
                            MemLp (fun x : V4 => uG x) 2 flat ∧
                            MemLp (fun x : V4 => yG x) 2 flat ∧
                            (∀ v, Test v → ∀ x ∈ W, Qstar v x =
                              (originalConeVolumeDensity ν (S.metricData.surfaceMetrics s) x)⁻¹ •
                                Qflat (fun y => originalConeVolumeDensity ν (S.metricData.surfaceMetrics s) y • v y) x) ∧
                            (∀ v, Test v →
                              (∫ x : V4, inner ℝ (uG x) (Qflat v x) ∂flat) =
                                ∫ x : V4, inner ℝ (yG x) (v x) ∂flat) ∧
                            let Sp := Model 3;
                            let sp := fun x : V4 => (WithLp.toLp 2
                              (fun i : Fin 3 => x.ofLp i.succ) : Sp);
                            let Woff := {x : V4 | ∃ z : off, z.val = x ∧ pc z ∈ region e};
                            ∃ Cphys : V4 → V4 →L[ℝ] ad →L[ℝ] ad,
                              ASDAdjoint.CoverConnectionCondition S.bundle Cb J Aref Dref Cphys ∧
                              ∃ Aphys : V4 → Color →L[ℝ] ad,
                                ContDiffOn ℝ ∞ Aphys Woff ∧
                                (∀ (z : ZR) (a : ASDAdjoint.Fiber S.bundle (pc z.val)),
                                  Aphys (pos z) (read (pc z.val) a) = Cb.fiberIsometry z.val a) ∧
                                ∀ (ell : ℕ) (q₀ : ℚ), (ν : ℝ) * (q₀ : ℝ) = (ell : ℝ) →
                                  ∀ (β : (c : Circle) → TangentSpace (𝓡 1) c →L[ℝ] ℝ)
                                    (hβ : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
                                      (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2)),
                                    ∀ S₀ : ℝ, NativeCollarNormalForm Kb A (q₀ : ℝ) β S₀ →
                                    ∀ (base : B) (c : Circle) (R : ℝ), 0 < R →
                                      R ≤ innerRadius Kb → R ≤ S₀ →
                                      let Ω := tubeArclengthSpatialRegion Kb c R ∩
                                        {v : Sp | (arclengthSpatialCoordinates.symm v).2 ≠ 0};
                                      let arc := tubeArclengthSpatialChart Kb c;
                                      let p₃ := fun y : Sp => regularCoveredParam Kb ν base (arc.symm y);
                                      ∃ (Garc : Sp → Color →L[ℝ] Color)
                                        (Carc : Sp → Sp →L[ℝ] Color →L[ℝ] Color),
                                        ContDiffOn ℝ ∞ Garc Ω ∧ ContDiff ℝ ∞ Carc ∧
                                        (∃ M : ℝ, 0 < M ∧ ∀ z, ‖Carc z‖ ≤ M) ∧
                                        (∀ y ∈ Ω, ∀ hy : arc.symm y ∈ nativeTubeSourceOpen Kb,
                                          ∀ v : Color,
                                          Garc y v = SU2HilbertTrace.gaugeIsometry
                                            (nativeRegularGauge Kb ell ⟨arc.symm y,hy⟩) v) ∧
                                        ∀ χ : 𝓢(Sp,ℝ), HasCompactSupport (χ : Sp → ℝ) →
                                          tsupport χ ⊆ tubeArclengthSpatialRegion Kb c R →
                                          ∃ (Uarc : V4 → Color) (Darc : Fin 4 → V4 → Color),
                                            let dv := (volume : Measure V4);
                                            MemLp Uarc 2 dv ∧ (∀ i, MemLp (Darc i) 2 dv) ∧
                                            (∀ (ψ : V4 → Color), ContDiff ℝ ∞ ψ →
                                              HasCompactSupport ψ → ∀ i : Fin 4,
                                              (∫ x : V4, inner ℝ (Darc i x) (ψ x) ∂dv) =
                                                -(∫ x : V4, inner ℝ (Uarc x)
                                                  (fderiv ℝ ψ x (dir i)) ∂dv)) ∧
                                            ∀ (branch : OpenPartialHomeomorph V4 V4)
                                              (τ : V4 → Completion.PositiveTime) (O : Set V4),
                                              IsOpen O → IsCompact (closure O) →
                                              closure O ⊆ branch.source → O ⊆ W →
                                              branch.source ⊆ Woff →
                                              ContDiffOn ℝ ∞ branch branch.source →
                                              ContDiffOn ℝ ∞ branch.symm branch.target →
                                              (∀ x ∈ branch.source, sp (branch x) ∈ Ω ∧
                                                1 < (τ x).val ∧ (branch x).ofLp 0 = (τ x).val ∧
                                                F x = endMap e ((p₃ (sp (branch x))).val,τ x)) →
                                              (∀ x ∈ O, χ (sp (branch x)) = 1) →
                                              let M := fun x : V4 =>
                                                (Aphys x).comp (Garc (sp (branch x))).adjoint;
                                              ContDiffOn ℝ ∞ M branch.source ∧
                                              (∀ x ∈ branch.source, ‖M x‖ ≤ 1) ∧
                                              (∀ x ∈ branch.source, ∀ v : V4,
                                                fderiv ℝ M x v =
                                                  (M x).comp (Carc (sp (branch x))
                                                    (sp (fderiv ℝ (fun y : V4 => branch y) x v))) -
                                                  (Cphys x v).comp (M x)) ∧
                                              (fun x : V4 => uG x) =ᵐ[dv.restrict O]
                                                fun x => M x (Uarc (branch x)))
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap Color idColor J g Aref Dref Δ φ Core
    ad0 adjFib tanFib AdjMap TanMap hAdj hTan hGeom hReg hFlat region readTime hOpen hRegion hTime physVol
  obtain ⟨cyl,hPoint,hReadTime,hVol,hPhysical⟩ :=
    OriginalASDSameSpectralColorsSatisfyTheActualFlatEndAdjointLaw.the_same_two_physical_spectral_colors_satisfy_the_original_flat_end_adjoint_law
      S hAdj hTan hGeom hReg hFlat region readTime hOpen hRegion hTime
  refine ⟨cyl,hPoint,hReadTime,hVol,?_⟩
  intro e hν z₀ Kb B μ EndR EndH A hA hreg T V dt L paired
    basis freq C ι hι hFreq hRot hClosed hSym W includePair pairGraph hModes TB hTB hFinite
    F q τFreq ang δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  obtain ⟨Full,Local,hNorm,hFull,hLocal,hComplexGreen,hRealGreen,hCover⟩ :=
    hPhysical e hν z₀ basis freq C ι hι hFreq hRot hClosed hSym hModes TB hTB hFinite
      T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  refine ⟨Full,Local,hNorm,hFull,hLocal,?_⟩
  intro read u ustar
  refine ⟨hComplexGreen,hRealGreen,?_⟩
  run_tac liftM (recordBoundary "SAME_B1300_PHYSICAL_CYLINDER_AND_BOTH_GREEN_PAIRINGS")
  intro hWeight hWeightPos s basePoint V4 Mat ad Cb U Fcover off pc ec ht
    Wband hW hWcompact hWU hAbove hEndCover w hw hwPos hwRead
    Gamma iGamma hMaps IsActual hFromDeck hToDeck hFree ρ μW ZR p pos μZ avg dir EndA mi
  letI : Fintype Gamma := iGamma
  obtain ⟨Read,gram,lower,zero,hRead,hGram,hGPos,hLower,hZero,hPrimal,hEach⟩ :=
    hCover hWeight hWeightPos s basePoint Wband hW hWcompact hWU hAbove hEndCover
      w hw hwPos hwRead Gamma hMaps hFromDeck hToDeck hFree
  refine ⟨Read,gram,lower,zero,hRead,hGram,hGPos,hLower,hZero,?_⟩
  intro Pcover
  refine ⟨hPrimal,?_⟩
  intro Qstar f j
  obtain ⟨uG,yG,huG,hyG,hAvg,hInv,hWeighted,huFlat,hyFlat,hFormula,hGreen⟩ := hEach f j
  refine ⟨uG,yG,huG,hyG,hAvg,?_⟩
  intro act
  refine ⟨hInv,hWeighted,?_⟩
  intro flat Test delta Qflat
  refine ⟨huFlat,hyFlat,hFormula,hGreen,?_⟩
  run_tac liftM (recordBoundary "SAME_B1300_U_G_Y_G_AND_ACTUAL_FLAT_GREEN_LAW")
  intro Sp sp Woff
  have hCoverMaps (h : Gamma) : MapsTo (h.val.1 : V4 → V4) U U := (hMaps h).1
  obtain ⟨Cphys,hCphys,hFrame⟩ :=
    OriginalASDActualEndFrameDerivativeIsTheDifferenceOfTheSameConnections.the_true_arclength_and_physical_frames_intertwine_the_same_reference_derivative
      S hGeom s
  have hActualEnd (x : P) (hx : x ∈ region e) := (hRegion e x).mp hx
  obtain ⟨Aphys,hAsmooth,hIso,hAread,hArc⟩ :=
    hFrame Gamma hCoverMaps hFromDeck hToDeck hFree e (region e) (hOpen e) hActualEnd
  refine ⟨Cphys,hCphys,Aphys,hAsmooth,?_,?_⟩
  · intro z a
    exact hAread z.val z.property a
  have hReadSame (z : ZR) (a : Color) : Read z a = Aphys (pos z) a := by
    obtain ⟨r,hr,_,hEq⟩ := hActualEnd (pc z.val) z.property
    have hs : Function.Surjective (read (ASDGeometry.endPoint G e r hr)) :=
      end_color_surjective S.bundle e r hr
    have hsAt : Function.Surjective (read (pc z.val)) :=
      Eq.mp (congrArg (fun x : P => Function.Surjective (read x)) hEq) hs
    obtain ⟨v,hv⟩ := hsAt a
    exact (congrArg (Read z) hv).symm.trans
      ((hRead z v).trans ((hAread z.val z.property v).symm.trans (congrArg (Aphys (pos z)) hv)))
  have hOffOpen : IsOpen off := original_off_axis_source_isOpen G ν Cb.chart
  have hPc : Continuous pc := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hn : ASDGeometry.normalProjection z.val ≠ 0 :=
      ((Set.ext_iff.mp (original_off_axis_source_eq ν Cb.chart) z.val).mp z.property).2
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    exact (ASDGeometry.uniformizingMap_contMDiffAt G ν Cb.chart z.property.1 hn).continuousAt.comp
      continuous_subtype_val.continuousAt
  have hZR : MeasurableSet (pc ⁻¹' region e) := (hOpen e).measurableSet.preimage hPc.measurable
  have hPosEmbed : MeasurableEmbedding pos :=
    (MeasurableEmbedding.subtype_coe hOffOpen.measurableSet).comp
      (MeasurableEmbedding.subtype_coe hZR)
  have hRho : Measurable ρ :=
    (original_cone_volume_density_continuous ν (S.metricData.surfaceMetrics s)).measurable.ennreal_ofReal
  have hRhoPos (x : V4) : ρ x ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (original_cone_volume_density_pos hGeom.metric.1
      (S.metricData.surfaceMetrics s) x))
  run_tac liftM (recordBoundary "SAME_B1301_PHYSICAL_FRAME_AND_ORIGINAL_MEASURE_ON_THE_OFF_AXIS_SUBTYPE")
  intro ell q₀ hq β hβ S₀ hCollar base c R hR0 hR hRS Ω arc p₃
  obtain ⟨Garc,Carc,hGarc,hCarc,hCarcB,_,hGRead,hFrameDeriv⟩ :=
    hArc ell (q₀ : ℝ) hq β hβ S₀ hCollar base c z₀ R hR hRS
  refine ⟨Garc,Carc,hGarc,hCarc,hCarcB,fun y hy h a => (hGRead y hy h a).1,?_⟩
  intro χ hχ hχΩ
  let pick : Bool := decide (j.val = 1)
  obtain ⟨Earc,Uarc,Darc,hCoord,hPres,hUmeas,hUm,hDm,hWeak,hArcNested⟩ :=
    arclength_weak_values_from_same_multiplier Kb ν hν ell z₀ base c R S₀ hR0 hR hRS
      (S.boundary e) q₀ hq β hβ hCollar χ hχ hχΩ basis freq e C ι hι hFreq hRot hModes TB hTB T0 hT0
      f pick Garc (fun y hy h a => (hGRead y hy h a).2)
  refine ⟨Uarc,Darc,?_⟩
  intro dv
  refine ⟨hUm,hDm,hWeak,?_⟩
  have hn : ν ≠ 0 := Nat.ne_of_gt hGeom.metric.1
  let pp (y : Sp) : B := if y ∈ Ω then p₃ y else base
  let Oarc : Set V4 := {x | 1 < x.ofLp 0 ∧ sp x ∈ Ω}
  obtain ⟨hΩ,hOarc,hpp,hppMeas,hppBound,hMeasure⟩ :=
    OriginalASDActualArclengthEndBranchesPreserveCylinderNullSets.the_literal_time_first_cover_transfers_both_joint_cylinder_representatives
      Kb ν hn base c R hR
  have hPosP : ∀ y ∈ Ω, pp y = p₃ y := fun _ hy => ite_eq_left hy
  obtain ⟨_,hNativeDomain,_⟩ :=
    OriginalASDArclengthEndFrameRecoversItsPhysicalColor.the_actual_arclength_cover_frame_has_a_smooth_contracting_physical_color_recovery
      Kb ν hn ell z₀ c R hR
  let dx := (volume : Measure Sp)
  have hppQ : Measure.QuasiMeasurePreserving pp (dx.restrict Ω) μ :=
    ⟨hppMeas,(Measure.absolutelyContinuous_of_le_smul hppBound).trans
      (Measure.restrict_le_self (s := complementTubeBall Kb R)).absolutelyContinuous⟩
  let fj (t : ℝ) : EndR := if pick then (C (T0 f t)).snd else (C (T0 f t)).fst
  have hSlice : ∀ᵐ t ∂dt, (fun b : B => fj t b) =ᵐ[μ] fun b => Full j (T0 f) (b,t) := by
    filter_upwards [hFull (T0 f)] with t h
    fin_cases j
    · change (fun b : B => (C (T0 f t)).fst b) =ᵐ[μ] fun b => Full 0 (T0 f) (b,t)
      exact h.1
    · change (fun b : B => (C (T0 f t)).snd b) =ᵐ[μ] fun b => Full 1 (T0 f) (b,t)
      exact h.2
  let Gtot : Sp → Color →L[ℝ] Color := Ω.piecewise Garc (fun _ => 0)
  have hGtot : Measurable Gtot :=
    hGarc.continuousOn.measurable_piecewise continuousOn_const hΩ.measurableSet
  have hGtotVal (y : Sp) (hy : y ∈ Ω) : Gtot y = Garc y := piecewise_eq_of_mem _ _ _ hy
  let target (x : V4) : Color :=
    χ (sp x) • Gtot (sp x) (Full j (T0 f) (pp (sp x),x.ofLp 0))
  have hSp : Continuous sp :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i.succ)
  have hTimeProjection : Measurable (fun x : V4 => x.ofLp 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).measurable
  have hMeasTarget : Measurable target := by
    have hFullMeas := (Lp.stronglyMeasurable (Full j (T0 f))).measurable.comp
      ((hppMeas.comp hSp.measurable).prodMk hTimeProjection)
    have hEval : Continuous (fun r : (Color →L[ℝ] Color) × Color => r.1 r.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (χ.continuous.measurable.comp hSp.measurable).smul
      (hEval.measurable.comp ((hGtot.comp hSp.measurable).prodMk hFullMeas))
  let coord (v : ℝ × Sp) : V4 := Earc (WithLp.toLp 2 v)
  have hNested : ∀ᵐ t ∂dt, ∀ᵐ y ∂dx.restrict Ω,
      Uarc (coord (t,y)) = target (coord (t,y)) := by
    filter_upwards [hArcNested,hSlice] with t hU hL
    have hLs := hppQ.ae hL
    filter_upwards [hU,hLs,ae_restrict_mem hΩ.measurableSet] with y hUni hLi hy
    have hNat := hNativeDomain y hy
    have hRewrite := hpp y hy hNat
    have hEq := hUni hNat
    change fj t (pp y) = Full j (T0 f) (pp y,t) at hLi
    change Uarc (coord (t,y)) = χ y • Garc y (fj t (nativeTubeCoveredParam Kb ν ⟨arc.symm y,hNat⟩))
      at hEq
    calc
      _ = χ y • Garc y (fj t (pp y)) :=
        hEq.trans (congrArg (fun b => χ y • Garc y (fj t b)) hRewrite.symm)
      _ = χ y • Garc y (Full j (T0 f) (pp y,t)) :=
        congrArg (fun a => χ y • Garc y a) hLi
      _ = _ := by
        change _ = χ (sp (coord (t,y))) • Gtot (sp (coord (t,y)))
          (Full j (T0 f) (pp (sp (coord (t,y))),(coord (t,y)).ofLp 0))
        have hs : sp (coord (t,y)) = y := (hCoord t y).2
        rw [hs,(hCoord t y).1,hGtotVal y hy]
  have hJoint : Uarc =ᵐ[dv.restrict Oarc] target :=
    joint_arclength_read hΩ Earc hCoord hPres hUmeas hMeasTarget hNested
  run_tac liftM (recordBoundary "SAME_B1308_B1300_COLOR_SLICES_ON_THE_ACTUAL_JOINT_CHART")
  intro branch τ O hO hOCompact hOsrc hOW hSrc he heInv hBranch hCut M
  obtain ⟨hMsmooth,hMNorm,_,hMDeriv⟩ := hFrameDeriv branch τ hSrc he hBranch
  refine ⟨hMsmooth,hMNorm,hMDeriv,?_⟩
  have hInside (x : V4) (hx : x ∈ O) : x ∈ branch.source := hOsrc (subset_closure hx)
  have hBranchInside (x : V4) (hx : x ∈ O) : branch x ∈ Oarc := by
    obtain ⟨hs,ht,hh,_⟩ := hBranch x (hInside x hx)
    exact ⟨hh.symm ▸ ht, hs⟩
  let η : V4 → V4 := O.indicator (fun x => branch x)
  let xy (v : V4) : Cyl e := (pp (sp v),actualTime (v.ofLp 0))
  obtain ⟨hη,hxy,_⟩ := (hMeasure Earc hCoord hPres).2.2.2.2 branch O
    hO hOCompact hOsrc he heInv hBranchInside
  have hArcOn : (fun x => Uarc (η x)) =ᵐ[dv.restrict O] (fun x => target (η x)) := hη.ae hJoint
  have hLocalOn : (fun x => Local j (T0 f) (cyl e (xy (η x)))) =ᵐ[dv.restrict O]
      (fun x => Full j (T0 f) ((xy (η x)).1,(xy (η x)).2.val)) :=
    hxy.ae (hLocal j (T0 f))
  have hOPos (x : V4) (hx : x ∈ O) : x ∈ Set.range pos := by
    obtain ⟨z,hz,hzP⟩ := hSrc (hInside x hx)
    exact ⟨⟨z,hzP⟩,hz⟩
  have hODensity (x : V4) (_hx : x ∈ O) : ρ x ≠ 0 := hRhoPos x
  have hCoverOn : ∀ᵐ x ∂dv.restrict O, ∀ z : ZR, pos z = x →
      uG (pos z) = Read z (Local j (T0 f) (p z)) :=
    ae_cover_to_flat dv pos hPosEmbed ρ hRho hW.measurableSet hO.measurableSet hOW hOPos hODensity _ huG
  run_tac liftM (recordBoundary "B1311_BRANCH_CYLINDER_NULL_SETS_AND_SAME_POSITIVE_DENSITY_READ")
  filter_upwards [hArcOn,hLocalOn,hCoverOn,ae_restrict_mem hO.measurableSet] with x hU hL hCoverX hx
  have hxSrc := hInside x hx
  obtain ⟨hy,htau,hTimeEq,hBase⟩ := hBranch x hxSrc
  obtain ⟨zx,hzx,hzPhys⟩ := hSrc hxSrc
  let zr : ZR := ⟨zx,hzPhys⟩
  have hrz : pos zr = x := hzx
  have hηx : η x = branch x := indicator_of_mem hx _
  let y := sp (branch x)
  let tx := (branch x).ofLp 0
  have htx : 1 < tx := by
    change 1 < (branch x).ofLp 0
    rw [hTimeEq]
    exact htau
  have hTy : (actualTime tx).val = tx := by
    unfold actualTime
    rw [dite_eq_left htx]
  have hPointSame : cyl e (xy (branch x)) = p zr := by
    apply Subtype.ext
    apply Subtype.ext
    have hOld := hPoint e (xy (branch x))
    change (((cyl e (xy (branch x))).val : P).val) =
      endMap e ((pp y).val,⟨(actualTime tx).val,
        lt_trans (by norm_num : (0 : ℝ) < 1) (actualTime tx).property⟩) at hOld
    have hInput : ((pp y).val,(⟨(actualTime tx).val,
        lt_trans (by norm_num : (0 : ℝ) < 1) (actualTime tx).property⟩ : Completion.PositiveTime)) =
        ((p₃ y).val,τ x) :=
      Prod.ext (congrArg Subtype.val (hPosP y hy)) (Subtype.ext (hTy.trans hTimeEq))
    exact hOld.trans ((congrArg (endMap e) hInput).trans
      (hBase.symm.trans (congrArg Fcover hzx.symm)))
  have hTargetVal : target (branch x) = Garc y (Full j (T0 f) (pp y,tx)) := by
    change χ y • Gtot y (Full j (T0 f) (pp y,tx)) = _
    rw [hCut x hx,hGtotVal y hy,one_smul]
  have hU' : Uarc (branch x) = target (branch x) := by
    simpa only [hηx] using hU
  have hLocal' : Local j (T0 f) (p zr) = Full j (T0 f) (pp y,tx) := by
    change Local j (T0 f) (cyl e (xy (η x))) =
      Full j (T0 f) ((xy (η x)).1,(xy (η x)).2.val) at hL
    rw [hηx,hPointSame] at hL
    exact hL.trans (congrArg (fun t : ℝ => Full j (T0 f) (pp y,t)) hTy)
  have hGcancel (a : Color) : (Garc y).adjoint (Garc y a) = a := by
    let L := SU2HilbertTrace.gaugeIsometry (nativeRegularGauge Kb ell ⟨arc.symm y,hNativeDomain y hy⟩)
    have hG : Garc y = L.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun b => (hGRead y hy (hNativeDomain y hy) b).1
    rw [hG]
    exact congrArg (fun D : Color →L[ℝ] Color => D a) L.toLinearIsometry.adjoint_comp_self
  have hUX : uG x = Read zr (Local j (T0 f) (p zr)) := by
    have hSame := hCoverX zr hrz
    rwa [hrz] at hSame
  calc
    uG x = Read zr (Local j (T0 f) (p zr)) := hUX
    _ = Aphys x (Local j (T0 f) (p zr)) :=
      (hReadSame zr _).trans (congrArg (fun x' : V4 => Aphys x' (Local j (T0 f) (p zr))) hrz)
    _ = Aphys x (Full j (T0 f) (pp y,tx)) := congrArg (Aphys x) hLocal'
    _ = Aphys x ((Garc y).adjoint (Garc y (Full j (T0 f) (pp y,tx)))) :=
      (congrArg (Aphys x) (hGcancel _)).symm
    _ = M x (Uarc (branch x)) :=
      (congrArg (M x) ((hU'.trans hTargetVal).symm))

run_cmd recordBoundary "SAME_ARCLENGTH_VALUE_AND_WEAK_JETS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalGreenValueHasItsArclengthRepresentative
