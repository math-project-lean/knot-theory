import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakDensityHasItsUniqueSmoothPhysicalLocalRepresentative
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsHigherForcingAndConnectionOnItsAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftSendsTheSupportedNativePatchForward

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAmbientEndSlabTransportsItsActualFullAxisScalarCore

universe u


open private actual_smooth_pullback_norms push_cut_zero_tensor_smooth
  weighted_jets_zero_on_open smooth_sub weightedJet_sub pullback_sub restrictLp
  restrictLp_read lp_zero_on_compl_of_tendsto lp_push_read_limit_eq_smul
  eLpNorm_eq_restrict_of_ae_zero_compl eLpNorm_comp_mp
  from KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftSendsTheSupportedNativePatchForward
open private lp_ae_pair_limit memLp_via_chart_norm
  from KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm
open private jet jet_smooth jet_comp d1 fixed_iterate_word wordDirs local_weak
  domOff_map compact_density_comparison transported_energy extend_axis_word
  from KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsHigherForcingAndConnectionOnItsAxisCover

private abbrev V := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev AX : Set V := {z | ASDGeometry.normalProjection z = 0}
private abbrev N := Module.finrank ℝ Ad
private abbrev F := EuclideanSpace ℝ (Fin N)
private def eAd : Ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ Ad).repr

local instance scalarCoverNormedGroup : NormedAddCommGroup (OriginalCoverTensorSpace 0) := inferInstance
local instance scalarCoverNormedSpace : NormedSpace ℝ (OriginalCoverTensorSpace 0) := inferInstance

private def scalarCoverEquiv : OriginalCoverTensorSpace 0 ≃ₗᵢ[ℝ] Ad :=
  continuousMultilinearCurryFin0 ℝ V Ad

/-- Order-zero Euclidean read of the original cover tensor. -/
private def euclideanZero : OriginalCoverTensorSpace 0 →L[ℝ] F :=
  (scalarCoverEquiv.trans eAd).toContinuousLinearEquiv.toContinuousLinearMap


private theorem open_axis_ball {U : Set V} (hU : IsOpen U) (z : U) :
    ∃ W : Set V, IsOpen W ∧ z.val ∈ W ∧ IsCompact (closure W) ∧ closure W ⊆ U := by
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp hU z.val z.property
  let W := Metric.ball z.val (r / 2)
  have hSub : closure W ⊆ Metric.closedBall z.val (r / 2) := Metric.closure_ball_subset_closedBall
  exact ⟨W, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr),
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hSub,
    hSub.trans ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hB)⟩

/-- The local pure all-order system has a smooth representative on the whole
patch and agrees pointwise with the given smooth function on the puncture. -/
private theorem full_axis_local_representative {W : Set V} (hW : IsOpen W) (θ : V → F)
    (hθ : ContDiffOn ℝ ∞ θ (W \ AX))
    (hMem : ∀ w : List (Fin 4), MemLp (jet w θ) 2 ((volume : Measure V).restrict W)) :
    ∃ f : V → Ad, ContDiffOn ℝ ∞ f W ∧ EqOn f (eAd.symm ∘ θ) (W \ AX) := by
  let flat := (volume : Measure V).restrict W
  let J (w : List (Fin 4)) : Lp F 2 flat := (hMem w).toLp (jet w θ)
  have hJ (w : List (Fin 4)) : (fun x : V => J w x) =ᵐ[flat] jet w θ :=
    (hMem w).coeFn_toLp
  have hAX : IsClosed AX := isClosed_eq ASDGeometry.normalProjection.continuous continuous_const
  have hOpenOff : IsOpen (W \ AX) := hW.sdiff hAX
  have hAway (w : List (Fin 4)) (i : Fin 4) (v : V → F)
      (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ W \ AX) :
      (∫ x : V, inner ℝ (J (i :: w) x) (v x) ∂flat) =
        -(∫ x : V, inner ℝ (J w x) (d1 i v x) ∂flat) := by
    calc
      _ = ∫ x : V, inner ℝ (jet (i :: w) θ x) (v x) ∂flat :=
        integral_congr_ae ((hJ (i :: w)).mono fun x hx => congrArg (fun a => inner ℝ a (v x)) hx)
      _ = -(∫ x : V, inner ℝ (jet w θ x) (d1 i v x) ∂flat) :=
        local_weak hOpenOff (jet_smooth hOpenOff hθ w) hv hc
          (hs.trans sdiff_subset) hs i
      _ = _ := congrArg Neg.neg (integral_congr_ae ((hJ w).symm.mono
        fun x hx => congrArg (fun a => inner ℝ a (d1 i v x)) hx))
  have hSystem (w : List (Fin 4)) (i : Fin 4) (v : V → F)
      (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ W) :
      (∫ x : V, inner ℝ (J (i :: w) x) (v x) ∂flat) =
        -(∫ x : V, inner ℝ (J w x) (d1 i v x) ∂flat) :=
    extend_axis_word hW (J w) (fun j => J (j :: w)) (hAway w) i v hv hc hs
  have hB1391 :=
    OriginalASDWeakDensityHasItsUniqueSmoothPhysicalLocalRepresentative.the_actual_weak_density_and_native_weight_recover_the_unique_smooth_physical_local_value
  obtain ⟨f, hf, hRead, _, _⟩ := hB1391 N eAd.symm W hW (J [])
    (fun _ => ⟨J, rfl, fun w i _ v hv => hSystem w i v hv.1 hv.2.1 hv.2.2⟩)
    (fun _ => 1) (fun _ => 1) contDiffOn_const (fun _ _ => zero_lt_one)
    contDiffOn_const (fun _ _ => zero_lt_one)
  have hRead' : f =ᵐ[flat] (eAd.symm ∘ θ) := by
    filter_upwards [hRead, hJ []] with x hx hJx
    simpa only [one_mul, inv_one, one_smul, Function.comp_apply, hJx, jet, List.foldr_nil] using hx
  exact ⟨f, hf, Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset sdiff_subset hRead') hOpenOff
    (hf.continuousOn.mono sdiff_subset)
    (eAd.symm.continuous.comp_continuousOn hθ.continuousOn)⟩

/-- Smooth patch values on the full cover are uniquely fixed by the same
off-axis native section. -/
private theorem glue_full_axis_representative
    {U Off : Set V} (hOffU : Off ⊆ U) (hDense : U ⊆ closure Off) (θ : V → Ad)
    (hLocal : ∀ z : U, ∃ (W : Set V) (s : V → Ad),
      IsOpen W ∧ z.val ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ s W ∧ EqOn s θ (W ∩ Off)) :
    ∃ s : V → Ad, ContDiffOn ℝ ∞ s U ∧ EqOn s θ Off := by
  classical
  choose W s hWo hzW hWU hSmooth hRead using hLocal
  let f (x : V) : Ad := if hx : x ∈ U then s ⟨x, hx⟩ x else 0
  have hGlue (z : U) : EqOn f (s z) (W z) := by
    intro x hx
    have hxU := hWU z hx
    let y : U := ⟨x, hxU⟩
    have hOverlap : IsOpen (W y ∩ W z) := (hWo y).inter (hWo z)
    have hEq : EqOn (s y) (s z) ((W y ∩ W z) ∩ Off) := by
      intro v hv
      exact (hRead y ⟨hv.1.1,hv.2⟩).trans (hRead z ⟨hv.1.2,hv.2⟩).symm
    have hClosure : W y ∩ W z ⊆ closure ((W y ∩ W z) ∩ Off) :=
      fun v hv => hOverlap.inter_closure ⟨hv,hDense (hWU y hv.1)⟩
    have hAt := hEq.of_subset_closure ((hSmooth y).continuousOn.mono inter_subset_left)
      ((hSmooth z).continuousOn.mono inter_subset_right) inter_subset_left hClosure
      (show x ∈ W y ∩ W z from ⟨hzW y,hx⟩)
    simpa only [f, dite_eq_left hxU] using hAt
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    let y : U := ⟨x,hx⟩
    have hAt := ((hSmooth y) x (hzW y)).contDiffAt ((hWo y).mem_nhds (hzW y))
    exact (hAt.congr_of_eventuallyEq (Filter.eventually_of_mem
      ((hWo y).mem_nhds (hzW y)) (hGlue y))).contDiffWithinAt
  · intro x hx
    let y : U := ⟨x,hOffU hx⟩
    exact (hGlue y (hzW y)).trans (hRead y ⟨hzW y,hx⟩)



private def tensorZero : Ad →L[ℝ] OriginalCoverTensorSpace 0 :=
  scalarCoverEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap

set_option linter.style.haveILetI false in
private theorem literal_smooth_all_order_section_has_original_orbifold_lift
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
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
    ∀ (_q₀ : P) (T : ASDAdjoint.CovariantTensor S.bundle 0),
      CovariantSobolev.SmoothTensor Ad T →
      (∀ j : ℕ, MemLp
        (CovariantSobolev.weightedJet Ad S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) T j) 2 S.measure) →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 T := by
  classical
  intro G P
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
  intro q₀ T hT hMem s
  have hν := (S.atlas.charts s).positive_order
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Dref := S.nativeAdjoint
  let μ := S.measure
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let inc : Off → V := Subtype.val
  let pc : Off → P := ASDAdjoint.coverPoint ν C.chart
  let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
  let vol := (volume : Measure V)
  let Lift := originalActualOffAxisCoverTensor E J C 0 T
  let θ := euclideanZero ∘ Lift
  let WJ (j : ℕ) := CovariantSobolev.weightedJet Ad g Dref.val ASDDomains.coefficientBasis
    (fun _ => 1) T j
  have hU : IsOpen U := C.uniformizing_open
  have hOff : IsOpen Off := C.offAxis_open
  have hOffU : Off ⊆ U := fun _ hx => hx.1
  have hOffEq : Off = U \ AX := original_off_axis_source_eq ν C.chart
  have hLift : ContDiffOn ℝ ∞ Lift Off :=
    original_actual_off_axis_cover_tensor_is_smooth E J (ne_of_gt hν) C 0 T hT
  have hRead (z : Off) (v : Fin 0 → V) :
      Lift z.val v = C.fiberIsometry z (T (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) :=
    original_actual_off_axis_cover_tensor_full_value E J C 0 T z v
  let cone (C' : ASDGeometry.AdaptedNormalChart G) : Prop :=
    let Off' := ASDAdjoint.OffAxisSource (G := G) ν C'
    let inc' : Off' → V := Subtype.val
    MeasurePreserving (ASDAdjoint.coverPoint ν C')
      ((vol.comap inc').withDensity (fun z => ENNReal.ofReal (ρ z.val)))
      (μ.restrict (originalComplementAdaptedChart G C' q₀).target)
  have hConeN : cone (S.metricData.normalCharts s) :=
    (OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,0}
      S hGeom s q₀).2.1
  have hCone : cone C.chart := (hGeom.atlasReduction.1 s).symm ▸ hConeN
  obtain ⟨B, gc, hB, hMetric, hFamily⟩ :=
    same_original_raw_supplies_all_native_cover_tensor_jet_families_off_axis S hGeom s
  let Γ := originalCoverChristoffelLinear gc
  have hΓ : ContDiffOn ℝ ∞ Γ U := (original_cover_christoffel_linear_smooth gc).contDiffOn
  have hρ : Continuous ρ := original_cone_volume_density_continuous ν (S.metricData.surfaceMetrics s)
  have hLift' : ContDiffOn ℝ ∞ Lift (U ∩ originalModelFourOffAxis) :=
    (original_cover_off_axis_is_intersection ν C.chart) ▸ hLift
  have hNative (j : ℕ) (q : P) :
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        Ad g q ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref T hT j q) =
        WJ j q :=
    congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet E J g
      S.reference.val.val Dref T hT j) q
  have hLocal (z₀ : U) : ∃ (W : Set V) (s₀ : V → Ad), IsOpen W ∧ z₀.val ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ s₀ W ∧ EqOn s₀ (eAd.symm ∘ θ) (W ∩ Off) := by
    obtain ⟨W, hW, hzW, hCompact, hQU⟩ := open_axis_ball hU z₀
    let Q := closure W
    have hWU : W ⊆ U := subset_closure.trans hQU
    have hWOff : W \ AX = W ∩ Off := by
      rw [hOffEq]
      exact Set.ext fun w => ⟨fun hw => ⟨hw.1,hWU hw.1,hw.2⟩, fun hw => ⟨hw.1,hw.2.2⟩⟩
    have hWo : IsOpen (W \ AX) := hWOff ▸ hW.inter hOff
    have hθ : ContDiffOn ℝ ∞ θ (W \ AX) := hWOff ▸
      (euclideanZero.contDiff.comp_contDiffOn hLift).mono inter_subset_right
    let flat := vol.restrict W
    let flatOff := flat.comap inc
    let phys := flat.withDensity (fun z => ENNReal.ofReal (ρ z))
    let fullOff := (vol.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val))
    let mZ := fullOff.restrict (inc ⁻¹' W)
    have hEmb : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff.measurableSet
    have hFlatOff : ∀ᵐ x ∂flat, x ∈ Off := by
      filter_upwards [ae_restrict_mem (μ := vol) hW.measurableSet,
        ae_restrict_of_ae (μ := vol) (s := W) original_normal_axis_ae_nonzero] with x hx hn
      rw [hOffEq]
      exact ⟨hWU hx, hn⟩
    obtain ⟨hInc, _⟩ := domOff_map hOff.measurableSet hW.measurableSet hFlatOff ρ
    have hWae : ∀ᵐ x ∂flat, x ∈ W \ AX := by
      filter_upwards [hFlatOff, ae_restrict_mem (μ := vol) hW.measurableSet] with x ho hw
      exact hWOff.symm ▸ ⟨hw,ho⟩
    have hOffW : ∀ᵐ z ∂flatOff, z.val ∈ W :=
      hInc.quasiMeasurePreserving.ae (ae_restrict_mem hW.measurableSet)
    obtain ⟨q, hq, hMin⟩ := hCompact.exists_isMinOn ⟨z₀.val,subset_closure hzW⟩ hρ.continuousOn
    let c := ρ q
    have hc : 0 < c := original_cone_volume_density_pos hν _ q
    let mRat := (ENNReal.ofReal c)⁻¹
    have hRat : mRat ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'
    have hFlatLe : flat ≤ mRat • phys := compact_density_comparison hW.measurableSet ρ hρ.measurable
      c hc (fun y hy => hMin (subset_closure hy))
    have hZeq : mZ = flatOff.withDensity (fun z => ENNReal.ofReal (ρ z.val)) := by
      change ((vol.comap inc).withDensity _).restrict (inc ⁻¹' W) = _
      rw [restrict_withDensity (hW.measurableSet.preimage hEmb.measurable), ← hEmb.comap_restrict]
    have hIncPhys : MeasurePreserving inc mZ phys := by
      refine ⟨hEmb.measurable, ?_⟩
      ext t ht
      rw [hEmb.map_apply mZ t, hZeq, withDensity_apply _ (ht.preimage hEmb.measurable),
        show phys = flat.withDensity (fun x => ENNReal.ofReal (ρ x)) from rfl, withDensity_apply _ ht]
      exact hInc.setLIntegral_comp_preimage ht hρ.measurable.ennreal_ofReal
    have hOffLe : flatOff ≤ mRat • mZ := by
      have hh : phys.comap inc = mZ := by rw [← hIncPhys.map_eq, hEmb.comap_map]
      rw [← hh, ← Measure.comap_smul]
      apply Measure.le_iff.mpr
      intro t ht
      rw [show flatOff = flat.comap inc from rfl, hEmb.comap_apply flat t,
        hEmb.comap_apply (mRat • phys) t]
      exact hFlatLe _
    have hDom : Measure.map pc mZ ≤ μ := by
      refine (Measure.map_mono (Measure.restrict_le_self : mZ ≤ fullOff) hCone.measurable).trans ?_
      rw [hCone.map_eq]
      exact Measure.restrict_le_self
    have hAllWords (w : List (Fin 4)) : MemLp (jet w θ) 2 flat := by
      obtain ⟨M,hM,hEst⟩ := original_cover_compact_uniform_mixed_derivative_estimate_off_axis
        0 U hU B Γ hB.1 hΓ (wordDirs w) (fun _ => 1) contDiffOn_const w.length Q hCompact hQU
      have hb (j : Fin (w.length + 1)) := original_cover_tensor_norm_le_original_CFC_on_compact
        E J C g gc hMetric (CovariantSobolev.tensorRank 0 j.val) N ASDDomains.coefficientBasis Q hCompact
      choose B₀ hB₀ hBound using hb
      let C₀ : ℝ := 1 + ∑ j, B₀ j
      have hC₀ (j : Fin (w.length + 1)) : B₀ j ≤ C₀ :=
        (Finset.single_le_sum (fun m _ => (hB₀ m).le) (Finset.mem_univ j)).trans
          (le_add_of_nonneg_left zero_le_one)
      have hFam := (hFamily 0 T hT Lift hLift hRead).2
      have hNorm (z : Off) (hz : z.val ∈ W) :
          ‖jet w θ z.val‖ ≤ (M * C₀) * ∑ j : Fin (w.length + 1), ‖WJ j.val (pc z)‖ := by
        have hIn : z.val ∈ U ∩ originalModelFourOffAxis := by
          have hzoff : z.val ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart := z.property
          rwa [original_cover_off_axis_is_intersection] at hzoff
        have h := hEst Lift hLift' z.val ⟨subset_closure hz,hIn.2⟩
        have hOne : (fun y : V => (1 : ℝ) • Lift y) = Lift := funext fun y => one_smul ℝ (Lift y)
        rw [hOne, fixed_iterate_word] at h
        have hSum :
            (∑ j : Fin (w.length + 1), ‖originalCoverCovariantTensorJetFamily 0 Lift B Γ j.val z.val‖) ≤
              C₀ * ∑ j : Fin (w.length + 1), ‖WJ j.val (pc z)‖ := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro j _
          refine (hBound j
            (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref T hT j.val)
            (originalCoverCovariantTensorJetFamily 0 Lift B Γ j.val) (hFam j.val) z
            (subset_closure hz)).trans ?_
          rw [hNative]
          exact mul_le_mul_of_nonneg_right (hC₀ j) (norm_nonneg _)
        change ‖jet w (euclideanZero ∘ Lift) z.val‖ ≤ _
        rw [jet_comp euclideanZero hOff hLift w z.property]
        change ‖(scalarCoverEquiv.trans eAd) (jet w Lift z.val)‖ ≤ _
        rw [LinearIsometryEquiv.norm_map, mul_assoc]
        exact h.trans (mul_le_mul_of_nonneg_left hSum hM.le)

      have hMeas := (jet_smooth hWo hθ w).continuousOn.aestronglyMeasurable (μ := flat) hWo.measurableSet
      rw [Measure.restrict_eq_self_of_ae_mem hWae] at hMeas
      have hC₀pos : 0 ≤ C₀ := add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => (hB₀ j).le)
      exact (transported_energy hInc hCone.measurable hDom mRat hRat hOffLe _
        (mul_nonneg hM.le hC₀pos)
        (fun j : Fin (w.length + 1) => WJ j.val) (fun j => hMem j.val) _ hMeas
        (hOffW.mono fun z hz => hNorm z hz)).choose
    obtain ⟨s₀, hs₀, hEq⟩ := full_axis_local_representative hW θ hθ hAllWords
    exact ⟨W, s₀, hW, hzW, hWU, hs₀, hWOff ▸ hEq⟩
  obtain ⟨s₀, hs₀, hEq⟩ := glue_full_axis_representative hOffU
    (original_off_axis_cover_dense ν C.chart) (eAd.symm ∘ θ) hLocal
  apply original_smooth_native_tensor_lift_is_orbifold E C 0 T (tensorZero ∘ s₀)
    (tensorZero.contDiff.comp_contDiffOn hs₀)
  intro z v
  change ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => V) (s₀ z.val) v = _
  rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
  rw [hEq z.property]
  change eAd.symm (eAd (Lift z.val 0)) = _
  rw [eAd.symm_apply_apply, hRead]
  exact congrArg (fun w => C.fiberIsometry z (T (pc z) w)) (Subsingleton.elim _ _)



set_option linter.style.haveILetI false in
private theorem compact_time_slab_is_closed
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (e : Bool) (region : Set (ASDGeometry.Complement G))
    (readTime : ASDGeometry.Complement G → ℝ)
    (hRegion : ∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q)
    (hTime : ∀ z (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val → readTime (ASDGeometry.endPoint G e z hz) = z.2.val)
    (A : Set ℝ) (hCompact : IsCompact A) (hA : A ⊆ Set.Ioi 1) :
    IsClosed {q : ASDGeometry.Complement G | q ∈ region ∧ readTime q ∈ A} := by
  letI := G.ambientT2
  let Time := Completion.PositiveTime
  let ta : Set Time := (Subtype.val : Time → ℝ) ⁻¹' A
  have hTa : IsCompact ta := by
    apply Subtype.isCompact_iff.mpr
    convert hCompact using 1
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro ht
      have ht1 : 1 < t := hA ht
      exact ⟨⟨t, zero_lt_one.trans ht1⟩, ht, rfl⟩
  let H : Set (Completion.Ambient disk) :=
    ASDGeometry.openEndMap (d := disk) e '' ((univ : Set UnitS3) ×ˢ ta)
  have hCont : Continuous (ASDGeometry.openEndMap (d := disk) e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding.continuous
    · exact G.outerOpenEnd_openEmbedding.continuous
  have hH : IsCompact H := (isCompact_univ.prod hTa).image hCont
  have hEq : {q : ASDGeometry.Complement G | q ∈ region ∧ readTime q ∈ A} =
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) ⁻¹' H := by
    ext q
    constructor
    · rintro ⟨hq,hqa⟩
      obtain ⟨z, hz, ht, rfl⟩ := (hRegion q).mp hq
      rw [hTime z hz ht] at hqa
      exact ⟨z, ⟨mem_univ z.1,hqa⟩, rfl⟩
    · rintro ⟨z, ⟨_,hzA⟩, hzEq⟩
      have hzOut : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk) :=
        by rw [hzEq]; exact q.property
      have hzq : ASDGeometry.endPoint G e z hzOut = q := Subtype.ext hzEq
      have ht : 1 < z.2.val := hA hzA
      refine ⟨(hRegion q).mpr ⟨z,hzOut,ht,hzq⟩, ?_⟩
      rw [← hzq, hTime z hzOut ht]
      exact hzA
  rw [hEq]
  exact hH.isClosed.preimage continuous_subtype_val

private theorem supported_lp_norm_preserved {P F₁ F₂ : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F₁] [NormedAddCommGroup F₂] {μ : Measure P} {R Q : Set P}
    (hR : MeasurableSet R) (hQ : MeasurableSet Q)
    {f : P → P} (hF : MeasurePreserving f (μ.restrict R) (μ.restrict Q))
    (x : Lp F₁ 2 μ) (y : Lp F₂ 2 μ)
    (hx0 : ∀ᵐ q ∂μ, q ∉ R → x q = 0) (hy0 : ∀ᵐ q ∂μ, q ∉ Q → y q = 0)
    (hN : ∀ᵐ q ∂μ.restrict R, ‖x q‖ = ‖y (f q)‖) : ‖x‖ = ‖y‖ := by
  have hx : AEStronglyMeasurable (fun q => x q) (μ.restrict R) :=
    (Lp.aestronglyMeasurable x).mono_measure Measure.restrict_le_self
  have hy : AEStronglyMeasurable (fun q => y q) (μ.restrict Q) :=
    (Lp.aestronglyMeasurable y).mono_measure Measure.restrict_le_self
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_eq_restrict_of_ae_zero_compl hR hx0,
    eLpNorm_eq_restrict_of_ae_zero_compl hQ hy0, ← eLpNorm_comp_mp hF hy]
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae hx
    (hy.comp_quasiMeasurePreserving hF.quasiMeasurePreserving) hN)


set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_same_ambient_supported_scalar_core_and_completed_piece_move_to_the_actual_end_slab :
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
  S.GeometryConditions →
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ASDAdjoint.AdjointModel AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ASDAdjoint.AdjointModel AdjV a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →

  ∀ reducible : Bool → Prop, S.EndWeightConditions reducible →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∀ (e : Bool) (a : ℝ) (ha : 0 ≤ a)
          (p0 : UnitS3 × Completion.PositiveTime)
          (hp0 : endMap e p0 ∉ Set.range (Completion.surfaceMap disk)),
          let κ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0;
          let μ := (S.measure : Measure P);
          let tail := {q : P | q ∈ region e ∧ 1 + a < readTime e q};
          ∃ f : OpenPartialHomeomorph P P,
            f.source = region e ∧ f.target = tail ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target ∧
            (∀ q ∈ region e, ∀ (v w : TangentSpace (𝓡 4) q),
              S.metricData.metric.tensor q v w =
                S.metricData.metric.tensor (f q)
                  (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) ∧
            (∀ z : Cyl e, f (cyl e z).val =
              (cyl e (z.1,⟨z.2.val + a,lt_of_lt_of_le z.2.property (le_add_of_nonneg_right ha)⟩)).val) ∧
            (∀ q ∈ region e, readTime e (f q) = readTime e q + a ∧
               0 < S.weight q ∧ S.weight (f q) = Real.exp (κ * a) * S.weight q ∧
                 (S.weight (f q))⁻¹ = Real.exp (-κ * a) * (S.weight q)⁻¹) ∧
            let push : P → P := by classical exact (region e).piecewise f id;
            let pull : P → P := by classical exact tail.piecewise f.symm id;
            MeasurePreserving push (μ.restrict (region e)) (μ.restrict tail) ∧
            MeasurePreserving pull (μ.restrict tail) (μ.restrict (region e)) ∧
            (∀ A : Set ℝ, MeasurableSet A →
              let src := {q : P | q ∈ region e ∧ readTime e q ∈ A};
              let dst := {q : P | q ∈ tail ∧ readTime e q - a ∈ A};
              MeasurableSet src ∧ MeasurableSet dst ∧
              MeasurePreserving push (μ.restrict src) (μ.restrict dst) ∧
              MeasurePreserving pull (μ.restrict dst) (μ.restrict src)) ∧
            let Adj := ASDAdjoint.Fiber S.bundle;
            let ad := ASDAdjoint.AdjointModel;
            let b := ASDDomains.coefficientBasis;
            let I := AdjointModelIdentification.modelIdentification.val;
            let Z := CovariantSobolev.JetValue (n := 4)
              (r := ASDDomains.coefficientDimension) 0 0;
            let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
            let Zero := fun (q : P) (a : Tensor) =>
              CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad
                S.metricData.metric q b (a q);
            let J := S.adjoint;
            let Xs := fun k : ℕ => ASDDomains.SobolevJetSet S.bundle J S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 0 k;
            let Js := fun k : ℕ => ASDDomains.JetSpace S.measure 0 k;
            ∃ Read : P → Z →L[ℝ] SU2HilbertTrace.HilbertSU2,
              (∀ q ∈ region e, Function.Injective (Read q)) ∧
              (∀ q ∈ region e, ∀ (a : Tensor),
                Read q (Zero q a) = I (originalActualAdjointEndCoefficient S.bundle e q (a q 0))) ∧

              let WJ := fun (T : Tensor) (j : ℕ) =>
                CovariantSobolev.weightedJet ad S.metricData.metric S.nativeAdjoint.val b (fun _ => 1) T j;
              let Core := fun k : ℕ =>
                ASDDomains.OrbifoldCore S.bundle J S.atlas S.metricData.metric μ
                  S.reference.val.val S.nativeAdjoint 0 k;
              let coreJet := fun k (c : Core k) =>
                ASDDomains.jetMap S.bundle J S.atlas S.metricData.metric μ
                  S.reference.val.val S.nativeAdjoint 0 k c;
              ∀ (A : Set ℝ), IsCompact A → A ⊆ Set.Ioi 1 →
                let src := {q : P | q ∈ region e ∧ readTime e q ∈ A};
                let dst := {q : P | q ∈ tail ∧ readTime e q - a ∈ A};
                (∀ (T : Tensor), CovariantSobolev.SmoothTensor ad T →
                  (∀ j : ℕ, MemLp (WJ T j) 2 μ) →
                  (∀ q ∉ src, T q = 0) →
                  ∃ V : Tensor,
                    CovariantSobolev.SmoothTensor ad V ∧
                    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 V ∧
                    (∀ q ∉ dst, V q = 0) ∧
                    (∀ j : ℕ, MemLp (WJ V j) 2 μ) ∧
                    (∀ q ∈ region e, Read (f q) (Zero (f q) V) = Read q (Zero q T)) ∧
                    (∀ j : ℕ, ∀ q ∈ region e, ‖WJ V j (f q)‖ = ‖WJ T j q‖)) ∧
                ∀ (k : ℕ) (X : Submodule ℝ (Js k)), (X : Set (Js k)) = Xs k →
                  ∀ (x : X) (core : ℕ → Core k),
                    Tendsto (fun n => coreJet k (core n)) atTop (𝓝 x.val) →
                    (∀ n j, MemLp (WJ (core n).val.val j) 2 μ) →
                    (∀ n q, q ∉ src → (core n).val.val q = 0) →
                    ∃ moved : X,
                      ((fun q : P => Read q (x.val.ofLp 0 q)) =ᵐ[μ.restrict (region e)]
                        fun q => Read (f q) (moved.val.ofLp 0 (f q))) ∧
                      (∀ j : Fin (k+1), ∀ᵐ q : P ∂μ, q ∉ dst → moved.val.ofLp j q = 0) ∧
                      (∀ j : Fin (k+1), (fun q : P => ‖x.val.ofLp j q‖) =ᵐ[μ.restrict (region e)]
                        fun q => ‖moved.val.ofLp j (f q)‖) ∧
                      ‖moved‖ = ‖x‖
 := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap hGeom AdjV Tan AdjMap TanMap
    adjPreferred tanFixed hAdj hTan reducible hWeight region readTime hOpen hRegion hTime
  obtain ⟨cyl, hPoint, hCylTime, hMeasure, hShiftSupply⟩ :=
    OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm.the_same_actual_end_shift_preserves_all_completed_native_covariant_jet_norms
      S hGeom reducible hWeight region readTime hOpen hRegion hTime
  refine ⟨cyl, hPoint, hCylTime, hMeasure, ?_⟩
  intro e a ha p₀ hp₀ κ μ tail
  obtain ⟨f, hSource, hTarget, hf, hfi, hMetric, hShift, hWeightShift, hPush, hPull, hSlab,
    Read, hInj, hRead, hAgreement⟩ := hShiftSupply e a ha p₀ hp₀
  refine ⟨f, hSource, hTarget, hf, hfi, hMetric, hShift, hWeightShift, ?_⟩
  intro push pull
  refine ⟨hPush, hPull, hSlab, ?_⟩
  intro Adj ad b I Z Tensor Zero J Xs Js
  refine ⟨Read, hInj, hRead, ?_⟩
  intro WJ Core coreJet A hA hApos src dst
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let D := S.nativeAdjoint
  let q₀ : P := ASDGeometry.endPoint G e p₀ hp₀
  have hTailSub : tail ⊆ region e := fun _ h => h.1
  have hTailOpen : IsOpen tail := by
    change IsOpen {q : P | q ∈ region e ∧ 1 + a < readTime e q}
    rw [← hTarget]
    exact f.open_target
  have hRegMeas : MeasurableSet (region e) := (hOpen e).measurableSet
  have hSrcSub : src ⊆ region e := fun _ h => h.1
  have hSrcClosed : IsClosed src :=
    compact_time_slab_is_closed G e (region e) (readTime e) (hRegion e) (hTime e) A hA hApos
  let A' := (fun t : ℝ => t + a) '' A
  have hA' : IsCompact A' := hA.image (continuous_id.add continuous_const)
  have hA'pos : A' ⊆ Set.Ioi 1 := by
    rintro _ ⟨t,ht,rfl⟩
    exact lt_of_lt_of_le (hApos ht) (le_add_of_nonneg_right ha)
  have hDstEq : dst = {q : P | q ∈ region e ∧ readTime e q ∈ A'} := by
    ext q
    constructor
    · rintro ⟨ht, hq⟩
      exact ⟨ht.1, ⟨readTime e q - a, hq, sub_add_cancel _ _⟩⟩
    · rintro ⟨hq, t, ht, hte⟩
      change t + a = readTime e q at hte
      have ht' : 1 < t := hApos ht
      refine ⟨⟨hq, by linarith⟩, ?_⟩
      simpa only [← hte, add_sub_cancel_right] using ht
  have hDstClosed : IsClosed dst := hDstEq.symm ▸
    compact_time_slab_is_closed G e (region e) (readTime e) (hRegion e) (hTime e) A' hA' hA'pos
  obtain ⟨hSrcMeas, hDstMeas, hPushSlab, _⟩ := hSlab A hA.isClosed.measurableSet
  have hMaps : MapsTo f (region e) tail := by
    intro q hq
    have h := f.map_source (hSource.symm ▸ hq)
    rw [hTarget] at h
    exact h
  have hPushEq (q : P) (hq : q ∈ region e) : push q = f q := Set.piecewise_eq_of_mem _ _ _ hq
  have hFmem (q : P) (hq : q ∈ region e) : f q ∈ dst ↔ q ∈ src := by
    have ht := (hWeightShift q hq).1
    change (f q ∈ tail ∧ readTime e (f q) - a ∈ A) ↔ q ∈ region e ∧ readTime e q ∈ A
    rw [ht, add_sub_cancel_right]
    exact ⟨fun h => ⟨hq,h.2⟩, fun h => ⟨hMaps hq,h.2⟩⟩
  let native (z : Cyl e) : UnitS3 × Completion.PositiveTime :=
    (z.1.val, ⟨z.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) z.2.property⟩)
  let shift (z : Cyl e) : Cyl e :=
    (z.1,⟨z.2.val + a,lt_of_lt_of_le z.2.property (le_add_of_nonneg_right ha)⟩)
  have hEndInj : Function.Injective (endMap e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding.injective
    · exact G.outerOpenEnd_openEmbedding.injective
  have hForward (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
      (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)) :
      f (ASDGeometry.endPoint G e z hz) =
        ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
          (original_actual_end_time_shift_preserves_complement G e z hz a ha) := by
    have hq : ASDGeometry.endPoint G e z hz ∈ region e :=
      (hRegion e _).mpr ⟨z,hz,ht,rfl⟩
    let cz := (cyl e).symm ⟨ASDGeometry.endPoint G e z hz,hq⟩
    have hc : (cyl e cz).val = ASDGeometry.endPoint G e z hz :=
      congrArg Subtype.val ((cyl e).apply_symm_apply ⟨_,hq⟩)
    have hn : native cz = z := hEndInj
      ((hPoint e cz).symm.trans (congrArg Subtype.val hc))
    calc
      f (ASDGeometry.endPoint G e z hz) = f (cyl e cz).val :=
        congrArg (fun q => f q) hc.symm
      _ = (cyl e (shift cz)).val := hShift cz
      _ = _ := by
        apply Subtype.ext
        refine (hPoint e (shift cz)).trans ?_
        exact congrArg (fun w => endMap e (originalCylinderTimeShift a ha w)) hn
  have hCoefInv (q : P) (hq : q ∈ region e) :
      (originalActualAdjointEndCoefficientLinear S.bundle e q).IsInvertible := by
    obtain ⟨z, hz, _, rfl⟩ := (hRegion e q).mp hq
    exact original_actual_adjoint_end_coefficient_linear_isInvertible S.bundle e z hz
  have hCoefNorm (q : P) (hq : q ∈ region e) (v : Adj q) :
      ‖originalActualAdjointEndCoefficient S.bundle e q v‖ = ‖v‖ := by
    obtain ⟨z, hz, _, rfl⟩ := (hRegion e q).mp hq
    exact original_actual_adjoint_end_coefficient_norm S.bundle e z hz v
  let move (T : Tensor) : Tensor := fun q =>
    if q ∈ tail then originalActualAdjointTensorPullback S.bundle J e f.symm T q else 0
  have hMoveOut (T : Tensor) (hT0 : ∀ q ∉ src, T q = 0) (q : P) (hq : q ∉ dst) :
      move T q = 0 := by
    by_cases hqt : q ∈ tail
    · have hpre : f.symm q ∈ region e := hSource ▸ f.map_target (hTarget.symm ▸ hqt)
      have hn : f.symm q ∉ src := by
        intro hs
        have ht := (hFmem (f.symm q) hpre).mpr hs
        rw [f.right_inv (hTarget.symm ▸ hqt)] at ht
        exact hq ht
      change (if q ∈ tail then originalActualAdjointTensorPullback S.bundle J e f.symm T q else 0) = 0
      rw [ite_eq_left hqt]
      apply ContinuousMultilinearMap.ext
      intro v
      rw [original_actual_adjoint_tensor_pullback_full_value, hT0 _ hn]
      simp [← original_actual_adjoint_end_coefficient_linear_full_value]
    · exact ite_eq_right hqt
  have hMoveSmooth (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T)
      (hT0 : ∀ q ∉ src, T q = 0) : CovariantSobolev.SmoothTensor ad (move T) := by
    apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations S.bundle J _).mpr
    intro O hO Y hY q hq
    by_cases hqt : q ∈ tail
    · obtain ⟨χ, _, hχSupp⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp
        (hTailOpen.mem_nhds hqt)
      let U : Tensor := fun y => χ y • originalActualAdjointTensorPullback S.bundle J e f.symm T y
      have hU : CovariantSobolev.SmoothTensor ad U :=
        push_cut_zero_tensor_smooth S.bundle J e (region e) tail (hOpen e) hTailSub (hRegion e)
          f hSource hTarget hfi χ χ.contMDiff hχSupp T hT
      apply ((AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations S.bundle J _).mp hU
        O hO Y hY q hq).congr_of_eventuallyEq_of_mem _ hq
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [hTailOpen.mem_nhds hqt, χ.eventuallyEq_one] with y hy hχ
      change χ y = (1 : ℝ) at hχ
      have hUeq : U y = move T y := by simp only [U, hχ, one_smul, move, ite_eq_left hy]
      rw [hUeq]
    · have hq' : q ∉ dst := fun h => hqt h.1
      apply ContMDiffAt.contMDiffWithinAt
      apply (contMDiff_zeroSection ℝ Adj).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [hDstClosed.isOpen_compl.mem_nhds hq'] with y hy
      rw [hMoveOut T hT0 y hy]
      rfl
  have hBackGerm (T : Tensor) (q : P) (hq : q ∈ region e) :
      ∀ᶠ y in 𝓝 q, T y = originalActualAdjointTensorPullback S.bundle J e f (move T) y := by
    filter_upwards [(hOpen e).mem_nhds hq] with y hy
    apply ContinuousMultilinearMap.ext
    intro v
    rw [original_actual_adjoint_tensor_pullback_full_value]
    symm
    apply (hCoefInv y hy).inverse_apply_eq.mpr
    rw [original_actual_adjoint_end_coefficient_linear_full_value]
    symm
    change originalActualAdjointEndCoefficient S.bundle e y (T y v) =
      originalActualAdjointEndCoefficient S.bundle e (f y)
        (move T (f y) (fun i => mfderiv (𝓡 4) (𝓡 4) f y (v i)))
    simp only [move, ite_eq_left (hMaps hy)]
    rw [← original_actual_adjoint_end_coefficient_linear_full_value S.bundle e (f y),
      original_actual_adjoint_tensor_pullback_full_value, (hCoefInv _ (hTailSub (hMaps hy))).self_apply_inverse,
      f.left_inv (hSource.symm ▸ hy)]
    exact congrArg (fun w => originalActualAdjointEndCoefficient S.bundle e y (T y w))
      (Subsingleton.elim _ _)
  have hNormRead (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T)
      (hT0 : ∀ q ∉ src, T q = 0) (q : P) (hq : q ∈ region e) :
      Read (f q) (Zero (f q) (move T)) = Read q (Zero q T) ∧
        ∀ j : ℕ, ‖WJ (move T) j (f q)‖ = ‖WJ T j q‖ := by
    have hM := hMoveSmooth T hT hT0
    have hn := actual_smooth_pullback_norms S hGeom e (region e) (hOpen e) (hRegion e)
      a ha f hSource hf hfi hMetric hForward (move T) T hM hT q hq (hBackGerm T q hq)
    refine ⟨?_, ?_⟩
    · rw [hRead _ (hTailSub (hMaps hq)), hRead _ hq, hn.1]
    · intro j
      have hV := congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet
        S.bundle J g Aref D (move T) hM j) (f q)
      have hTj := congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet
        S.bundle J g Aref D T hT j) q
      dsimp only [WJ]
      rw [← hV, ← hTj]
      apply original_actual_CFC_tensor_norm_invariant_under_native_isometry
        S.bundle J g q (f q) (mfderiv (𝓡 4) (𝓡 4) f q) (hMetric q hq) b
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle J g Aref D T hT j q)
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle J g Aref D (move T) hM j (f q))
      intro v
      exact (hCoefNorm (f q) (hTailSub (hMaps hq)) _).symm.trans
        ((congrArg norm (hn.2 j v).symm).trans (hCoefNorm q hq _))
  have hNativeOut (U : Tensor) (Q : Set P) (hQ : IsClosed Q)
      (hU : ∀ q ∉ Q, U q = 0) (j : ℕ) (q : P) (hq : q ∉ Q) : WJ U j q = 0 :=
    weighted_jets_zero_on_open g D.val b U hQ.isOpen_compl hU j q hq
  have hMoveMem (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T)
      (hTmem : ∀ j, MemLp (WJ T j) 2 μ) (hT0 : ∀ q ∉ src, T q = 0) (j : ℕ) :
      MemLp (WJ (move T) j) 2 μ := by
    let Vj := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j
    letI : MeasurableSpace Vj := borel Vj
    letI : BorelSpace Vj := ⟨rfl⟩
    have hMeas := OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
      S hAdj hTan 0 (move T) (hMoveSmooth T hT hT0) (fun _ => 1)
      (measurable_const : Measurable (fun _ : P => (1 : ℝ)))
    have hAES : AEStronglyMeasurable (WJ (move T) j) μ := (hMeas j).aestronglyMeasurable
    have hSrcLp := (hTmem j).restrict src
    let b0 := hSrcLp.toLp (WJ T j)
    have hMatch : ∀ᵐ q ∂μ.restrict src, ‖WJ (move T) j (push q)‖ = ‖b0 q‖ := by
      filter_upwards [ae_restrict_mem hSrcMeas, hSrcLp.coeFn_toLp] with q hq hb0
      rw [hPushEq q (hSrcSub hq), hb0]
      exact (hNormRead T hT hT0 q (hSrcSub hq)).2 j
    have hDstLp := memLp_via_chart_norm hPushSlab (WJ (move T) j)
      (hAES.mono_measure Measure.restrict_le_self) b0 hMatch
    have hFull : eLpNorm (WJ (move T) j) 2 μ < ⊤ := by
      calc
        _ = eLpNorm (WJ (move T) j) 2 (μ.restrict dst) :=
          eLpNorm_eq_restrict_of_ae_zero_compl hDstMeas
            (Eventually.of_forall fun q => hNativeOut (move T) dst hDstClosed (hMoveOut T hT0) j q)
        _ < ⊤ := hDstLp.eLpNorm_lt_top
    exact hFull
  have hPack (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T)
      (hTm : ∀ j, MemLp (WJ T j) 2 μ) (hT0 : ∀ q ∉ src, T q = 0) :
      CovariantSobolev.SmoothTensor ad (move T) ∧
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 (move T) ∧
      (∀ q ∉ dst, move T q = 0) ∧ (∀ j, MemLp (WJ (move T) j) 2 μ) := by
    have hm := hMoveSmooth T hT hT0
    have hmem := hMoveMem T hT hTm hT0
    exact ⟨hm, literal_smooth_all_order_section_has_original_orbifold_lift S hGeom q₀ (move T) hm hmem,
      hMoveOut T hT0, hmem⟩
  constructor
  · intro T hT hTm hT0
    obtain ⟨hm, horb, hz, hmem⟩ := hPack T hT hTm hT0
    exact ⟨move T, hm, horb, hz, hmem, fun q hq => (hNormRead T hT hT0 q hq).1,
      fun j q hq => (hNormRead T hT hT0 q hq).2 j⟩
  · intro k X hX x core hLim hAll hSupport
    let Tx (n : ℕ) : Tensor := (core n).val.val
    have hSmooth (n : ℕ) : CovariantSobolev.SmoothTensor ad (Tx n) := (core n).val.property.1
    have hMoved := fun n => hPack (Tx n) (hSmooth n) (hAll n) (hSupport n)
    let cp (n : ℕ) : Core k :=
      ⟨⟨move (Tx n), (hMoved n).1, fun j => (hMoved n).2.2.2 j.val⟩, (hMoved n).2.1⟩
    let jx (n : ℕ) := coreJet k (core n)
    let jy (n : ℕ) := coreJet k (cp n)
    let Value (j : Fin (k+1)) :=
      CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val
    have hXread (n : ℕ) (j : Fin (k+1)) :
        (fun q : P => (jx n).ofLp j q) =ᵐ[μ] WJ (Tx n) j.val := (hAll n j.val).coeFn_toLp
    have hYread (n : ℕ) (j : Fin (k+1)) :
        (fun q : P => (jy n).ofLp j q) =ᵐ[μ] WJ (move (Tx n)) j.val :=
      ((hMoved n).2.2.2 j.val).coeFn_toLp
    have hXzero (n : ℕ) (j : Fin (k+1)) :
        ∀ᵐ q ∂μ, q ∉ src → (jx n).ofLp j q = 0 :=
      (hXread n j).mono fun q he hq => he.trans (hNativeOut (Tx n) src hSrcClosed (hSupport n) j.val q hq)
    have hYzero (n : ℕ) (j : Fin (k+1)) :
        ∀ᵐ q ∂μ, q ∉ dst → (jy n).ofLp j q = 0 :=
      (hYread n j).mono fun q he hq => he.trans
        (hNativeOut (move (Tx n)) dst hDstClosed ((hMoved n).2.2.1) j.val q hq)
    have hSlots (n : ℕ) (j : Fin (k+1)) :
        ∀ᵐ q ∂μ.restrict (region e), ‖(jx n).ofLp j q‖ = ‖(jy n).ofLp j (push q)‖ := by
      filter_upwards [ae_restrict_mem hRegMeas, ae_restrict_of_ae (hXread n j),
        hPush.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae (hYread n j))]
        with q hq hx hy
      change (jy n).ofLp j (push q) = WJ (move (Tx n)) j.val (push q) at hy
      rw [hx, hy, hPushEq q hq]
      exact ((hNormRead (Tx n) (hSmooth n) (hSupport n) q hq).2 j.val).symm
    have hNormSeq (n : ℕ) : ‖jy n‖ = ‖jx n‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← supported_lp_norm_preserved hSrcMeas hDstMeas hPushSlab _ _
        (hXzero n j) (hYzero n j)
        (ae_restrict_of_ae_restrict_of_subset hSrcSub (hSlots n j))]
    have hDist (n m : ℕ) : dist (jy n) (jy m) = dist (jx n) (jx m) := by
      let T := Tx n - Tx m
      have hT : CovariantSobolev.SmoothTensor ad T :=
        smooth_sub S.bundle J (Tx n) (Tx m) (hSmooth n) (hSmooth m)
      have hT0 (q : P) (hq : q ∉ src) : T q = 0 := by
        change Tx n q - Tx m q = 0
        have hn : Tx n q = 0 := hSupport n q hq
        have hm : Tx m q = 0 := hSupport m q hq
        exact sub_eq_zero.mpr (hn.trans hm.symm)
      have hMoveSub : move T = move (Tx n) - move (Tx m) := by
        funext q
        change move T q = move (Tx n) q - move (Tx m) q
        by_cases hq : q ∈ tail
        · simpa only [move, ite_eq_left hq, T, Pi.sub_apply] using
            congrFun (pullback_sub S.bundle J e f.symm (Tx n) (Tx m)) q
        · simp only [move, ite_eq_right hq, sub_zero]
      have hs (j : Fin (k+1)) : ‖(jx n).ofLp j - (jx m).ofLp j‖ =
          ‖(jy n).ofLp j - (jy m).ofLp j‖ := by
        apply supported_lp_norm_preserved hSrcMeas hDstMeas hPushSlab
        · filter_upwards [hXzero n j, hXzero m j, Lp.coeFn_sub ((jx n).ofLp j) ((jx m).ofLp j)]
            with q hn hm hsub hq
          simpa only [Pi.sub_apply, hn hq, hm hq, sub_zero] using hsub
        · filter_upwards [hYzero n j, hYzero m j, Lp.coeFn_sub ((jy n).ofLp j) ((jy m).ofLp j)]
            with q hn hm hsub hq
          simpa only [Pi.sub_apply, hn hq, hm hq, sub_zero] using hsub
        · have hN : (fun q : P => ((jx n).ofLp j - (jx m).ofLp j) q) =ᵐ[μ] WJ T j.val := by
            have heq : WJ T j.val = WJ (Tx n) j.val - WJ (Tx m) j.val :=
              weightedJet_sub S.bundle J g Aref D (Tx n) (Tx m) (hSmooth n) (hSmooth m) j.val
            rw [heq]
            filter_upwards [hXread n j, hXread m j, Lp.coeFn_sub ((jx n).ofLp j) ((jx m).ofLp j)]
              with q h1 h2 h3
            simpa only [h1, h2, Pi.sub_apply] using h3
          have hM : (fun q : P => ((jy n).ofLp j - (jy m).ofLp j) q) =ᵐ[μ] WJ (move T) j.val := by
            have heq : WJ (move (Tx n) - move (Tx m)) j.val =
                WJ (move (Tx n)) j.val - WJ (move (Tx m)) j.val :=
              weightedJet_sub S.bundle J g Aref D _ _ (hMoved n).1 (hMoved m).1 j.val
            rw [hMoveSub, heq]
            filter_upwards [hYread n j, hYread m j, Lp.coeFn_sub ((jy n).ofLp j) ((jy m).ofLp j)]
              with q h1 h2 h3
            simpa only [h1, h2, Pi.sub_apply] using h3
          filter_upwards [ae_restrict_mem hSrcMeas, ae_restrict_of_ae hN,
            hPushSlab.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae hM)]
            with q hq hx hy
          change ((jy n).ofLp j - (jy m).ofLp j) (push q) = WJ (move T) j.val (push q) at hy
          rw [hx, hy, hPushEq q (hSrcSub hq)]
          exact ((hNormRead T hT hT0 q (hSrcSub hq)).2 j.val).symm
      rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      change ‖(jy n).ofLp j - (jy m).ofLp j‖ ^ 2 = ‖(jx n).ofLp j - (jx m).ofLp j‖ ^ 2
      rw [hs]
    have hCauchy : CauchySeq jy := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp hLim.cauchySeq ε hε
      exact ⟨n, fun i hi j hj => (hDist i j).trans_lt (hn i hi j hj)⟩
    obtain ⟨y, hYLim⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hy : y ∈ (X : Set (Js k)) := by
      rw [hX]
      exact mem_closure_of_tendsto hYLim (Eventually.of_forall fun n => ⟨cp n,rfl⟩)
    let moved : X := ⟨y,hy⟩
    have hProj (j : Fin (k+1)) : Continuous (fun z : Js k => z.ofLp j) :=
      PiLp.continuous_apply (2 : ℝ≥0∞) (fun i : Fin (k+1) => Lp (Value i) 2 μ) j
    have hXlim (j : Fin (k+1)) : Tendsto (fun n => (jx n).ofLp j) atTop (𝓝 (x.val.ofLp j)) :=
      ((hProj j).tendsto _).comp hLim
    have hYlim (j : Fin (k+1)) : Tendsto (fun n => (jy n).ofLp j) atTop (𝓝 (moved.val.ofLp j)) :=
      ((hProj j).tendsto _).comp hYLim
    have hZeroJet (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) (q : P) :
        WJ T 0 q = Zero q T := by
      have h₀ := (congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet
        S.bundle J g Aref D T hT 0) q).symm
      refine h₀.trans ?_
      change CFCMetricReadout.originalTensorReadout (V := Adj) ad g q b
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle J g Aref D T hT 0 q) = _
      rw [AdjointHigherCovariantJets.smoothJetTensor_zero]
      rfl
    have hPointRead (n : ℕ) (q : P) (hq : q ∈ region e) :
        Read (f q) (WJ (move (Tx n)) 0 (f q)) = (1 : ℝ) • Read q (WJ (Tx n) 0 q) := by
      rw [hZeroJet _ (hMoved n).1, hZeroJet _ (hSmooth n), one_smul]
      exact (hNormRead (Tx n) (hSmooth n) (hSupport n) q hq).1
    have hReadLim :=
      lp_push_read_limit_eq_smul hRegMeas hPushEq hPush Read (fun _ => (1 : ℝ))
        (hYlim 0) (hXlim 0) (fun n => hYread n 0) (fun n => hXread n 0) hPointRead
    have hReadOut : (fun q : P => Read q (x.val.ofLp 0 q)) =ᵐ[μ.restrict (region e)]
        fun q => Read (f q) (moved.val.ofLp 0 (f q)) := by
      filter_upwards [hReadLim] with q hq
      simpa only [one_smul] using hq.symm
    refine ⟨moved, hReadOut, ?_, hAgreement k X hX (region e) (hOpen e) subset_rfl x moved hReadOut, ?_⟩
    · intro j
      have hSupp := lp_zero_on_compl_of_tendsto hDstMeas (hYlim j) (fun n => hYread n j)
        (fun n q hq => hNativeOut (move (Tx n)) dst hDstClosed (hMoved n).2.2.1 j.val q hq)
      exact (ae_restrict_iff' hDstMeas.compl).mp hSupp
    · exact tendsto_nhds_unique hYLim.norm (hLim.norm.congr fun n => (hNormSeq n).symm)

end KnotHolonomy.ProofExecution20261113.OriginalASDAmbientEndSlabTransportsItsActualFullAxisScalarCore

