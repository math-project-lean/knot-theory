import Pro002V004.EndSourceParts.Part04

section
/- Original source unit: Pro002V004.OriginalActualCylinderSourceReturn -/
section
noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261021
open Task0606TimeConvolution Task0606GenericRegularity Task0606MollifiedGraph
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002V004.OriginalActualCylinderCoreLift
open Pro002V004.OriginalActualCylinderCoreRows
open Pro002V004.OriginalActualStripSpatialCompletion
open Pro002V004.OriginalEndEtaSpatialProduct
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalEndNativeCoreSupport
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalHalfLineLinearProfile
open Pro002V004.OriginalHalfLineContinuousGraphReads
open Pro002V004.OriginalCylinderWholeCoreNorm
open Pro002V004.OriginalCylinderLiteralTensorProfiles
open Pro002V004.OriginalCylinderFiniteTensorReturn
open Pro002V004.OriginalCylinderTestTensorCore
open Pro002V004.OriginalCylinderCompactTensorDensity
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalActualCylinderSourceReturn
universe u
open Pro002V004.OriginalBoundaryCompactStripCoefficients

/-- The actual fixed-strip native return and the original signed cylinder
inverse give a bounded return into the same original SourceSet. Every
compact cylinder generator is returned by the actual Borel frame lift.
Its whole finite-sum native norm is derived from the literal first array;
there is no native-return-bound hypothesis. -/
theorem same_actual_strip_return_lifts_the_whole_original_cylinder
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hNu : 0 < (nu : ℝ)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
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
    let XT := ASDLinearization.SourceSpace S.measure 1
    let NativeCore := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1
    ∀ (side : Bool) (anchor : Circle),
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let mu := SphereIntegration.patchedConeMeasure Kb (nu : ℝ)
      letI : IsFiniteMeasure mu := SphereIntegration.patchedConeMeasure_isFinite Kb hNu
      let Core := FixedCone.compactSmoothCore Kb (nu : ℝ) anchor
      let H := FixedCone.H Kb (nu : ℝ)
      let T : H →ₗ.[ℝ] H := FixedCone.minimalHessian Kb hNu anchor
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
      let Slots := PiLp 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2)
      let sigma := ASDGeometry.endTimeSign side
      let hSign : sigma = 1 ∨ sigma = -1 := by cases side <;> simp [sigma,ASDGeometry.endTimeSign]
      let pos := fun t : HalfTime =>
        (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ : ↥Completion.PositiveTime)
      let field := fun c : Core => FixedCone.fieldCoordinates Kb (nu : ℝ) anchor
        (FixedCone.smoothNativeField Kb c.val)
      let row := fun (a : NativeCore) (y : B) (tm : ↥Completion.PositiveTime) (i j : Fin 4) =>
        let hp := actual_boundary_cylinder_is_off_surface S.completion side (y,tm)
        let q := actualEndMap S.completion side (y,tm)
        let frame := actualEndMetricFrame S side (y.val,tm) hp anchor
        AdjointModelIdentification.modelIdentification.val
          (_root_.KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficientLinear S.bundle side q
            (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val a.val.val 1 q ![frame i,frame j]))
    ∀ (SX : Submodule ℝ XT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (U : TopologicalSpace.Opens P) (cyl : (B × HalfTime) ≃ₜ U),
      (∀ p, ((cyl p).val).val = ASDGeometry.openEndMap (K := K) (d := disk) side
        (p.1.val,pos p.2)) →
    ∀ (read0 : SX →L[ℝ] Lp SU2OneForm.RealForm 2 (mu.prod halfTimeMeasure))
      (read1 : SX →L[ℝ] Lp Slots 2 (mu.prod halfTimeMeasure)),
      (∀ a : NativeCore, (fun p => read0 (actualOriginalCoreInSourceSubmodule S 1 SX hSX a) p)
        =ᵐ[mu.prod halfTimeMeasure] fun p =>
          actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor a.val.val (p.1,pos p.2)) →
      (∀ a : NativeCore, (fun p => read1 (actualOriginalCoreInSourceSubmodule S 1 SX hSX a) p)
        =ᵐ[mu.prod halfTimeMeasure] fun p =>
          WithLp.toLp 2 (fun alpha : Fin 2 → Fin 4 => row a p.1 (pos p.2) (alpha 0) (alpha 1))) →
      (∀ x : SX, (∀ j : Fin 2, ∀ᵐ q ∂S.measure, q ∉ U → (x : XT) j q = 0) →
        ‖x‖ ≤ ‖read0 x‖ + ‖read1 x‖) →
    ∀ (e : Core →ₗ[ℝ] T.graph), DenseRange e →
      (∀ c, (e c).val.1 = FixedCone.compactCoreToH Kb anchor hNu c) →
    ∀ (eta0 : ℝ → ℝ) (hEta0 : MemLp eta0 2 (volume : Measure ℝ)),
      0 < ‖hEta0.toLp eta0‖ → tsupport eta0 ⊆ Ioi (1 : ℝ) →
    ∀ (tm0 : ↥Completion.PositiveTime), 1 < tm0.val → eta0 tm0.val = 1 →
    ∀ (stripReturn : T.graph →L[ℝ] SX) (stripCore : Core → NativeCore),
      (∀ c, stripReturn (e c) = actualOriginalCoreInSourceSubmodule S 1 SX hSX (stripCore c)) →
      (∀ (c : Core) (y : B) (tm : ↥Completion.PositiveTime), 1 < tm.val →
        actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor (stripCore c).val.val (y,tm) =
          eta0 tm.val • temporalSignedRead sigma (field c y)) →
    ∀ (rho : ℝ → ℝ), ContDiff ℝ ∞ rho → tsupport rho ⊆ Ici (3/2 : ℝ) →
      (∀ t, ‖rho t‖ ≤ 1) →
    ∀ Cderiv : ℝ, 0 ≤ Cderiv → (∀ t, ‖deriv rho t‖ ≤ Cderiv) →
    ∀ (shift : ℝ), IsSelfAdjoint T →
    ∀ (XE : ClosedSubmodule ℝ (TimeL2 H × TimeL2 H × TimeL2 H)),
      (∀ v : TimeL2 H × TimeL2 H × TimeL2 H, v ∈ XE.toSubmodule ↔
        WeakTimeDerivative H v.1 v.2.1 ∧ (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (v.1 t,v.2.2 t) ∈ T.graph)) →
    ∀ (PE : XE →L[ℝ] TimeL2 H) (RE : TimeL2 H →L[ℝ] XE),
      (∀ v : XE, PE v = sigma • v.val.2.1 + v.val.2.2 + shift • v.val.1) →
      RE.comp PE = ContinuousLinearMap.id ℝ XE →
      PE.comp RE = ContinuousLinearMap.id ℝ (TimeL2 H) →
    ∃ (Rnative : XE →L[ℝ] SX) (M : TimeL2 H →L[ℝ] TimeL2 H),
      (∀ f, (fun t => M f t) =ᵐ[(volume : Measure ℝ)] fun t => rho t • f t) ∧
      (∀ v : XE, fullCylinderLinearProfile (read0 (Rnative v)) =
        (((temporalSignedIsometry (E := SU2HilbertTrace.HilbertSU2) sigma hSign).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 mu).compLpL 2 (volume : Measure ℝ)) (M v.val.1)) ∧
      (∀ (v : XE) (j : Fin 2), ∀ᵐ q ∂S.measure, q ∉ U → (Rnative v : XT) j q = 0) ∧
      ∀ (phi : SchwartzMap ℝ ℝ) (hCompact : HasCompactSupport (phi : ℝ → ℝ)) (c : Core),
        ∃ (a : NativeCore) (v : XE),
          v.val = (testTensor H phi (e c).val.1,
            testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) (e c).val.1,
            testTensor H phi (e c).val.2) ∧
          Rnative v = actualOriginalCoreInSourceSubmodule S 1 SX hSX a ∧
          (∀ (y : B) (tm : ↥Completion.PositiveTime), 1 < tm.val →
            actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor a.val.val (y,tm) =
              (rho tm.val * phi tm.val) • temporalSignedRead sigma (field c y)) ∧
          (∀ q : P, q ∉ U → a.val.val q = 0) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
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
  intro _P XT NativeCore side anchor Kb B mu
  letI : IsFiniteMeasure mu := SphereIntegration.patchedConeMeasure_isFinite Kb hNu
  intro Core H T Slots sigma hSign pos field row SX hSX U cyl hCylinder
    read0 read1 hRead0 hRead1 hNativeNorm e hDense hGraph0
    eta0 hEta0 hEta0Pos hEta0Support tm0 ht0 hEta0Center stripReturn stripCore
    hStripReturn hStripLiteral rho hRho hRhoSupport hRhoBound Cderiv hCderiv hRhodBound
    shift hSelf XE hXE PE RE hPE hREPE hPERE
  have hClosed : IsClosed (SX : Set XT) := by rw [hSX]; exact isClosed_closure
  letI : CompleteSpace SX := hClosed.completeSpace_coe
  have hDCompletion :=
    same_actual_strip_return_completes_its_literal_native_spatial_operator
      S hGeom hNu side anchor SX hSX Core T.graph e stripReturn stripCore hStripReturn
      eta0 hEta0 hEta0Pos hEta0Support tm0 ht0 hEta0Center
      (fun c y => temporalSignedRead sigma (field c y)) hStripLiteral read1 hRead1
  let D : T.graph →L[ℝ] Lp Slots 2 mu := hDCompletion.choose
  have _hDCore := hDCompletion.choose_spec.1
  have hDRead : ∀ c : Core, (fun y => D (e c) y) =ᵐ[mu]
      fun y => originalSpatialRowArray (row (stripCore c) y tm0) :=
    hDCompletion.choose_spec.2
  let Tests := {phi : SchwartzMap ℝ ℝ // HasCompactSupport (phi : ℝ → ℝ)}
  let eta : Tests → ℝ → ℝ := fun p t => rho t * p.val t
  have hEtaData (p : Tests) : ContDiff ℝ ∞ (eta p) ∧ HasCompactSupport (eta p) ∧
      tsupport (eta p) ⊆ Ioi (1 : ℝ) :=
    same_retained_cutoff_preserves_each_compact_temporal_test rho p.val hRho
      (p.val.smooth ⊤) p.property hRhoSupport
  have hEtaFull (p : Tests) :=
    same_compact_temporal_coefficient_keeps_its_full_L2_derivative_and_zero_extension
      (eta p) (hEtaData p).1 (hEtaData p).2.1 (hEtaData p).2.2
  have hLiftData (p : Tests) :=
    actual_frames_and_the_given_end_chart_lift_each_compact_cylinder_tensor
      S hFrame hGeom hNu side anchor sigma U cyl hCylinder SX hSX (eta p)
      (hEtaData p).1 (hEtaData p).2.1 (hEtaData p).2.2
  choose lift nativeCore hLift hLiteral hOutside hSupport using hLiftData
  let SignPoint := temporalSignedIsometry (E := SU2HilbertTrace.HilbertSU2) sigma hSign
  let SignL : H →L[ℝ] H := SignPoint.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 mu
  let Sign : H →ₗᵢ[ℝ] H :=
    { toLinearMap := SignL.toLinearMap
      norm_map' := same_linear_isometry_keeps_the_original_time_L2_norm
        mu SignPoint.toLinearIsometry }
  let TimePoint : SU2OneForm.RealForm →L[ℝ] Slots :=
    originalTemporalArrayL.comp SignPoint.toContinuousLinearEquiv.toContinuousLinearMap
  let TimeRead : H →L[ℝ] Lp Slots 2 mu := TimePoint.compLpL 2 mu
  let r0 : SX →L[ℝ] TimeL2 H :=
    fullCylinderLinearProfile.toContinuousLinearMap.comp read0
  let r1 : SX →L[ℝ] TimeL2 (Lp Slots 2 mu) :=
    fullCylinderLinearProfile.toContinuousLinearMap.comp read1
  have hMultiplier0 := same_bounded_scalar_has_its_literal_L2_multiplier
    (E := H) (volume : Measure ℝ) rho hRho.continuous.aestronglyMeasurable 1
      (Eventually.of_forall hRhoBound)
  let M0 : TimeL2 H →L[ℝ] TimeL2 H := hMultiplier0.choose
  have hM0 : ∀ f : TimeL2 H, (fun t => M0 f t) =ᵐ[(volume : Measure ℝ)]
      fun t => rho t • f t := hMultiplier0.choose_spec
  have hMultiplier1 := same_bounded_scalar_has_its_literal_L2_multiplier
    (E := H) (volume : Measure ℝ) (deriv rho)
      (hRho.continuous_deriv (by simp)).aestronglyMeasurable Cderiv
      (Eventually.of_forall hRhodBound)
  let M1 : TimeL2 H →L[ℝ] TimeL2 H := hMultiplier1.choose
  have hM1 : ∀ f : TimeL2 H, (fun t => M1 f t) =ᵐ[(volume : Measure ℝ)]
      fun t => deriv rho t • f t := hMultiplier1.choose_spec
  let I := Tests × Core
  let generator : I → XE := fun i =>
    ⟨(testTensor H i.1.val (e i.2).val.1,
      testTensor H (SchwartzMap.derivCLM ℝ ℝ i.1.val) (e i.2).val.1,
      testTensor H i.1.val (e i.2).val.2),
      same_spatial_graph_pair_has_its_actual_tensor_cylinder_triple H T XE hXE i.1.val (e i.2)⟩
  let native : I → SX := fun i => lift i.1 i.2
  let phiLp : I → Lp ℝ 2 (volume : Measure ℝ) := fun i => i.1.val.toLp 2 volume
  let dphiLp : I → Lp ℝ 2 (volume : Measure ℝ) := fun i =>
    (SchwartzMap.derivCLM ℝ ℝ i.1.val).toLp 2 volume
  let etaLp : I → Lp ℝ 2 (volume : Measure ℝ) := fun i => (hEtaFull i.1).1.toLp (eta i.1)
  let detaLp : I → Lp ℝ 2 (volume : Measure ℝ) := fun i =>
    (hEtaFull i.1).2.1.toLp (deriv (eta i.1))
  have hTensorDense := same_spatial_compact_core_tensors_are_dense_in_the_given_cylinder
    H T hSelf Core e hDense sigma shift hSign XE hXE PE RE hPE hREPE hPERE
  have hRange : Set.range generator = {v : XE | ∃ phi : SchwartzMap ℝ ℝ,
      HasCompactSupport (phi : ℝ → ℝ) ∧ ∃ c : Core,
        v.val = (testTensor H phi (e c).val.1,
          testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) (e c).val.1,
          testTensor H phi (e c).val.2)} := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.1.val,i.1.property,i.2,rfl⟩
    · rintro ⟨phi,hCompact,c,hv⟩
      exact ⟨(⟨phi,hCompact⟩,c),Subtype.ext hv.symm⟩
  have hFiniteDense : DenseRange (Finsupp.linearCombination ℝ generator) := by
    have hLinRange :
        (Finsupp.linearCombination ℝ generator).range =
          Submodule.span ℝ (Set.range generator) :=
      Finsupp.range_linearCombination ℝ (v := generator)
    change Dense ((Finsupp.linearCombination ℝ generator).range : Set XE)
    have hSpanGen : Dense (Submodule.span ℝ (Set.range generator) : Set XE) :=
      (congrArg (fun A : Set XE => Dense (Submodule.span ℝ A : Set XE)) hRange).mpr
        hTensorDense
    exact (congrArg (fun A : Submodule ℝ XE => Dense (A : Set XE)) hLinRange).mpr
      hSpanGen
  have hEtaLp (i : I) : (fun t => etaLp i t) =ᵐ[(volume : Measure ℝ)] fun t => rho t * phiLp i t := by
    filter_upwards [(hEtaFull i.1).1.coeFn_toLp,i.1.val.coeFn_toLp 2 volume]
      with t he hp
    change (hEtaFull i.1).1.toLp (eta i.1) t = rho t * (i.1.val.toLp 2 volume) t
    rw [he,hp]
  have hDetaLp (i : I) : (fun t => detaLp i t) =ᵐ[(volume : Measure ℝ)]
      fun t => deriv rho t * phiLp i t + rho t * dphiLp i t := by
    filter_upwards [(hEtaFull i.1).2.1.coeFn_toLp,
      i.1.val.coeFn_toLp 2 volume,
      (SchwartzMap.derivCLM ℝ ℝ i.1.val).coeFn_toLp 2 volume]
      with t hd hp hdp
    change (hEtaFull i.1).2.1.toLp (deriv (eta i.1)) t =
      deriv rho t * (i.1.val.toLp 2 volume) t +
      rho t * ((SchwartzMap.derivCLM ℝ ℝ i.1.val).toLp 2 volume) t
    rw [hd,hp,hdp]
    change deriv (fun r => rho r * i.1.val r) t =
      deriv rho t * i.1.val t + rho t * deriv i.1.val t
    exact deriv_mul (hRho.differentiable (by simp)).differentiableAt
      ((i.1.val.smooth 1).differentiable (by simp)).differentiableAt
  have hField (c : Core) : (fun b => (e c).val.1 b) =ᵐ[mu] field c := by
    have hf : MemLp (field c) 2 mu :=
      (same_original_smooth_boundary_field_has_smooth_coordinates Kb hNu.ne' anchor c.val).continuous.memLp_of_hasCompactSupport c.property
    rw [hGraph0 c]
    exact hf.coeFn_toLp
  have hRows (i : I) :
      r0 (native i) = Sign.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ)
        (sameScalarTensorL (volume : Measure ℝ) (etaLp i) (e i.2).val.1) ∧
      r1 (native i) = TimeRead.compLpL 2 (volume : Measure ℝ)
        (sameScalarTensorL (volume : Measure ℝ) (detaLp i) (e i.2).val.1) +
        sameScalarTensorL (volume : Measure ℝ) (etaLp i) (D (e i.2)) := by
    have h0 : (fun p => read0 (native i) p) =ᵐ[mu.prod halfTimeMeasure]
        fun p => eta i.1 p.2.val • SignPoint (field i.2 p.1) := by
      change (fun p => read0 (lift i.1 i.2) p) =ᵐ[mu.prod halfTimeMeasure] _
      rw [hLift i.1 i.2]
      filter_upwards [hRead0 (nativeCore i.1 i.2)] with p hp
      exact hp.trans (hLiteral i.1 i.2 (p.1,pos p.2) p.2.property)
    have h1 : (fun p => read1 (native i) p) =ᵐ[mu.prod halfTimeMeasure]
        fun p => deriv (eta i.1) p.2.val • TimePoint (field i.2 p.1) +
          eta i.1 p.2.val • originalSpatialRowArray (row (stripCore i.2) p.1 tm0) := by
      change (fun p => read1 (lift i.1 i.2) p) =ᵐ[mu.prod halfTimeMeasure] _
      rw [hLift i.1 i.2]
      filter_upwards [hRead1 (nativeCore i.1 i.2)] with p hp
      refine hp.trans ?_
      exact same_actual_compact_cylinder_core_has_its_whole_literal_first_array
        S hGeom hNu (nativeCore i.1 i.2).val.val (stripCore i.2).val.val
          (nativeCore i.1 i.2).val.property.1 (stripCore i.2).val.property.1 side anchor
          (eta i.1) eta0 sigma (field i.2) (hEtaData i.1).1 tm0 ht0 hEta0Center
          (fun y tm ht => hLiteral i.1 i.2 (y,tm) ht) (hStripLiteral i.2)
          p.1 (pos p.2) p.2.property
    exact same_literal_native_rows_have_their_exact_full_tensor_profiles
      mu (eta i.1) (deriv (eta i.1)) (hEtaFull i.1).1 (hEtaFull i.1).2.1
      (hEtaFull i.1).2.2.1 (hEtaFull i.1).2.2.2
      SignPoint.toContinuousLinearEquiv.toContinuousLinearMap TimePoint
      (e i.2).val.1 (D (e i.2)) (field i.2)
      (fun b => originalSpatialRowArray (row (stripCore i.2) b tm0))
      (hField i.2) (hDRead i.2) (read0 (native i)) (read1 (native i)) h0 h1
  have hNorm (a : I →₀ ℝ) : ‖Finsupp.linearCombination ℝ native a‖ ≤
      ‖r0 (Finsupp.linearCombination ℝ native a)‖ +
      ‖r1 (Finsupp.linearCombination ℝ native a)‖ := by
    have hSupport := same_actual_finite_native_core_sum_keeps_all_original_end_slot_supports
      S hGeom 1 SX hSX U I native (fun i => nativeCore i.1 i.2)
      (fun i => hLift i.1 i.2) (fun i => hOutside i.1 i.2) a
    have h := hNativeNorm (Finsupp.linearCombination ℝ native a) hSupport
    change ‖Finsupp.linearCombination ℝ native a‖ ≤
      ‖fullCylinderLinearProfile (read0 (Finsupp.linearCombination ℝ native a))‖ +
      ‖fullCylinderLinearProfile (read1 (Finsupp.linearCombination ℝ native a))‖
    simpa only [fullCylinderLinearProfile_norm] using h
  have hNativeReturn :=
    same_dense_compact_tensor_rows_return_into_the_given_complete_source
      (volume : Measure ℝ) T.graph XE generator hFiniteDense Sign TimeRead D r0 r1
      rho (deriv rho) Cderiv hCderiv (Eventually.of_forall hRhoBound)
      (Eventually.of_forall hRhodBound) M0 M1 hM0 hM1
      phiLp dphiLp etaLp detaLp hEtaLp hDetaLp (fun i => e i.2) native
      (fun i => rfl) (fun i => (hRows i).1) (fun i => (hRows i).2) hNorm
  let R : XE →L[ℝ] SX := hNativeReturn.choose
  have hCore : ∀ i : I, R (generator i) = native i := hNativeReturn.choose_spec.1
  have hBound := hNativeReturn.choose_spec.2.1
  have hValue : ∀ v : XE, r0 (R v) =
      Sign.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ) (M0 v.val.1) :=
    hNativeReturn.choose_spec.2.2
  have hAllSupport (v : XE) (j : Fin 2) :
      ∀ᵐ q ∂S.measure, q ∉ U → (R v : XT) j q = 0 := by
    let slot : SX →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val) 2 S.measure :=
      (PiLp.proj (p := 2) (𝕜 := ℝ)
        (β := fun l : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
          (r := ASDDomains.coefficientDimension) 1 l.val) 2 S.measure) j).comp SX.subtypeL
    apply same_dense_native_return_keeps_the_original_end_support
      S.measure U U.isOpen.measurableSet generator hFiniteDense R slot ?_ v
    intro i
    rw [hCore i]
    change ∀ᵐ q ∂S.measure, q ∉ U → slot (lift i.1 i.2) q = 0
    rw [hLift i.1 i.2]
    exact same_actual_end_native_core_keeps_all_its_original_slot_supports
      S hGeom 1 SX hSX U (nativeCore i.1 i.2) (hOutside i.1 i.2) j
  refine ⟨R,M0,hM0,hValue,hAllSupport,?_⟩
  intro phi hCompact c
  let p : Tests := ⟨phi,hCompact⟩
  refine ⟨nativeCore p c,generator (p,c),rfl,?_,?_,hOutside p c⟩
  · exact (hCore (p,c)).trans (hLift p c)
  · intro y tm ht
    exact hLiteral p c (y,tm) ht

end Pro002V004.OriginalActualCylinderSourceReturn

end
end -- isolated actual source map unit

/- Original source unit: Pro002V004.OriginalActualCylinderSourceEntrance -/
section
noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261021
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.ProductL2Profile
open Pro002V004.OriginalEndJetCoefficientMaps
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalHalfLineLinearProfile
open Pro002V004.OriginalHalfLineContinuousGraphReads
open Pro002V004.OriginalCylinderLiteralTensorProfiles
open Pro002V004.OriginalEndNativeSourceIn
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalActualCylinderSourceEntrance
universe u
open Pro002V004.OriginalEndJointCoefficientDerivatives

/-- The original cylinder entrance uses the caller's same actual measured
zero read. Its value identity holds on every element of the original
SourceSet, and every original smooth core time/spatial row is retained. -/
theorem actual_given_original_end_value_read_has_the_same_cylinder_entrance
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : 0 < (ν : ℝ)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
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
    let Time := ↥(Set.Ioi (1 : ℝ))
    let E := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e)
    let μCyl := fun e : Bool =>
      (SphereIntegration.patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ)).prod
        (Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ))
    let endMap := fun e : Bool => ASDGeometry.openEndMap (K := K) (d := disk) e
    let XT := ASDLinearization.SourceSpace S.measure 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1
    ∀ (SX : Submodule ℝ XT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1),
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (e : Bool) (z₀ : Circle) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
      (ρ : ℝ → ℝ), ContDiff ℝ 1 ρ →
      (∀ t : ℝ, t ≤ 3/2 → ρ t = 0) →
      ∀ (C D : ℝ), (∀ t : ℝ, ‖ρ t‖ ≤ C) → (∀ t : ℝ, ‖deriv ρ t‖ ≤ D) →
      let Kb := ASDGeometry.endKnot (K := K) e
      let μ : Measure (E e) := SphereIntegration.patchedConeMeasure Kb (ν : ℝ)
      letI : IsFiniteMeasure μ := SphereIntegration.patchedConeMeasure_isFinite Kb hν
      let T : Lp SU2OneForm.RealForm 2 μ →ₗ.[ℝ] Lp SU2OneForm.RealForm 2 μ :=
        FixedCone.minimalHessian Kb hν z₀ (S.boundary e).val
          (S.boundary e).property.1 (S.boundary e).property.2
      T.adjoint = T →
      let L := Task0606TimeConvolution.TimeL2 (Lp SU2OneForm.RealForm 2 μ)
      ∀ (Cyl : ClosedSubmodule ℝ (L × L × L)),
        (∀ v : L × L × L, v ∈ Cyl.toSubmodule ↔
          Task0606GenericRegularity.WeakTimeDerivative (Lp SU2OneForm.RealForm 2 μ)
            v.1 v.2.1 ∧ ∀ᵐ t : ℝ ∂(volume : Measure ℝ), (v.1 t,v.2.2 t) ∈ T.graph) →
      let pos := fun t : Time =>
        (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ : ↥Completion.PositiveTime)
      let c := fun (a : Core) (p : E e × Time) => temporalSignedRead σ
        (actualEndRankOneCoefficients S.bundle e (ν : ℝ) z₀ a.val.val (p.1,pos p.2))
      let d := fun (a : Core) (p : E e × Time) => temporalSignedRead σ
        (actualEndRankOneDirectionalDerivative S.bundle e (ν : ℝ) z₀ a.val.val 0 (p.1,pos p.2))
      let first := fun (a : Core) (p : E e × Time) =>
        let q := actualEndMap S.completion e (p.1,pos p.2)
        let frame := actualEndMetricFrame S e (p.1.val,pos p.2)
          (actual_boundary_cylinder_is_off_surface S.completion e (p.1,pos p.2)) z₀
        (WithLp.toLp 2 (fun α : Fin 2 → Fin 4 =>
          AdjointModelIdentification.modelIdentification.val
            (_root_.KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficientLinear S.bundle e q
              (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
                S.nativeAdjoint.val a.val.val 1 q (fun j => frame (α j))))) :
                  PiLp 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2))
      ∀ (read0 : SX →L[ℝ] Lp SU2OneForm.RealForm 2 (μ.prod halfTimeMeasure)),
        (∀ a : Core, (fun p => read0 (actualOriginalCoreInSourceSubmodule S 1 SX hSX a) p)
          =ᵐ[μ.prod halfTimeMeasure] fun p => actualEndRankOneCoefficients S.bundle e
            (ν : ℝ) z₀ a.val.val (p.1,pos p.2)) →
      ∀ (M : L →L[ℝ] L),
        (∀ u, (fun t => M u t) =ᵐ[(volume : Measure ℝ)] fun t => ρ t • u t) →
      ∃ R : SX →L[ℝ] Cyl,
        (∀ x : SX, (R x).val.1 = M
          ((((temporalSignedIsometry (E := SU2HilbertTrace.HilbertSU2) σ hσ).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ).compLpL 2 (volume : Measure ℝ)) (fullCylinderLinearProfile (read0 x)))) ∧
        ∀ a : Core,
          let x := actualOriginalCoreInSourceSubmodule S 1 SX hSX a
          (((R x : L × L × L).1) =ᵐ[(volume : Measure ℝ)]
            boundaryProfile μ (literalZeroExtension (fun p : E e × Time => ρ p.2.val • c a p))) ∧
          (((R x : L × L × L).2.1) =ᵐ[(volume : Measure ℝ)]
            boundaryProfile μ (literalZeroExtension (fun p : E e × Time =>
              deriv ρ p.2.val • c a p + ρ p.2.val • d a p))) ∧
          (((R x : L × L × L).2.2) =ᵐ[(volume : Measure ℝ)]
            boundaryProfile μ (literalZeroExtension (fun p : E e × Time =>
              ρ p.2.val • hessianMap σ hσ (first a p)))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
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
  intro _P Time E μCyl endMap XT Core SX hSX endRegion readTime hOpen hRegion hTime
    e z₀ σ hσ ρ hρ hρzero C D hρbound hρdbound Kb μ
  letI : IsFiniteMeasure μ := SphereIntegration.patchedConeMeasure_isFinite Kb hν
  intro T hSelf L Cyl hCyl pos c d first read0 hRead0 M hM
  have hEntrance :=
    actual_original_source_enters_the_same_full_cylinder_with_the_given_temporal_cutoff
      S hFrame hGeom hν SX hSX endRegion readTime hOpen hRegion hTime
      e z₀ σ hσ ρ hρ hρzero C D hρbound hρdbound hSelf Cyl hCyl
  let I : SX →L[ℝ] Cyl := hEntrance.choose
  have hCore := hEntrance.choose_spec
  let core := actualOriginalCoreInSourceSubmodule S 1 SX hSX
  let μHalf := μ.prod halfTimeMeasure
  let sign : SU2OneForm.RealForm →L[ℝ] SU2OneForm.RealForm :=
    (temporalSignedIsometry (E := SU2HilbertTrace.HilbertSU2) σ hσ).toContinuousLinearEquiv.toContinuousLinearMap
  let Sign : Lp SU2OneForm.RealForm 2 μ →L[ℝ] Lp SU2OneForm.RealForm 2 μ := sign.compLpL 2 μ
  have hTimeMeas : Measurable (fun p : E e × Time => p.2.val) :=
    measurable_subtype_coe.comp measurable_snd
  have hHalfMultiplier := same_bounded_scalar_has_its_literal_L2_multiplier
    (E := SU2OneForm.RealForm) μHalf (fun p : E e × Time => ρ p.2.val)
      ((hρ.continuous.measurable.comp hTimeMeas).aestronglyMeasurable) C
      (Eventually.of_forall fun p => hρbound p.2.val)
  let Mhalf : Lp SU2OneForm.RealForm 2 μHalf →L[ℝ]
      Lp SU2OneForm.RealForm 2 μHalf := hHalfMultiplier.choose
  have hMhalf : ∀ f : Lp SU2OneForm.RealForm 2 μHalf,
      (fun p => Mhalf f p) =ᵐ[μHalf] fun p => ρ p.2.val • f p :=
    hHalfMultiplier.choose_spec
  let half : SX →L[ℝ] Lp SU2OneForm.RealForm 2 μHalf :=
    Mhalf.comp ((sign.compLpL 2 μHalf).comp read0)
  let profile : SX →L[ℝ] L := fullCylinderLinearProfile.toContinuousLinearMap.comp read0
  let read : SX →L[ℝ] L := M.comp ((Sign.compLpL 2 (volume : Measure ℝ)).comp profile)
  let value : SX →L[ℝ] L :=
    (ContinuousLinearMap.fst ℝ L (L × L)).comp (Cyl.toSubmodule.subtypeL.comp I)
  have hHalf (x : SX) : (fun p => half x p) =ᵐ[μHalf]
      fun p => ρ p.2.val • sign (read0 x p) := by
    filter_upwards [hMhalf (sign.compLpL 2 μHalf (read0 x)),sign.coeFn_compLpL (read0 x)]
      with p hm hs
    change Mhalf (sign.compLpL 2 μHalf (read0 x)) p = _
    rw [hm,hs]
  have hProfile (x : SX) : fullCylinderLinearProfile (half x) = read x :=
    same_full_profile_commutes_with_the_literal_boundary_and_time_read
      μ ρ sign M hM (read0 x) (half x) (hHalf x)
  have hCoreValue (a : Core) : value (core a) = read (core a) := by
    have hLiteral : (fun p => half (core a) p) =ᵐ[μHalf]
        fun p => ρ p.2.val • c a p := by
      filter_upwards [hHalf (core a),hRead0 a] with p hh hr
      exact hh.trans (congrArg (fun z => ρ p.2.val • sign z) hr)
    have hEq : fullCylinderLinearProfile (half (core a)) = (I (core a)).val.1 :=
      same_halfline_coefficient_class_has_the_given_full_profile
        (half (core a)) _ hLiteral (I (core a)).val.1 (hCore a).1
    exact hEq.symm.trans (hProfile (core a))
  have hAll : ∀ x : SX, value x = read x :=
    congrFun ((actual_original_core_in_source_submodule_denseRange S 1 SX hSX).equalizer value.continuous read.continuous (funext hCoreValue))
  exact ⟨I,hAll,hCore⟩

end Pro002V004.OriginalActualCylinderSourceEntrance

end
end -- isolated actual source map unit

/- Original source unit: Pro002V004.OriginalActualEndNativeRoundtrip -/
section
noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261021
open Task0606TimeConvolution
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalHalfLineLinearProfile
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalCylinderLiteralTensorProfiles
open Pro002V004.OriginalEndNativeRoundtrip
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace Pro002V004.OriginalActualEndNativeRoundtrip
universe u

/-- The actual original end source maps compose to the same native cutoff.
The point read, source support, cylinder sign, and temporal auxiliary
cutoff all retain the original data. Faithfulness is that of SourceSet. -/
theorem same_actual_end_entrance_and_return_have_the_given_native_cutoff_roundtrip
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let XT := ASDLinearization.SourceSpace S.measure 1
    ∀ (SX : Submodule ℝ XT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (side : Bool),
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let mu := SphereIntegration.patchedConeMeasure Kb (nu : ℝ)
      letI : IsFiniteMeasure mu := SphereIntegration.patchedConeMeasure_isFinite Kb hNu
      let H := FixedCone.H Kb (nu : ℝ)
      let sigma := ASDGeometry.endTimeSign side
      let hSign : sigma = 1 ∨ sigma = -1 := by cases side <;> simp [sigma,ASDGeometry.endTimeSign]
      let sign := (temporalSignedIsometry (E := SU2HilbertTrace.HilbertSU2) sigma hSign).toContinuousLinearEquiv.toContinuousLinearMap
      let Sign : H →L[ℝ] H := sign.compLpL 2 mu
    ∀ (U : TopologicalSpace.Opens P) (cyl : (B × HalfTime) ≃ₜ U)
      (read0 : SX →L[ℝ] Lp SU2OneForm.RealForm 2 (mu.prod halfTimeMeasure)),
      (∀ x : SX, (∀ᵐ q ∂S.measure, q ∉ U → (x : XT) (0 : Fin 2) q = 0) →
        ‖read0 x‖ = ‖(x : XT) (0 : Fin 2)‖) →
    ∀ (chi : P → ℝ) (Mchi : SX →L[ℝ] SX),
      (∀ q, q ∉ U → chi q = 0) →
      (∀ x : SX, (fun q => (Mchi x : XT) (0 : Fin 2) q) =ᵐ[S.measure]
        fun q => chi q • (x : XT) (0 : Fin 2) q) →
      (∀ x : SX, (fun p => read0 (Mchi x) p) =ᵐ[mu.prod halfTimeMeasure]
        fun p => chi (cyl p).val • read0 x p) →
    ∀ (rho : ℝ → ℝ) (Mrho : TimeL2 H →L[ℝ] TimeL2 H),
      (∀ f, (fun t => Mrho f t) =ᵐ[(volume : Measure ℝ)] fun t => rho t • f t) →
      (∀ p : B × HalfTime, chi (cyl p).val ≠ 0 → rho p.2.val = 1) →
    ∀ (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
      (valueG : G →L[ℝ] TimeL2 H) (R : G →L[ℝ] SX) (I : SX →L[ℝ] G),
      (∀ g, fullCylinderLinearProfile (read0 (R g)) =
        Sign.compLpL 2 (volume : Measure ℝ) (Mrho (valueG g))) →
      (∀ x, valueG (I x) = Mrho
        (Sign.compLpL 2 (volume : Measure ℝ) (fullCylinderLinearProfile (read0 x)))) →
      (∀ g, ∀ᵐ q ∂S.measure, q ∉ U → (R g : XT) (0 : Fin 2) q = 0) →
      R.comp (I.comp Mchi) = Mchi := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro XT SX hSX side Kb B mu
  letI : IsFiniteMeasure mu := SphereIntegration.patchedConeMeasure_isFinite Kb hNu
  intro H sigma hSign sign Sign U cyl read0 hNorm chi Mchi hChiOff hMchi hReadChi
    rho Mrho hMrho hRhoUnit G _ _ valueG R I hR hI hROff
  let zero : SX →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 0) 2 S.measure :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val) 2 S.measure) 0).comp SX.subtypeL
  let read : SX →L[ℝ] TimeL2 H := fullCylinderLinearProfile.toContinuousLinearMap.comp read0
  have hZeroInj : Function.Injective zero :=
    actual_original_source_has_its_injective_native_zero_slot S hGeom SX hSX
  have hFullNorm (x : SX) (hx : ∀ᵐ q ∂S.measure, q ∉ U → zero x q = 0) :
      ‖read x‖ = ‖zero x‖ := by
    change ‖fullCylinderLinearProfile (read0 x)‖ = ‖zero x‖
    rw [fullCylinderLinearProfile_norm]
    exact hNorm x hx
  have hCutoffSupport (x : SX) : ∀ᵐ q ∂S.measure, q ∉ U → zero (Mchi x) q = 0 := by
    filter_upwards [hMchi x] with q hq
    intro ho
    change (Mchi x : XT) (0 : Fin 2) q = 0
    rw [hq,hChiOff q ho,zero_smul]
  have hInvolution (v : H) : Sign (Sign v) = v := by
    apply Lp.ext
    filter_upwards [sign.coeFn_compLpL (Sign v),sign.coeFn_compLpL v] with b h0 h1
    rw [h0,h1]
    exact temporalSignedRead_involution sigma hSign (v b)
  have hAbsorb (x : SX) : Mrho (read (Mchi x)) = read (Mchi x) := by
    apply same_absorbed_halfline_cutoff_fixes_the_original_full_profile
      mu rho Mrho hMrho (read0 (Mchi x))
    filter_upwards [hReadChi x] with p hp
    rw [hp]
    by_cases hc : chi (cyl p).val = 0
    · rw [hc,zero_smul,smul_zero]
    · rw [hRhoUnit p hc,one_smul]
  exact same_signed_native_entrance_and_return_give_the_same_cutoff
    S.measure (volume : Measure ℝ) U zero hZeroInj read hFullNorm valueG R I Mchi
    rho Mrho hMrho Sign hInvolution hR hI hROff hCutoffSupport hAbsorb

end Pro002V004.OriginalActualEndNativeRoundtrip

end
end -- isolated actual source map unit

end -- isolated original source unit
