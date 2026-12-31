import Pro002V004.EndSourceParts.Part01
import Pro002V004.EndSourceParts.Part02
import Pro002V004.OriginalCylinderNativeEnergyTools

section
/- Actual full-cylinder forward proof units, with unchanged original public statements. -/

/- Original namespace unit: OriginalEndNativeSourceIn -/
noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal Matrix
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261021
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002V004.OriginalEndNativeSourceCoefficientReads
open Pro002V004.OriginalEndJetCoefficientMaps
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalEndTimeFirstJetRow
open Pro002V004.OriginalEndJointCoefficientDerivatives
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalHalfLineLinearProfile
open Pro002V004.OriginalHalfLineInteriorCutoffGraph
open Pro002V004.OriginalHalfLineContinuousGraphReads
open Pro002V004.OriginalHalfLineSpatialGraph
open Pro002V004.OriginalSignedEndCoreLiteralGraph
open Pro002Resume.ProductL2Profile
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndNativeSourceIn
universe u

/-- The original unchanged SourceSet enters the caller's actual closed
cylinder through the same measured zero and first native slots. The fixed
rho is shared with the native return, and its derivative gives the literal
product-rule time row. Every core formula is retained after dense extension. -/
theorem actual_original_source_enters_the_same_full_cylinder_with_the_given_temporal_cutoff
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
            (originalActualAdjointEndCoefficientLinear S.bundle e q
              (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
                S.nativeAdjoint.val a.val.val 1 q (fun j => frame (α j))))) :
                  PiLp 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2))
      ∃ R : SX →L[ℝ] Cyl,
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
  have hNativeReads :=
    actual_source_frames_supply_the_same_native_first_two_end_reads
      S hFrame hGeom hν SX hSX endRegion readTime hOpen hRegion hTime
  let cyl : ∀ e, E e × Time ≃ₜ ↥(endRegion e) := hNativeReads.choose
  have _hCylinder := hNativeReads.choose_spec.1
  have _hTimeRead := hNativeReads.choose_spec.2.1
  have _hMeasure := hNativeReads.choose_spec.2.2.1
  have hReads := hNativeReads.choose_spec.2.2.2
  intro e z₀ σ hσ ρ hρ hρzero C D hρbound hρdbound Kb μ T hSelf L Cyl hCyl pos c d first
  have hReadPair := hReads e z₀
  let read0 : SX →L[ℝ] Lp SU2OneForm.RealForm 2 (μCyl e) := hReadPair.choose
  let read1 : SX →L[ℝ] Lp
      (PiLp 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2)) 2 (μCyl e) :=
    hReadPair.choose_spec.choose
  have hRead0 := hReadPair.choose_spec.choose_spec.1
  have hRead1 := hReadPair.choose_spec.choose_spec.2
  letI : IsFiniteMeasure μ := SphereIntegration.patchedConeMeasure_isFinite Kb hν
  let μHalf := μ.prod halfTimeMeasure
  let HalfLp := Lp SU2OneForm.RealForm 2 μHalf
  let sign : SU2OneForm.RealForm →L[ℝ] SU2OneForm.RealForm :=
    (temporalSignedIsometry (E := SU2HilbertTrace.HilbertSU2) σ hσ).toContinuousLinearEquiv.toContinuousLinearMap
  let timeRow := timeMap (E := SU2HilbertTrace.HilbertSU2) σ hσ
  let hessianRow := hessianMap (E := SU2HilbertTrace.HilbertSU2) σ hσ
  let V0 : SX →L[ℝ] HalfLp := (sign.compLpL 2 μHalf).comp read0
  let D0 : SX →L[ℝ] HalfLp := (timeRow.compLpL 2 μHalf).comp read1
  let B0 : SX →L[ℝ] HalfLp := (hessianRow.compLpL 2 μHalf).comp read1
  let core := actualOriginalCoreInSourceSubmodule S 1 SX hSX
  have hV0 (a : Core) : (fun p => V0 (core a) p) =ᵐ[μHalf] c a := by
    filter_upwards [sign.coeFn_compLpL (read0 (core a)),hRead0 a] with p hp ha
    exact hp.trans (congrArg sign ha)
  have hD0 (a : Core) : (fun p => D0 (core a) p) =ᵐ[μHalf] d a := by
    filter_upwards [timeRow.coeFn_compLpL (read1 (core a)),hRead1 a] with p hp ha
    refine hp.trans ((congrArg timeRow ha).trans ?_)
    change temporalSignedRead σ (WithLp.toLp 2 (fun i : Fin 4 => first a p ![0,i])) = _
    apply congrArg (temporalSignedRead σ)
    apply PiLp.ext
    intro i
    let frame := actualEndMetricFrame S e (p.1.val,pos p.2)
      (actual_boundary_cylinder_is_off_surface S.completion e (p.1,pos p.2)) z₀
    have hPair : (fun z : Fin 2 => frame (![0,i] z)) = ![frame 0,frame i] := by
      funext z
      fin_cases z <;> rfl
    have hPhysicalFrame (j : Fin 4) : frame j = ASDGeometry.endVector S.completion e
        (p.1.val,pos p.2)
        (actual_boundary_cylinder_is_off_surface S.completion e (p.1,pos p.2))
        (Pro002Resume.OriginalEndJointNativeDirections.actualBoundaryCylinderDirection e (ν : ℝ) z₀ (p.1,pos p.2) j) := by
      refine Fin.cases ?_ (fun l => ?_) j <;> rfl
    change AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle e
        (actualEndMap S.completion e (p.1,pos p.2))
        (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val a.val.val 1 (actualEndMap S.completion e (p.1,pos p.2))
          (fun z => frame (![0,i] z)))) = _
    have hPhysicalPair : ![frame 0,frame i] =
        ![ASDGeometry.endVector S.completion e (p.1.val,pos p.2)
            (actual_boundary_cylinder_is_off_surface S.completion e (p.1,pos p.2)) (0,1),
          ASDGeometry.endVector S.completion e (p.1.val,pos p.2)
            (actual_boundary_cylinder_is_off_surface S.completion e (p.1,pos p.2))
            (Pro002Resume.OriginalEndJointNativeDirections.actualBoundaryCylinderDirection e (ν : ℝ) z₀ (p.1,pos p.2) i)] := by
      funext z
      fin_cases z
      · exact hPhysicalFrame 0
      · exact hPhysicalFrame i
    refine (congrArg (fun vv => AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle e
        (actualEndMap S.completion e (p.1,pos p.2))
        (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val a.val.val 1 (actualEndMap S.completion e (p.1,pos p.2)) vv)))
      (hPair.trans hPhysicalPair)).trans ?_
    exact (original_all_four_time_derivatives_are_the_same_native_first_jet
      S hGeom hν.ne' a.val.val a.val.property.1 e z₀ (pos p.2) p.2.property p.1 i).symm
  have hB0 (a : Core) : (fun p => B0 (core a) p) =ᵐ[μHalf]
      fun p => hessianMap σ hσ (first a p) := by
    filter_upwards [hessianRow.coeFn_compLpL (read1 (core a)),hRead1 a] with p hp ha
    exact hp.trans (congrArg hessianRow ha)
  have hTimeMeas : Measurable (fun p : E e × Time => p.2.val) :=
    measurable_subtype_coe.comp measurable_snd
  have hRhoMultiplier := same_bounded_scalar_has_its_literal_L2_multiplier
    (E := SU2OneForm.RealForm) μHalf (fun p : E e × Time => ρ p.2.val)
      ((hρ.continuous.measurable.comp hTimeMeas).aestronglyMeasurable) C
      (Eventually.of_forall fun p => hρbound p.2.val)
  let Mρ : HalfLp →L[ℝ] HalfLp := hRhoMultiplier.choose
  have hMρ := hRhoMultiplier.choose_spec
  have hRhoDerivMultiplier := same_bounded_scalar_has_its_literal_L2_multiplier
    (E := SU2OneForm.RealForm) μHalf (fun p : E e × Time => deriv ρ p.2.val)
      (((hρ.continuous_deriv le_rfl).measurable.comp hTimeMeas).aestronglyMeasurable) D
      (Eventually.of_forall fun p => hρdbound p.2.val)
  let Mρd : HalfLp →L[ℝ] HalfLp := hRhoDerivMultiplier.choose
  have hMρd := hRhoDerivMultiplier.choose_spec
  let halfValue : SX →L[ℝ] HalfLp := Mρ.comp V0
  let halfTime : SX →L[ℝ] HalfLp := Mρd.comp V0 + Mρ.comp D0
  let halfSpatial : SX →L[ℝ] HalfLp := Mρ.comp B0
  let profile : HalfLp →L[ℝ] L :=
    (fullCylinderLinearProfile (μ := μ)).toContinuousLinearMap
  let value : SX →L[ℝ] L := profile.comp halfValue
  let time : SX →L[ℝ] L := profile.comp halfTime
  let spatial : SX →L[ℝ] L := profile.comp halfSpatial
  have hCore (a : Core) :
      ((value (core a)) =ᵐ[(volume : Measure ℝ)]
        boundaryProfile μ (literalZeroExtension (fun p : E e × Time => ρ p.2.val • c a p))) ∧
      ((time (core a)) =ᵐ[(volume : Measure ℝ)]
        boundaryProfile μ (literalZeroExtension (fun p : E e × Time =>
          deriv ρ p.2.val • c a p + ρ p.2.val • d a p))) ∧
      ((spatial (core a)) =ᵐ[(volume : Measure ℝ)]
        boundaryProfile μ (literalZeroExtension (fun p : E e × Time =>
          ρ p.2.val • hessianMap σ hσ (first a p)))) ∧
      (value (core a),time (core a),spatial (core a)) ∈ Cyl.toSubmodule := by
    let x := core a
    have hHalfV : (fun p => halfValue x p) =ᵐ[μHalf]
        fun p => ρ p.2.val • c a p := by
      filter_upwards [hMρ (V0 x),hV0 a] with p hp hc
      exact hp.trans (congrArg (ρ p.2.val • ·) hc)
    have hHalfD : (fun p => halfTime x p) =ᵐ[μHalf]
        fun p => deriv ρ p.2.val • c a p + ρ p.2.val • d a p := by
      filter_upwards [Lp.coeFn_add (Mρd (V0 x)) (Mρ (D0 x)),
        hMρd (V0 x),hMρ (D0 x),hV0 a,hD0 a] with p ha hp hq hv hd
      change (Mρd (V0 x) + Mρ (D0 x)) p = _
      exact ha.trans (congrArg₂ (fun y z : SU2OneForm.RealForm => y + z)
        (hp.trans (congrArg (deriv ρ p.2.val • ·) hv))
        (hq.trans (congrArg (ρ p.2.val • ·) hd)))
    have hHalfB : (fun p => halfSpatial x p) =ᵐ[μHalf]
        fun p => ρ p.2.val • hessianMap σ hσ (first a p) := by
      filter_upwards [hMρ (B0 x),hB0 a] with p hp hb
      exact hp.trans (congrArg (ρ p.2.val • ·) hb)
    have hc : MemLp (c a) 2 μHalf := MemLp.ae_eq (hV0 a) (Lp.memLp (V0 x))
    have hd : MemLp (d a) 2 μHalf := MemLp.ae_eq (hD0 a) (Lp.memLp (D0 x))
    have hDeriv : ∀ᵐ b ∂μ, ∀ t : HalfTime,
        HasDerivAt (fun r => c a (b,halfTimeCurve t r)) (d a (b,t)) t.val := by
      exact Eventually.of_forall fun b t => sign.hasFDerivAt.comp_hasDerivAt t.val
        (original_joint_rank_one_coefficients_have_their_literal_halfline_time_derivative
          S.bundle S.adjoint e hν.ne' z₀ a.val.val a.val.property.1 b t)
    have hTimePacket := same_interior_cutoff_has_the_actual_full_time_graph
      hc hd hDeriv (3/2 : ℝ) (by norm_num) ρ hρ hρzero C D hρbound hρdbound
    let U : L := hTimePacket.choose
    let DU : L := hTimePacket.choose_spec.choose
    have hTimeRows := hTimePacket.choose_spec.choose_spec
    have hU := hTimeRows.1
    have hDU := hTimeRows.2.1
    have hWeak := hTimeRows.2.2
    have hLiteralBoundaryGraph :=
      same_original_InputCore_supplies_its_literal_signed_boundary_hessian_graph
        S hGeom hν σ hσ endRegion readTime hOpen hRegion hTime e z₀ a hSelf
    let bf := hLiteralBoundaryGraph.choose
    have hCoordinates := hLiteralBoundaryGraph.choose_spec.1
    have hLiteral := hLiteralBoundaryGraph.choose_spec.2.1
    have hcGraph := hLiteralBoundaryGraph.choose_spec.2.2.1
    have hg := hLiteralBoundaryGraph.choose_spec.2.2.2.1
    have hGraph := hLiteralBoundaryGraph.choose_spec.2.2.2.2.2.2.2
    let Bop := SphereIntegration.nativeConeExtendedHessian Kb hν.ne' z₀
      (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2
    let g := fun p : E e × Time => FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
      (FixedCone.smoothNativeField Kb (Bop (bf p.2))) p.1
    have hSpatialPacket :=
      same_halfline_spatial_graph_survives_its_literal_cutoff_extension
        T hcGraph hg hGraph ρ hρ.continuous.measurable C hρbound U hU
    let BU : L := hSpatialPacket.choose
    have hBU := hSpatialPacket.choose_spec.1
    have hSpatial := hSpatialPacket.choose_spec.2
    have hCutG : (fun p : E e × Time => ρ p.2.val • g p) =
        (fun p : E e × Time => ρ p.2.val • hessianMap σ hσ (first a p)) := by
      funext p
      exact congrArg (ρ p.2.val • ·) (hLiteral p)
    change BU =ᵐ[(volume : Measure ℝ)] boundaryProfile μ
      (literalZeroExtension (fun p : E e × Time => ρ p.2.val • g p)) at hBU
    rw [hCutG] at hBU
    have hVEq : value x = U :=
      same_halfline_coefficient_class_has_the_given_full_profile
        (halfValue x) _ hHalfV U hU
    have hDEq : time x = DU :=
      same_halfline_coefficient_class_has_the_given_full_profile
        (halfTime x) _ hHalfD DU hDU
    have hBEq : spatial x = BU :=
      same_halfline_coefficient_class_has_the_given_full_profile
        (halfSpatial x) _ hHalfB BU hBU
    refine ⟨?_,?_,?_,?_⟩
    · change value x =ᵐ[(volume : Measure ℝ)]
        boundaryProfile μ (literalZeroExtension (fun p : E e × Time => ρ p.2.val • c a p))
      rw [hVEq]
      exact hU
    · change time x =ᵐ[(volume : Measure ℝ)]
        boundaryProfile μ (literalZeroExtension (fun p : E e × Time =>
          deriv ρ p.2.val • c a p + ρ p.2.val • d a p))
      rw [hDEq]
      exact hDU
    · change spatial x =ᵐ[(volume : Measure ℝ)]
        boundaryProfile μ (literalZeroExtension (fun p : E e × Time =>
          ρ p.2.val • hessianMap σ hσ (first a p)))
      rw [hBEq]
      exact hBU
    · apply (hCyl _).mpr
      change Task0606GenericRegularity.WeakTimeDerivative (Lp SU2OneForm.RealForm 2 μ)
          (value x) (time x) ∧ ∀ᵐ t : ℝ ∂(volume : Measure ℝ), (value x t,spatial x t) ∈ T.graph
      rw [hVEq,hDEq,hBEq]
      exact ⟨hWeak,hSpatial⟩
  have hDense : Dense (Set.range core) :=
    actual_original_core_in_source_submodule_denseRange S 1 SX hSX
  have hCylinderExtension := same_dense_literal_triples_enter_the_given_closed_cylinder
    Cyl value time spatial (Set.range core) hDense (by
      rintro x ⟨a,rfl⟩
      exact (hCore a).2.2.2)
  let R : SX →L[ℝ] Cyl := hCylinderExtension.choose
  have hR := hCylinderExtension.choose_spec
  refine ⟨R,?_⟩
  intro a x
  have hv := congrArg (fun z : L × L × L => z.1) (hR x)
  have hd := congrArg (fun z : L × L × L => z.2.1) (hR x)
  have hb := congrArg (fun z : L × L × L => z.2.2) (hR x)
  refine ⟨?_,?_,?_⟩
  · rw [hv]
    exact (hCore a).1
  · rw [hd]
    exact (hCore a).2.1
  · rw [hb]
    exact (hCore a).2.2.1

end Pro002V004.OriginalEndNativeSourceIn

end

end -- isolated original source unit
