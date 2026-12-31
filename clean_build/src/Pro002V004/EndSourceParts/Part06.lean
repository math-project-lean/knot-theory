import Pro002V004.EndSourceParts.Part05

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
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.OriginalEndJointNativeDirections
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

open Pro002V004.OriginalGivenEndNativeGraphReturn
open Pro002V004.OriginalEndNativeSourceCoefficientReads
open Pro002V004.OriginalActualCylinderSourceReturn
open Pro002V004.OriginalActualCylinderSourceEntrance
open Pro002V004.OriginalEndTimeFirstJetRow
open Pro002V004.OriginalEndJetCoefficientMaps
open Pro002Resume.ProductL2Profile

namespace Pro002V004.OriginalEndGivenNativeSourcePair
open Pro002V004.OriginalEndJointCoefficientDerivatives
universe u v

/-- The same body estimate, actual Borel frames, and fixed cylinder produce
both native source maps together. The return is admitted into the caller's
literal SourceSet and its uniform bound is derived from the fixed-strip
construction. The forward and reverse maps use one retained auxiliary
cutoff and one actual signed coefficient read. -/
theorem same_given_original_source_and_reference_supply_both_native_end_maps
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
    let Time := HalfTime
    let XT := ASDLinearization.SourceSpace S.measure 1
    let YT := ASDLinearization.TargetSpace S.measure 1
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure
    let NativeCore := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1
    let nativeRead := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Y, nativeRead (IY f) =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (PRef value : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight (fun _ => 0) SX TY
        (IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)) →
      (∀ x : X, (fun q => value x q) =ᵐ[S.measure] fun q =>
        (WithLp.toLp 2 (fun j : Fin 12 =>
          ((IX x : XT) (0 : Fin 2) q) (sourceIndex.symm j)) :
            EuclideanSpace ℝ (Fin 12))) →
      (∀ e, ∃ Cg : ℝ, 0 < Cg ∧ ∀ x : X,
        (∀ᵐ q ∂S.measure, value x q ≠ 0 → q ∈ endRegion e ∧ readTime e q < 2) →
        ‖x‖ ≤ Cg * (‖PRef x‖ + ‖value x‖)) →
    ∃ (cyl : ∀ e, (KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e) × Time) ≃ₜ ↥(endRegion e)),
      (∀ e p, ((cyl e p).val).val = ASDGeometry.openEndMap (K := K) (d := disk) e
        (p.1.val,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)) ∧
      (∀ e p, readTime e (cyl e p).val = p.2.val) ∧
      (∀ e,
        let mu := SphereIntegration.patchedConeMeasure
          (ASDGeometry.endKnot (K := K) e) (nu : ℝ)
        let j := fun p => (cyl e p).val
        MeasurableEmbedding j ∧ Measure.map j (mu.prod halfTimeMeasure) =
          S.measure.restrict (endRegion e) ∧ Measure.comap j S.measure = mu.prod halfTimeMeasure) ∧
      ∀ (side : Bool) (anchor : Circle),
        let Kb := ASDGeometry.endKnot (K := K) side
        let B := KnotHolonomy.Family.KnotComplement.Complement Kb
        let mu := SphereIntegration.patchedConeMeasure Kb (nu : ℝ)
        letI : IsFiniteMeasure mu := SphereIntegration.patchedConeMeasure_isFinite Kb hNu
        let H := FixedCone.H Kb (nu : ℝ)
        let L := TimeL2 H
        let T := FixedCone.minimalHessian Kb hNu anchor
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
        let sigma := ASDGeometry.endTimeSign side
        let hSign : sigma = 1 ∨ sigma = -1 := by cases side <;> simp [sigma,ASDGeometry.endTimeSign]
        let pos := fun t : Time =>
          (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ : ↥Completion.PositiveTime)
        let zero := fun (a : NativeCore) (p : B × Time) =>
          actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor a.val.val (p.1,pos p.2)
        let first := fun (a : NativeCore) (p : B × Time) =>
          let q := actualEndMap S.completion side (p.1,pos p.2)
          let frame := actualEndMetricFrame S side (p.1.val,pos p.2)
            (actual_boundary_cylinder_is_off_surface S.completion side (p.1,pos p.2)) anchor
          (WithLp.toLp 2 (fun alpha : Fin 2 → Fin 4 =>
            AdjointModelIdentification.modelIdentification.val
              (originalActualAdjointEndCoefficientLinear S.bundle side q
                (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
                  S.nativeAdjoint.val a.val.val 1 q (fun j => frame (alpha j))))) :
                    PiLp 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2))
        let time := fun (a : NativeCore) (p : B × Time) => temporalSignedRead sigma
          (actualEndRankOneDirectionalDerivative S.bundle side (nu : ℝ) anchor
            a.val.val 0 (p.1,pos p.2))
        let Sign := (((temporalSignedIsometry (E := SU2HilbertTrace.HilbertSU2) sigma hSign).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 mu).compLpL 2 (volume : Measure ℝ))
        ∀ (rho : ℝ → ℝ), ContDiff ℝ ∞ rho → tsupport rho ⊆ Ici (3/2 : ℝ) →
          (∀ t, t ≤ 3/2 → rho t = 0) → (∀ t, ‖rho t‖ ≤ 1) →
        ∀ Cderiv : ℝ, 0 ≤ Cderiv → (∀ t, ‖deriv rho t‖ ≤ Cderiv) →
        ∀ shift : ℝ, IsSelfAdjoint T →
        ∀ (XE : ClosedSubmodule ℝ (L × L × L)),
          (∀ v : L × L × L, v ∈ XE.toSubmodule ↔
            WeakTimeDerivative H v.1 v.2.1 ∧ ∀ᵐ t : ℝ ∂(volume : Measure ℝ), (v.1 t,v.2.2 t) ∈ T.graph) →
        ∀ (PE : XE →L[ℝ] L) (RE : L →L[ℝ] XE),
          (∀ v : XE, PE v = sigma • v.val.2.1 + v.val.2.2 + shift • v.val.1) →
          RE.comp PE = ContinuousLinearMap.id ℝ XE →
          PE.comp RE = ContinuousLinearMap.id ℝ L →
        ∃ (read0 : SX →L[ℝ] Lp SU2OneForm.RealForm 2 (mu.prod halfTimeMeasure))
          (read1 : SX →L[ℝ] Lp
            (PiLp 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2)) 2 (mu.prod halfTimeMeasure))
          (R : XE →L[ℝ] SX) (I : SX →L[ℝ] XE) (W : L →L[ℝ] L),
          (∀ a : NativeCore, (fun p => read0 (actualOriginalCoreInSourceSubmodule S 1 SX hSX a) p)
            =ᵐ[mu.prod halfTimeMeasure] zero a) ∧
          (∀ a : NativeCore, (fun p => read1 (actualOriginalCoreInSourceSubmodule S 1 SX hSX a) p)
            =ᵐ[mu.prod halfTimeMeasure] first a) ∧
          (∀ x : SX, (∀ᵐ q ∂S.measure, q ∉ endRegion side → (x : XT) (0 : Fin 2) q = 0) →
            ‖read0 x‖ = ‖(x : XT) (0 : Fin 2)‖) ∧
          (∀ (chi : P → ℝ) (M : SX →L[ℝ] SX),
            (∀ x : SX, (fun q => (M x : XT) (0 : Fin 2) q) =ᵐ[S.measure]
              fun q => chi q • (x : XT) (0 : Fin 2) q) →
            ∀ x : SX, (fun p => read0 (M x) p) =ᵐ[mu.prod halfTimeMeasure]
              fun p => chi (cyl side p).val • read0 x p) ∧
          (∀ f, (fun t => W f t) =ᵐ[(volume : Measure ℝ)] fun t => rho t • f t) ∧
          (∀ v : XE, fullCylinderLinearProfile (read0 (R v)) = Sign (W v.val.1)) ∧
          (∀ x : SX, (I x).val.1 = W (Sign (fullCylinderLinearProfile (read0 x)))) ∧
          (∀ (v : XE) (j : Fin 2), ∀ᵐ q ∂S.measure,
            q ∉ endRegion side → (R v : XT) j q = 0) ∧
          ∀ a : NativeCore,
            let x := actualOriginalCoreInSourceSubmodule S 1 SX hSX a
            ((I x).val.1 =ᵐ[(volume : Measure ℝ)] boundaryProfile mu
              (literalZeroExtension (fun p => rho p.2.val • temporalSignedRead sigma (zero a p)))) ∧
            ((I x).val.2.1 =ᵐ[(volume : Measure ℝ)] boundaryProfile mu
              (literalZeroExtension (fun p => deriv rho p.2.val • temporalSignedRead sigma (zero a p) +
                rho p.2.val • timeMap sigma hSign (first a p)))) ∧
            ((I x).val.2.2 =ᵐ[(volume : Measure ℝ)] boundaryProfile mu
              (literalZeroExtension (fun p => rho p.2.val •
                Pro002V004.OriginalEndJetCoefficientMaps.hessianMap sigma hSign (first a p)))) := by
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
  intro _P Time XT YT Y NativeCore nativeRead isR hRegular endRegion readTime
    hOpen hRegion hTime SX TY hSX hTY X _ _ IX IY sourceIndex targetFrame hTargetRead
    PRef value hPRef hValue hGarding
  have hCylinderPacket :=
    actual_source_frames_supply_the_same_native_first_two_end_reads_with_supported_norm
      S hFrame hGeom hNu SX hSX endRegion readTime hOpen hRegion hTime
  let cyl : ∀ e : Bool, (KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e) × Time) ≃ₜ ↥(endRegion e) :=
    hCylinderPacket.choose
  have hCylinder : ∀ (e : Bool) (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e) × Time),
      ((cyl e p).val).val = ASDGeometry.openEndMap (K := K) (d := disk) e
        (p.1.val,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩) :=
    hCylinderPacket.choose_spec.1
  have hCylinderTime : ∀ (e : Bool) (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e) × Time),
      readTime e (cyl e p).val = p.2.val := hCylinderPacket.choose_spec.2.1
  have hMeasure :
      ∀ e : Bool,
        let muE := SphereIntegration.patchedConeMeasure
          (ASDGeometry.endKnot (K := K) e) (nu : ℝ)
        let j : KnotHolonomy.Family.KnotComplement.Complement
            (ASDGeometry.endKnot (K := K) e) × Time → P := fun p => (cyl e p).val
        MeasurableEmbedding j ∧ Measure.map j (muE.prod halfTimeMeasure) =
          S.measure.restrict (endRegion e) ∧ Measure.comap j S.measure =
            muE.prod halfTimeMeasure := hCylinderPacket.choose_spec.2.2.1
  have hReads := hCylinderPacket.choose_spec.2.2.2
  refine ⟨cyl,hCylinder,hCylinderTime,hMeasure,?_⟩
  intro side anchor Kb B mu
  letI : IsFiniteMeasure mu := SphereIntegration.patchedConeMeasure_isFinite Kb hNu
  intro H L T sigma hSign pos zero first time Sign rho hRho hRhoSupport hRhoZero hRhoBound
    Cderiv hCderiv hDerivBound shift hSelf XE hXE PE RE hPE hREPE hPERE
  have hReadPacket := hReads side anchor
  let read0 : SX →L[ℝ] Lp SU2OneForm.RealForm 2 (mu.prod halfTimeMeasure) :=
    hReadPacket.choose
  let read1 : SX →L[ℝ] Lp
      (PiLp 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2)) 2
        (mu.prod halfTimeMeasure) := hReadPacket.choose_spec.choose
  have hReadProperties := hReadPacket.choose_spec.choose_spec
  have hRead0 : ∀ a : NativeCore,
      (fun p : B × Time => read0 (actualOriginalCoreInSourceSubmodule S 1 SX hSX a) p)
        =ᵐ[mu.prod halfTimeMeasure] zero a := hReadProperties.1
  have hRead1 : ∀ a : NativeCore,
      (fun p : B × Time => read1 (actualOriginalCoreInSourceSubmodule S 1 SX hSX a) p)
        =ᵐ[mu.prod halfTimeMeasure] first a := hReadProperties.2.1
  have hReadNorm : ∀ x : SX,
      (∀ᵐ q ∂S.measure, q ∉ endRegion side → (x : XT) (0 : Fin 2) q = 0) →
        ‖read0 x‖ = ‖(x : XT) (0 : Fin 2)‖ := hReadProperties.2.2.1
  have hNativeNorm : ∀ x : SX,
      (∀ j : Fin 2, ∀ᵐ q ∂S.measure, q ∉ endRegion side → (x : XT) j q = 0) →
        ‖x‖ ≤ ‖read0 x‖ + ‖read1 x‖ := hReadProperties.2.2.2.1
  have hReadCutoff : ∀ (chi : P → ℝ) (M : SX →L[ℝ] SX),
      (∀ x : SX, (fun q => (M x : XT) (0 : Fin 2) q) =ᵐ[S.measure]
        fun q => chi q • (x : XT) (0 : Fin 2) q) →
      ∀ x : SX, (fun p : B × Time => read0 (M x) p) =ᵐ[mu.prod halfTimeMeasure]
        fun p => chi (cyl side p).val • read0 x p := hReadProperties.2.2.2.2
  let firstPairs := fun (a : NativeCore) (p : B × Time) =>
    let q := actualEndMap S.completion side (p.1,pos p.2)
    let frame := actualEndMetricFrame S side (p.1.val,pos p.2)
      (actual_boundary_cylinder_is_off_surface S.completion side (p.1,pos p.2)) anchor
    (WithLp.toLp 2 (fun alpha : Fin 2 → Fin 4 =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear S.bundle side q
          (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val a.val.val 1 q
            ![frame (alpha 0),frame (alpha 1)]))) :
              PiLp 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2))
  have hRead1Pairs (a : NativeCore) :
      (fun p => read1 (actualOriginalCoreInSourceSubmodule S 1 SX hSX a) p)
        =ᵐ[mu.prod halfTimeMeasure] firstPairs a := by
    filter_upwards [hRead1 a] with p hp
    refine hp.trans ?_
    apply PiLp.ext
    intro alpha
    let q := actualEndMap S.completion side (p.1,pos p.2)
    let frame := actualEndMetricFrame S side (p.1.val,pos p.2)
      (actual_boundary_cylinder_is_off_surface S.completion side (p.1,pos p.2)) anchor
    let color := fun v : ASDAdjoint.Fiber S.bundle q =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear S.bundle side q v)
    let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val a.val.val 1 q
    change color (J (fun z => frame (alpha z))) =
      color (J ![frame (alpha 0),frame (alpha 1)])
    apply congrArg color
    apply congrArg J
    funext z
    fin_cases z <;> rfl
  let U : TopologicalSpace.Opens P := ⟨endRegion side,hOpen side⟩
  have hStripPacket :=
    actual_same_frames_and_end_chart_return_the_original_minimal_boundary_graph
      S hFrame hGeom hNu isR hRegular endRegion readTime hOpen hRegion hTime
        SX TY hSX hTY X IX IY sourceIndex targetFrame hTargetRead PRef value hPRef hValue
        side anchor U (cyl side) (hCylinder side) (hGarding side)
  let StripCore := FixedCone.compactSmoothCore Kb (nu : ℝ) anchor
  let eta : ℝ → ℝ := hStripPacket.choose
  let J : Set ↥Completion.PositiveTime := hStripPacket.choose_spec.choose
  have hEtaProperties := hStripPacket.choose_spec.choose_spec
  have hEtaSmooth : ContDiff ℝ ∞ eta := hEtaProperties.1
  have hEtaCompact : HasCompactSupport eta := hEtaProperties.2.1
  have hEtaSupport : tsupport eta ⊆ Ioo (1 : ℝ) 2 := hEtaProperties.2.2.1
  have hEtaCenter : eta (3/2) = 1 := hEtaProperties.2.2.2.1
  have hEtaUnit : ∀ t : ℝ, 0 ≤ eta t ∧ eta t ≤ 1 := hEtaProperties.2.2.2.2.1
  have hJCompact : IsCompact J := hEtaProperties.2.2.2.2.2.1
  have hEtaOutside : ∀ t : ↥Completion.PositiveTime, t ∉ J → eta t.val = 0 :=
    hEtaProperties.2.2.2.2.2.2.1
  have hJTime : ∀ t : ↥Completion.PositiveTime, t ∈ J → 1 < t.val ∧ t.val < 2 :=
    hEtaProperties.2.2.2.2.2.2.2.1
  have hEtaLp : ∃ h0 : MemLp eta 2 (volume : Measure ℝ),
      MemLp (deriv eta) 2 (volume : Measure ℝ) ∧ 0 < ‖h0.toLp eta‖ :=
    hEtaProperties.2.2.2.2.2.2.2.2.1
  have hLiftPacket := hEtaProperties.2.2.2.2.2.2.2.2.2
  let lift : StripCore →ₗ[ℝ] SX := hLiftPacket.choose
  let core : StripCore → NativeCore := hLiftPacket.choose_spec.choose
  have hLiftProperties := hLiftPacket.choose_spec.choose_spec
  have hLift : ∀ a : StripCore,
      lift a = actualOriginalCoreInSourceSubmodule S 1 SX hSX (core a) :=
    hLiftProperties.1
  have hLiteral : ∀ (a : StripCore) (p : B × ↥Completion.PositiveTime), 1 < p.2.val →
      actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor (core a).val.val p =
        eta p.2.val • temporalSignedRead (ASDGeometry.endTimeSign side)
          (FixedCone.fieldCoordinates Kb (nu : ℝ) anchor
            (FixedCone.smoothNativeField Kb a.val) p.1) := hLiftProperties.2.1
  have hSupport : ∀ (a : StripCore) (q : P),
      q ∉ actualEndMap S.completion side ''
        (tsupport (FixedCone.fieldCoordinates Kb (nu : ℝ) anchor
          (FixedCone.smoothNativeField Kb a.val)) ×ˢ J) →
        (core a).val.val q = 0 := hLiftProperties.2.2.1
  have hBoundPacket := hLiftProperties.2.2.2
  let C : ℝ := hBoundPacket.choose
  have hC : 0 < C := hBoundPacket.choose_spec.1
  have hBound := hBoundPacket.choose_spec.2.1
  have hGraphPacket := hBoundPacket.choose_spec.2.2
  let e : StripCore →ₗ[ℝ] T.graph := hGraphPacket.choose
  let stripReturn : T.graph →L[ℝ] SX := hGraphPacket.choose_spec.choose
  have hGraphProperties := hGraphPacket.choose_spec.choose_spec
  have hDense : DenseRange e := hGraphProperties.1
  have hGraph : ∀ a : StripCore, (e a : H × H) =
      (FixedCone.compactCoreToH Kb anchor hNu a,
        FixedCone.compactCoreToH Kb anchor hNu
          (FixedCone.compactCoreHessian Kb anchor hNu
            (S.boundary side).val (S.boundary side).property.1
              (S.boundary side).property.2 a)) := hGraphProperties.2.1
  have hReturn : ∀ a : StripCore, stripReturn (e a) = lift a := hGraphProperties.2.2.1
  have hReturnNorm : ∀ g : T.graph, ‖stripReturn g‖ ≤ (2 * C) * ‖g‖ :=
    hGraphProperties.2.2.2
  obtain ⟨hEta,hDeta,hEtaPos⟩ := hEtaLp
  let tm0 : ↥Completion.PositiveTime := ⟨3/2,by change (0 : ℝ) < 3/2; norm_num⟩
  have hWholeReturnPacket :=
    same_actual_strip_return_lifts_the_whole_original_cylinder
      S hFrame hGeom hNu side anchor SX hSX U (cyl side) (hCylinder side)
        read0 read1 hRead0 hRead1Pairs hNativeNorm e hDense
        (fun c => congrArg Prod.fst (hGraph c))
        eta hEta hEtaPos (hEtaSupport.trans Ioo_subset_Ioi_self)
        tm0 (by norm_num [tm0]) hEtaCenter stripReturn core
        (fun c => (hReturn c).trans (hLift c)) (fun c y t ht => hLiteral c (y,t) ht)
        rho hRho hRhoSupport hRhoBound Cderiv hCderiv hDerivBound
        shift hSelf XE hXE PE RE hPE hREPE hPERE
  let R : XE →L[ℝ] SX := hWholeReturnPacket.choose
  let W : L →L[ℝ] L := hWholeReturnPacket.choose_spec.choose
  have hWholeReturnProperties := hWholeReturnPacket.choose_spec.choose_spec
  have hW : ∀ f : L, (fun t : ℝ => W f t) =ᵐ[(volume : Measure ℝ)]
      fun t => rho t • f t := hWholeReturnProperties.1
  have hR : ∀ v : XE,
      fullCylinderLinearProfile (read0 (R v)) = Sign (W v.val.1) :=
    hWholeReturnProperties.2.1
  have hROff : ∀ (v : XE) (j : Fin 2), ∀ᵐ q ∂S.measure,
      q ∉ U → (R v : XT) j q = 0 := hWholeReturnProperties.2.2.1
  have _hRCore := hWholeReturnProperties.2.2.2
  have hEntrancePacket :=
    actual_given_original_end_value_read_has_the_same_cylinder_entrance
      S hFrame hGeom hNu SX hSX endRegion readTime hOpen hRegion hTime
        side anchor sigma hSign rho (hRho.of_le (by simp)) hRhoZero
        1 Cderiv hRhoBound hDerivBound (LinearPMap.isSelfAdjoint_def.mp hSelf)
        XE hXE read0 hRead0 W hW
  let I : SX →L[ℝ] XE := hEntrancePacket.choose
  have hI : ∀ x : SX,
      (I x).val.1 = W (Sign (fullCylinderLinearProfile (read0 x))) :=
    hEntrancePacket.choose_spec.1
  have hICore : ∀ a : NativeCore,
      let x := actualOriginalCoreInSourceSubmodule S 1 SX hSX a
      ((I x).val.1 =ᵐ[(volume : Measure ℝ)] boundaryProfile mu
        (literalZeroExtension (fun p : B × Time =>
          rho p.2.val • temporalSignedRead sigma (zero a p)))) ∧
      ((I x).val.2.1 =ᵐ[(volume : Measure ℝ)] boundaryProfile mu
        (literalZeroExtension (fun p : B × Time =>
          deriv rho p.2.val • temporalSignedRead sigma (zero a p) +
            rho p.2.val • time a p))) ∧
      ((I x).val.2.2 =ᵐ[(volume : Measure ℝ)] boundaryProfile mu
        (literalZeroExtension (fun p : B × Time => rho p.2.val •
          Pro002V004.OriginalEndJetCoefficientMaps.hessianMap sigma hSign (first a p)))) :=
    hEntrancePacket.choose_spec.2
  have hTimeFirst (a : NativeCore) (p : B × Time) :
      timeMap sigma hSign (first a p) = time a p := by
    change temporalSignedRead sigma (WithLp.toLp 2 (fun i : Fin 4 => first a p ![0,i])) = _
    apply congrArg (temporalSignedRead sigma)
    apply PiLp.ext
    intro i
    let frame := actualEndMetricFrame S side (p.1.val,pos p.2)
      (actual_boundary_cylinder_is_off_surface S.completion side (p.1,pos p.2)) anchor
    have hPair : (fun z : Fin 2 => frame (![0,i] z)) = ![frame 0,frame i] := by
      funext z
      fin_cases z <;> rfl
    have hFrame (j : Fin 4) : frame j = ASDGeometry.endVector S.completion side
        (p.1.val,pos p.2)
        (actual_boundary_cylinder_is_off_surface S.completion side (p.1,pos p.2))
        (actualBoundaryCylinderDirection side (nu : ℝ) anchor (p.1,pos p.2) j) := by
      refine Fin.cases ?_ (fun l => ?_) j <;> rfl
    change AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle side
        (actualEndMap S.completion side (p.1,pos p.2))
        (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val a.val.val 1 (actualEndMap S.completion side (p.1,pos p.2))
          (fun z => frame (![0,i] z)))) = _
    have hPhysicalPair : ![frame 0,frame i] =
        ![ASDGeometry.endVector S.completion side (p.1.val,pos p.2)
            (actual_boundary_cylinder_is_off_surface S.completion side (p.1,pos p.2)) (0,1),
          ASDGeometry.endVector S.completion side (p.1.val,pos p.2)
            (actual_boundary_cylinder_is_off_surface S.completion side (p.1,pos p.2))
            (actualBoundaryCylinderDirection side (nu : ℝ) anchor (p.1,pos p.2) i)] := by
      funext z
      fin_cases z
      · exact hFrame 0
      · exact hFrame i
    refine (congrArg (fun vv => AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle side
        (actualEndMap S.completion side (p.1,pos p.2))
        (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val a.val.val 1 (actualEndMap S.completion side (p.1,pos p.2)) vv)))
      (hPair.trans hPhysicalPair)).trans ?_
    exact (original_all_four_time_derivatives_are_the_same_native_first_jet
      S hGeom hNu.ne' a.val.val a.val.property.1 side anchor (pos p.2) p.2.property p.1 i).symm
  refine ⟨read0,read1,R,I,W,hRead0,hRead1,hReadNorm,hReadCutoff,hW,hR,hI,hROff,?_⟩
  intro a
  simpa only [hTimeFirst] using hICore a

end Pro002V004.OriginalEndGivenNativeSourcePair
end

end -- isolated original source unit
