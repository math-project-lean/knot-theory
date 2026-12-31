import Pro002V004.EndSourceParts.Part10
import Pro002V004.EndSourceParts.Part12

section
noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory Matrix
open scoped Topology Manifold ContDiff BigOperators ENNReal InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open OriginalASDRegularSourcePRO002HigherNativeTarget
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.ProductL2Profile
open Pro002V004.OriginalEndActualTargetPointIsometry
open Pro002V004.OriginalEndPositiveTargetPairing
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalHalfLineLinearProfile
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalEndJetCoefficientMaps
open Pro002V004.OriginalEndLiteralReferenceRead
open Pro002V004.OriginalEndGivenReferenceHalfRead
open Pro002V004.OriginalEndSameNativeReferenceBridge
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndGivenReferenceEntrance
open OriginalASDLinearizationToNativeFredholm
open scoped Classical
universe u v

/-- The actual given reference realizer, original native arrays and the
three profiles of the same native entrance give its complete signed
cylinder equation. The logarithmic drift is derived from the prescribed
regular weight, and the dense cores are those of the unchanged SourceSet. -/
theorem same_original_given_reference_and_native_entrance_have_the_literal_cylinder_row
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) :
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
    let YT := ASDLinearization.TargetSpace S.measure 1
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1
    let nativeRead := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativeTargetValue),
      (∀ f : Y, nativeRead (IY f) =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ PRef : X →L[ℝ] Y,
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight (fun _ => 0) SX TY
        (IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)) →
    ∀ (side : Bool) (anchor : Circle),
      let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
      let mu := SphereIntegration.patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
      letI : IsFiniteMeasure mu := SphereIntegration.patchedConeMeasure_isFinite
        (ASDGeometry.endKnot (K := K) side) hNu
      let C := B × HalfTime
      let muC := mu.prod halfTimeMeasure
      let H := SU2OneForm.RealForm
      let J := FirstArray (E := SU2HilbertTrace.HilbertSU2)
      let L := Lp (Lp H 2 mu) 2 (volume : Measure ℝ)
      let pos := fun t : HalfTime =>
        (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ : ↥Completion.PositiveTime)
      let q := fun p : C => actualEndMap S.completion side (p.1,pos p.2)
      let directions := fun p : C => actualEndMetricFrame S side (p.1.val,pos p.2)
        (actual_boundary_cylinder_is_off_surface S.completion side (p.1,pos p.2)) anchor
      let color := fun p : C =>
        AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (originalActualAdjointEndCoefficientLinear S.bundle side (q p))
      let sigma := ASDGeometry.endTimeSign side
      let hSign : sigma = 1 ∨ sigma = -1 := by cases side <;> simp [sigma,ASDGeometry.endTimeSign]
      let kappa := if isR side then -S.delta side else 0
      let zero := fun (a : Core) (p : C) =>
        actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor a.val.val (p.1,pos p.2)
      let first := fun (a : Core) (p : C) => WithLp.toLp 2
        (fun alpha : Fin 2 → Fin 4 => color p
          (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val a.val.val 1 (q p) (fun j => directions p (alpha j))))
    ∀ (R0 : C → NativeZeroValue →ₗᵢ[ℝ] EndZero)
      (R2 : C → NativeTwoValue →ₗᵢ[ℝ] EndTwo),
      (∀ p (a : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => EuclideanSpace ℝ (Fin 4))
        (ASDAdjoint.Fiber S.bundle (q p))),
        R0 p (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (q p) ASDDomains.coefficientBasis a) =
            WithLp.toLp 2 (fun alpha => color p (a (fun j => directions p (alpha j))))) →
      (∀ p (a : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 4))
        (ASDAdjoint.Fiber S.bundle (q p))),
        R2 p (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (q p) ASDDomains.coefficientBasis a) =
            WithLp.toLp 2 (fun alpha => color p (a (fun j => directions p (alpha j))))) →
      MeasurePreserving q muC (S.measure.restrict (endRegion side)) →
    ∀ (half : Y →L[ℝ] Lp H 2 muC),
      (∀ y, (fun p => half y p) =ᵐ[muC] fun p =>
        pointTargetRead sigma (R0 p) (R2 p) (targetFrame (q p) (y (q p)))) →
    ∀ (read0 : SX →L[ℝ] Lp H 2 muC) (read1 : SX →L[ℝ] Lp J 2 muC),
      (∀ a : Core, (fun p => read0 (actualOriginalCoreInSourceSubmodule S 1 SX hSX a) p)
        =ᵐ[muC] zero a) →
      (∀ a : Core, (fun p => read1 (actualOriginalCoreInSourceSubmodule S 1 SX hSX a) p)
        =ᵐ[muC] first a) →
    ∀ (rho : ℝ → ℝ), ContDiff ℝ ∞ rho →
    ∀ (C0 C1 : ℝ), (∀ t, ‖rho t‖ ≤ C0) → (∀ t, ‖deriv rho t‖ ≤ C1) →
    ∀ (W DW : L →L[ℝ] L),
      (∀ f, (fun t => W f t) =ᵐ[(volume : Measure ℝ)] fun t => rho t • f t) →
      (∀ f, (fun t => DW f t) =ᵐ[(volume : Measure ℝ)] fun t => deriv rho t • f t) →
    ∀ (Cyl : ClosedSubmodule ℝ (L × L × L)) (I : SX →L[ℝ] Cyl) (Pi : Cyl →L[ℝ] L),
      (∀ v, Pi v = sigma • v.val.2.1 + v.val.2.2 + (sigma*kappa) • v.val.1) →
      (∀ a : Core,
        let x := actualOriginalCoreInSourceSubmodule S 1 SX hSX a
        ((I x).val.1 =ᵐ[(volume : Measure ℝ)] boundaryProfile mu (literalZeroExtension
          (fun p => rho p.2.val • temporalSignedRead sigma (zero a p)))) ∧
        ((I x).val.2.1 =ᵐ[(volume : Measure ℝ)] boundaryProfile mu (literalZeroExtension
          (fun p => deriv rho p.2.val • temporalSignedRead sigma (zero a p) +
            rho p.2.val • timeMap sigma hSign (first a p)))) ∧
        ((I x).val.2.2 =ᵐ[(volume : Measure ℝ)] boundaryProfile mu (literalZeroExtension
          (fun p => rho p.2.val • hessianMap sigma hSign (first a p))))) →
      ∀ x : X, Pi (I (IX x)) = W (fullCylinderLinearProfile (half (PRef x))) +
        sigma • DW (fullCylinderLinearProfile
          ((temporalSignedIsometry (E := SU2HilbertTrace.HilbertSU2) sigma hSign).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 muC (read0 (IX x)))) := by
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
  intro _P XT YT Y Core nativeRead isR hRegular endRegion hOpen hRegion
    SX TY hSX hTY X _ _ IX IY targetFrame hTarget PRef hPRef side anchor B mu
  letI : IsFiniteMeasure mu := SphereIntegration.patchedConeMeasure_isFinite
    (ASDGeometry.endKnot (K := K) side) hNu
  intro C muC H J L pos q directions color sigma hSign kappa zero first
    R0 R2 hR0 hR2 hMP half hHalf read0 read1 hRead0 hRead1 rho hRho C0 C1 hBound hDBound
    W DW hW hDW Cyl I Pi hPi hI
  let core := fun a : Core => IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX a)
  have hDense : DenseRange core := IX.symm.surjective.denseRange.comp
    (actual_original_core_in_source_submodule_denseRange S 1 SX hSX) IX.symm.continuous
  have hX (a : Core) : (IX (core a) : XT) =
      ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 1 a := by
    change (IX (IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX a)) : XT) = _
    rw [IX.apply_symm_apply]
    rfl
  have hZero (a : Core) (p : C) : WithLp.toLp 2
      (fun i : Fin 4 => color p (a.val.val (q p) ![directions p i])) = zero a p := by
    apply PiLp.ext
    intro i
    change color p (a.val.val (q p) ![directions p i]) = _
    have hv : ![directions p i] = (fun _ : Fin 1 => directions p i) := by
      funext j
      fin_cases j
      rfl
    rw [hv]
    fin_cases i <;> rfl
  have hFirst (a : Core) (p : C) (i j : Fin 4) : first a p ![i,j] =
      color p (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val a.val.val 1 (q p) ![directions p i,directions p j]) := by
    change color p (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val a.val.val 1 (q p) (fun n => directions p (![i,j] n))) = _
    apply congrArg (color p)
    apply congrArg (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val a.val.val 1 (q p))
    funext n
    fin_cases n <;> rfl
  have hRefCore (a : Core) : (fun p => half (PRef (core a)) p) =ᵐ[muC] fun p =>
      principalMatrix sigma (fun i j => first a p ![i,j]) +
        (sigma*kappa) • temporalSignedRead sigma (zero a p) := by
    have h := same_given_reference_core_has_its_literal_original_end_target_read
      S hGeom hNu side anchor C muC (fun p => (p.1.val,pos p.2))
        (fun p => p.2.property)
        (fun p => actual_boundary_cylinder_is_off_surface S.completion side (p.1,pos p.2))
        isR hRegular endRegion hOpen hRegion (endRegion side) hMP R0 R2 hR0 hR2
        TY hTY IY targetFrame hTarget half hHalf SX X IX PRef hPRef a (core a) (hX a)
    change (fun p => half (PRef (core a)) p) =ᵐ[muC] fun p =>
      principalMatrix sigma (fun i j => color p
        (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val a.val.val 1 (q p) ![directions p i,directions p j])) +
        (sigma*kappa) • temporalSignedRead sigma
          (WithLp.toLp 2 (fun i : Fin 4 => color p (a.val.val (q p) ![directions p i]))) at h
    simpa only [hFirst,hZero] using h
  have hRead0X (a : Core) : (fun p => (read0.comp IX.toContinuousLinearMap) (core a) p)
      =ᵐ[muC] zero a := by simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
        core,IX.apply_symm_apply] using hRead0 a
  have hRead1X (a : Core) : (fun p => (read1.comp IX.toContinuousLinearMap) (core a) p)
      =ᵐ[muC] first a := by simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
        core,IX.apply_symm_apply] using hRead1 a
  have hICore : ∀ a : Core,
      (((I.comp IX.toContinuousLinearMap) (core a)).val.1 =ᵐ[(volume : Measure ℝ)]
        boundaryProfile mu (literalZeroExtension (fun p =>
          rho p.2.val • temporalSignedRead sigma (zero a p)))) ∧
      (((I.comp IX.toContinuousLinearMap) (core a)).val.2.1 =ᵐ[(volume : Measure ℝ)]
        boundaryProfile mu (literalZeroExtension (fun p =>
          deriv rho p.2.val • temporalSignedRead sigma (zero a p) +
            rho p.2.val • timeMap sigma hSign (first a p)))) ∧
      (((I.comp IX.toContinuousLinearMap) (core a)).val.2.2 =ᵐ[(volume : Measure ℝ)]
        boundaryProfile mu (literalZeroExtension (fun p =>
          rho p.2.val • hessianMap sigma hSign (first a p)))) := by
    intro a
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      core,IX.apply_symm_apply] using hI a
  exact same_original_native_arrays_and_profiles_give_the_exact_reference_entrance
    mu core hDense sigma hSign (sigma*kappa) rho hRho C0 C1 hBound hDBound
      (read0.comp IX.toContinuousLinearMap) (read1.comp IX.toContinuousLinearMap)
      (half.comp PRef) zero first hRead0X hRead1X hRefCore W DW hW hDW
      Cyl (I.comp IX.toContinuousLinearMap) Pi hPi hICore

end Pro002V004.OriginalEndGivenReferenceEntrance
end

end -- isolated original source unit
