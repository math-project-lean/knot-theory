import Pro002V004.EndSourceParts.Part01
import Pro002V004.EndSourceParts.Part02
import Pro002V004.EndSourceParts.Part03
import Pro002V004.OriginalFixedStripNativeHessianAssembly
import Pro002V004.OriginalGlobalAndEndReferenceFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness

section
/- Original source unit: Pro002V004.OriginalEndNativeSourceNormReads -/
section
/- Original namespace unit: OriginalEndNativeSourceCoefficientReads -/
noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002V004.OriginalEndSameFrameL2Reads
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndNativeSourceCoefficientReads
universe u

/-- Actual all-rank reads of the same source's zero and first slots. The
literal first array consists of the genuine original covariant jet, and
the two maps are defined on the caller's unchanged closed SourceSet. -/
theorem actual_source_frames_supply_the_same_native_first_two_end_reads_with_supported_norm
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
    ∃ (cyl : ∀ e, E e × Time ≃ₜ ↥(endRegion e)),
      (∀ e (p : E e × Time), ((cyl e p).val).val =
        endMap e (p.1.val, ⟨p.2.val, lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)) ∧
      (∀ e (p : E e × Time), readTime e (cyl e p).val = p.2.val) ∧
      (∀ e, let j : E e × Time → P := fun p => (cyl e p).val
        MeasurableEmbedding j ∧ Measure.map j (μCyl e) = S.measure.restrict (endRegion e) ∧
          Measure.comap j S.measure = μCyl e) ∧
      ∀ (e : Bool) (z₀ : Circle),
        let pos := fun t : Time =>
          (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ : ↥Completion.PositiveTime)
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
        ∃ (read0 : SX →L[ℝ] Lp SU2OneForm.RealForm 2 (μCyl e))
          (read1 : SX →L[ℝ] Lp
            (PiLp 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2)) 2 (μCyl e)),
          (∀ a : Core, (fun p => read0 (actualOriginalCoreInSourceSubmodule S 1 SX hSX a) p)
            =ᵐ[μCyl e] fun p => actualEndRankOneCoefficients S.bundle e (ν : ℝ) z₀
              a.val.val (p.1,pos p.2)) ∧
          (∀ a : Core, (fun p => read1 (actualOriginalCoreInSourceSubmodule S 1 SX hSX a) p)
            =ᵐ[μCyl e] first a) ∧
          (∀ x : SX,
            (∀ᵐ q ∂S.measure, q ∉ endRegion e → (x : XT) (0 : Fin 2) q = 0) →
            ‖read0 x‖ = ‖(x : XT) (0 : Fin 2)‖) ∧
          (∀ x : SX,
            (∀ j : Fin 2, ∀ᵐ q ∂S.measure, q ∉ endRegion e → (x : XT) j q = 0) →
            ‖x‖ ≤ ‖read0 x‖ + ‖read1 x‖) ∧
          (∀ (chi : P → ℝ) (M : SX →L[ℝ] SX),
            (∀ x : SX, (fun q => (M x : XT) (0 : Fin 2) q) =ᵐ[S.measure]
              fun q => chi q • (x : XT) (0 : Fin 2) q) →
            ∀ x : SX, (fun p => read0 (M x) p) =ᵐ[μCyl e]
              fun p => chi (cyl e p).val • read0 x p) := by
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
  obtain ⟨cyl,hCylinder,hTimeRead,hMeasure,hReads⟩ :=
    actual_source_frames_read_all_same_native_L2_slots_on_the_given_end
      S hFrame hGeom hν endRegion readTime hOpen hRegion hTime
  refine ⟨cyl,hCylinder,hTimeRead,hMeasure,?_⟩
  intro e z₀ pos first
  obtain ⟨point0,R0,hLiteral0,_hMeas0,hR0,_hBound0⟩ := hReads e z₀ 1
  obtain ⟨point1,R1,hLiteral1,_hMeas1,hR1,_hBound1⟩ := hReads e z₀ 2
  let Code0 := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 1)
  let Code1 := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 2)
  let slot0 : SX →L[ℝ] Lp Code0 2 S.measure :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val) 2 S.measure) 0).comp SX.subtypeL
  let slot1 : SX →L[ℝ] Lp Code1 2 S.measure :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val) 2 S.measure) 1).comp SX.subtypeL
  let reindex : PiLp 2 (fun _ : Fin 1 → Fin 4 => SU2HilbertTrace.HilbertSU2) ≃ₗᵢ[ℝ]
      SU2OneForm.RealForm :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ SU2HilbertTrace.HilbertSU2
      (Equiv.funUnique (Fin 1) (Fin 4))
  let read0 : SX →L[ℝ] Lp SU2OneForm.RealForm 2 (μCyl e) :=
    (reindex.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 (μCyl e)).comp
      (R0.comp slot0)
  let read1 := R1.comp slot1
  have hMP : MeasurePreserving (fun p : E e × Time => (cyl e p).val)
      (μCyl e) (S.measure.restrict (endRegion e)) :=
    ⟨(hMeasure e).1.measurable,(hMeasure e).2.1⟩
  have hPoint (p : E e × Time) (a : ASDAdjoint.CovariantTensor S.bundle 1) :
      reindex (point0 p (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (cyl e p).val ASDDomains.coefficientBasis (a (cyl e p).val))) =
      actualEndRankOneCoefficients S.bundle e (ν : ℝ) z₀ a (p.1,pos p.2) := by
    let frame := actualEndMetricFrame S e (p.1.val,pos p.2)
      (actual_boundary_cylinder_is_off_surface S.completion e (p.1,pos p.2)) z₀
    let atPoint : P → SU2OneForm.RealForm := fun q => WithLp.toLp 2 (fun i : Fin 4 =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear S.bundle e q
          (a q (fun _ : Fin 1 => frame i))))
    have hRead : reindex (point0 p (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (cyl e p).val ASDDomains.coefficientBasis (a (cyl e p).val))) =
        atPoint (cyl e p).val := by
      refine (congrArg reindex (hLiteral0 p a)).trans ?_
      apply PiLp.ext
      intro i
      rfl
    have hPointEq : (cyl e p).val = actualEndMap S.completion e (p.1,pos p.2) := by
      apply Subtype.ext
      exact hCylinder e p
    refine hRead.trans ((congrArg atPoint hPointEq).trans ?_)
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  have hRead0All (x : SX) : (fun p => read0 x p) =ᵐ[μCyl e] fun p =>
      (reindex.toLinearIsometry.comp (point0 p).toLinearIsometry) (slot0 x (cyl e p).val) := by
    have hIndex := reindex.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
      (R0 (slot0 x))
    filter_upwards [hIndex,hR0 (slot0 x)] with p hi hr
    change reindex.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 (μCyl e)
      (R0 (slot0 x)) p = _
    rw [hi,hr] <;> rfl
  have hNorm0All (x : SX)
      (hSupport : ∀ᵐ q ∂S.measure, q ∉ endRegion e → (x : XT) (0 : Fin 2) q = 0) :
      ‖read0 x‖ = ‖slot0 x‖ :=
    Pro002V004.OriginalCylinderWholeCoreNorm.same_supported_literal_end_read_has_its_full_original_norm
      S.measure (μCyl e) (endRegion e) (hOpen e).measurableSet
        (fun p => (cyl e p).val) hMP
        (fun p => reindex.toLinearIsometry.comp (point0 p).toLinearIsometry)
        (slot0 x) (read0 x) (hRead0All x) hSupport
  refine ⟨read0,read1,?_,?_,hNorm0All,?_,?_⟩
  · intro a
    let x := actualOriginalCoreInSourceSubmodule S 1 SX hSX a
    have hCore := hMP.quasiMeasurePreserving.ae
      (ae_restrict_of_ae (a.val.property.2 (0 : Fin 2)).coeFn_toLp)
    have hIndex := reindex.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
      (R0 (slot0 x))
    filter_upwards [hIndex,hR0 (slot0 x),hCore] with p hi hr hj
    change read0 x p = _
    change (slot0 x) (cyl e p).val =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0
          (cyl e p).val at hj
    change reindex.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 (μCyl e)
      (R0 (slot0 x)) p = _
    rw [hi,hr,hj]
    exact (congrArg (fun v : Code0 => reindex (point0 p v))
      (actual_original_native_zero_jet_readout S 1 a.val.val (cyl e p).val)).trans
        (hPoint p a.val.val)
  · intro a
    let x := actualOriginalCoreInSourceSubmodule S 1 SX hSX a
    let T := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 1
    have hT (q : P) w : T q w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val a.val.val 1 q w :=
      congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
        S.metricData.metric S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 1 q) w
    have hNative : (fun q => slot1 x q) =ᵐ[S.measure] fun q =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          q ASDDomains.coefficientBasis (T q) := by
      filter_upwards [(a.val.property.2 (1 : Fin 2)).coeFn_toLp] with q hq
      exact hq.trans (same_first_tensor_read_is_the_original_first_jet S a.val.val T hT q).symm
    have hCore := hMP.quasiMeasurePreserving.ae (ae_restrict_of_ae hNative)
    filter_upwards [hR1 (slot1 x),hCore] with p hr hj
    change R1 (slot1 x) p = first a p
    refine hr.trans ((congrArg (point1 p) hj).trans ?_)
    refine (hLiteral1 p T).trans ?_
    let frame := actualEndMetricFrame S e (p.1.val,pos p.2)
      (actual_boundary_cylinder_is_off_surface S.completion e (p.1,pos p.2)) z₀
    let atPoint : P → PiLp 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2) :=
      fun q => WithLp.toLp 2 (fun α =>
        AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear S.bundle e q
            (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val a.val.val 1 q (fun j => frame (α j)))))
    have hPointEq : (cyl e p).val = actualEndMap S.completion e (p.1,pos p.2) := by
      apply Subtype.ext
      exact hCylinder e p
    refine Eq.trans (b := atPoint (cyl e p).val) ?_ (congrArg atPoint hPointEq)
    apply PiLp.ext
    intro α
    exact congrArg (fun v : ASDAdjoint.Fiber S.bundle (cyl e p).val =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear S.bundle e (cyl e p).val v)) (hT _ _)

  · intro x hSupport
    have hNorm0 : ‖read0 x‖ = ‖slot0 x‖ := hNorm0All x (hSupport 0)
    have hNorm1 : ‖read1 x‖ = ‖slot1 x‖ :=
      Pro002V004.OriginalCylinderWholeCoreNorm.same_supported_literal_end_read_has_its_full_original_norm
        S.measure (μCyl e) (endRegion e) (hOpen e).measurableSet
          (fun p => (cyl e p).val) hMP (fun p => (point1 p).toLinearIsometry)
          (slot1 x) (read1 x) (hR1 (slot1 x)) (hSupport 1)
    calc
      ‖x‖ = ‖(x : XT)‖ := rfl
      _ ≤ ∑ j : Fin 2, ‖(x : XT) j‖ :=
        OriginalASDRegularSourcePRO002RealizationFiniteJetBound.same_finite_native_tuple_norm_le_sum _
      _ = ‖slot0 x‖ + ‖slot1 x‖ := Fin.sum_univ_two _
      _ = ‖read0 x‖ + ‖read1 x‖ := by rw [hNorm0,hNorm1]


  · intro chi M hM x
    have hPull := hMP.quasiMeasurePreserving.ae (ae_restrict_of_ae (hM x))
    filter_upwards [hRead0All (M x),hRead0All x,hPull] with p hm hx hp
    let R := reindex.toLinearIsometry.comp (point0 p).toLinearIsometry
    change slot0 (M x) (cyl e p).val = chi (cyl e p).val • slot0 x (cyl e p).val at hp
    calc
      read0 (M x) p = R (slot0 (M x) (cyl e p).val) := hm
      _ = R (chi (cyl e p).val • slot0 x (cyl e p).val) := congrArg R hp
      _ = chi (cyl e p).val • R (slot0 x (cyl e p).val) := R.map_smul _ _
      _ = chi (cyl e p).val • read0 x p := congrArg (chi (cyl e p).val • ·) hx.symm

end Pro002V004.OriginalEndNativeSourceCoefficientReads

end
end -- isolated original source unit

/- Original source unit: Pro002V004.OriginalEndNativeCoreSupport -/
section
noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open Pro002V004.OriginalSupportedEndReadNorm
open Pro002V004.OriginalCylinderWholeCoreNorm
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Pro002V004.OriginalEndNativeCoreSupport
universe u

/-- Every original native slot of a compact end core has the original end
support. The higher slots use the genuine native vanishing-jet theorem. -/
theorem same_actual_end_native_core_keeps_all_its_original_slot_supports
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (k : ℕ),
      let XT := ASDLinearization.SourceSpace S.measure k
      let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint k
    ∀ (SX : Submodule ℝ XT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint k)
      (U : Set P) (a : Core),
      (∀ q : P, q ∉ U → a.val.val q = 0) →
      ∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ U →
        ((actualOriginalCoreInSourceSubmodule S k SX hSX a : SX) : XT) j q = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro k XT Core SX hSX U a hZero j
  have hJets := same_supported_native_tensor_keeps_all_its_original_jet_supports
    S hGeom 1 a.val.val a.val.property.1 U hZero
  filter_upwards [hJets,(a.val.property.2 j).coeFn_toLp] with q hq hCore
  intro hOutside
  exact hCore.trans (hq hOutside j.val)

/-- The entire finite parameterization of actual native end cores retains
all original slot supports, with no choice of a larger support set. -/
theorem same_actual_finite_native_core_sum_keeps_all_original_end_slot_supports
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (k : ℕ),
      let XT := ASDLinearization.SourceSpace S.measure k
      let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint k
    ∀ (SX : Submodule ℝ XT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint k)
      (U : Set P) (I : Type*) (native : I → SX) (a : I → Core),
      (∀ i, native i = actualOriginalCoreInSourceSubmodule S k SX hSX (a i)) →
      (∀ i q, q ∉ U → (a i).val.val q = 0) →
      ∀ c : I →₀ ℝ, ∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ U →
        ((Finsupp.linearCombination ℝ native c : SX) : XT) j q = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro k XT Core SX hSX U I native a hNative hZero c j
  let slot : SX →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 j.val) 2 S.measure :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun l : Fin (k+1) => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 l.val) 2 S.measure) j).comp SX.subtypeL
  have hSupport (i : I) : ∀ᵐ q ∂S.measure, q ∉ U → slot (native i) q = 0 := by
    rw [hNative i]
    exact same_actual_end_native_core_keeps_all_its_original_slot_supports
      S hGeom k SX hSX U (a i) (hZero i) j
  have hSlot : slot (Finsupp.linearCombination ℝ native c) =
      Finsupp.linearCombination ℝ (fun i => slot (native i)) c := by
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  change ∀ᵐ q ∂S.measure, q ∉ U → slot (Finsupp.linearCombination ℝ native c) q = 0
  rw [hSlot]
  exact same_finite_native_L2_sum_keeps_its_common_original_end_support
    S.measure U (fun i => slot (native i)) hSupport c


/-- Support in the same measurable original end survives bounded dense
extension. The proof uses the kernel of multiplication by the complement
indicator, so it makes no choice of point values for general L2 classes. -/
theorem same_dense_native_return_keeps_the_original_end_support
    {P E X G I : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (mu : Measure P) (U : Set P) (hU : MeasurableSet U)
    (generator : I → G) (hDense : DenseRange (Finsupp.linearCombination ℝ generator))
    (R : G →L[ℝ] X) (slot : X →L[ℝ] Lp E 2 mu)
    (hCore : ∀ i, ∀ᵐ q ∂mu, q ∉ U → slot (R (generator i)) q = 0) :
    ∀ v : G, ∀ᵐ q ∂mu, q ∉ U → slot (R v) q = 0 := by
  classical
  let a : P → ℝ := Uᶜ.indicator (fun _ => 1)
  have hMeas : AEStronglyMeasurable a mu :=
    (measurable_const.indicator hU.compl).aestronglyMeasurable
  have hBound : ∀ᵐ q ∂mu, ‖a q‖ ≤ 1 := by
    apply Eventually.of_forall
    intro q
    by_cases hq : q ∈ Uᶜ <;> simp [a,hq]
  obtain ⟨M,hM⟩ := OriginalHalfLineContinuousGraphReads.same_bounded_scalar_has_its_literal_L2_multiplier
    (E := E) mu a hMeas 1 hBound
  let Q : G →L[ℝ] Lp E 2 mu := M.comp (slot.comp R)
  have hQCore (i : I) : Q (generator i) = 0 := by
    apply Lp.ext
    filter_upwards [hM (slot (R (generator i))),hCore i,Lp.coeFn_zero E 2 mu]
      with q hm hs hz
    change M (slot (R (generator i))) q = (0 : Lp E 2 mu) q
    change (0 : Lp E 2 mu) q = (0 : E) at hz
    rw [hm,hz]
    by_cases hq : q ∈ U
    · simp only [a,Set.indicator_of_notMem (show q ∉ Uᶜ from fun h => h hq),zero_smul]
    · rw [hs hq,smul_zero]
  have hQ (v : G) : Q v = 0 := by
    have hClosed : IsClosed {v : G | Q v = 0} := isClosed_eq Q.continuous continuous_const
    have hRange : Set.range (Finsupp.linearCombination ℝ generator) ⊆ {v : G | Q v = 0} := by
      rintro _ ⟨c,rfl⟩
      change Q (Finsupp.linearCombination ℝ generator c) = 0
      simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
        hQCore,smul_zero,Finset.sum_const_zero]
    exact closure_minimal hRange hClosed (hDense v)
  intro v
  have hClass : M (slot (R v)) = 0 := hQ v
  filter_upwards [hM (slot (R v)),Lp.coeFn_zero E 2 mu] with q hm hz
  intro hq
  rw [hClass,hz] at hm
  have hOne : a q = 1 := Set.indicator_of_mem hq (fun _ => 1)
  rw [hOne,one_smul] at hm
  exact hm.symm

end Pro002V004.OriginalEndNativeCoreSupport

end
end -- isolated original source unit

/- Original source unit: Pro002V004.OriginalCylinderLiteralTensorProfiles -/
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology BigOperators ContDiff
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalHalfLineLinearProfile
open KnotHolonomy.ProofExecution20261021
open Task0606TimeConvolution Task0606GenericRegularity Task0606MollifiedGraph
open Pro002V004.OriginalCylinderWholeCoreNorm
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Pro002V004.OriginalCylinderLiteralTensorProfiles

/-- The full profile of a literal compact end tensor is its original
scalar L2 tensor. The equality includes the same zero extension before
the physical end and does not evaluate an arbitrary class at a time. -/
theorem same_literal_end_product_has_the_original_full_tensor_profile
    {B E : Type} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (mu : Measure B) [SFinite mu] [IsSeparable mu]
    (eta : ℝ → ℝ) (hEta : MemLp eta 2 (volume : Measure ℝ))
    (hZero : ∀ t, t ≤ 1 → eta t = 0)
    (z : Lp E 2 mu) (f : Lp E 2 (mu.prod halfTimeMeasure))
    (hRead : (fun p => f p) =ᵐ[mu.prod halfTimeMeasure]
      fun p => eta p.2.val • z p.1) :
    fullCylinderLinearProfile f =
      sameScalarTensorL (volume : Measure ℝ) (hEta.toLp eta) z := by
  let F : B × HalfTime → E := fun p => eta p.2.val • z p.1
  have hExtended : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), ∀ᵐ b ∂mu,
      literalZeroExtension f (b,t) = literalZeroExtension F (b,t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := mu)).quasiMeasurePreserving.ae
        (same_halfline_ae_read_has_the_same_literal_zero_extension hRead))
  have hPoint (b : B) (t : ℝ) : literalZeroExtension F (b,t) = eta t • z b := by
    by_cases ht : 1 < t
    · simp only [literalZeroExtension,dif_pos ht,F]
    · simp only [literalZeroExtension,dif_neg ht,hZero t (le_of_not_gt ht),zero_smul]
  apply Lp.ext
  filter_upwards [fullCylinderLinearProfile_coefficients f,hExtended,
    same_scalar_tensor_has_its_literal_coefficients (volume : Measure ℝ) (hEta.toLp eta) z,
    hEta.coeFn_toLp] with t ht he hTensor hEtaAt
  rw [hTensor,hEtaAt]
  apply Lp.ext
  filter_upwards [ht,he,Lp.coeFn_smul (eta t) z] with b hb he hbsmul
  rw [hb,he,hPoint,hbsmul,Pi.smul_apply]

/-- The exact temporal and spatial products of an original native first
array have precisely their sum of full time tensors. This retains both
terms before the uniform whole-core estimate. -/
theorem same_literal_two_end_products_have_their_original_full_tensor_profile
    {B E : Type} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (mu : Measure B) [SFinite mu] [IsSeparable mu]
    (eta0 eta1 : ℝ → ℝ)
    (hEta0 : MemLp eta0 2 (volume : Measure ℝ))
    (hEta1 : MemLp eta1 2 (volume : Measure ℝ))
    (hZero0 : ∀ t, t ≤ 1 → eta0 t = 0)
    (hZero1 : ∀ t, t ≤ 1 → eta1 t = 0)
    (z0 z1 : Lp E 2 mu) (f : Lp E 2 (mu.prod halfTimeMeasure))
    (hRead : (fun p => f p) =ᵐ[mu.prod halfTimeMeasure]
      fun p => eta0 p.2.val • z0 p.1 + eta1 p.2.val • z1 p.1) :
    fullCylinderLinearProfile f =
      sameScalarTensorL (volume : Measure ℝ) (hEta0.toLp eta0) z0 +
        sameScalarTensorL (volume : Measure ℝ) (hEta1.toLp eta1) z1 := by
  let F : B × HalfTime → E := fun p =>
    eta0 p.2.val • z0 p.1 + eta1 p.2.val • z1 p.1
  let R0 := sameScalarTensorL (volume : Measure ℝ) (hEta0.toLp eta0) z0
  let R1 := sameScalarTensorL (volume : Measure ℝ) (hEta1.toLp eta1) z1
  have hExtended : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), ∀ᵐ b ∂mu,
      literalZeroExtension f (b,t) = literalZeroExtension F (b,t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := mu)).quasiMeasurePreserving.ae
        (same_halfline_ae_read_has_the_same_literal_zero_extension hRead))
  have hPoint (b : B) (t : ℝ) :
      literalZeroExtension F (b,t) = eta0 t • z0 b + eta1 t • z1 b := by
    by_cases ht : 1 < t
    · simp only [literalZeroExtension,dif_pos ht,F]
    · simp only [literalZeroExtension,dif_neg ht,hZero0 t (le_of_not_gt ht),
        hZero1 t (le_of_not_gt ht),zero_smul,add_zero]
  apply Lp.ext
  filter_upwards [fullCylinderLinearProfile_coefficients f,hExtended,
    same_scalar_tensor_has_its_literal_coefficients (volume : Measure ℝ) (hEta0.toLp eta0) z0,
    same_scalar_tensor_has_its_literal_coefficients (volume : Measure ℝ) (hEta1.toLp eta1) z1,
    hEta0.coeFn_toLp,hEta1.coeFn_toLp,Lp.coeFn_add R0 R1]
      with t ht he hT0 hT1 hE0 hE1 hAdd
  change fullCylinderLinearProfile f t = (R0+R1) t
  rw [hAdd]
  change fullCylinderLinearProfile f t = R0 t + R1 t
  change R0 t = (hEta0.toLp eta0) t • z0 at hT0
  change R1 t = (hEta1.toLp eta1) t • z1 at hT1
  rw [hT0,hT1,hE0,hE1]
  apply Lp.ext
  filter_upwards [ht,he,Lp.coeFn_add (eta0 t • z0) (eta1 t • z1),
    Lp.coeFn_smul (eta0 t) z0,Lp.coeFn_smul (eta1 t) z1] with b hb he hAddb h0 h1
  rw [hb,he,hPoint,hAddb]
  simp only [Pi.add_apply,h0,h1,Pi.smul_apply]

/-- A literal bounded time multiplier commutes with every original scalar
L2 tensor. This identity is linear before taking whole finite sums. -/
theorem same_literal_time_multiplier_keeps_the_same_scalar_tensor
    {T V : Type*} [MeasurableSpace T]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tau : Measure T) (rho : T → ℝ)
    (M : Lp V 2 tau →L[ℝ] Lp V 2 tau)
    (hM : ∀ f, (fun t => M f t) =ᵐ[tau] fun t => rho t • f t)
    (eta eta0 : Lp ℝ 2 tau)
    (hEta : (fun t => eta t) =ᵐ[tau] fun t => rho t * eta0 t)
    (v : V) :
    M (sameScalarTensorL tau eta0 v) = sameScalarTensorL tau eta v := by
  apply Lp.ext
  filter_upwards [hM (sameScalarTensorL tau eta0 v),hEta,
    same_scalar_tensor_has_its_literal_coefficients tau eta0 v,
    same_scalar_tensor_has_its_literal_coefficients tau eta v] with t hMAt hEtaAt h0 h1
  rw [hMAt,h0,h1,hEtaAt,mul_smul]

/-- Specializing the generic scalar tensor to the pinned compact Schwartz
test gives definitionally the original cylinder test tensor. -/
theorem same_scalar_tensor_of_a_Schwartz_test_is_the_original_cylinder_test
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (phi : SchwartzMap ℝ ℝ) (v : H) :
    sameScalarTensorL (volume : Measure ℝ) (phi.toLp 2 volume) v =
      testTensor H phi v := rfl


/-- Literal native value and first-array formulas pass to the same full
cylinder profiles through their actual boundary coefficient operators.
The two input equalities may be obtained on smooth native cores, while
the output lives entirely in the original L2 equivalence classes. -/
theorem same_literal_native_rows_have_their_exact_full_tensor_profiles
    {B E V : Type} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    (mu : Measure B) [SFinite mu] [IsSeparable mu]
    (eta deta : ℝ → ℝ)
    (hEta : MemLp eta 2 (volume : Measure ℝ))
    (hDeta : MemLp deta 2 (volume : Measure ℝ))
    (hZero : ∀ t, t ≤ 1 → eta t = 0)
    (hDZero : ∀ t, t ≤ 1 → deta t = 0)
    (Sgn : E →L[ℝ] E) (Tread : E →L[ℝ] V)
    (u : Lp E 2 mu) (du : Lp V 2 mu)
    (f : B → E) (g : B → V)
    (hU : (fun b => u b) =ᵐ[mu] f)
    (hDU : (fun b => du b) =ᵐ[mu] g)
    (r0 : Lp E 2 (mu.prod halfTimeMeasure))
    (r1 : Lp V 2 (mu.prod halfTimeMeasure))
    (hRead0 : (fun p => r0 p) =ᵐ[mu.prod halfTimeMeasure]
      fun p => eta p.2.val • Sgn (f p.1))
    (hRead1 : (fun p => r1 p) =ᵐ[mu.prod halfTimeMeasure]
      fun p => deta p.2.val • Tread (f p.1) + eta p.2.val • g p.1) :
    fullCylinderLinearProfile r0 =
      (Sgn.compLpL 2 mu).compLpL 2 (volume : Measure ℝ)
        (sameScalarTensorL (volume : Measure ℝ) (hEta.toLp eta) u) ∧
    fullCylinderLinearProfile r1 =
      (Tread.compLpL 2 mu).compLpL 2 (volume : Measure ℝ)
        (sameScalarTensorL (volume : Measure ℝ) (hDeta.toLp deta) u) +
      sameScalarTensorL (volume : Measure ℝ) (hEta.toLp eta) du := by
  have hSigned : (fun b => Sgn.compLpL 2 mu u b) =ᵐ[mu]
      fun b => Sgn (f b) := by
    filter_upwards [Sgn.coeFn_compLpL u,hU] with b hS hF
    rw [hS,hF]
  have hTime : (fun b => Tread.compLpL 2 mu u b) =ᵐ[mu]
      fun b => Tread (f b) := by
    filter_upwards [Tread.coeFn_compLpL u,hU] with b hT hF
    rw [hT,hF]
  have hSignedProd : ∀ᵐ p ∂mu.prod halfTimeMeasure,
      Sgn.compLpL 2 mu u p.1 = Sgn (f p.1) :=
    Measure.quasiMeasurePreserving_fst.ae hSigned
  have hTimeProd : ∀ᵐ p ∂mu.prod halfTimeMeasure,
      Tread.compLpL 2 mu u p.1 = Tread (f p.1) :=
    Measure.quasiMeasurePreserving_fst.ae hTime
  have hDUProd : ∀ᵐ p ∂mu.prod halfTimeMeasure, du p.1 = g p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hDU
  have h0 : (fun p => r0 p) =ᵐ[mu.prod halfTimeMeasure]
      fun p => eta p.2.val • Sgn.compLpL 2 mu u p.1 := by
    filter_upwards [hRead0,hSignedProd] with p hR hS
    rw [hR,hS]
  have h1 : (fun p => r1 p) =ᵐ[mu.prod halfTimeMeasure]
      fun p => deta p.2.val • Tread.compLpL 2 mu u p.1 + eta p.2.val • du p.1 := by
    filter_upwards [hRead1,hTimeProd,hDUProd] with p hR hT hD
    rw [hR,hT,hD]
  constructor
  · rw [same_literal_end_product_has_the_original_full_tensor_profile
      mu eta hEta hZero (Sgn.compLpL 2 mu u) r0 h0,
      same_scalar_tensor_commutes_with_the_given_bounded_linear_read]
  · rw [same_literal_two_end_products_have_their_original_full_tensor_profile
      mu deta eta hDeta hEta hDZero hZero (Tread.compLpL 2 mu u) du r1 h1,
      same_scalar_tensor_commutes_with_the_given_bounded_linear_read]


/-- The full zero-extension profile commutes with the same literal time
multiplier and a fixed bounded boundary coefficient operator. This is an
AE identity on the product measure, including the pre-end zero region. -/
theorem same_full_profile_commutes_with_the_literal_boundary_and_time_read
    {B E V : Type} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    (mu : Measure B) [SFinite mu] [IsSeparable mu]
    (rho : ℝ → ℝ) (S : E →L[ℝ] V)
    (M : Lp (Lp V 2 mu) 2 (volume : Measure ℝ) →L[ℝ]
      Lp (Lp V 2 mu) 2 (volume : Measure ℝ))
    (hM : ∀ u, (fun t => M u t) =ᵐ[(volume : Measure ℝ)] fun t => rho t • u t)
    (f : Lp E 2 (mu.prod halfTimeMeasure))
    (g : Lp V 2 (mu.prod halfTimeMeasure))
    (hRead : (fun p => g p) =ᵐ[mu.prod halfTimeMeasure]
      fun p => rho p.2.val • S (f p)) :
    fullCylinderLinearProfile g =
      M ((S.compLpL 2 mu).compLpL 2 (volume : Measure ℝ) (fullCylinderLinearProfile f)) := by
  let F : B × HalfTime → V := fun p => rho p.2.val • S (f p)
  have hExtended : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), ∀ᵐ b ∂mu,
      literalZeroExtension g (b,t) = literalZeroExtension F (b,t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := mu)).quasiMeasurePreserving.ae
        (same_halfline_ae_read_has_the_same_literal_zero_extension hRead))
  have hPoint (b : B) (t : ℝ) :
      literalZeroExtension F (b,t) = rho t • S (literalZeroExtension f (b,t)) := by
    by_cases ht : 1 < t
    · simp only [literalZeroExtension,dif_pos ht,F]
    · simp only [literalZeroExtension,dif_neg ht,map_zero,smul_zero]
  let SL := S.compLpL 2 mu
  let U := fullCylinderLinearProfile f
  let SU := SL.compLpL 2 (volume : Measure ℝ) U
  apply Lp.ext
  filter_upwards [fullCylinderLinearProfile_coefficients g,
    fullCylinderLinearProfile_coefficients f,hExtended,hM SU,SL.coeFn_compLpL U]
      with t hg hf he hm hs
  change fullCylinderLinearProfile g t = M SU t
  rw [hm,hs]
  apply Lp.ext
  filter_upwards [hg,hf,he,Lp.coeFn_smul (rho t) (SL (U t)),S.coeFn_compLpL (U t)]
      with b hgb hfb heb hsmul hS
  change (SL (U t)) b = S ((fullCylinderLinearProfile f t) b) at hS
  rw [hsmul,Pi.smul_apply,hS,hfb]
  exact hgb.trans (heb.trans (hPoint b t))

/-- The unchanged full profile is fixed by the literal time multiplier
whenever the corresponding original halfline coefficient is fixed. -/
theorem same_absorbed_halfline_cutoff_fixes_the_original_full_profile
    {B E : Type} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (mu : Measure B) [SFinite mu] [IsSeparable mu]
    (rho : ℝ → ℝ)
    (M : Lp (Lp E 2 mu) 2 (volume : Measure ℝ) →L[ℝ]
      Lp (Lp E 2 mu) 2 (volume : Measure ℝ))
    (hM : ∀ u, (fun t => M u t) =ᵐ[(volume : Measure ℝ)] fun t => rho t • u t)
    (f : Lp E 2 (mu.prod halfTimeMeasure))
    (hFix : ∀ᵐ p ∂mu.prod halfTimeMeasure, rho p.2.val • f p = f p) :
    M (fullCylinderLinearProfile f) = fullCylinderLinearProfile f := by
  have h := same_full_profile_commutes_with_the_literal_boundary_and_time_read
    mu rho (ContinuousLinearMap.id ℝ E) M hM f f (by
      filter_upwards [hFix] with p hp
      exact hp.symm)
  have hId : ((ContinuousLinearMap.id ℝ E).compLpL 2 mu).compLpL 2 (volume : Measure ℝ)
      (fullCylinderLinearProfile f) = fullCylinderLinearProfile f := by
    apply Lp.ext
    filter_upwards [((ContinuousLinearMap.id ℝ E).compLpL 2 mu).coeFn_compLpL (fullCylinderLinearProfile f)] with t ht
    rw [ht]
    apply Lp.ext
    exact (ContinuousLinearMap.id ℝ E).coeFn_compLpL (fullCylinderLinearProfile f t)
  rw [hId] at h
  exact h.symm

/-- Literal annihilation on the actual halfline coefficients survives the
same full zero-extension profile. -/
theorem same_annihilated_halfline_coefficient_has_zero_full_time_product
    {B E : Type} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (mu : Measure B) [SFinite mu] [IsSeparable mu]
    (rho : ℝ → ℝ)
    (M : Lp (Lp E 2 mu) 2 (volume : Measure ℝ) →L[ℝ]
      Lp (Lp E 2 mu) 2 (volume : Measure ℝ))
    (hM : ∀ u, (fun t => M u t) =ᵐ[(volume : Measure ℝ)] fun t => rho t • u t)
    (f : Lp E 2 (mu.prod halfTimeMeasure))
    (hZero : ∀ᵐ p ∂mu.prod halfTimeMeasure, rho p.2.val • f p = 0) :
    M (fullCylinderLinearProfile f) = 0 := by
  have hRead : (fun p => (0 : Lp E 2 (mu.prod halfTimeMeasure)) p) =ᵐ[mu.prod halfTimeMeasure]
      fun p => rho p.2.val • (ContinuousLinearMap.id ℝ E) (f p) := by
    filter_upwards [Lp.coeFn_zero E 2 (mu.prod halfTimeMeasure),hZero] with p hp hz
    exact hp.trans hz.symm
  have h := same_full_profile_commutes_with_the_literal_boundary_and_time_read
    mu rho (ContinuousLinearMap.id ℝ E) M hM f 0 hRead
  have hId : ((ContinuousLinearMap.id ℝ E).compLpL 2 mu).compLpL 2 (volume : Measure ℝ)
      (fullCylinderLinearProfile f) = fullCylinderLinearProfile f := by
    apply Lp.ext
    filter_upwards [((ContinuousLinearMap.id ℝ E).compLpL 2 mu).coeFn_compLpL (fullCylinderLinearProfile f)] with t ht
    rw [ht]
    apply Lp.ext
    exact (ContinuousLinearMap.id ℝ E).coeFn_compLpL (fullCylinderLinearProfile f t)
  rw [map_zero,hId] at h
  exact h.symm

/-- The actual involutive coefficient sign and the one retained time
cutoff cancel on every profile fixed by that cutoff. This is the algebra
used in the original native return-entrance roundtrip. -/
theorem same_involutive_sign_and_absorbed_time_cutoff_cancel
    {T H : Type*} [MeasurableSpace T]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (tau : Measure T) (rho : T → ℝ) (S : H →L[ℝ] H)
    (hS : ∀ v, S (S v) = v)
    (M : Lp H 2 tau →L[ℝ] Lp H 2 tau)
    (hM : ∀ u, (fun t => M u t) =ᵐ[tau] fun t => rho t • u t)
    (f : Lp H 2 tau) (hFix : M f = f) :
    S.compLpL 2 tau (M (M (S.compLpL 2 tau f))) = f := by
  let ST := S.compLpL 2 tau
  have hComm (u : Lp H 2 tau) : ST (M u) = M (ST u) := by
    apply Lp.ext
    filter_upwards [S.coeFn_compLpL (M u),hM u,hM (ST u),S.coeFn_compLpL u]
      with t h0 h1 h2 h3
    rw [h0,h1,h2,h3,map_smul]
  have hInv (u : Lp H 2 tau) : ST (ST u) = u := by
    apply Lp.ext
    filter_upwards [S.coeFn_compLpL (ST u),S.coeFn_compLpL u] with t h0 h1
    rw [h0,h1,hS]
  change ST (M (M (ST f))) = f
  calc
    ST (M (M (ST f))) = M (ST (M (ST f))) := hComm _
    _ = M (M (ST (ST f))) := congrArg M (hComm _)
    _ = M (M f) := congrArg (fun u => M (M u)) (hInv f)
    _ = f := by rw [hFix,hFix]

end Pro002V004.OriginalCylinderLiteralTensorProfiles

end
end -- isolated original source unit

/- Original source unit: Pro002V004.OriginalCylinderFiniteTensorReturn -/
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology BigOperators ContDiff
open Pro002V004.OriginalCylinderWholeCoreNorm
open Pro002V004.OriginalCylinderWholeCoreReturnBound
open Pro002V004.OriginalCylinderLiteralTensorProfiles
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000

namespace Pro002V004.OriginalCylinderFiniteTensorReturn

theorem same_linear_isometry_keeps_the_original_time_L2_norm
    {T H V : Type*} [MeasurableSpace T]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tau : Measure T) (S : H →ₗᵢ[ℝ] V) (u : Lp H 2 tau) :
    ‖S.toContinuousLinearMap.compLpL 2 tau u‖ = ‖u‖ := by
  have hPoint : ∀ᵐ t ∂tau,
      ‖S.toContinuousLinearMap.compLpL 2 tau u t‖ = ‖u t‖ := by
    filter_upwards [S.toContinuousLinearMap.coeFn_compLpL u] with t ht
    rw [ht]
    exact S.norm_map (u t)
  exact le_antisymm
    (Lp.norm_le_norm_of_ae_le (hPoint.mono (fun _ ht => ht.le)))
    (Lp.norm_le_norm_of_ae_le (hPoint.mono (fun _ ht => ht.ge)))

/-- The literal derivative of one temporal product has exactly its two
original time-multiplier terms as an L2 tensor. -/
theorem same_literal_temporal_product_derivative_keeps_both_original_terms
    {T H : Type*} [MeasurableSpace T]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (tau : Measure T) (rho rhod : T → ℝ)
    (M0 M1 : Lp H 2 tau →L[ℝ] Lp H 2 tau)
    (hM0 : ∀ f, (fun t => M0 f t) =ᵐ[tau] fun t => rho t • f t)
    (hM1 : ∀ f, (fun t => M1 f t) =ᵐ[tau] fun t => rhod t • f t)
    (phi dphi deta : Lp ℝ 2 tau)
    (hDeta : (fun t => deta t) =ᵐ[tau] fun t => rhod t * phi t + rho t * dphi t)
    (v : H) :
    sameScalarTensorL tau deta v =
      M1 (sameScalarTensorL tau phi v) + M0 (sameScalarTensorL tau dphi v) := by
  apply Lp.ext
  filter_upwards [hM1 (sameScalarTensorL tau phi v),
    hM0 (sameScalarTensorL tau dphi v),hDeta,
    same_scalar_tensor_has_its_literal_coefficients tau phi v,
    same_scalar_tensor_has_its_literal_coefficients tau dphi v,
    same_scalar_tensor_has_its_literal_coefficients tau deta v,
    Lp.coeFn_add (M1 (sameScalarTensorL tau phi v))
      (M0 (sameScalarTensorL tau dphi v))] with t hm1 hm0 hd hp hdp hdt hadd
  rw [hdt,hd,hadd,Pi.add_apply,hm1,hm0,hp,hdp,add_smul,mul_smul,mul_smul]

/-- The entire finite cylinder tensor sum returns with one original native
source norm bound. The hypotheses are the literal native row identities
and actual cutoff multipliers; no bound on the native return is assumed. -/
theorem same_literal_cylinder_tensor_rows_have_one_uniform_native_return_bound
    {T H V X I : Type*} [MeasurableSpace T]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (tau : Measure T) (G : Submodule ℝ (H × H))
    (Sgn : H →ₗᵢ[ℝ] H) (Tread : H →L[ℝ] V) (D : G →L[ℝ] V)
    (r0 : X →L[ℝ] Lp H 2 tau) (r1 : X →L[ℝ] Lp V 2 tau)
    (rho rhod : T → ℝ) (Cderiv : ℝ) (hCderiv : 0 ≤ Cderiv)
    (hRho : ∀ᵐ t ∂tau, ‖rho t‖ ≤ 1)
    (hRhod : ∀ᵐ t ∂tau, ‖rhod t‖ ≤ Cderiv)
    (M0 M1 : Lp H 2 tau →L[ℝ] Lp H 2 tau)
    (hM0 : ∀ f, (fun t => M0 f t) =ᵐ[tau] fun t => rho t • f t)
    (hM1 : ∀ f, (fun t => M1 f t) =ᵐ[tau] fun t => rhod t • f t)
    (phi dphi eta deta : I → Lp ℝ 2 tau)
    (hEta : ∀ i, (fun t => eta i t) =ᵐ[tau] fun t => rho t * phi i t)
    (hDeta : ∀ i, (fun t => deta i t) =ᵐ[tau]
      fun t => rhod t * phi i t + rho t * dphi i t)
    (c : I → G) (native : I → X)
    (hNative0 : ∀ i, r0 (native i) =
      Sgn.toContinuousLinearMap.compLpL 2 tau (sameScalarTensorL tau (eta i) (c i).val.1))
    (hNative1 : ∀ i, r1 (native i) =
      Tread.compLpL 2 tau (sameScalarTensorL tau (deta i) (c i).val.1) +
        sameScalarTensorL tau (eta i) (D (c i)))
    (s : Finset I) (a : I → ℝ)
    (hNativeNorm : ‖∑ i ∈ s, a i • native i‖ ≤
      ‖r0 (∑ i ∈ s, a i • native i)‖ + ‖r1 (∑ i ∈ s, a i • native i)‖) :
    let w : Lp H 2 tau × Lp H 2 tau × Lp H 2 tau :=
      (∑ i ∈ s, a i • sameScalarTensorL tau (phi i) (c i).val.1,
        ∑ i ∈ s, a i • sameScalarTensorL tau (dphi i) (c i).val.1,
        ∑ i ∈ s, a i • sameScalarTensorL tau (phi i) (c i).val.2)
    0 < 1 + ‖Tread‖ * (Cderiv + 1) + 2 * ‖D‖ ∧
      ‖∑ i ∈ s, a i • native i‖ ≤
        (1 + ‖Tread‖ * (Cderiv + 1) + 2 * ‖D‖) * ‖w‖ := by
  intro w
  let n : X := ∑ i ∈ s, a i • native i
  let u := w.1
  let du := w.2.1
  let b := w.2.2
  let eu : Lp H 2 tau := ∑ i ∈ s, a i • sameScalarTensorL tau (eta i) (c i).val.1
  let eb : Lp H 2 tau := ∑ i ∈ s, a i • sameScalarTensorL tau (eta i) (c i).val.2
  let et : Lp H 2 tau := ∑ i ∈ s, a i • sameScalarTensorL tau (deta i) (c i).val.1
  let spatial : Lp V 2 tau := ∑ i ∈ s, a i • sameScalarTensorL tau (eta i) (D (c i))
  have hTensorEta (i : I) (v : H) :
      M0 (sameScalarTensorL tau (phi i) v) = sameScalarTensorL tau (eta i) v :=
    same_literal_time_multiplier_keeps_the_same_scalar_tensor
      tau rho M0 hM0 (eta i) (phi i) (hEta i) v
  have hTensorDeta (i : I) (v : H) : sameScalarTensorL tau (deta i) v =
      M1 (sameScalarTensorL tau (phi i) v) + M0 (sameScalarTensorL tau (dphi i) v) :=
    same_literal_temporal_product_derivative_keeps_both_original_terms
      tau rho rhod M0 M1 hM0 hM1 (phi i) (dphi i) (deta i) (hDeta i) v
  have hEU : M0 u = eu := by
    dsimp only [u,w,eu]
    simp only [map_sum,map_smul,hTensorEta]
  have hEB : M0 b = eb := by
    dsimp only [b,w,eb]
    simp only [map_sum,map_smul,hTensorEta]
  have hET : et = M1 u + M0 du := by
    dsimp only [et,u,du,w]
    simp only [hTensorDeta,smul_add,Finset.sum_add_distrib,map_sum,map_smul]
  have hRead0 : r0 n = Sgn.toContinuousLinearMap.compLpL 2 tau eu := by
    dsimp only [n,eu]
    simp only [map_sum,map_smul,hNative0]
  have hRead1 : r1 n = Tread.compLpL 2 tau et + spatial := by
    dsimp only [n,et,spatial]
    simp only [map_sum,map_smul,hNative1,smul_add,Finset.sum_add_distrib]
  have hM0Bound (f : Lp H 2 tau) : ‖M0 f‖ ≤ ‖f‖ := by
    simpa only [one_mul] using
      same_literal_bounded_scalar_controls_the_whole_original_L2_profile
        tau rho 1 hRho f (M0 f) (hM0 f)
  have hM1Bound (f : Lp H 2 tau) : ‖M1 f‖ ≤ Cderiv * ‖f‖ :=
    same_literal_bounded_scalar_controls_the_whole_original_L2_profile
      tau rhod Cderiv hRhod f (M1 f) (hM1 f)
  have hEu : ‖eu‖ ≤ ‖u‖ := by rw [← hEU]; exact hM0Bound u
  have hEb : ‖eb‖ ≤ ‖b‖ := by rw [← hEB]; exact hM0Bound b
  have hEt : ‖et‖ ≤ Cderiv * ‖u‖ + ‖du‖ := by
    rw [hET]
    exact (norm_add_le _ _).trans (add_le_add (hM1Bound u) (hM0Bound du))
  have hZero : ‖r0 n‖ ≤ ‖u‖ := by
    rw [hRead0,same_linear_isometry_keeps_the_original_time_L2_norm]
    exact hEu
  have hSpatial : ‖spatial‖ ≤ ‖D‖ * (‖u‖ + ‖b‖) :=
    (same_whole_finite_graph_tensor_sum_has_its_uniform_spatial_L2_bound
      tau G D s a eta c).trans
        (mul_le_mul_of_nonneg_left (add_le_add hEu hEb) (norm_nonneg D))
  have hFirst : ‖r1 n‖ ≤
      ‖Tread‖ * (Cderiv * ‖u‖ + ‖du‖) + ‖D‖ * (‖u‖ + ‖b‖) := by
    rw [hRead1]
    exact (norm_add_le _ _).trans
      (add_le_add ((Tread.norm_compLp_le _).trans
        (mul_le_mul_of_nonneg_left hEt (norm_nonneg Tread))) hSpatial)
  have hU : ‖u‖ ≤ ‖w‖ := le_max_left _ _
  have hDU : ‖du‖ ≤ ‖w‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hBU : ‖b‖ ≤ ‖w‖ := (le_max_right _ _).trans (le_max_right _ _)
  have hTimeTotal : Cderiv * ‖u‖ + ‖du‖ ≤ (Cderiv + 1) * ‖w‖ := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hU hCderiv) hDU
    nlinarith
  have hGraphTotal : ‖u‖ + ‖b‖ ≤ 2 * ‖w‖ := by linarith
  have hT := mul_le_mul_of_nonneg_left hTimeTotal (norm_nonneg Tread)
  have hD := mul_le_mul_of_nonneg_left hGraphTotal (norm_nonneg D)
  have hCoeff : 0 ≤ ‖Tread‖ * (Cderiv + 1) :=
    mul_nonneg (norm_nonneg _) (by linarith)
  have hCoeffD : 0 ≤ 2 * ‖D‖ := mul_nonneg (by norm_num) (norm_nonneg D)
  refine ⟨by linarith,?_⟩
  change ‖n‖ ≤ _
  change ‖n‖ ≤ ‖r0 n‖ + ‖r1 n‖ at hNativeNorm
  nlinarith


/-- A dense family of the given cylinder's actual compact tensors admits
one bounded return into the given complete native source. The estimate is
derived from their literal temporal and spatial rows, and the original
value read is retained on the entire cylinder by density. -/
theorem same_dense_compact_tensor_rows_return_into_the_given_complete_source
    {T H V X I : Type*} [MeasurableSpace T]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (tau : Measure T) (G : Submodule ℝ (H × H))
    (XE : ClosedSubmodule ℝ (Lp H 2 tau × Lp H 2 tau × Lp H 2 tau))
    (generator : I → XE)
    (hDense : DenseRange (Finsupp.linearCombination ℝ generator))
    (Sgn : H →ₗᵢ[ℝ] H) (Tread : H →L[ℝ] V) (D : G →L[ℝ] V)
    (r0 : X →L[ℝ] Lp H 2 tau) (r1 : X →L[ℝ] Lp V 2 tau)
    (rho rhod : T → ℝ) (Cderiv : ℝ) (hCderiv : 0 ≤ Cderiv)
    (hRho : ∀ᵐ t ∂tau, ‖rho t‖ ≤ 1)
    (hRhod : ∀ᵐ t ∂tau, ‖rhod t‖ ≤ Cderiv)
    (M0 M1 : Lp H 2 tau →L[ℝ] Lp H 2 tau)
    (hM0 : ∀ f, (fun t => M0 f t) =ᵐ[tau] fun t => rho t • f t)
    (hM1 : ∀ f, (fun t => M1 f t) =ᵐ[tau] fun t => rhod t • f t)
    (phi dphi eta deta : I → Lp ℝ 2 tau)
    (hEta : ∀ i, (fun t => eta i t) =ᵐ[tau] fun t => rho t * phi i t)
    (hDeta : ∀ i, (fun t => deta i t) =ᵐ[tau]
      fun t => rhod t * phi i t + rho t * dphi i t)
    (c : I → G) (native : I → X)
    (hGenerator : ∀ i, (generator i).val =
      (sameScalarTensorL tau (phi i) (c i).val.1,
        sameScalarTensorL tau (dphi i) (c i).val.1,
        sameScalarTensorL tau (phi i) (c i).val.2))
    (hNative0 : ∀ i, r0 (native i) =
      Sgn.toContinuousLinearMap.compLpL 2 tau (sameScalarTensorL tau (eta i) (c i).val.1))
    (hNative1 : ∀ i, r1 (native i) =
      Tread.compLpL 2 tau (sameScalarTensorL tau (deta i) (c i).val.1) +
        sameScalarTensorL tau (eta i) (D (c i)))
    (hNativeNorm : ∀ a : I →₀ ℝ,
      ‖Finsupp.linearCombination ℝ native a‖ ≤
        ‖r0 (Finsupp.linearCombination ℝ native a)‖ +
        ‖r1 (Finsupp.linearCombination ℝ native a)‖) :
    ∃ R : XE →L[ℝ] X,
      (∀ i, R (generator i) = native i) ∧
      (∀ v : XE, ‖R v‖ ≤
        (1 + ‖Tread‖ * (Cderiv + 1) + 2 * ‖D‖) * ‖v‖) ∧
      ∀ v : XE, r0 (R v) = Sgn.toContinuousLinearMap.compLpL 2 tau (M0 v.val.1) := by
  classical
  let embed : (I →₀ ℝ) →ₗ[ℝ] XE := Finsupp.linearCombination ℝ generator
  let core : (I →₀ ℝ) →ₗ[ℝ] X := Finsupp.linearCombination ℝ native
  let value : XE →L[ℝ] Lp H 2 tau :=
    (ContinuousLinearMap.fst ℝ (Lp H 2 tau) (Lp H 2 tau × Lp H 2 tau)).comp
      XE.toSubmodule.subtypeL
  let read : XE →L[ℝ] Lp H 2 tau :=
    (Sgn.toContinuousLinearMap.compLpL 2 tau).comp (M0.comp value)
  have hEmbed (a : I →₀ ℝ) : (embed a).val =
      (∑ i ∈ a.support, a i • sameScalarTensorL tau (phi i) (c i).val.1,
        ∑ i ∈ a.support, a i • sameScalarTensorL tau (dphi i) (c i).val.1,
        ∑ i ∈ a.support, a i • sameScalarTensorL tau (phi i) (c i).val.2) := by
    change XE.toSubmodule.subtypeL (Finsupp.linearCombination ℝ generator a) = _
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
    change (∑ i ∈ a.support, a i • (generator i).val) = _
    simp only [hGenerator,Prod.smul_mk,← prod_mk_sum]
  have hBound (a : I →₀ ℝ) : ‖core a‖ ≤
      (1 + ‖Tread‖ * (Cderiv + 1) + 2 * ‖D‖) * ‖embed a‖ := by
    have h := (same_literal_cylinder_tensor_rows_have_one_uniform_native_return_bound
      tau G Sgn Tread D r0 r1 rho rhod Cderiv hCderiv hRho hRhod M0 M1 hM0 hM1
      phi dphi eta deta hEta hDeta c native hNative0 hNative1 a.support a
      (by simpa only [Finsupp.linearCombination_apply,Finsupp.sum] using hNativeNorm a)).2
    change ‖core a‖ ≤ _
    have hN : ‖embed a‖ = ‖(embed a).val‖ := rfl
    rw [hN,hEmbed]
    simpa only [core,Finsupp.linearCombination_apply,Finsupp.sum] using h
  have hCoreRead (a : I →₀ ℝ) : r0 (core a) = read (embed a) := by
    have hTensor (i : I) :
        M0 (sameScalarTensorL tau (phi i) (c i).val.1) =
          sameScalarTensorL tau (eta i) (c i).val.1 :=
      same_literal_time_multiplier_keeps_the_same_scalar_tensor
        tau rho M0 hM0 (eta i) (phi i) (hEta i) (c i).val.1
    change r0 (core a) = Sgn.toContinuousLinearMap.compLpL 2 tau (M0 (embed a).val.1)
    rw [hEmbed]
    simp only [core,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
      hNative0,hTensor]
  obtain ⟨R,hCore,hNorm,hRead⟩ :=
    OriginalCylinderNativeCompletion.same_complete_source_receives_the_whole_bounded_core_return
      embed hDense core (1 + ‖Tread‖ * (Cderiv + 1) + 2 * ‖D‖) hBound r0 read hCoreRead
  refine ⟨R,?_,hNorm,?_⟩
  · intro i
    have h := hCore (Finsupp.single i 1)
    simpa only [embed,core,Finsupp.linearCombination_single,one_smul] using h
  · intro v
    exact DFunLike.congr_fun hRead v

end Pro002V004.OriginalCylinderFiniteTensorReturn

end
end -- isolated original source unit

/- Original source unit: Pro002V004.OriginalEndNativeRoundtrip -/
section
noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Pro002V004.OriginalEndNativeRoundtrip
universe u

/-- The zero slot of the original closed SourceSet is faithful, by the
original native zero-jet theorem with the same volume identification. -/
theorem actual_original_source_has_its_injective_native_zero_slot
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let XT := ASDLinearization.SourceSpace S.measure 1
    ∀ (SX : Submodule ℝ XT),
      (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1 →
      Function.Injective (fun x : SX => (x : XT) (0 : Fin 2)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro XT SX hSX x y hZero
  let Native := originalNativeSobolevSubmodule S 1 1
  let nx : Native := ⟨x.val,by
    change x.val ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1
    rw [← hSX]
    exact x.property⟩
  let ny : Native := ⟨y.val,by
    change y.val ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1
    rw [← hSX]
    exact y.property⟩
  have hNative : nx = ny := by
    apply AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 1 hGeom.volume
    exact hZero
  exact Subtype.ext (congrArg (fun z : Native => z.val) hNative)

/-- An isometric end read is faithful on original sections supported in
that end. Only the original zero-slot faithfulness is used after the
measured norm identity. -/
theorem same_supported_isometric_zero_read_is_faithful
    {P F E X : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (mu : Measure P) (U : Set P)
    (zero : X →L[ℝ] Lp F 2 mu) (hInjective : Function.Injective zero)
    (read : X →L[ℝ] E)
    (hNorm : ∀ x, (∀ᵐ q ∂mu, q ∉ U → zero x q = 0) → ‖read x‖ = ‖zero x‖)
    (x y : X)
    (hx : ∀ᵐ q ∂mu, q ∉ U → zero x q = 0)
    (hy : ∀ᵐ q ∂mu, q ∉ U → zero y q = 0)
    (hRead : read x = read y) : x = y := by
  have hSupport : ∀ᵐ q ∂mu, q ∉ U → zero (x-y) q = 0 := by
    rw [map_sub]
    filter_upwards [hx,hy,Lp.coeFn_sub (zero x) (zero y)] with q hxq hyq hsub
    intro hq
    rw [hsub,Pi.sub_apply,hxq hq,hyq hq,sub_self]
  have hReadZero : read (x-y) = 0 := by rw [map_sub,hRead,sub_self]
  have hZero : zero (x-y) = 0 := by
    apply norm_eq_zero.mp
    rw [← hNorm (x-y) hSupport,hReadZero,norm_zero]
  apply hInjective
  exact sub_eq_zero.mp (by simpa only [map_sub] using hZero)

/-- The original native return and entrance compose to the actual cutoff
once their same measured zero read is identified. Both end supports are
retained explicitly; no arbitrary values outside the end are discarded. -/
theorem same_supported_native_reads_give_the_exact_cutoff_roundtrip
    {P F E X G : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (mu : Measure P) (U : Set P)
    (zero : X →L[ℝ] Lp F 2 mu) (hInjective : Function.Injective zero)
    (read : X →L[ℝ] E)
    (hNorm : ∀ x, (∀ᵐ q ∂mu, q ∉ U → zero x q = 0) → ‖read x‖ = ‖zero x‖)
    (R : G →L[ℝ] X) (BS : X →L[ℝ] G) (M : X →L[ℝ] X)
    (hReturnSupport : ∀ g, ∀ᵐ q ∂mu, q ∉ U → zero (R g) q = 0)
    (hCutoffSupport : ∀ x, ∀ᵐ q ∂mu, q ∉ U → zero (M x) q = 0)
    (hRead : ∀ x, read (R (BS x)) = read (M x)) :
    R.comp BS = M := by
  apply ContinuousLinearMap.ext
  intro x
  exact same_supported_isometric_zero_read_is_faithful mu U zero hInjective read hNorm
    (R (BS x)) (M x) (hReturnSupport (BS x)) (hCutoffSupport x) (hRead x)


/-- The same signed cylinder entrance and actual native return give the
exact original cutoff roundtrip. The auxiliary temporal cutoff disappears
because the retained physical cutoff is supported where it equals one. -/
theorem same_signed_native_entrance_and_return_give_the_same_cutoff
    {P T F H X G : Type*} [MeasurableSpace P] [MeasurableSpace T]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (mu : Measure P) (tau : Measure T) (U : Set P)
    (zero : X →L[ℝ] Lp F 2 mu) (hInjective : Function.Injective zero)
    (read : X →L[ℝ] Lp H 2 tau)
    (hNorm : ∀ x, (∀ᵐ q ∂mu, q ∉ U → zero x q = 0) → ‖read x‖ = ‖zero x‖)
    (valueG : G →L[ℝ] Lp H 2 tau)
    (R : G →L[ℝ] X) (I : X →L[ℝ] G) (Mchi : X →L[ℝ] X)
    (rho : T → ℝ) (Mrho : Lp H 2 tau →L[ℝ] Lp H 2 tau)
    (hMrho : ∀ f, (fun t => Mrho f t) =ᵐ[tau] fun t => rho t • f t)
    (Sign : H →L[ℝ] H) (hSign : ∀ v, Sign (Sign v) = v)
    (hRValue : ∀ g, read (R g) = Sign.compLpL 2 tau (Mrho (valueG g)))
    (hIValue : ∀ x, valueG (I x) = Mrho (Sign.compLpL 2 tau (read x)))
    (hReturnSupport : ∀ g, ∀ᵐ q ∂mu, q ∉ U → zero (R g) q = 0)
    (hCutoffSupport : ∀ x, ∀ᵐ q ∂mu, q ∉ U → zero (Mchi x) q = 0)
    (hAbsorb : ∀ x, Mrho (read (Mchi x)) = read (Mchi x)) :
    R.comp (I.comp Mchi) = Mchi := by
  apply same_supported_native_reads_give_the_exact_cutoff_roundtrip
    mu U zero hInjective read hNorm R (I.comp Mchi) Mchi hReturnSupport hCutoffSupport
  intro x
  change read (R (I (Mchi x))) = read (Mchi x)
  rw [hRValue,hIValue]
  exact OriginalCylinderLiteralTensorProfiles.same_involutive_sign_and_absorbed_time_cutoff_cancel
    tau rho Sign hSign Mrho hMrho (read (Mchi x)) (hAbsorb x)

end Pro002V004.OriginalEndNativeRoundtrip

end
end -- isolated original source unit

end -- isolated original source unit
