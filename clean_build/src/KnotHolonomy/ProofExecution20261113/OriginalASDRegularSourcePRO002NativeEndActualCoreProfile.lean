import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndJointL2
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSmoothL2Slices
import Pro002Resume.NativeZeroJetTransport

noncomputable section
open Set Function Bundle Filter MeasureTheory
open scoped Manifold BigOperators Matrix ENNReal Topology ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndActualCoreProfile
universe u

/-- An unchanged original InputCore supplies its literal end product-L2
coefficients and the same smooth boundary slices and Hilbert classes. Every
measurability input comes from this already admitted core's zero weighted jet;
this forward theorem makes no assertion about arbitrary local inverse outputs. -/
theorem same_original_InputCore_has_its_literal_end_L2_and_boundary_Hilbert_profile
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) :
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
      ∀ e (z₀ : Circle)
        (a : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1),
        let μ := SphereIntegration.patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ)
        let τ := Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ)
        let f := fun q : P => CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) (p := 1)
          ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (a.val.val q)
        let c := fun p : E e × Time => actualEndRankOneCoefficients S.bundle e (ν : ℝ) z₀
          a.val.val (p.1,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)
        MemLp c 2 (μ.prod τ) ∧
        eLpNorm c 2 (μ.prod τ) = eLpNorm f 2 (S.measure.restrict (endRegion e)) ∧
        ∃ bf : Time → FixedCone.SmoothExtended (ASDGeometry.endKnot (K := K) e),
          (∀ t b, FixedCone.fieldCoordinates (ASDGeometry.endKnot (K := K) e) (ν : ℝ) z₀
            (FixedCone.smoothNativeField _ (bf t)) b = c (b,t)) ∧
          (∀ᵐ t ∂τ, FixedCone.NativeMemL2 _ (ν : ℝ) z₀
            (FixedCone.smoothNativeField _ (bf t))) ∧
          MemLp (Pro002Resume.ProductL2Profile.boundaryProfile μ c) 2 τ ∧
          (∀ᵐ t ∂τ, ∀ hf : FixedCone.NativeMemL2 _ (ν : ℝ) z₀
            (FixedCone.smoothNativeField _ (bf t)),
            FixedCone.toH _ (ν : ℝ) z₀ (FixedCone.smoothNativeField _ (bf t)) hf =
              Pro002Resume.ProductL2Profile.boundaryProfile μ c t) := by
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
  intro _P Time E μCyl endMap endRegion readTime hOpen hMembership hTimeRead
  obtain ⟨cyl,hCylinder,hTime,hFamily⟩ :=
    OriginalASDRegularSourcePRO002NativeEndJointL2.same_original_smooth_rank_one_end_coefficients_have_their_actual_product_L2_norm
      S hGeom hν endRegion readTime hOpen hMembership hTimeRead
  refine ⟨cyl,hCylinder,hTime,?_⟩
  intro e z₀ a μ τ f c
  let j0 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0
  have h0 : MemLp j0 2 S.measure := a.val.property.2 (0 : Fin 2)
  have h0read : j0 = f := by
    funext q
    change CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0 q = f q
    rw [Pro002Resume.NativeZeroJetTransport.weightedJet_zero_eq_weighted_originalTensorReadout,
      one_smul]
  have hf : MemLp f 2 S.measure := h0read ▸ h0
  have hfEnd : MemLp f 2 (S.measure.restrict (endRegion e)) :=
    MemLp.mono_measure Measure.restrict_le_self hf
  have hc := hFamily e z₀ a.val.val a.val.property.1 hfEnd
  refine ⟨hc.1,hc.2,?_⟩
  exact OriginalASDRegularSourcePRO002NativeEndSmoothL2Slices.same_original_smooth_end_slices_have_their_actual_native_L2_and_Hilbert_classes
    S hν e z₀ a.val.val a.val.property.1 hc.1

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndActualCoreProfile
