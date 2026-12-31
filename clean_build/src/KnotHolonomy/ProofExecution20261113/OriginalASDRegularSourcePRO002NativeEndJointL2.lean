import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndJointNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndJointL2
universe u

/-- A smooth original rank-one tensor already having its native CFC L2 norm
on each given end has the same literal jointly measurable end coefficients
in the unchanged product L2 space. This is forward admission from the native
core; it is not an inverse-output native-return assertion. -/
theorem same_original_smooth_rank_one_end_coefficients_have_their_actual_product_L2_norm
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
      ∀ e (z₀ : Circle) (T : ASDAdjoint.CovariantTensor S.bundle 1),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        let f := fun q : P => CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) (p := 1)
          ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q)
        let c := fun p : E e × Time => actualEndRankOneCoefficients S.bundle e (ν : ℝ) z₀ T
          (p.1,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)
        MemLp f 2 (S.measure.restrict (endRegion e)) →
        MemLp c 2 (μCyl e) ∧
        eLpNorm c 2 (μCyl e) = eLpNorm f 2 (S.measure.restrict (endRegion e)) := by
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
    OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure.same_given_original_end_regions_have_their_actual_product_measure_and_coefficient_Lp_norms
      S hGeom endRegion readTime hOpen hMembership hTimeRead
  refine ⟨cyl,hCylinder,hTime,?_⟩
  intro e z₀ T hT f c hf
  let fC := fun p : E e × Time => f (cyl e p).val
  have hTransfer := (hFamily e).2.2.2 _ 2 f
  have hfC : MemLp fC 2 (μCyl e) := hTransfer.1.mp hf
  have hcMeas : AEStronglyMeasurable c (μCyl e) :=
    (original_far_end_rank_one_coefficients_are_jointly_measurable S.bundle S.adjoint
      e hν.ne' z₀ T hT).aestronglyMeasurable
  have hNorm : ∀ p : E e × Time, ‖c p‖ = ‖fC p‖ := by
    intro p
    let pos : ↥Completion.PositiveTime :=
      ⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩
    have hPoint : (cyl e p).val = actualEndMap S.completion e (p.1,pos) := by
      apply Subtype.ext
      exact hCylinder e p
    have hActual :=
      OriginalASDRegularSourcePRO002NativeEndJointNorm.same_original_joint_end_coefficients_have_the_exact_native_metric_norm
        S hGeom hν e z₀ T p
    change ‖c p‖ = ‖f (cyl e p).val‖
    rw [hPoint]
    exact hActual
  refine ⟨hfC.congr_norm hcMeas (Eventually.of_forall fun p => (hNorm p).symm), ?_⟩
  exact (eLpNorm_congr_norm_ae hcMeas hfC.aestronglyMeasurable
    (Eventually.of_forall hNorm)).trans hTransfer.2.symm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndJointL2
