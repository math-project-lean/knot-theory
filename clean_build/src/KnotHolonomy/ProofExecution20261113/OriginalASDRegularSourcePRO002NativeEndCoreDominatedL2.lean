import Pro002Resume.OriginalEndSmoothMap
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
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndCoreDominatedL2
universe u

/-- Every literal original InputCore jet controls any independently measurable
end read dominated by its actual CFC norm, in the unchanged original product
measure, at every source order and on both ends. The measurable end read must
be supplied independently; no local inverse native-admission assertion occurs. -/
theorem same_original_InputCore_jets_control_their_actual_measured_end_reads
    {F : Type*} [NormedAddCommGroup F]
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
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
      ∀ (e : Bool) (k : ℕ)
        (a : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k) (j : Fin (k+1)),
        let jet := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val j.val
        ∀ (C : ℝ) (g : E e × Time → F),
          AEStronglyMeasurable g (μCyl e) →
          (∀ p : E e × Time, ‖g p‖ ≤ C * ‖jet (actualEndMap S.completion e
            (p.1,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩))‖) →
          MemLp g 2 (μCyl e) ∧
          eLpNorm g 2 (μCyl e) ≤
            ENNReal.ofReal C * eLpNorm jet 2 (S.measure.restrict (endRegion e)) := by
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
  intro e k a j jet C g hg hBound
  have hjet : MemLp jet 2 S.measure := a.val.property.2 j
  have hjetEnd : MemLp jet 2 (S.measure.restrict (endRegion e)) :=
    MemLp.mono_measure Measure.restrict_le_self hjet
  let fC := fun p : E e × Time => jet (cyl e p).val
  have hTransfer := (hFamily e).2.2.2 _ 2 jet
  have hfC : MemLp fC 2 (μCyl e) := hTransfer.1.mp hjetEnd
  have hPoint (p : E e × Time) : (cyl e p).val = actualEndMap S.completion e
      (p.1,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩) := by
    apply Subtype.ext
    exact hCylinder e p
  have hDom : ∀ p, ‖g p‖ ≤ C * ‖fC p‖ := by
    intro p
    change ‖g p‖ ≤ C * ‖jet (cyl e p).val‖
    rw [hPoint p]
    exact hBound p
  refine ⟨hfC.of_le_mul hg (Eventually.of_forall hDom),?_⟩
  calc
    _ ≤ ENNReal.ofReal C * eLpNorm fC 2 (μCyl e) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul hg (Eventually.of_forall hDom) 2
    _ = _ := congrArg (fun x => ENNReal.ofReal C * x) hTransfer.2.symm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndCoreDominatedL2
