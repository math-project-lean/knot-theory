import P043GlobalPhysicalReadbacksAssembly
import P043IncomingOriginalBoundaryMeasure
import P043OutgoingOriginalBoundaryMeasure
set_option maxErrors 1 -- P043_GLOBAL_CONTINUATION_FIRST_ERROR_ONLY

/-! Preserved helper: P043GlobalPhysicalEndIntegral. -/
section P043GlobalEndIntegrationAssemblyPart1

/-! Whole physical-cylinder integrals on the actual positive original
end. The exact time>1 restriction and both already identified boundary
measures are used without changing either physical norm. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalPhysicalEndIntegral
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open P043OriginalPhysicalEndEnergy P043OriginalCollarSliceMeasure
open Geometry.GG41Original
open KnotHolonomy.P002I02
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
universe u v

theorem time_pushforward :
    Measure.map (Subtype.val : Completion.PositiveTime→ℝ) nativeEndTailTimeMeasure=
      (volume : Measure ℝ).restrict (Ioi 1) :=
  KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure.nativeEndTailTimeMeasure_map

def inclusion (p : UnitS3×Completion.PositiveTime) : UnitS3×ℝ := (p.1,p.2.val)
def tail : Set (UnitS3×ℝ) := {p | 1<p.2}

theorem inclusion_continuous : Continuous inclusion :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

theorem product_pushforward (sigma : Measure UnitS3) [SFinite sigma] :
    Measure.map inclusion (sigma.prod nativeEndTailTimeMeasure)=
      (sigma.prod (volume : Measure ℝ)).restrict tail := by
  letI := nativeEndTailTimeMeasure_sigmaFinite
  calc
    _=(Measure.map (id : UnitS3→UnitS3) sigma).prod
        (Measure.map (Subtype.val : Completion.PositiveTime→ℝ) nativeEndTailTimeMeasure) :=
      (Measure.map_prod_map sigma nativeEndTailTimeMeasure measurable_id
        (measurable_subtype_coe : Measurable (Subtype.val : Completion.PositiveTime→ℝ))).symm
    _=sigma.prod ((volume : Measure ℝ).restrict (Ioi 1)) := by rw [Measure.map_id,time_pushforward]
    _=(sigma.restrict univ).prod ((volume : Measure ℝ).restrict (Ioi 1)) := by rw [Measure.restrict_univ]
    _=_ := by
      rw [Measure.prod_restrict]
      congr 1
      ext p
      simp [tail]

section Original
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
  (anchor : Circle) (side : Bool)

include hS anchor in
theorem integral_bound (nu : Measure (UnitS3×ℝ))
    (hmeasure : nu.restrict tail=Measure.map inclusion (physicalEndMeasure K (n:ℝ) side))
    (e : Completion.Ambient d→ℝ) (E : UnitS3×ℝ→ℝ)
    (heC : Continuous e) (hEC : Continuous E)
    (he : Integrable e (originalFullMeasure S)) (hE : Integrable E nu)
    (he0 : ∀p,0≤e p) (hzero : ∀p,p.2≤1→E p=0)
    (B : ℝ) (hpoint : ∀p,E (inclusion p)≤B^2*e (physicalEndPoint S side p)) :
    (∫p,E p ∂nu)≤B^2*(∫q,e q ∂originalFullMeasure S) := by
  have hePull : Integrable (fun p=>e (physicalEndPoint S side p))
      (physicalEndMeasure K (n:ℝ) side) :=
    (integrable_map_measure heC.aestronglyMeasurable
      (physicalEndPoint_continuous S side).measurable.aemeasurable).mp
      (he.mono_measure (ambient_domination S hS anchor side))
  have hEPull : Integrable (fun p=>E (inclusion p)) (physicalEndMeasure K (n:ℝ) side) := by
    apply (integrable_map_measure hEC.aestronglyMeasurable
      inclusion_continuous.measurable.aemeasurable).mp
    rw [←hmeasure]
    exact hE.mono_measure Measure.restrict_le_self
  have hread : (∫p,E p ∂nu)=(∫p,E (inclusion p) ∂physicalEndMeasure K (n:ℝ) side) := by
    have hr : (∫p,E p ∂nu)=(∫p in tail,E p ∂nu) := by
      rw [←setIntegral_univ (f:=E) (μ:=nu)]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (subset_univ _) (fun p hp=>hzero p (le_of_not_gt hp.2))
    rw [hr,hmeasure]
    exact integral_map_of_stronglyMeasurable inclusion_continuous.measurable hEC.stronglyMeasurable
  rw [hread]
  calc
    _≤∫p,B^2*e (physicalEndPoint S side p) ∂physicalEndMeasure K (n:ℝ) side :=
      integral_mono hEPull (hePull.const_mul _) hpoint
    _=B^2*(∫p,e (physicalEndPoint S side p) ∂physicalEndMeasure K (n:ℝ) side) :=
      integral_const_mul _ _
    _≤_ := mul_le_mul_of_nonneg_left (integral_end_le S hS anchor side e heC he0 he) (sq_nonneg _)
end Original

variable (x : TargetSpectralPoint) (d : KnotHolonomy.ContractRevision20261109.SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hn : 0<n) (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)

include B in
theorem incoming_measure :
    (P043PhysicalCylinderProjection.Incoming.measure x d n hn S hS).restrict tail=
      Measure.map inclusion (physicalEndMeasure d.representative (n:ℝ) false) := by
  let sigma := Geometry.GG41CollarMeasure.incomingPhysicalBoundaryMeasure x d S hS hn
  letI := P037ActualBandMeasure.incomingPhysicalBoundary_finite x d n hn S hS
  have h := product_pushforward sigma
  dsimp only [sigma] at h
  rw [P043IncomingOriginalBoundaryMeasure.boundary_eq x d n S hS hn anchor B] at h
  change ((Geometry.GG41CollarMeasure.incomingPhysicalBoundaryMeasure x d S hS hn).prod volume).restrict tail=_
  rw [P043IncomingOriginalBoundaryMeasure.boundary_eq x d n S hS hn anchor B]
  exact h.symm

include hS in
theorem outgoing_measure :
    (P043PhysicalCylinderProjection.Outgoing.measure x d n hn S anchor B).restrict tail=
      Measure.map inclusion (physicalEndMeasure d.representative (n:ℝ) true) := by
  let sigma := Geometry.GG41OutgoingPhysicalMeasure.outgoingPhysicalBoundaryMeasure x d n S hn anchor B
  letI := P037ActualBandMeasure.outgoingPhysicalBoundary_finite x d n hn S anchor B
  have h := product_pushforward sigma
  dsimp only [sigma] at h
  rw [P043OutgoingOriginalBoundaryMeasure.boundary_eq x d n S hS hn anchor B] at h
  change ((Geometry.GG41OutgoingPhysicalMeasure.outgoingPhysicalBoundaryMeasure x d n S hn anchor B).prod volume).restrict tail=_
  rw [P043OutgoingOriginalBoundaryMeasure.boundary_eq x d n S hS hn anchor B]
  exact h.symm

#print axioms incoming_measure
#print axioms outgoing_measure
#print axioms integral_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalPhysicalEndIntegral

end
end P043GlobalEndIntegrationAssemblyPart1

/-! Preserved helper: P043GlobalPhysicalEndInverseIntegral. -/
section P043GlobalEndIntegrationAssemblyPart2

/-! Exact full original measure restriction to the real product end,
and its reverse energy transport.  The original axis is handled by the
unchanged physical measure; no new null-set assumption is introduced. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalPhysicalEndInverseIntegral
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261020.NativeProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261020.NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.P002I02
open P043OriginalPhysicalEndEnergy P043GlobalPhysicalEndIntegral
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
  KnotHolonomy.P002I02.originalComplementMeasurableSpace
  KnotHolonomy.P002I02.originalComplementBorelSpace
  P043OriginalCollarSliceMeasure.originalBoundaryRegularMeasurable
  P043OriginalCollarSliceMeasure.originalBoundaryRegularBorel
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (anchor : Circle) (side : Bool)

def endRegion : Set (Completion.Ambient d) :=
  physicalEndPoint S side '' {p : UnitS3×Completion.PositiveTime | 1<p.2.val}

theorem regular_preimage :
    (originalInclusion S)⁻¹' endRegion S side=
      nativeProductEndPoint S.completion side '' nativeProductEndTail K side := by
  ext q
  constructor
  · rintro ⟨p,hp,hq⟩
    have ho : physicalEndPoint S side p∉range (Completion.surfaceMap d) := by
      rw [hq]
      exact q.property
    have hy : p.1∈KnotHolonomy.Family.KnotComplement.complementOpen (endKnot (K:=K) side) :=
      (nativeOpenEnd_offAxis_iff S.completion side p).mp ho
    refine ⟨(⟨p.1,hy⟩,p.2),hp,?_⟩
    apply Subtype.ext
    exact hq
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(p.1.val,p.2),hp,rfl⟩

include hS anchor in
theorem full_restriction :
    (originalFullMeasure S).restrict (endRegion S side)=
      Measure.map (physicalEndPoint S side) (physicalEndMeasure K (n:ℝ) side) := by
  have hi := originalInclusion_measurableEmbedding S
  have hp := (P043OriginalEndMeasure.original_measure_preserving S hS anchor side).measurable
  change (Measure.map (originalInclusion S) S.measure).restrict (endRegion S side)=_
  rw [hi.restrict_map,regular_preimage S side,
    ←P043OriginalEndMeasure.original_pushforward S hS anchor side,
    Measure.map_map hi.measurable hp]
  exact (physical_pushforward S side).symm

include hS anchor in
theorem integral_bound (nu : Measure (UnitS3×ℝ))
    (hmeasure : nu.restrict tail=Measure.map inclusion (physicalEndMeasure K (n:ℝ) side))
    (e : UnitS3×ℝ→ℝ) (E : Completion.Ambient d→ℝ)
    (heC : Continuous e) (hEC : Continuous E)
    (he : Integrable e nu) (hE : Integrable E (originalFullMeasure S))
    (he0 : ∀p,0≤e p) (hzero : ∀p,p∉endRegion S side→E p=0)
    (B : ℝ) (hpoint : ∀p,E (physicalEndPoint S side p)≤B^2*e (inclusion p)) :
    (∫p,E p ∂originalFullMeasure S)≤B^2*(∫q,e q ∂nu) := by
  have hEPull : Integrable (fun p=>E (physicalEndPoint S side p)) (physicalEndMeasure K (n:ℝ) side) := by
    apply (integrable_map_measure hEC.aestronglyMeasurable
      (physicalEndPoint_continuous S side).measurable.aemeasurable).mp
    rw [←full_restriction S hS anchor side]
    exact hE.mono_measure Measure.restrict_le_self
  have hePull : Integrable (fun p=>e (inclusion p)) (physicalEndMeasure K (n:ℝ) side) := by
    apply (integrable_map_measure heC.aestronglyMeasurable
      inclusion_continuous.measurable.aemeasurable).mp
    rw [←hmeasure]
    exact he.mono_measure Measure.restrict_le_self
  have hread : (∫p,E p ∂originalFullMeasure S)=
      (∫p,E (physicalEndPoint S side p) ∂physicalEndMeasure K (n:ℝ) side) := by
    have hr : (∫p,E p ∂originalFullMeasure S)=
        (∫p in endRegion S side,E p ∂originalFullMeasure S) := by
      rw [←setIntegral_univ (f:=E) (μ:=originalFullMeasure S)]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (subset_univ _) (fun p hp=>hzero p hp.2)
    rw [hr,full_restriction S hS anchor side]
    exact integral_map_of_stronglyMeasurable (physicalEndPoint_continuous S side).measurable hEC.stronglyMeasurable
  have hsource : (∫p,e (inclusion p) ∂physicalEndMeasure K (n:ℝ) side)≤∫q,e q ∂nu := by
    calc
      _=∫q,e q ∂Measure.map inclusion (physicalEndMeasure K (n:ℝ) side) :=
        (integral_map_of_stronglyMeasurable inclusion_continuous.measurable heC.stronglyMeasurable).symm
      _=∫q in tail,e q ∂nu := by rw [hmeasure]
      _≤_ := integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall he0) he
  rw [hread]
  calc
    _≤∫p,B^2*e (inclusion p) ∂physicalEndMeasure K (n:ℝ) side :=
      integral_mono hEPull (hePull.const_mul _) hpoint
    _=B^2*(∫p,e (inclusion p) ∂physicalEndMeasure K (n:ℝ) side) := integral_const_mul _ _
    _≤_ := mul_le_mul_of_nonneg_left hsource (sq_nonneg _)

#print axioms full_restriction
#print axioms integral_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalPhysicalEndInverseIntegral

end
end P043GlobalEndIntegrationAssemblyPart2
