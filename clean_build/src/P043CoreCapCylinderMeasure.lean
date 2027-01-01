import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.AEMeasurable
import P043ShortTailClockMeasure
import P043IncomingFullShortTailMeasure
import P043OutgoingFullShortTailMeasure
import P043N01CylinderChannels
import P043RotationIncomingCylinderPosting
import P043RotationOutgoingCylinderPosting

/-! Exact normalized native measures of the actual two cap/cylinder
copies. Both sides are read from the same whole short-tail product
measure. The actual inverse posting, including its reflected clock,
therefore transports the complete restricted measure in either
direction. No equality of unrelated physical boundary measures is
assumed here. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
open Set Function Topology MeasureTheory Manifold
open scoped Topology ENNReal Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41IncomingMeasure
open Geometry.GG41OutgoingPhysicalMeasure Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037ActualNative P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort P037Postings
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

namespace Incoming
local instance : MeasurableSpace IncomingBoundary := borel _
local instance : BorelSpace IncomingBoundary := ⟨rfl⟩
local notation "N" => ActualIncomingNativeCap x d
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "P" => shortTailPoint x d B.gamma B.gamma_lt_width.le
local notation "lam" => incomingBoundaryMeasure x d S hS hn
local notation "nu" => (n : ℝ≥0∞)⁻¹ • P043ShortTailMeasure.shortMeasure lam B.gamma
local notation "CM" => P043N01CylinderChannels.Incoming.physicalNativeMeasure x d n hn S hS
local notation "AM" => P039ActualCapMeasure.Incoming.physicalNativeMeasure x d n hn S hS

theorem cap_short_tail : letI := CS;
    (AM).restrict (F).target=Measure.map P nu := by
  letI := CS
  have ht : (F).target=range P := by
    rw [P043RotationIncomingCylinderPosting.toCap_target]
    rw [←(shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le).image_source_eq_target,
      shortTailPosting_source,Set.image_univ]
    exact congrArg Set.range (funext
      (shortTailPosting_value x d B.gamma B.gamma_pos B.gamma_lt_width.le))
  rw [ht]
  exact P043IncomingFullShortTailMeasure.physicalNativeMeasure_shortTail
    x d n hn S anchor B hS

theorem cylinder_short_tail : letI := CS;
    (CM).restrict (F).source=Measure.map (P043ShortTailMeasure.clock B.gamma) nu := by
  letI := CS
  letI := incomingBoundaryMeasure_finite x d S hS hn
  rw [P043RotationIncomingCylinderPosting.toCap_source]
  change ((n : ℝ≥0∞)⁻¹ • (lam).prod (volume : Measure ℝ)).restrict
    {p : IncomingCylinder | p.2<2+B.gamma}=_
  exact (P043ShortTailMeasure.clock_product_smul lam B.gamma (n : ℝ≥0∞)⁻¹).symm

theorem fromCap_map : letI := CS;
    Measure.map (F).symm ((AM).restrict (F).target)=(CM).restrict (F).source := by
  letI := CS
  have hp : Measurable P :=
    (shortTailPoint_isOpenEmbedding x d B.gamma B.gamma_lt_width.le).continuous.measurable
  have hf : AEMeasurable (F).symm (Measure.map P nu) := by
    rw [←cap_short_tail x d n hn S hS anchor B]
    exact (F).symm.toOpenPartialHomeomorph.continuousOn.aemeasurable (F).open_target.measurableSet
  calc
    Measure.map (F).symm ((AM).restrict (F).target)=Measure.map (F).symm (Measure.map P nu) :=
      congrArg (Measure.map (F).symm) (cap_short_tail x d n hn S hS anchor B)
    _=Measure.map ((F).symm∘P) nu := hf.map_map_of_aemeasurable hp.aemeasurable
    _=Measure.map (P043ShortTailMeasure.clock B.gamma) nu := by
      congr 1
      funext q
      exact P043RotationIncomingCylinderPosting.fromCap_posted x d n S hn anchor B q
    _=(CM).restrict (F).source := (cylinder_short_tail x d n hn S hS anchor B).symm

theorem toCap_map : letI := CS;
    Measure.map F ((CM).restrict (F).source)=(AM).restrict (F).target := by
  letI := CS
  have hf : AEMeasurable F (Measure.map (P043ShortTailMeasure.clock B.gamma) nu) := by
    rw [←cylinder_short_tail x d n hn S hS anchor B]
    exact (F).toOpenPartialHomeomorph.continuousOn.aemeasurable (F).open_source.measurableSet
  calc
    Measure.map F ((CM).restrict (F).source)=
        Measure.map F (Measure.map (P043ShortTailMeasure.clock B.gamma) nu) :=
      congrArg (Measure.map F) (cylinder_short_tail x d n hn S hS anchor B)
    _=Measure.map (F∘P043ShortTailMeasure.clock B.gamma) nu :=
      hf.map_map_of_aemeasurable (P043ShortTailMeasure.clock_measurable B.gamma).aemeasurable
    _=Measure.map P nu := by
      congr 1
      funext q
      exact P043RotationIncomingCylinderPosting.toCap_posted x d n S hn anchor B q
    _=(AM).restrict (F).target := (cap_short_tail x d n hn S hS anchor B).symm
end Incoming

namespace Outgoing
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "P" => actualGG40SignedTailPosting x d n hn S anchor B
local notation "lam" => sameOutgoingBoundaryMeasure x d n S hn anchor B
local notation "nu" => (n : ℝ≥0∞)⁻¹ • P043ShortTailMeasure.shortMeasure lam B.gamma
local notation "CM" => P043N01CylinderChannels.Outgoing.physicalNativeMeasure x d n hn S anchor B
local notation "AM" => P039ActualCapMeasure.Outgoing.physicalNativeMeasure x d n hn S anchor B

theorem cap_short_tail : letI := CS;
    (AM).restrict (F).target=Measure.map P nu := by
  letI := CS
  have ht : (F).target=range P := by
    rw [P043RotationOutgoingCylinderPosting.toCap_target]
    rw [←(outgoingTailPosting x d n hn S anchor B hS).image_source_eq_target,
      outgoingTailPosting_source,Set.image_univ]
    exact congrArg Set.range (funext
      (outgoingTailPosting_value x d n hn S anchor B hS))
  rw [ht]
  exact P043OutgoingFullShortTailMeasure.physicalNativeMeasure_shortTail
    x d n hn S anchor B hS

theorem cylinder_short_tail : letI := CS;
    (CM).restrict (F).source=Measure.map (P043ShortTailMeasure.clock B.gamma) nu := by
  letI := CS
  letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  rw [P043RotationOutgoingCylinderPosting.toCap_source]
  change ((n : ℝ≥0∞)⁻¹ • (lam).prod (volume : Measure ℝ)).restrict
    {p : OutgoingCylinder x d n | p.2<2+B.gamma}=_
  exact (P043ShortTailMeasure.clock_product_smul lam B.gamma (n : ℝ≥0∞)⁻¹).symm

theorem fromCap_map : letI := CS;
    Measure.map (F).symm ((AM).restrict (F).target)=(CM).restrict (F).source := by
  letI := CS
  have hp : Measurable P :=
    (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B).continuous.measurable
  have hf : AEMeasurable (F).symm (Measure.map P nu) := by
    rw [←cap_short_tail x d n hn S hS anchor B]
    exact (F).symm.toOpenPartialHomeomorph.continuousOn.aemeasurable (F).open_target.measurableSet
  calc
    Measure.map (F).symm ((AM).restrict (F).target)=Measure.map (F).symm (Measure.map P nu) :=
      congrArg (Measure.map (F).symm) (cap_short_tail x d n hn S hS anchor B)
    _=Measure.map ((F).symm∘P) nu := hf.map_map_of_aemeasurable hp.aemeasurable
    _=Measure.map (P043ShortTailMeasure.clock B.gamma) nu := by
      congr 1
      funext q
      exact P043RotationOutgoingCylinderPosting.fromCap_posted x d n hn S anchor B hS q
    _=(CM).restrict (F).source := (cylinder_short_tail x d n hn S hS anchor B).symm

theorem toCap_map : letI := CS;
    Measure.map F ((CM).restrict (F).source)=(AM).restrict (F).target := by
  letI := CS
  have hf : AEMeasurable F (Measure.map (P043ShortTailMeasure.clock B.gamma) nu) := by
    rw [←cylinder_short_tail x d n hn S hS anchor B]
    exact (F).toOpenPartialHomeomorph.continuousOn.aemeasurable (F).open_source.measurableSet
  calc
    Measure.map F ((CM).restrict (F).source)=
        Measure.map F (Measure.map (P043ShortTailMeasure.clock B.gamma) nu) :=
      congrArg (Measure.map F) (cylinder_short_tail x d n hn S hS anchor B)
    _=Measure.map (F∘P043ShortTailMeasure.clock B.gamma) nu :=
      hf.map_map_of_aemeasurable (P043ShortTailMeasure.clock_measurable B.gamma).aemeasurable
    _=Measure.map P nu := by
      congr 1
      funext q
      exact P043RotationOutgoingCylinderPosting.toCap_posted x d n hn S anchor B hS q
    _=(AM).restrict (F).target := (cap_short_tail x d n hn S hS anchor B).symm
end Outgoing

#print axioms Incoming.fromCap_map
#print axioms Incoming.toCap_map
#print axioms Outgoing.fromCap_map
#print axioms Outgoing.toCap_map
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderMeasure
