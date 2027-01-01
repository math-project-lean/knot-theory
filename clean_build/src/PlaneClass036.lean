import AxialDet036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2640000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 10500

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapNormalCharts SourceActualCapInteriorModel
open SourceCapFullDiskTransition SourceCapFilledProjectionNeighborhood SourceActualCapLocalNativeTube
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.Repair809

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)


open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)

open private normal_projection_read from GaugeAxes036
open private base_zero₂ base_zero₃ from AxisRotation036
theorem is_axis_iff (z : Plane) :
    z ∈ native949NormalPlane ↔ axisBase (planeFirst z) = z := by
  constructor
  · intro h
    apply planeFirst_right
    have hr := normal_projection_read z
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hr.1.trans h.1
    · exact hr.2.trans h.2
  · intro h
    rw [← h]
    exact ⟨base_zero₂ _,base_zero₃ _⟩

open SourceActualTwoCapGluing001
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem domain_type (h3 : 2 < n) (β : ℝ) (i : Normalized809Index x d n S)
    (z : Plane) :
    z ∈ actual949NativeAxis x d n S (normalized809Origin x d n S i) ↔
      axisBase (planeFirst z) = z ∧ (normalized809Family x d n S hn β i).order ≠ 1 := by
  have h : n ≠ 1 := by omega
  rcases i with ⟨e|a,he⟩ | (q | (q | q))
  · change z ∈ (∅ : Set Plane) ↔ _ ∧ (1:ℕ) ≠ 1
    simp
  · change z ∈ native949NormalPlane ↔ _ ∧ n ≠ 1
    exact ⟨fun hz => ⟨(is_axis_iff z).mp hz,h⟩,fun hz => (is_axis_iff z).mpr hz.1⟩
  · change z ∈ native949NormalPlane ↔ _ ∧ n ≠ 1
    exact ⟨fun hz => ⟨(is_axis_iff z).mp hz,h⟩,fun hz => (is_axis_iff z).mpr hz.1⟩
  · change z ∈ native949NormalPlane ↔ _ ∧ n ≠ 1
    exact ⟨fun hz => ⟨(is_axis_iff z).mp hz,h⟩,fun hz => (is_axis_iff z).mpr hz.1⟩
  · change z ∈ (∅ : Set Plane) ↔ _ ∧ (1:ℕ) ≠ 1
    simp

#print axioms is_axis_iff
#print axioms domain_type
end Knot036.Chart
end
