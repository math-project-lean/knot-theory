import P026SelectedCoefficients
import D01NativeCoreDifferential
import P043NativeMultiplierEnergy
import P043EuclideanMetricPullback

/-! The coefficient of an original finite selection depends only on its
actual normalized index and collar parameter.  This projection is checked
before substituting the large same-witness records. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
set_option maxRecDepth 8192
open Set Function
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalSelectedCoefficientReadback
open Geometry.GG02.NormalizedFamily809 GG28Construction P026Connection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
universe u v

section Selected
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- The normalized slot and collar parameter are independent inputs here.
This prevents a rewrite from abstracting the finite atlas inside its own
presentation-dependent index. -/
private theorem normalized_coefficient_heq (beta gamma : ℝ)
    (i j : Normalized809Index x d n S) (hb : beta=gamma) (hi : i=j) :
    HEq (conjugateCoefficients
      (originalChartCoordinates x d n S hS hAb anchor i)
      (modelCoefficients x d S hS hn beta i))
    (conjugateCoefficients
      (originalChartCoordinates x d n S hS hAb anchor j)
      (modelCoefficients x d S hS hn gamma j)) := by
  cases hb
  cases hi
  rfl

theorem selected_coefficient_heq (A B : GG07Data x d n S hn)
    (i : A.native.Chart) (j : B.native.Chart)
    (hb : A.charts.beta=B.charts.beta)
    (hi : A.charts.finite.index i=B.charts.finite.index j) :
    HEq (selectedCoefficients x d S hS hAb anchor hn A i)
      (selectedCoefficients x d S hS hAb anchor hn B j) := by
  change HEq
    (conjugateCoefficients
      (originalChartCoordinates x d n S hS hAb anchor (A.charts.finite.index i))
      (modelCoefficients x d S hS hn A.charts.beta (A.charts.finite.index i)))
    (conjugateCoefficients
      (originalChartCoordinates x d n S hS hAb anchor (B.charts.finite.index j))
      (modelCoefficients x d S hS hn B.charts.beta (B.charts.finite.index j)))
  exact normalized_coefficient_heq x d n S hS hAb anchor hn
    A.charts.beta B.charts.beta (A.charts.finite.index i) (B.charts.finite.index j) hb hi
end Selected

section Native
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (g : NativeMetricData A)
  (V : A.Chart→Type v) [∀i,NormedAddCommGroup (V i)]
  [∀i,InnerProductSpace ℝ (V i)]
  (C : ∀i,A.Model→A.Model→L[ℝ]V i→L[ℝ]V i)

theorem original_step_read {r : ℕ} (i : A.Chart)
    (f : A.Model→NativeOrdered A.dimension r (V i)) (z : A.Model) :
    NativeFiniteJets.orderedCovariantTensor
      (D01NativeCore.originalCoefficients A g V C) i f z=
      P026TensorAllSlots.derivative
        (P043EuclideanMetricPullback.coefficient (m:=A.dimension) (g.tensor i))
        (C i) f z :=
  P043NativeMultiplierEnergy.orderedCovariantTensor_eq_derivative
    (D01NativeCore.originalCoefficients A g V C) i f z
end Native

#print axioms selected_coefficient_heq
#print axioms original_step_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalSelectedCoefficientReadback
