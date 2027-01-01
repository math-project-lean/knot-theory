import P043GlobalAddedChartLC

set_option linter.unusedSectionVars false


/-! Every original compact core defined by a genuine full normalized
family has exactly the same all-order energy in a finite selection with
one original chart added. Old charts retain the identical fields and
coefficient connection; the true Levi-Civita equality follows from the
already proved actual metric readback. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
open Set Function Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedChartEnergy
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction P026Connection
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043NativeMultiplierEnergy NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance stepTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance stepHausdorff : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance stepCompact : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "D0" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "D28" j => P043GlobalAddedChartData.D28 x d n S hn anchor w hS hAb pos hR j
local notation "D31" j => P043GlobalAddedChartData.D31 x d n S hn anchor w hS hAb pos hR j
local notation "D29" j => P043GlobalAddedChartData.D29 x d n S hn anchor w hS hAb pos hR j
local notation "F0" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "FA" j => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "C0" => D01NativeCore.originalCoefficients w.Q.D7.native w.Q.D8.metric F0
  (selectedCoefficients x d S hS hAb anchor hn w.Q.D7)
local notation "CA" j => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (selectedCoefficients x d S hS hAb anchor hn (D7 j))


theorem old_step {k : ℕ} (j : J) (i : w.Q.D7.native.Chart)
    (f : E4→NativeOrdered 4 k (F0 i)) (z : E4) :
    orderedCovariantTensor (CA j) i.succ f z=orderedCovariantTensor C0 i f z := by
  have ha := P043GlobalSelectedCoefficientReadback.original_step_read
    (D7 j).native (D8 j).metric (FA j)
    (selectedCoefficients x d S hS hAb anchor hn (D7 j)) i.succ f z
  have hb := P043GlobalSelectedCoefficientReadback.original_step_read
    w.Q.D7.native w.Q.D8.metric F0
    (selectedCoefficients x d S hS hAb anchor hn w.Q.D7) i f z
  have hc := P043GlobalSelectedCoefficientReadback.selected_coefficient_heq
    x d n S hS hAb anchor hn (D7 j) w.Q.D7 i.succ i rfl rfl
  have hce : selectedCoefficients x d S hS hAb anchor hn w.Q.D7 i =
      selectedCoefficients x d S hS hAb anchor hn (D7 j) i.succ := eq_of_heq hc.symm
  have hgamma :
      P043EuclideanMetricPullback.coefficient (m:=4) ((D8 j).metric.tensor i.succ) =
        P043EuclideanMetricPullback.coefficient (m:=4) (w.Q.D8.metric.tensor i) :=
    old_lc x d n S hn anchor w hS j i
  have hmid := congrArg₂
    (fun gamma alpha =>
      @P026TensorAllSlots.derivative E4 _ _ (F0 i)
        (selectedFibreNormed x d n S hS hAb anchor hn w.Q.D7 i)
        (selectedFibreInner x d n S hS hAb anchor hn w.Q.D7 i).toNormedSpace
        k gamma alpha f z) hgamma hce.symm
  exact ha.trans (hmid.trans hb.symm)

#print axioms old_step
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedChartEnergy
