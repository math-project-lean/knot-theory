import P043OriginalSelectedAlternating
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections P043RotationFullOrderedSection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext
open P030ExactHodge P037Hodge P037BandFields P037PairedSourceMetric
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
attribute [local instance] selectedTargetAttachmentTopology selectedTargetAttachmentCompactSpace
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7


variable (s : SourceSection x d n S hn w.Q.D7.charts.beta
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
    (Normalized809Index x d n S) id)
variable (h0 : ∀i,ContDiffOn ℝ ∞ (s.scalar i)
    (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (h2 : ∀i,ContDiffOn ℝ ∞ (s.two i)
    (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)

private theorem project_of_coordinate_values {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (iso : V ≃ₗᵢ[ℝ] W) (b : E4 [⋀^Fin 2]→L[ℝ] W) (a : E4 [×2]→L[ℝ] V)
    (h : ∀ v, iso (a v) = b v) :
    P043AlternatingTwoProjection.project a =
      iso.symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap b := by
  let T := iso.symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap b
  have hr : a = T.toContinuousMultilinearMap := by
    apply ContinuousMultilinearMap.ext
    intro v
    apply iso.injective
    exact (h v).trans (iso.apply_symm_apply (b v)).symm
  exact (congrArg P043AlternatingTwoProjection.project hr).trans
    (P043AlternatingTwoProjection.project_alternating T)

def two_read (i : w.Q.D7.native.Chart) (z : E4) (hz : z∈w.Q.D7.native.domain i) :=
  let he := P043RotationAlternatingCore.core_read w.Q.D7.native F (P).D28.native
    ((P).D29.tensor.ordered 2) ((P).D29.tensor.alternating 2)
    (orderedTwo x d n S hS hAb anchor hn w pos hR s h2) i z
  let hs := P043RotationSelectedOrdered.core_read x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29
    (P043RotationFullOrderedSection.two s h2) univ isCompact_univ
    (fun _ _ _ hp=>False.elim (hp (mem_univ _))) i z hz
  he.trans (project_of_coordinate_values (e i) (s.two (w.Q.D7.charts.finite.index i) z)
    ((orderedTwo x d n S hS hAb anchor hn w pos hR s h2).val i z) hs)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget
