import P026ActualBundle
import P026GG29TensorPackage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096



namespace P026GG29Ordinary
open P026FullBundle Geometry.GG02.NormalizedFamily809 GG28Construction
variable {x d n S} {hn : 0 < n} (D7 : GG07Data x d n S hn)

/-- A genuine local branch of the literal selected uniformizer on the actual
ordinary complement.  The selected full chart is not replaced or shrunk. -/
structure PatchShape (ι B X : Type*) [TopologicalSpace X] [ChartedSpace E4 X]
    (forget : X → B) (domain : ι → Set E4) (projection : ι → E4 → B) where
  index : ι
  map : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞
  source_subset : map.source ⊆ domain index
  projection : ∀ u ∈ map.source, forget (map u) = projection index u

abbrev Patch :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  PatchShape D7.native.Chart (ActualTwoCapAttachment x d S.completion)
    (ActualTwoCapComplement x d S.completion)
    (fun y : ActualTwoCapComplement x d S.completion => y.val)
    D7.native.domain D7.native.projection

variable {D7}

/-- GG06 supplies the actual original smooth dictionary at every regular
point; restricting this local branch does not alter any selected chart. -/
theorem patch_exists (i : D7.native.Chart) (u : E4)
    (hu : u ∈ D7.native.domain i)
    (hr : D7.native.projection i u ∉ actualTwoCapDivisor x d S.completion) :
    ∃ P : Patch D7, P.index = i ∧ u ∈ P.map.source := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨P, hp, read⟩ := D7.charts.regular_Xreg i u hu hr
  let R := P.toOpenPartialHomeomorph.restrOpen (D7.native.domain i) (D7.native.domain_open i)
  let Q : PartialDiffeomorph (𝓡 4) (𝓡 4) E4
      (ActualTwoCapComplement x d S.completion) ∞ := {
    toPartialEquiv := R.toPartialEquiv
    open_source := R.open_source
    open_target := R.open_target
    contMDiffOn_toFun := P.contMDiffOn_toFun.mono inter_subset_left
    contMDiffOn_invFun := P.contMDiffOn_invFun.mono inter_subset_left }
  exact ⟨⟨i,Q,fun _ h => h.2,fun v hv => read v hv.1 hv.2⟩,rfl,hp,hu⟩

theorem patch_covers (y : ActualTwoCapComplement x d S.completion) :
    ∃ P : Patch D7, y ∈ P.map.target := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨i,u,hu,he⟩ := D7.native.covers y.val
  have hr : D7.native.projection i u ∉ actualTwoCapDivisor x d S.completion := by
    rw [he]
    exact y.property
  obtain ⟨P,hi,hp⟩ := patch_exists i u hu hr
  have hval : P.map u = y := by
    apply Subtype.ext
    rw [P.projection u hp, hi, he]
  exact ⟨P,hval ▸ P.map.map_source hp⟩

namespace Patch
variable (P Q R : Patch D7)

/-- Actual ordinary local product trivialization, retaining precisely the
original local fibre V_i.  Both inverse laws are those of the native smooth
ordinary dictionary. -/
def localProduct (F : Type u) [TopologicalSpace F] :
    (P.map.source × F) ≃ₜ (P.map.target × F) :=
  P.map.toOpenPartialHomeomorph.toHomeomorphSourceTarget.prodCongr (Homeomorph.refl F)

theorem localProduct_base (F : Type u) [TopologicalSpace F]
    (a : P.map.source × F) :
    ((P.localProduct F a).1.val).val = D7.native.projection P.index a.1.val :=
  P.projection a.1.val a.1.property

theorem localProduct_fibre (F : Type u) [TopologicalSpace F]
    (a : P.map.source × F) : (P.localProduct F a).2 = a.2 := rfl

/-- Every overlap of two ordinary local products is an actual smooth arrow
of the same normalized family.  Its base is the actual dictionary change. -/
def overlap : Arrow x d n S hn D7.charts.beta
    (D7.charts.finite.index P.index) (D7.charts.finite.index Q.index) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact {
    base := (P.map.trans Q.map.symm).toOpenPartialHomeomorph
    smooth := (P.map.trans Q.map.symm).contMDiffOn.contDiffOn
    smooth_inverse := (P.map.trans Q.map.symm).symm.contMDiffOn.contDiffOn
    source := fun _ h => P.source_subset h.1
    target := fun _ h => Q.source_subset h.1
    projection := by
      intro u hu
      have hQ : P.map u ∈ Q.map.target := hu.2
      have hInv : Q.map (Q.map.symm (P.map u)) = P.map u := Q.map.right_inv hQ
      exact (Q.projection _ (Q.map.map_target hQ)).symm.trans
        ((congrArg (fun y : ActualTwoCapComplement x d S.completion => y.val) hInv).trans
          (P.projection u hu.1)) }

theorem overlap_mem (y : ActualTwoCapComplement x d S.completion)
    (hyP : y ∈ P.map.target) (hyQ : y ∈ Q.map.target) :
    P.map.symm y ∈ (P.overlap Q).base.source := by
  refine ⟨P.map.map_target hyP, ?_⟩
  change P.map (P.map.symm y) ∈ Q.map.target
  have h : P.map (P.map.symm y) = y := P.map.right_inv hyP
  rw [h]
  exact hyQ

theorem overlap_apply (y : ActualTwoCapComplement x d S.completion)
    (hyP : y ∈ P.map.target) :
    (P.overlap Q).base (P.map.symm y) = Q.map.symm y := by
  change Q.map.symm (P.map (P.map.symm y)) = Q.map.symm y
  exact congrArg (fun t => Q.map.symm t) (show P.map (P.map.symm y) = y from P.map.right_inv hyP)

theorem overlap_comp : P026FullFamilyGroupoid.BaseComp x d n S
    (P.overlap Q) (Q.overlap R) (P.overlap R) := by
  intro u _hPR hPQ _hQR
  change R.map.symm (P.map u) = R.map.symm (Q.map (Q.map.symm (P.map u)))
  have hQ : P.map u ∈ Q.map.target := hPQ.2
  exact (congrArg (fun t => R.map.symm t) (show Q.map (Q.map.symm (P.map u)) = P.map u from Q.map.right_inv hQ)).symm

theorem overlap_self (u : E4) (hu : u ∈ (P.overlap P).base.source) :
    (P.overlap P).base u = u := P.map.left_inv hu.1

end Patch

#print axioms patch_exists
#print axioms patch_covers
#print axioms Patch.localProduct
#print axioms Patch.overlap
end P026GG29Ordinary
end KnotHolonomy.ContractRevision20261117.SourceForward0306
