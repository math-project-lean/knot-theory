import K036ExplicitApplication
import K036AtlasHomAlgebra

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxRecDepth 12288
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
  SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalFlat P037ActualNative P037NativeAtlas P039FlatSignedSource
open P037ProductCalibration Geometry.GG41ProductMeasure P037OrientedCharts
open P037Hodge P037BandFields SourceCapBranchedCarrier SourceCapFilledChartedSpace
open P036OriginalTargetDensity P043OriginalProductCores P043NativeChannelCores
open P037IncomingAuxiliary P037IncomingGeometry P037SameWitness
open P043RotationNativeCoordinates P043RotationPhysicalCutoff
open NativeTargetJets Knot036.Return

attribute [local instance] originalA07Add

open private additive_zero additive_neg at_post zero_sum original_target_ext from K036AtlasHomAlgebra
universe u
section Refinement
open P043QuotientAtlasAllRefinement NativeFiniteJets P039FlatSignedSource
universe v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι→ PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (base : ZMod n→ Diffeomorph I I M M ∞)
  (base_zero : ∀p,base 0 p=p)
  (base_add : ∀k l p,base (k+l) p=base k (base l p))
  (dichotomy : ∀p : M,(∀k,base k p=p) ∨ Injective (fun k=>base k p))
local notation "Cs" => P043QuotientAtlasAllRefinement.charts I C base base_zero base_add dichotomy
variable {X : Type v} [TopologicalSpace X] [T2Space X]
  (D : P043LocalQuotientAtlas.CoverData I (P043QuotientAtlasAllRefinement.charts I C base base_zero base_add dichotomy) base X)
local notation "QC" q => P043RotationLocalCore.QuotientCore x d S hS hAb anchor D26 I Cs base D q

local notation "oldMap" => P043RotationRefinementEnergy.oldCore x d S hS hAb anchor D26
  I C covers base base_zero base_add dichotomy D

private theorem refinement_add {q : ℕ} (s t : QC q) :
    (oldMap) (s + t) = (oldMap) s + (oldMap) t := by
  let L := P043RotationRestrictedCore.equivalence x d S hS hAb anchor I C covers
    base base_zero base_add dichotomy (q := q)
  let F := P043RotationLocalCore.equivalence x d S hS hAb anchor D26 I Cs base D (q := q)
  have he := congrArg (fun a => L.symm (Subtype.val a)) (F.symm.map_add s t)
  have hf := L.symm.map_add (F.symm s).val (F.symm t).val
  k036_done he.trans hf

private theorem transfer_add {q : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) q)
    (back : (QC q) → OriginalCore S q R)
    (tensor : OrderedCore x d S hS hAb anchor I C covers q → CovariantTensor S.bundle q)
    (read : ∀ a, physicalTensor S R (back a) = tensor ((oldMap) a))
    (linear : ∀ a b, tensor (a + b) = tensor a + tensor b)
    (s t : QC q) : back (s + t) = back s + back t := by
  apply KnotHolonomy.P043RotationOriginalCoreExt.physicalTensor_injective S R
  have ho := refinement_add x d S hS hAb anchor D26 I C covers base
    base_zero base_add dichotomy D s t
  have h1 := congrArg tensor ho
  have h2 := linear ((oldMap) s) ((oldMap) t)
  have h3 := congrArg₂ (fun a b : CovariantTensor S.bundle q => a + b) (read s) (read t)
  have h4 := (physicalTensorLinear S R).map_add (back s) (back t)
  k036_done (read (s + t)).trans (h1.trans (h2.trans (h3.symm.trans h4.symm)))

end Refinement

private theorem ordered_sum (D : OriginalNativeAnalyticChannel) (s t : D.TargetCore) :
    P043NativeEnergyIntegration.targetTwo D (s + t).2 =
      P043NativeEnergyIntegration.targetTwo D s.2 + P043NativeEnergyIntegration.targetTwo D t.2 :=
  (P043NativeEnergyIntegration.targetTwo D).map_add s.2 t.2

section TargetAddition
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion

private abbrev channelRank (D : OriginalNativeAnalyticChannel) (q : ℕ) :=
  NativeCompactCore.Core D.atlas (fun i => NativeOrdered D.atlas.dimension q (D.colour i))
    (D.ordered q).toNativeLinearTransport

variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega₁ : ℝ}
  (S : ASDSetup.Raw.{u} d n omega₁) (hS : S.GeometryConditions)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)

private theorem add_of_components (D : OriginalNativeAnalyticChannel)
    (back : D.TargetCore → Analytic.A07.targetCore S hS R0 Ra)
    (scalar : channelRank D 0 → OriginalCore S 0 R0)
    (two : channelRank D 2 → OriginalCore S 2 R2)
    (read₀ : ∀ a, (back a).1 = scalar a.1)
    (read₂ : ∀ a, alternatingCoreToOrdered Ra R2 (back a).2.val =
      two (P043NativeEnergyIntegration.targetTwo D a.2))
    (add₀ : ∀ a b, scalar (a + b) = scalar a + scalar b)
    (add₂ : ∀ a b, two (a + b) = two a + two b)
    (s t : D.TargetCore) : back (s + t) = back s + back t := by
  apply original_target_ext S hS R0 Ra R2
  · have h := add₀ s.1 t.1
    have he := congrArg₂ (fun a b => a + b) (read₀ s).symm (read₀ t).symm
    k036_done (read₀ (s + t)).trans (h.trans he)
  · have ho := congrArg two (ordered_sum D s t)
    have h := add₂ (P043NativeEnergyIntegration.targetTwo D s.2)
      (P043NativeEnergyIntegration.targetTwo D t.2)
    have he := congrArg₂ (fun a b => a + b) (read₂ s).symm (read₂ t).symm
    have hl := (alternatingCoreToOrdered Ra R2).map_add (back s).2.val (back t).2.val
    k036_done (read₂ (s + t)).trans (ho.trans (h.trans (he.trans hl.symm)))

end TargetAddition

end Knot036.Atlas
end
