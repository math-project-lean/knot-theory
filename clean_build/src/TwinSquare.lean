import K036CapSquareReads
import AtlasSquare
import CylinderReturnSD
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037OriginalFlat P037ActualNative P037NativeAtlas P037ProductCalibration
open Geometry.GG41Original Geometry.GG41Product NativeCompactCore
open KnotHolonomy.ContractRevision20261109 SourceActualCapSphereRegularity
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry

open Geometry.GG41ProductMeasure
open KnotHolonomy.Dots.Development.ImmersedCobordism
universe u

open P053E29Cap
open SourceEndpointContracts
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open scoped P053E29Cap
set_option synthInstance.maxHeartbeats 300000
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n] (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)


open P036OriginalTargetDensity P043NativeChannelCores
open P037OrientedCharts
open P043RotationRestrictedCore SourceCapFilledHausdorff
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space

open P053N12OriginalChannelDifferential
open scoped RealInnerProductSpace InnerProductSpace

open P037IncomingAuxiliary P037IncomingGeometry P039FlatSignedSource P043RotationNativeCoordinates
open SourceCapBranchedCarrier SourceCapFilledChartedSpace

open P037Hodge P037BandFields ASDAdjoint

open ASDGeometry ASDCharacteristicNumbers ASDNormalConventions
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043RotationPhysicalCutoff
open Knot036.Return
variable (pos : PositiveNormalConvention S)


open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037SameWitness KnotHolonomy.P036OriginalNativeHodgeData
variable (w : Paired x d n S hn anchor)
variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)



open P043RotationOriginalEndPartition P026Ordinary
variable (hR : ReductionEndCondition S.bundle S.normalReduction)
    (tau : capAttachmentTimeOpen x d)
local notation "PI" => P043OriginalIncomingInverseGeometry.posting n x d S
local notation "PO" => P043OriginalOutgoingInverseGeometry.posting x d n S
local notation "f" => fA x d n S hn anchor w.B
local notation "g" => gA x d n S hn anchor w.B
local notation "Qi" => P043RotationCylinderRefinementEnergy.Incoming.QuotientCore x d n hn S hS hAb anchor w.B D26
local notation "Qo" => P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore x d n hn S hS hAb anchor w.B D26
local notation "oi" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor w.B D26
local notation "oo" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor w.B D26
local notation "ki" => P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w
local notation "ko" => P043OriginalOutgoingCylinderCore.core x d n S hS hAb pos anchor hn w
local notation "bi" => Incoming.toRetained x d n hn S hS hAb anchor D26 pos w hR tau
local notation "bo" => Outgoing.toRetained x d n hn S hS hAb anchor D26 pos w
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
          (originalNativeAdjoint S) r)


private theorem twinCases {X Y Z : Type*} (left : X → Z) (right : Y → Z)
    (sep : Disjoint (range left) (range right)) (P : Z → Prop)
    (hl : ∀ q, left q ∉ range right → P (left q))
    (hr : ∀ q, right q ∉ range left → P (right q))
    (hz : ∀ z, z ∉ range left → z ∉ range right → P z) (z : Z) : P z := by
  by_cases h : z ∈ range left
  · change ∃ q, left q = z at h
    exact Eq.mp (congrArg P h.choose_spec)
      (hl h.choose (fun k => Set.disjoint_left.mp sep ⟨h.choose, rfl⟩ k))
  by_cases k : z ∈ range right
  · change ∃ q, right q = z at k
    exact Eq.mp (congrArg P k.choose_spec)
      (hr k.choose (fun j => Set.disjoint_left.mp sep j ⟨k.choose, rfl⟩))
  exact hz z h k

private theorem twinWeight {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b : ℝ} {u v : V} (h : u = a ^ 2 • v) (e : a = b) :
    u = b ^ 2 • v :=
  h.trans (congrArg (fun t : ℝ => t ^ 2 • v) e)

theorem twin_square (a : OriginalCore S r R) (i : Qi r) (o : Qo r)
    (hi : (oi) i = (ki) R a) (ho : (oo) o = (ko) R a)
    (p : Complement S.completion) :
    physicalTensor S R ((bi) R i) p + physicalTensor S R ((bo) R o) p =
      g p.val ^ 2 • physicalTensor S R a p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  refine twinCases PI PO (ranges_disjoint x d n S)
    (fun z => physicalTensor S R ((bi) R i) z + physicalTensor S R ((bo) R o) z =
      g z.val ^ 2 • physicalTensor S R a z) ?_ ?_ ?_ p
  · intro q hpo
    have hz := Outgoing.backward_outside x d n hn S hS hAb anchor D26 pos w R o (PI q) hpo
    refine ((congrArg (fun t => physicalTensor S R ((bi) R i) (PI q) + t) hz).trans
      (add_zero _)).trans ?_
    apply ContinuousMultilinearMap.ext
    intro v
    exact twinWeight (Incoming.backward_forward x d n hn S hS hAb anchor D26 pos w hR tau R a i hi q v)
      (incoming_g_at_posting x d n S hn anchor w.B q)
  · intro q hpi
    have hz := Incoming.backward_outside x d n hn S hS hAb anchor D26 pos w hR tau R i (PO q) hpi
    refine ((congrArg (fun t => t + physicalTensor S R ((bo) R o) (PO q)) hz).trans
      (zero_add _)).trans ?_
    apply ContinuousMultilinearMap.ext
    intro v
    exact twinWeight (Outgoing.backward_forward x d n hn S hS hAb anchor D26 pos w R a o ho q v)
      (outgoing_g_at_posting x d n S hn anchor w.B q)
  · intro z hpi hpo
    have hi₀ := Incoming.backward_outside x d n hn S hS hAb anchor D26 pos w hR tau R i z hpi
    have ho₀ := Outgoing.backward_outside x d n hn S hS hAb anchor D26 pos w R o z hpo
    have hv := g_zero_outside x d n S hn anchor w.B z hpi hpo
    have he : g z.val ^ 2 = 0 := (congrArg (fun c : ℝ => c ^ 2) hv).trans (zero_pow (by decide : 2 ≠ 0))
    refine ((congrArg₂ (fun u v => u + v) hi₀ ho₀).trans (zero_add _)).trans ?_
    apply ContinuousMultilinearMap.ext
    intro v
    exact ((congrArg (fun c : ℝ => c • physicalTensor S R a z v) he).trans (zero_smul ℝ _)).symm

theorem assembled_rank (a b c d₁ : OriginalCore S r R) (i : Qi r) (o : Qo r)
    (hi : (oi) i = (ki) R a) (ho : (oo) o = (ko) R a)
    (hc : c = (bi) R i) (hd : d₁ = (bo) R o)
    (hb : ∀ p : Complement S.completion, physicalTensor S R b p =
        f p.val ^ 2 • physicalTensor S R a p) :
    b + (c + d₁) = a := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  refine (congrArg₂ (fun u v => b + (u + v)) hc hd).trans ?_
  apply original_ext S R
  intro p
  have hu : physicalTensor S R (b + ((bi) R i + (bo) R o)) p =
      physicalTensor S R b p + physicalTensor S R ((bi) R i + (bo) R o) p :=
    congrFun ((physicalTensorLinear S R).map_add b ((bi) R i + (bo) R o)) p
  have hv : physicalTensor S R ((bi) R i + (bo) R o) p =
      physicalTensor S R ((bi) R i) p + physicalTensor S R ((bo) R o) p :=
    congrFun ((physicalTensorLinear S R).map_add ((bi) R i) ((bo) R o)) p
  refine hu.trans ?_
  have hg := twin_square x d n hn S hS hAb anchor D26 pos w hR tau R a i o hi ho p
  have h₂ : physicalTensor S R ((bi) R i + (bo) R o) p =
      g p.val ^ 2 • physicalTensor S R a p := by
    exact hv.trans hg
  refine (congrArg₂ (fun u v => u + v) (hb p) h₂).trans ?_
  apply ContinuousMultilinearMap.ext
  intro v
  let value := physicalTensor S R a p v
  exact (add_smul (f p.val^2) (g p.val^2) value).symm.trans
    ((congrArg (fun c : ℝ => c • value) (original_circle x d n S hn anchor w.B p.val)).trans
      (one_smul ℝ value))

#print axioms twin_square
#print axioms assembled_rank
end Knot036.Atlas
end
