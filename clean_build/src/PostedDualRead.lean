import K036TargetReadbacks
import KnotHolonomy.ContractRevision20261029.NativeNormalTopFormPullback
import KnotHolonomy.ContractRevision20261030.ActualRegularOriginalHighFredholm
import ColumnDiagonal
import CurvatureSums
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import P053FirstJetCoercivity
import P053IncomingAdjointReadback
import P053N12OriginalNativeCompleteness
import P053OutgoingAdjointReadback
import P037OriginalCalibratedCopyData
import P053IncomingBallChartMeasure
import P053IncomingCylinderOrientation
import P053N12CompactWeightSameQReadbacks
import P053N12OriginalActualWeightMatching
import P053ProductCoefficientReadback
import P053RefinedHodgeDescent
import P053TailChartMeasure
import OriginalProductInstances
import P053N12OriginalChannelDifferential
import P053OrientedChartMeasure
import P053RefinedCoarseSquare
import P053RefinedSignedCore
import RotationIndex
import K036ForwardSource
import P053N12OriginalCoreDefect
import K036PhysicalMixed
import PostedReturn
import OldCylinderDual
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 1350000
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
local notation "Col" => InitialFibre x d S hS hAb anchor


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

namespace Incoming
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .incomingCylinder j
local notation "Y" => IncomingCylinder
variable (γ δ : ℝ)

local notation "I₀" => SphereTimeModel
local notation "oldC" => P043IncomingCylinderAtlas.oldCharts
local notation "C" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "L" => P053N12OriginalCylinderGenuineCore.Incoming.sourceEquivalence x d n hn S hS hAb anchor G D26 δ (-δ)

open P043OriginalIncomingInverseGeometry
variable (hR : ReductionEndCondition S.bundle S.normalReduction) (tau : capAttachmentTimeOpen x d)
local notation "TZ" => P043NativeEnergyIntegration.targetTwo (C)
local notation "Vt" => Model 3 × ℝ
local notation "dep" => deep
local notation "ap" => activePoint
local notation "pp" => posting n x d S
local notation "Dd" => derivative n x d S hS hn
local notation "frm" => fun (p : dep) => P043OriginalIncomingPhysicalFibre.fibre x d n S hS hAb anchor hR tau ((ap) p)
local notation "go" => gIncoming x d n S hn anchor G
local notation "OIx" => ((IncomingChartIndex × ℝ) × Bool)
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor G D26
local notation "cvZ" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "unwind" => P043OriginalIncomingInverseTensor.tensor x d n S hS hAb anchor hR tau hn G
local notation "TT" => tangent x d S hS hAb anchor (I₀) (oldC) (cvZ)
local notation "mop" => P043OriginalIncomingCylinderHodge.positivePull x d n S hS hAb anchor hR tau 

local notation "valT" => fun (s : (C).TargetCore) => (oldZ) ((TZ) s.2)
local notation "phys" => fun (s : (C).TargetCore) => (unwind) ((valT) s)

theorem old_repeated (s : (C).TargetCore) (p : Y) (v : Fin 2 → Vt) (hv : v 0 = v 1) :
    (TT) ((valT) s) p v = 0 := by
  obtain ⟨i,hi⟩ := (cvZ) p
  have h := tangent_at_chart x d S hS hAb anchor (I₀) (oldC) (cvZ) ((valT) s) i p hi v
  obtain ⟨a,ha,_⟩ := old_selfdual x d n hn S hS hAb anchor G D26 δ s i ((oldC) i p) (((oldC) i).map_source hi)
  rw [h,ha]
  exact diagonal_zero a (mfderiv (I₀) (𝓡 4) ((oldC) i) p) v hv

include pos in
theorem posted_alternating (s : (C).TargetCore) (p : dep) :
    ∃ A : TangentSpace (𝓡 4) ((pp) p) [⋀^Fin 2]→L[ℝ] Fiber S.bundle ((pp) p),
      (phys) s ((pp) p) = A.toContinuousMultilinearMap := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply exists_alt
  intro v hv
  have hv' : ((Dd) p).symm (v 0) = ((Dd) p).symm (v 1) := congrArg ((Dd) p).symm hv
  have he := old_repeated x d n hn S hS hAb anchor G D26 δ s p.val (fun l => ((Dd) p).symm (v l)) hv'
  have hv1 := posted_value x d n hn S hS hAb anchor G D26 pos hR tau ((TZ) s.2) p v
  rw [he,map_zero,smul_zero] at hv1
  exact hv1

include pos in
theorem positive_return (s : (C).TargetCore) (p : dep)
    (A : TangentSpace (𝓡 4) ((pp) p) [⋀^Fin 2]→L[ℝ] Fiber S.bundle ((pp) p))
    (hA : (phys) s ((pp) p) = A.toContinuousMultilinearMap)
    (i : OIx) (z : NativeE 4) (hz : z ∈ ((oldC) i).target) (hp : ((oldC) i).symm z = p.val) :
    ((mop) ((ap) p) i z A).toContinuousMultilinearMap =
      (go) p.val • ((valT) s).val i z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply ContinuousMultilinearMap.ext
  intro v
  let u : Fin 2 → Vt := fun l => mfderiv (𝓡 4) (I₀) ((oldC) i).symm z (v l)
  have h := posted_cancel x d n hn S hS hAb anchor G D26 pos hR tau ((TZ) s.2) p u
  change (frm) p ((phys) s ((pp) p) _) = _ at h
  rw [hA] at h
  have ht : (TT) ((valT) s) p.val u = ((valT) s).val i z v := by
    exact (congrArg (fun q : Y => (TT) ((valT) s) q u) hp.symm).trans
      (tangent_chart x d S hS hAb anchor (I₀) (oldC) (cvZ) ((valT) s) i z hz v)
  have hh := P043OriginalIncomingCylinderHodge.positivePull_read x d n S hS hAb anchor
    hR tau ((ap) p) i z hz A v
  k036_done hh.trans (h.trans (congrArg (fun m : Col => (go) p.val • m) ht))

#print axioms old_repeated
#print axioms posted_alternating
#print axioms positive_return

end Incoming
namespace Outgoing
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .outgoingCylinder j
local notation "Y" => OutgoingCylinder x d n
variable (γ δ : ℝ)

local notation "I₀" => OutgoingNativeProductModel
local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "C" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "L" => P053N12OriginalCylinderGenuineCore.Outgoing.sourceEquivalence x d n hn S hS hAb anchor G D26 δ (-δ)

open P043OriginalOutgoingInverseGeometry
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "TZ" => P043NativeEnergyIntegration.targetTwo (C)
local notation "Vt" => BoundaryCoord × ℝ
local notation "dep" => deep x d n
local notation "ap" => activePoint x d n
local notation "pp" => posting x d n S
local notation "Dd" => derivative x d n hn S hS anchor G
local notation "frm" => fun (p : dep) => (P043OriginalOutgoingCylinderTensor.physicalFrame x d n S hS hAb anchor ((ap) p)).symm
local notation "go" => gOutgoing x d n S hn anchor G
local notation "OIx" => ((OutgoingChartIndex x d n hn × ℝ) × Bool)
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor G D26
local notation "cvZ" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "unwind" => P043OriginalOutgoingInverseTensor.tensor x d n S hS hAb anchor hn G
local notation "TT" => tangent x d S hS hAb anchor (I₀) (oldC) (cvZ)
local notation "mop" => P043OriginalOutgoingCylinderHodge.positivePull x d n S hS hAb anchor hn 

local notation "valT" => fun (s : (C).TargetCore) => (oldZ) ((TZ) s.2)
local notation "phys" => fun (s : (C).TargetCore) => (unwind) ((valT) s)

theorem old_repeated (s : (C).TargetCore) (p : Y) (v : Fin 2 → Vt) (hv : v 0 = v 1) :
    (TT) ((valT) s) p v = 0 := by
  obtain ⟨i,hi⟩ := (cvZ) p
  have h := tangent_at_chart x d S hS hAb anchor (I₀) (oldC) (cvZ) ((valT) s) i p hi v
  obtain ⟨a,ha,_⟩ := old_selfdual x d n hn S hS hAb anchor G D26 δ s i ((oldC) i p) (((oldC) i).map_source hi)
  rw [h,ha]
  exact diagonal_zero a (mfderiv (I₀) (𝓡 4) ((oldC) i) p) v hv

include pos in
theorem posted_alternating (s : (C).TargetCore) (p : dep) :
    ∃ A : TangentSpace (𝓡 4) ((pp) p) [⋀^Fin 2]→L[ℝ] Fiber S.bundle ((pp) p),
      (phys) s ((pp) p) = A.toContinuousMultilinearMap := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply exists_alt
  intro v hv
  have hv' : ((Dd) p).symm (v 0) = ((Dd) p).symm (v 1) := congrArg ((Dd) p).symm hv
  have he := old_repeated x d n hn S hS hAb anchor G D26 δ s p.val (fun l => ((Dd) p).symm (v l)) hv'
  have hv1 := posted_value x d n hn S hS hAb anchor G D26 pos ((TZ) s.2) p v
  rw [he,map_zero,smul_zero] at hv1
  exact hv1

include pos in
theorem positive_return (s : (C).TargetCore) (p : dep)
    (A : TangentSpace (𝓡 4) ((pp) p) [⋀^Fin 2]→L[ℝ] Fiber S.bundle ((pp) p))
    (hA : (phys) s ((pp) p) = A.toContinuousMultilinearMap)
    (i : OIx) (z : NativeE 4) (hz : z ∈ ((oldC) i).target) (hp : ((oldC) i).symm z = p.val) :
    ((mop) ((ap) p) i z A).toContinuousMultilinearMap =
      (go) p.val • ((valT) s).val i z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply ContinuousMultilinearMap.ext
  intro v
  let u : Fin 2 → Vt := fun l => mfderiv (𝓡 4) (I₀) ((oldC) i).symm z (v l)
  have h := posted_cancel x d n hn S hS hAb anchor G D26 pos ((TZ) s.2) p u
  change (frm) p ((phys) s ((pp) p) _) = _ at h
  rw [hA] at h
  have ht : (TT) ((valT) s) p.val u = ((valT) s).val i z v := by
    exact (congrArg (fun q : Y => (TT) ((valT) s) q u) hp.symm).trans
      (tangent_chart x d S hS hAb anchor (I₀) (oldC) (cvZ) ((valT) s) i z hz v)
  have hh := P043OriginalOutgoingCylinderHodge.positivePull_read x d n S hS hAb anchor
    hn ((ap) p) i z hz A v
  k036_done hh.trans (h.trans (congrArg (fun m : Col => (go) p.val • m) ht))

#print axioms old_repeated
#print axioms posted_alternating
#print axioms positive_return

end Outgoing
end Knot036.Atlas
end
