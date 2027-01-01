import K036CapSquareReads
import OrdinaryFirst
import OrdinaryRegion
import AddedWeight
import RetainRead
import RetainedMass
import CylinderReturnSD
import CapsFromCylinder
import OrdinaryStarRead
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxRecDepth 12288
set_option maxHeartbeats 4730000
set_option synthInstance.maxHeartbeats 300000

open Set Function Filter Topology MeasureTheory Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Added

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG06.Rescue809
open Geometry.GG41Original GG28Construction P026Connection P026Ordinary
open NativeFiniteJets P043NativeTensorAlgebra

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "D7" j:arg => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j:arg => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "D28" j:arg => P043GlobalAddedChartData.D28 x d n S hn anchor w hS hAb pos hR j
local notation "D31" j:arg => P043GlobalAddedChartData.D31 x d n S hn anchor w hS hAb pos hR j
local notation "FA" j:arg => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "CA" j:arg => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (selectedCoefficients x d S hS hAb anchor hn (D7 j))


open P030ExactHodge Knot036.Atlas
variable
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))
open KnotHolonomy.P043OriginalWeight KnotHolonomy.P036OriginalDifferentialPhysical
open KnotHolonomy.P036OriginalDifferentialCore P043RotationPhysicalCutoff
open Knot036.Cutoff

variable (s : OriginalCore S 1 R1)
  (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)
local notation "j₀" => (.inr ⟨q, a⟩ : P026NoncapBundle.Index x d n S)
local notation "j" => (.inr (.inr (j₀)) : Normalized809Index x d n S)
local notation "i₀" => (0 : Fin (w.Q.D7.charts.finite.size + 1))
local notation "U" => (D7 j).native.domain (i₀)
local notation "rawAt" R:arg t:arg => P043GlobalNoncapMultiplier.raw x d n S hS hAb anchor hn (D7 j)
  R t (i₀) (j₀)
local notation "rr" => P043GlobalNoncapMultiplier.raw_read x d n S hS hAb anchor hn (D7 j)
local notation "P" => ordinaryPoint x d S q a
local notation "L" => selectedCoordinates x d n S hS hAb anchor hn (D7 j) (i₀)
local notation "H" => selectedHodgeTwo x d n S hn w.Q.g (D7 j) (D8 j) (FA j)
local notation "G" => (D8 j).metric
local notation "A" => (CA j).coefficient (i₀)
local notation "Γ" => (CA j).christoffel (i₀)
local notation "w₀" => originalBaseWeight S hphi
local notation "op" => operatorCore S hS R0 R1 R2 Ra (w₀)
local notation "ord" => NativeTargetJets.alternatingCoreToOrdered Ra R2
local notation "W" => weightedInput S R1 (w₀)
local notation "α" => Analytic.A07.targetCore S hS R0 Ra

include pos hR in
theorem ordinary_projection (z : E4) (hz : z ∈ U) :
    let t : α := runLinear (op) s
    let b := (rawAt R1 (W s))
    let R := jet (Γ) (A) b 1 z
    let B := project G H i₀ z (((w₀).val (P z).val)⁻¹ • R)
    B.1 = (rawAt R0 t.1) z Fin.elim0 ∧
      ∀ v, B.2 v = (rawAt R2 (ord t.2.val)) z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let t : α := runLinear (op) s
  let b := (rawAt R1 (W s))
  let R := jet (Γ) (A) b 1 z
  let T := mfderiv (𝓡 4) (𝓡 4) (P) z
  have hg := ordinary_metric x d n S hS anchor hn w q a z hz
  have hs := ordinary_star_read x d n S hS hAb anchor hn w q a z hz
  have hr := ordinary_first x d n S hS hAb pos anchor hn w hR R1 (W s) q a z hz
  have ha (v : Fin 0 → E4) := (rr R0 t.1 i₀ j₀ z v).trans
    (P043RotationOrdinary.ordered_slots x d n S R0 t.1 q a z v)
  have hb (v : Fin 2 → E4) := (rr R2 (ord t.2.val) i₀ j₀ z v).trans
    (P043RotationOrdinary.ordered_slots x d n S R2 (ord t.2.val) q a z v)
  k036_bind (raw_project S hS R0 R1 R2 Ra (w₀) s G H)
    from_slots [i₀,z,P z,T,L,hz,Equiv.refl (Fin 4),hg,hs,R,
      (rawAt R0 t.1) z,(rawAt R2 (ord t.2.val)) z,hr,ha,hb]

#print axioms ordinary_projection
end Knot036.Added
end
