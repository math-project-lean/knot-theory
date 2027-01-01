import OrdinaryRegion
import OrdinaryFirst
import RetainedMassProduct
import RetainedLift
import PhysicalControls
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import AddedData
import CapTangentSquare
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
local notation "π" => (D7 j).native.projection (i₀)
local notation "rawAt" R:arg t:arg => P043GlobalNoncapMultiplier.raw x d n S hS hAb anchor hn (D7 j)
  R t (i₀) (j₀)
local notation "rr" => P043GlobalNoncapMultiplier.raw_read x d n S hS hAb anchor hn (D7 j)
local notation "P" => ordinaryPoint x d S q a
local notation "L" => selectedCoordinates x d n S hS hAb anchor hn (D7 j) (i₀)
local notation "w₀" => originalBaseWeight S hphi
local notation "ord" => NativeTargetJets.alternatingCoreToOrdered Ra R2
local notation "W" => weightedInput S R1 (w₀)
local notation "α" => Analytic.A07.targetCore S hS R0 Ra
local notation "f" => fC x d n S hn anchor w.B

open P037OriginalSourceSections
local notation "full" => P043GlobalSelectedSourceEnergy.fullData x d n S hn anchor w hS hAb pos hR
local notation "F" => P043RotationCompactOriginal.core x d n S hn anchor w hS hAb pos hR R1
local notation "F₀" => P043RotationCompactOriginalTarget.core x d n S hS hAb anchor hn w pos hR R0 Ra R2
local notation "Obs" => Knot036.SelectedOutput.observation x d n S hS hAb anchor hn w pos hR

theorem ordinary_scaled (z : E4) :
    (rawAt R1 (W s)) z = (w₀).val (P z).val • (rawAt R1 s) z := by
  have ha (v : Fin 1 → E4) := (rr R1 s i₀ j₀ z v).trans
    (P043RotationOrdinary.ordered_slots x d n S R1 s q a z v)
  have hb (v : Fin 1 → E4) := (rr R1 (W s) i₀ j₀ z v).trans
    (P043RotationOrdinary.ordered_slots x d n S R1 (W s) q a z v)
  k036_bind (raw_weight S R1 (w₀) s (V:=(FA j) (i₀))) from_slots [P,z,L,
    (rawAt R1 s) z,(rawAt R1 (W s)) z,ha,hb]


theorem ordinary_output (t : α) (z : E4) (hz : z ∈ U) (v : Fin 2 → E4) :
    Obs (F₀ t.1 t.2) j z v =
      f (π z) • (L ((rawAt R0 t.1) z Fin.elim0), L ((rawAt R2 (ord t.2.val)) z v)) := by
  have hr := Knot036.SelectedOutput.original_sample x d n S hS hAb anchor hn w pos hR R0 Ra R2
    t.1 t.2 j₀ z hz v
  have ha := rr R0 t.1 i₀ j₀ z Fin.elim0
  have hb := rr R2 (ord t.2.val) i₀ j₀ z v
  k036_done hr.trans (congrArg (fun e : AdjointModel × AdjointModel => f (π z) • e)
    (congrArg₂ Prod.mk ha.symm hb.symm))


theorem ordinary_input (y : E4) (hy : y ∈ U) (v : Fin 1 → E4) :
    (full (F s)).value j y v = f (π y) • L ((rawAt R1 s) y v) := by
  let jj : AllRetainedIndex x d n S := ⟨j, ⟨j₀, rfl⟩⟩
  let src := P043RotationCompactOriginal.source x d n S hn anchor w hS hAb pos hR R1 s
  have hdom := P043RotationCanonicalSection.sourceDomain_own
    (index := allRetainedIndex x d n S) w.Q.D7.charts w.Q.g w.Q.D5 jj y hy
  have hc := P043RotationCanonicalSection.one_on_source src jj y hdom
  have hcAt := congrArg (fun T : E4 →L[ℝ] AdjointModel => T (v 0)) hc
  have hsrc := P043RotationOriginalSource.sourceSection_one x d n S hn anchor w hS hAb pos hR R1 s jj y (v 0)
  have hj : P043RotationOriginalSource.noncapIndex x d n S jj = j₀ :=
    P043RotationOriginalSource.noncapIndex_mk x d n S j₀
  have hv : (fun _ : Fin 1 => v 0) = v := by
    funext k
    exact congrArg v (Subsingleton.elim 0 k)
  let native := fun ℓ : P026NoncapBundle.Index x d n S => P043RotationNoncap.ordered x d n S R1 s ℓ y
  have hIndex := congrArg (fun l => native l (fun _ => v 0)) hj
  have hInput := congrArg (fun b : Fin 1 → E4 => native j₀ b) hv
  have hUnweighted :
      P037OriginalSourceSections.canonicalOne src j y (v 0) = native j₀ v := by
    k036_done hcAt.trans (hsrc.trans (hIndex.trans hInput))
  have hRead := P043RotationCompactReadbacks.original_full_data x d n S hS hAb anchor hn w pos hR
    R1 s j y hy v
  have hScaled := congrArg (fun b : AdjointModel => f (π y) • b)
    (hUnweighted.trans (rr R1 s i₀ j₀ y v).symm)
  k036_done hRead.trans hScaled

#print axioms ordinary_scaled
#print axioms ordinary_output
#print axioms ordinary_input
end Knot036.Added
end
