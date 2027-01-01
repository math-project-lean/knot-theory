import K036IncomingMassChart
import CylinderTargetInverse
import RightBackEnergy
import RetainedClosedOutside
import CapClosedSquare
import LocalGreen036
import SmoothPrimitive036
import TangentEvaluation036
import PureTerms036
import NativeCube036
import OpenComparison036

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 18000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff

namespace Knot036.Coh
open Knot036.Chart Knot036.Trivial Knot036.Clear

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "A" => w.Q.D7.native
local notation "CC" => clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2


open NativeFiniteJets NativeInvariantSmoothing

local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion


open Knot036.Coh Knot036.Clear Knot036.Gaussian Knot036.Cutoff
open NativeTargetJets NativeExteriorJets I13OriginalNormalizedConjugation
open KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P053E28 P043ChannelMeasureTransport
open scoped RealInnerProductSpace
local notation "Bₐ" => (N).D28.native
local notation "R₁" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 1
local notation "Sc" => (ActualNativeCores.Scalar (A) (F) (neutral (Bₐ)) (R₀))
local notation "Grad" => scalarGradient (Bₐ) (R₀) (R₁) w.Q.D7.laws
local notation "InS" => (CC).sourceInsertion 0
local notation "InT" => (CC).targetInsertion 0
local notation "μ₀" i:arg => volume.restrict ((A).domain i)

local notation "Q₀" => zeroTwo (CC)
local notation "One" => (ActualNativeCores.Source (A) (F) (neutral (Bₐ)) (R₁))
local notation "rc" => (R₁).toNativeLinearTransport

private theorem summed {ι X Y Z Qx : Type*} [Fintype ι]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup Qx] [InnerProductSpace ℝ Qx]
    (D : X →ₗ[ℝ] Y) (U : X →ₗ[ℝ] Z) (V : Y →ₗ[ℝ] Qx) (g₁ : X) (f : Y)
    (s : X) (r : ι → X) (he : ∑ j, r j = s)
    (h : ∀ j, inner ℝ (U g₁) (U (r j)) = inner ℝ (V f) (V (D (r j)))) :
    inner ℝ (U g₁) (U s) = inner ℝ (V f) (V (D s)) := by
  rw [← he,map_sum,map_sum,map_sum,inner_sum,inner_sum]
  exact Finset.sum_congr rfl (fun j _ => h j)

theorem green (f : Sc) (s : One) :
    inner ℝ ((InS) ((Grad) f)) ((InS) s) =
      inner ℝ ((InT) ((Q₀) f)) ((InT) ((P) s)) := by
  let r := fun l : Label (A) => portion w.Q.D7.laws (rc) l s
  have he := portion_sum w.Q.D7.laws (rc) s
  have hl (l : Label (A)) :
      inner ℝ ((InS) ((Grad) f)) ((InS) (r l)) =
        inner ℝ ((InT) ((Q₀) f)) ((InT) ((P) (r l))) := by
    have hs := fun (j : (A).Chart) z (_ : z ∈ (A).domain j) =>
      portion_off w.Q.D7.laws (rc) l s j z
    have ht := portion_support w.Q.D7.laws (rc) l s
    k036_bind (local_green x d n S hS hAb pos anchor hn w hR hphi mu f (r l)
      (patch (A) l) (tsupport (factor (A) l))) from_slots
        [factor_compact (A) l,factor_support (A) l,hs,ht]
  k036_bind (summed (P) (sourceInsertionLinear (CC) 0) (targetInsertionLinear (CC) 0)
    ((Grad) f) ((Q₀) f) s r) from_slots [he,hl]

#print axioms green
end Knot036.Coh
end
