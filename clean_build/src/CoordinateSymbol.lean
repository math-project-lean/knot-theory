import Synthesis
import LocalPair
import FrameOutput
import SourceMatch
import RetainedClosedIntegral
import TwelvePrimal
import PhysicalControls
import BothSlices
import ClosedTargetFrame
import RightCapTarget
import OriginalSamples
import CapSamples

set_option linter.unusedSectionVars false

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 11000

open Set Filter Topology MeasureTheory
open scoped ContDiff Topology BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P037SameWitness NativeFiniteJets

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "Q" => w.Q
local notation "A" => w.Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "g" => w.Q.D8.metric
local notation "Conn" => Analytic.W04.originalConnection x d n S hS hAb anchor hn w.Q
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "PT" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR
local notation "TF" => P038Geometry.originalTargetFrame x d n S hS hAb pos anchor hn w.Q hR
local notation "Pr" => P038Commutator.originalPrimal x d n S hS hAb pos anchor hn w.Q hR
local notation "Sym" => P038Commutator.originalSymbol x d n S hS hAb pos anchor hn w.Q hR
local notation "L" => chartOp x d n S hS hAb pos anchor hn w hR


theorem coordinate_symbol (i : w.Q.D7.native.Chart) (a : FirstMatrix) (b : ZeroMatrix)
    (hL : ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f (w.Q.D7.native.domain i) →
      ∀ z ∈ w.Q.D7.native.domain i, (L) i f z = operate a b f z)
    (z : Plane) (hz : z ∈ w.Q.D7.native.domain i) (ξ : Plane →L[ℝ] ℝ) (v : Fibre) :
    (∑ j : Fin 4, ξ (EuclideanSpace.single j (1 : ℝ)) • a j z v) =
      P046.SymbolMatrix.asdEuclidean (P046Physical.covectorComponents x d n S anchor hn w.Q i z ξ) v := by
  let χ (y : Plane) : ℝ := ξ (y - z)
  let f (y : Plane) : Fibre := χ y • v
  have hχ : ContDiff ℝ ∞ χ := ξ.contDiff.comp (contDiff_id.sub contDiff_const)
  have hf : ContDiff ℝ ∞ f := hχ.smul_const v
  have hχ₀ : χ z = 0 := by simp only [χ, sub_self, map_zero]
  have hχD : HasFDerivAt χ ξ z := by
    have h : HasFDerivAt (fun y : Plane => ξ y - ξ z) ξ z := ξ.hasFDerivAt.sub_const (ξ z)
    simpa only [χ, map_sub] using h
  have hfD : fderiv ℝ f z = ξ.smulRight v := (hχD.smul_const v).fderiv
  have hf₀ : f z = 0 := by simp only [f, hχ₀, zero_smul]
  have hOperate : operate a b f z = ∑ j : Fin 4, ξ (EuclideanSpace.single j (1 : ℝ)) • a j z v := by
    rw [operate, hf₀, map_zero, zero_add, hfD]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact map_smul (a j z) (ξ (EuclideanSpace.single j (1 : ℝ))) v
  have hCoordinates := (hL f hf.contDiffOn z hz).trans hOperate

  let s : Plane → NativeOrdered 4 1 ((F) i) := fun y => (SI) i y v
  let p : Plane → NativeOrdered 4 1 ((F) i) := fun y => χ y • s y
  let D := orderedCovariantTensor (Conn) i p z
  have hSmoothInverse := P038Geometry.originalPhysicalSourceInverse_smooth x d n S hS hAb pos anchor hn w.Q hR i
  have hSmoothS : ContDiffOn ℝ ∞ s ((A).domain i) := hSmoothInverse.clm_apply contDiffOn_const
  have hsD : DifferentiableAt ℝ s z :=
    (hSmoothS.contDiffAt (((A).domain_open i).mem_nhds hz)).differentiableAt (by simp)
  have hInput : (fun y : Plane => (SI) i y (f y)) = p := by
    funext y
    exact map_smul ((SI) i y) (χ y) v
  have hNative : (L) i f z = (PT) i z (Knot036.Cutoff.project (g) (H) i z D) := by
    have h := congrArg (fun q : Plane → NativeOrdered 4 1 ((F) i) =>
      (PT) i z (Knot036.Cutoff.project (g) (H) i z (orderedCovariantTensor (Conn) i q z))) hInput
    k036_done h
  have hLeibniz := P038Commutator.originalPrimal_scalar_leibniz
    x d n S hS hAb pos anchor hn w.Q hR i χ s z hz hχD.differentiableAt hsD
  have hSymbol : (Pr) i p z hz = (Sym) i z hz ξ (s z) := by
    simpa only [p, hχD.fderiv, hχ₀, zero_smul, add_zero] using hLeibniz
  have hCovariant := P038Commutator.originalPrimal_covariant x d n S hS hAb pos anchor hn w.Q hR i p z hz
  have hFrame := frame_output x d n S hS hAb pos anchor hn w.Q hR i z hz D
  let output := fun q : P030PointwiseTarget.Exterior (A) (F) (H) (g) (N).D28.native i z hz =>
    P038Geometry.originalHalfDensity x d n S anchor hn w.Q i z • (TF) i ⟨z, hz⟩ q
  have hOut := congrArg output (hCovariant.symm.trans hSymbol)
  have hPhysical : (L) i f z =
      P038Commutator.originalPhysicalPrimalSymbol x d n S hS hAb pos anchor hn w.Q hR i z hz ξ v := by
    k036_done hNative.trans (hFrame.trans hOut)
  exact hCoordinates.symm.trans (hPhysical.trans
    (P046Physical.actual_physical_primal x d n S hS hAb pos anchor hn w.Q hR i z hz ξ v))

#print axioms coordinate_symbol

end Knot036.Chart
end
