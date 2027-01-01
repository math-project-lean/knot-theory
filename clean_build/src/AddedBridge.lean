import K036ExplicitApplication
import PhysicalControls
import OutgoingRetainedBand
import RankTurn
import TwinSquare
import ClosedCapSquare
import OriginalPhysicalSquare
import AddedMove

set_option linter.unusedSectionVars false

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4480000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 12288

open Set Filter Topology
open scoped Topology ContDiff
namespace Knot036.Added

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction P026Connection
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeFiniteJets NativePositiveWeights P043GlobalAddedChartEnergy
open Knot036.Cutoff P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open P026FullBundle P030ExactHodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (w : P037SameWitness.Paired x d n S hn anchor)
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
local notation "D29" j:arg => P043GlobalAddedChartData.D29 x d n S hn anchor w hS hAb pos hR j
local notation "D31" j:arg => P043GlobalAddedChartData.D31 x d n S hn anchor w hS hAb pos hR j
local notation "FA" j:arg => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "CA" j:arg => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (selectedCoefficients x d S hS hAb anchor hn (D7 j))
local notation "enc" j:arg => selectedCoordinates x d n S hS hAb anchor hn (D7 j)
local notation "idx" j:arg => (D7 j).charts.finite.index

variable {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)


local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "I₀" => w.Q.D7.native
local notation "X" => ActualTwoCapAttachment x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "p₀" => (0 : Fin (w.Q.D7.charts.finite.size+1))
local notation "F₀" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "full" => P043GlobalSelectedSourceEnergy.fullData x d n S hn anchor w hS hAb pos hR
local notation "W" => coreEquiv ((CC).ordered 1).toNativeLinearTransport (CC).weight
local notation "HA" j:arg => selectedHodgeTwo x d n S hn w.Q.g (D7 j) (D8 j) (FA j)
local notation "encA" j:arg => (enc j) (p₀)
local notation "extA" => expand x d n S hS hAb pos anchor hn w hR hphi mu
local notation "dom" j:arg => (D7 j).native.domain (p₀)
local notation "π₁" j:arg => (D7 j).native.projection (p₀)
local notation "col" j:arg => (FA j) (p₀)
local notation "metric₁" j:arg => (D8 j).metric
local notation "Obs₁" => readPair x d n S hS hAb pos anchor hn w hR
local notation "Ord₁" j:arg => NativeOrdered 4 1 (col j)
local notation "Ord₂" j:arg => NativeOrdered 4 2 (col j)

local notation "arrow" => leg x d n S anchor hn w
local notation "clr" => colourLift x d n S hS hAb pos anchor hn w hR
local notation "WA" j:arg => (fun y => (CC).weight.val ((π₁ j) y))
local notation "der" j:arg => (D7 j).native.derivative
local notation "addedCut" j:arg f:arg => (fun y => f ((π₁ j) y))
/-- The full differential comparison written in a new chart of the same physical family. -/
def InChart (r : (CC).SourceCore) (t : (CC).TargetCore) (f : X → ℝ) (m : ℝ)
    (j : J) (y : E4) : Prop :=
  let Q := ((WA j) y)⁻¹ •
    orderedCovariantTensor (CA j) (p₀) ((extA (W r) j).val (p₀)) y
  SlotSymbol (metric₁ j) (HA j) (p₀) y (project (metric₁ j) (HA j) (p₀) y Q)
    (Obs₁ t j y) (fderiv ℝ (addedCut j f) y) m

local notation "atJ" => InChart x d n S hS hAb pos anchor hn w hR hphi mu

private theorem smoothAtLift {M : Type*} [TopologicalSpace M] [T2Space M]
    (A : NativeAtlasData M) (laws : NativeAtlasLaws A) (k l : A.Chart)
    (y z : A.Model) (hy : y ∈ A.domain k) (hz : z ∈ A.domain l)
    (hp : A.projection k y = A.projection l z) (f : M → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun b => f (A.projection l b)) (A.domain l)) :
    ContDiffAt ℝ ∞ (fun b => f (A.projection k b)) y := by
  let liftWitness := laws.lift_complete k l y z hy hz hp
  let a := liftWitness.choose
  have info := liftWitness.choose_spec
  have hs := smooth_from_chart (A := A) l f hf a info.2.1 y info.2.2.1
  exact (congrArg (fun b => ContDiffAt ℝ ∞ (fun v => f (A.projection b v)) y) info.1).mp hs

theorem chart_smooth (f : X → ℝ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun z => f ((I₀).projection i z)) ((I₀).domain i))
    (j : J) (y : E4) (hy : y ∈ dom j) :
    ContDiffAt ℝ ∞ (addedCut j f) y := by
  let cv := (I₀).covers ((π₁ j) y)
  let i := cv.choose
  let pt := cv.choose_spec
  let z := pt.choose
  have hz := pt.choose_spec.1
  have hp := pt.choose_spec.2
  k036_bind (smoothAtLift (D7 j).native (D7 j).laws) from_slots
    [p₀,Fin.succ i,y,z,hy,hz,hp.symm,f,hf i]

private theorem normalized_arrow {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (J' : Y ≃ₗᵢ[ℝ] V) (u : V) (v : Y) (s t : ℝ) (hs : s = t) (h : u = J' v) :
    s⁻¹ • u = J' (t⁻¹ • v) := by
  exact (congrArg₂ (fun (a : ℝ) (b : V) => a⁻¹ • b) hs h).trans (map_smul J' t⁻¹ v).symm


private theorem symbolOnLift (BL : NativeAdjointLaws (CC).atlas (CC).atlasLaws (CC).colour (CC).adjoint)
    (r : (CC).SourceCore) (t : (CC).TargetCore) (f : X → ℝ) (m : ℝ)
    (j : J) (i : (I₀).Chart) (z : E4) (hz : z ∈ (I₀).domain i)
    (a : (D7 j).native.Arrow) (hk : (D7 j).native.sourceChart a = i.succ)
    (hl : (D7 j).native.targetChart a = p₀) (ha : z ∈ (D7 j).native.arrowDomain a)
    (hp : (I₀).projection i z = (π₁ j) ((D7 j).native.arrow a z))
    (hy : (D7 j).native.arrow a z ∈ dom j)
    (hf : DifferentiableAt ℝ (addedCut j f) ((D7 j).native.arrow a z))
    (h : atJ r t f m j ((D7 j).native.arrow a z)) :
    SymbolAt (CC) (nativeCore (CC) BL r - t) f ((I₀).projection i z) m := by
  let U := (D7 j).native
  let y := U.arrow a z
  let L := U.derivative a z
  let c := k036_call (clr j) [i,a,hk,hl,z]
  have hd := k036_call (slope_arrow U) [a,z,ha,Fin.succ i,p₀,hk,hl,y,Eq.refl y,f,hf]
  have ht := (D7 j).laws.arrow_orientation a z ha
  have hg : ∀ v u, (metric₁ j).tensor (p₀) y (L v) (L u) = w.Q.D8.metric.tensor i z v u := by
    intro v u
    have hL := P037PairedNative.abstractLift_metric U (metric₁ j) i.succ (p₀) a z y ha hk hl rfl v u
    have hM := P043GlobalAddedChartData.old_metric x d n S hn anchor w hS j i z
    k036_done hL.trans (congrArg (fun b : E4 →L[ℝ] E4 →L[ℝ] ℝ => b v u) hM)
  have hs := k036_call (selected_copy x d n S hn w.Q.g w.Q.D7 w.Q.D8 (F₀)
    (D7 j) (D8 j) (FA j)) [i,z,p₀,y,L,c,ht,hg]
  let Q := ((WA j) y)⁻¹ •
    orderedCovariantTensor (CA j) (p₀) ((extA (W r) j).val (p₀)) y
  have hjet (v : Fin 2 → E4) :
      (((CC).weight.val ((I₀).projection i z))⁻¹ •
        orderedCovariantTensor (CC).connection i ((W r).val i) z) v =
      c (Q (fun k => L (v k))) := by
    have hu := k036_call (jet_arrow x d n S hS hAb pos anchor hn w hR hphi mu)
      [W r,j,i,a,hk,hl,z,ha,v]
    have hw := congrArg (CC).weight.val hp
    k036_done normalized_arrow c _ _ _ _ hw hu
  have hpair := k036_call (pair_arrow x d n S hS hAb pos anchor hn w hR hphi mu)
    [t,j,i,a,hk,hl,z,ha,hz]
  k036_bind (slot_lift (metric₁ j) (HA j) (p₀) y (CC)) from_slots
    [i,z,L,c,BL,hz,hy,Equiv.refl (Fin 4),hg,hs,f,m,r,t,Q,Obs₁ t j y,
     fderiv ℝ (addedCut j f) y,hd,hjet,hpair,h]

private theorem moveLift {α : Type*} (P : α → Prop) (a b : α)
    (e : a = b) (h : P a) : P b := (congrArg P e).mp h

theorem chart_symbol (BL : NativeAdjointLaws (CC).atlas (CC).atlasLaws (CC).colour (CC).adjoint)
    (r : (CC).SourceCore) (t : (CC).TargetCore) (f : X → ℝ) (m : ℝ)
    (j : J) (y : E4) (hy : y ∈ dom j)
    (hf : DifferentiableAt ℝ (addedCut j f) y)
    (h : atJ r t f m j y) :
    SymbolAt (CC) (nativeCore (CC) BL r - t) f ((π₁ j) y) m := by
  let cv := (I₀).covers ((π₁ j) y)
  let i := cv.choose
  let pt := cv.choose_spec
  let z := pt.choose
  have hz := pt.choose_spec.1
  have hp := pt.choose_spec.2
  let U := (D7 j).native
  let liftWitness := k036_call ((D7 j).laws.lift_complete) [Fin.succ i,p₀,z,y,hz,hy,hp]
  let a := liftWitness.choose
  have info := liftWitness.choose_spec
  let liftClaim := fun b : E4 =>
    (I₀).projection i z = (π₁ j) b → b ∈ dom j →
    DifferentiableAt ℝ (addedCut j f) b → atJ r t f m j b →
    SymbolAt (CC) (nativeCore (CC) BL r - t) f ((I₀).projection i z) m
  have along := k036_call (symbolOnLift x d n S hS hAb pos anchor hn w hR hphi mu)
    [BL,r,t,f,m,j,i,z,hz,a,info.1,info.2.1,info.2.2.1]
  have h₀ := k036_call (k036_call (moveLift liftClaim) [U.arrow a z,y,info.2.2.2,along]) [hp,hy,hf,h]
  k036_done (congrArg (fun p => SymbolAt (CC) (nativeCore (CC) BL r - t) f p m) hp).mp h₀

#print axioms InChart
#print axioms chart_smooth
#print axioms chart_symbol
end Knot036.Added
end
