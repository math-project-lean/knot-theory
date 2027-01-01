import DualSheet036
import ColumnForms036
import ExitData036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open P037NativeAtlas P037ActualNative P037OriginalFlat P037IncomingGeometry P037IncomingAuxiliary
open Geometry.GG41Original GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P053 SourcePositiveMetricGram
open Manifold
open scoped Manifold
open P037IncomingShort P037Postings Geometry.GG26CanonicalFibre P036OriginalTargetDensity
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open P037SameWitness Knot036.Neck
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "OO" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "c₂" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "μ₂" => actualGG40NativeSeamMeasure x d n hn S anchor B
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := ⟨rfl⟩


local notation "g₂" => P043OutgoingPhysical.metric x d n hn S anchor B hS
local notation "A₂" => P043OutgoingPhysical.atlas x d n hn S anchor B hS
local notation "nc" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "sel" => P043OutgoingPhysical.ChartIndex x d n hn S anchor B hS

local notation "Mρ" => fun (i : sel) (z : Plane) => density4 ((g₂).tensor i z)
local notation "smoothO" => P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS

open SC36P035 Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
local notation "deck₀" => deck x d n S hS hAb pos anchor

local notation "Q₁" => root_read x d n S hS anchor hAb
local notation "col" => root_column x d n S hS anchor hAb
local notation "Cout" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B (deck₀) 0 (-0)

local notation "R₂" => fun (i : sel) => onFrame ((A₂).domain i) ((g₂).tensor i)
  ((g₂).symmetric i) ((g₂).positive i)

open Knot036.NativeGraph NativePositiveWeights


local instance : SigmaCompactSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  P037OutgoingMeasure.outgoingNative_sigmaCompact x d n hn

theorem exit_orth (s : TwoRaw (Cout)) (hs : matchesTwo (Cout) s)
    (u : (Cout).TargetCore) (hp : pairsZero (Cout) s u) :
    letI := c₂; letI := smoothO
    ∀ (g b : NForm OO 2),
      chart_field (nc) b (fun i z => view2 (Q₁) (s i z).2) →
      (∀ i z, z ∈ ((nc) i).target → targetField (Cout) u i z =
        (0,plus_phys (Cout) i z ((col).compContinuousAlternatingMap (coord ((nc) i) g.val z)))) →
      (∫ p, cross (nc) (Mρ) g b p ∂(μ₂)) = 0 := by
  letI := c₂
  letI := smoothO
  intro g b hb hu
  have had : ∀ v w, inner ℝ ((col) v) w = inner ℝ v ((Q₁) w) := by
    intro v w
    rw [component_sum x d n S hS anchor hAb,
      (read_column x d n S hS anchor hAb v).1,
      (read_column x d n S hS anchor hAb v).2,inner_zero_left,zero_add]
  let V := fun p => Real.sqrt 2 * cross (nc) (Mρ) g b p
  have H : ∀ i z, z ∈ ((nc) i).target → V (((nc) i).symm z) =
      twoPair (Cout) s (targetField (Cout) u) i z := by
    intro i z hz
    have h0 := column_forms (nc) (Mρ) (R₂) (exit_book x d n hn S hS anchor B)
      s (col) (Q₁) had b g hb i z hz _ _ _ _ (exit_flat_patch x d n hn S hS anchor B hAb pos i)
      (hs.2.2.2 i z hz)
    unfold twoPair
    rw [hu i z hz]
    exact h0.symm
  have hv := (exit_pull x d n hn S hS anchor B hAb pos hp V H).2
  dsimp only [V] at hv
  rw [integral_const_mul,mul_zero] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by positivity)

#print axioms exit_orth
end Knot036.Tail
end
