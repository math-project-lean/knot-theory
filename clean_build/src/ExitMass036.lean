import RecoverMass036
import ExitData036
import ColumnForms036
import QuietForms036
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
local notation "π₂" => outgoingNativeToPhysical x d n hn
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
local notation "Q₀" => axis_read x d n S hS anchor hAb
local notation "Cout" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B (deck₀) 0 (-0)
local notation "W₂" => fun t : ℝ => P043OutgoingPhysical.weight x d n hn S anchor B hS t (-t)

local notation "R₂" => fun (i : sel) => onFrame ((A₂).domain i) ((g₂).tensor i)
  ((g₂).symmetric i) ((g₂).positive i)

open Knot036.NativeGraph NativePositiveWeights

local notation "H₂" => fun p : OO => height (Cout) (W₂) (π₂ p)

local notation "r₂" => actualOutgoingNativeEndHeight x d n hn


local instance : SigmaCompactSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  P037OutgoingMeasure.outgoingNative_sigmaCompact x d n hn

theorem exit_samples (s : OneRaw (Cout)) (q : ℝ) (f : ℕ → ℝ) (hs : Observed (Cout) (W₂) s q f) :
    letI := c₂; letI := smoothO
    ∀ a b : NForm OO 1,
      chart_field (nc) a (fun i z => view1 (Q₀) (s i z)) →
      chart_field (nc) b (fun i z => view1 (Q₁) (s i z)) →
      sample_mass (μ₂) n (H₂) q (stream (nc) (R₂) a b) f := by
  letI := c₂
  letI := smoothO
  intro a b ha hb j
  let v := fun p : OO => curtain ((H₂) p - (q+j))^2 * stream (nc) (R₂) a b p
  apply exit_pull x d n hn S hS anchor B hAb pos (hs j) v
  intro i z hz
  have he := stream_eq (nc) (Mρ) (R₂) (Q₀) (Q₁)
    (component_sum x d n S hS anchor hAb) (exit_book x d n hn S hS anchor B) s a b ha hb i z hz
  dsimp only [v,strip,oneSq]
  rw [he,exit_source x d n hn S hS anchor B hAb pos i z hz,exit_projection x d n hn S hS anchor B i z]
  <;> rfl

theorem exit_mass (s : TwoRaw (Cout)) (t : ℝ) (ht : 0 < t)
    (hs : matchesTwo (Cout) s)
    (hi : ∃ c, IntegralValue (Cout) (twoSq (Cout) (weightedT (Cout) ((W₂) t) s)) c) :
    letI := c₂; letI := smoothO
    ∀ (u v : NForm OO 0) (a b : NForm OO 2),
      dual_data (nc) (Mρ) (R₂) s →
      chart_field (nc) u (fun i z => view0 (Q₀) (s i z).1) →
      chart_field (nc) v (fun i z => view0 (Q₁) (s i z).1) →
      chart_field (nc) a (fun i z => view2 (Q₀) (s i z).2) →
      chart_field (nc) b (fun i z => view2 (Q₁) (s i z).2) →
      Integrable (pool (nc) (Mρ) u v a b) (μ₂) := by
  letI := c₂
  letI := smoothO
  intro u v a b h hu hv ha hb
  obtain ⟨k,hk⟩ := hi
  let w := fun p : OO => ((W₂) t).val (π₂ p)
  apply recover_mass (μ₂) (r₂) w _ (actualOutgoingNativeEndHeight_sublevel_compact x d n hn 0) (out_continuous x d n hn S hS anchor B t) (fun p => ((W₂) t).pos _)
  · intro p hp
    dsimp only [w]
    rw [out_exp x d n hn S hS anchor B t p hp]
    exact Real.one_le_exp (mul_pos ht hp).le
  refine (exit_pull x d n hn S hS anchor B hAb pos hk (fun p => w p ^ 2 * pool (nc) (Mρ) u v a b p) ?_).1
  intro i z hz
  have he := pool_eq (nc) (Mρ) (R₂) (Q₀) (Q₁)
    (component_sum x d n S hS anchor hAb) (exit_book x d n hn S hS anchor B) s u v a b hu hv ha hb h i z hz
      _ _ _ _ (exit_flat_patch x d n hn S hS anchor B hAb pos i) (hs.2.2.2 i z hz)
  dsimp only [w,twoSq,weightedT]
  rw [he,exit_projection x d n hn S hS anchor B i z,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  <;> rfl

#print axioms exit_samples
#print axioms exit_mass
end Knot036.Tail
end
