import RecoverMass036
import EntryData036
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
local notation "NN" => ActualIncomingNativeCap x d
local notation "π₁" => physicalProjection x d n
local notation "c₁" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "μ₁" => P037IncomingMeasure.nativeMeasure x d n hn S hS
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

local notation "g₁" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS
local notation "A₁" => P043IncomingPhysicalAtlas.atlas x d n
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "smoothI" => P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "ic" => fun _ : Unit => (L).toPartialDiffeomorph
local notation "Iρ" => fun (i : Unit) (z : Plane) => density4 ((g₁).tensor i z)

open SC36P035 Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
local notation "deck₀" => deck x d n S hS hAb pos anchor

local notation "Q₁" => root_read x d n S hS anchor hAb
local notation "Q₀" => axis_read x d n S hS anchor hAb
local notation "Cin" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B (deck₀) 0 (-0)
local notation "W₁" => fun t : ℝ => P043IncomingPhysicalWeight.weight x d n hn S anchor B t (-t)

local notation "R₁" => fun (i : Unit) => onFrame ((A₁).domain i) ((g₁).tensor i)
  ((g₁).symmetric i) ((g₁).positive i)

open Knot036.NativeGraph NativePositiveWeights

local notation "H₁" => fun p : NN => height (Cin) (W₁) (π₁ p)

local notation "r₁" => endHeight x d

theorem entry_samples (s : OneRaw (Cin)) (q : ℝ) (f : ℕ → ℝ) (hs : Observed (Cin) (W₁) s q f) :
    letI := c₁; letI := smoothI
    ∀ a b : NForm NN 1,
      chart_field (ic) a (fun i z => view1 (Q₀) (s i z)) →
      chart_field (ic) b (fun i z => view1 (Q₁) (s i z)) →
      sample_mass (μ₁) n (H₁) q (stream (ic) (R₁) a b) f := by
  letI := c₁
  letI := smoothI
  intro a b ha hb j
  let v := fun p : NN => curtain ((H₁) p - (q+j))^2 * stream (ic) (R₁) a b p
  apply entry_pull x d n hn S hS anchor B hAb pos (hs j) v
  intro i z hz
  have he := stream_eq (ic) (Iρ) (R₁) (Q₀) (Q₁)
    (component_sum x d n S hS anchor hAb) (entry_book x d n hn S hS anchor B) s a b ha hb i z hz
  dsimp only [v,strip,oneSq]
  rw [he,entry_source x d n hn S hS anchor B hAb pos i z hz,entry_projection x d n hn S anchor B i z]
  <;> rfl

theorem entry_mass (s : TwoRaw (Cin)) (t : ℝ) (ht : 0 < t)
    (hs : matchesTwo (Cin) s)
    (hi : ∃ c, IntegralValue (Cin) (twoSq (Cin) (weightedT (Cin) ((W₁) t) s)) c) :
    letI := c₁; letI := smoothI
    ∀ (u v : NForm NN 0) (a b : NForm NN 2),
      dual_data (ic) (Iρ) (R₁) s →
      chart_field (ic) u (fun i z => view0 (Q₀) (s i z).1) →
      chart_field (ic) v (fun i z => view0 (Q₁) (s i z).1) →
      chart_field (ic) a (fun i z => view2 (Q₀) (s i z).2) →
      chart_field (ic) b (fun i z => view2 (Q₁) (s i z).2) →
      Integrable (pool (ic) (Iρ) u v a b) (μ₁) := by
  letI := c₁
  letI := smoothI
  intro u v a b h hu hv ha hb
  obtain ⟨k,hk⟩ := hi
  let w := fun p : NN => ((W₁) t).val (π₁ p)
  apply recover_mass (μ₁) (r₁) w _ (endHeight_sublevel_compact x d 0) (in_continuous x d n hn S anchor B t) (fun p => ((W₁) t).pos _)
  · intro p hp
    dsimp only [w]
    rw [in_exp x d n hn S anchor B t p hp]
    exact Real.one_le_exp (mul_pos ht hp).le
  refine (entry_pull x d n hn S hS anchor B hAb pos hk (fun p => w p ^ 2 * pool (ic) (Iρ) u v a b p) ?_).1
  intro i z hz
  have he := pool_eq (ic) (Iρ) (R₁) (Q₀) (Q₁)
    (component_sum x d n S hS anchor hAb) (entry_book x d n hn S hS anchor B) s u v a b hu hv ha hb h i z hz
      _ _ _ _ (entry_flat_patch x d n hn S hS anchor B hAb pos i) (hs.2.2.2 i z hz)
  dsimp only [w,twoSq,weightedT]
  rw [he,entry_projection x d n hn S anchor B i z,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  <;> rfl

#print axioms entry_samples
#print axioms entry_mass
end Knot036.Tail
end
