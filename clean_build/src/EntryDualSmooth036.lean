import EntryMass036
import PoolEnd036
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

local notation "B₁" => P043IncomingPhysicalChannel.coefficientLaws x d n hn S hS hAb anchor B (deck₀) 0 (-0)

local notation "r₁" => endHeight x d

local instance : SigmaCompactSpace (ActualIncomingNativeCap x d) := sigma_in x d

set_option linter.style.haveILetI false
set_option maxHeartbeats 5000000

theorem entry_dual_smooth :
    letI := c₁; letI := smoothI
    core_cuts (ic) (Iρ) (R₁) (μ₁) (r₁) →
    (∀ a : NForm NN 2, dForm a = 0 → polar (ic) (R₁) a 1 → Integrable (cross (ic) (Iρ) a a) (μ₁) →
      ∃ d : NForm NN 1, dForm d = a ∧ quadratic_mass (ic) (R₁) (μ₁) (r₁) d) →
    dualSmooth (Cin) (B₁) (W₁) (0 : (Fin 0 → ℝ) →ₗ[ℝ] (Cin).TargetCore) := by
  letI := c₁
  letI := smoothI

  letI := (radialHomeomorph x d).symm.t2Space
  letI := chart_finite (ic) (Iρ) (entry_positive x d n hn S hS anchor B) (μ₁) (entry_volume x d n hn S hS anchor B)
  letI := chart_positive (ic) (Iρ) (entry_positive x d n hn S hS anchor B) (μ₁) (entry_volume x d n hn S hS anchor B)

  intro h hex t ht s hs hi hy _
  obtain ⟨u,eu⟩ := entry_zero_lift x d n hn S hS anchor B hAb pos (Q₀) s hs
  have hu : chart_field (ic) u (fun i z => view0 (Q₀) (s i z).1) :=
    fun _ z _ => eu z
  obtain ⟨v,ev⟩ := entry_zero_lift x d n hn S hS anchor B hAb pos (Q₁) s hs
  have hv : chart_field (ic) v (fun i z => view0 (Q₁) (s i z).1) :=
    fun _ z _ => ev z
  obtain ⟨a,ea⟩ := entry_two_lift x d n hn S hS anchor B hAb pos (Q₀) s hs
  have ha : chart_field (ic) a (fun i z => view2 (Q₀) (s i z).2) :=
    fun _ z _ => ea z
  obtain ⟨b,eb⟩ := entry_two_lift x d n hn S hS anchor B hAb pos (Q₁) s hs
  have hb : chart_field (ic) b (fun i z => view2 (Q₁) (s i z).2) :=
    fun _ z _ => eb z
  have hd := entry_dual x d n hn S hS anchor B hAb pos s hs hy
  have hh := entry_mass x d n hn S hS anchor B hAb pos s t ht hs hi u v a b hd hu hv ha hb
  exact pool_end (ic) (Iρ) (R₁) (μ₁) (Q₀) (Q₁) (component_sum x d n S hS anchor hAb)
    (r₁) h s hd u v a b hu hv ha hb hh (hex a) (hex b)

#print axioms entry_dual_smooth
end Knot036.Tail
end
