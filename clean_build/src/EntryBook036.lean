import EnergyBook036
import EntryVolume036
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
local notation "c₁" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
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


local notation "R₁" => fun (i : Unit) => onFrame ((A₁).domain i) ((g₁).tensor i)
  ((g₁).symmetric i) ((g₁).positive i)

theorem entry_book : letI := c₁; letI := smoothI
    energy_book (ic) (Iρ) (R₁) := by
  letI := c₁
  letI := smoothI
  refine ⟨entry_positive x d n hn S hS anchor B,?_,?_,?_⟩
  · intro i
    exact coframeField_inverse_smooth _ _ ((g₁).symmetric i) ((g₁).positive i)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis ((g₁).smooth i)
  · intro i z hz
    refine (frame_volume _ _ ?_ (onFrame_metric _ _ ((g₁).symmetric i) ((g₁).positive i) z hz)).2
    have he := onFrame_basis _ _ ((g₁).symmetric i) ((g₁).positive i) z hz
    rw [funext he]
    exact frame_oriented (g₁) i z hz
  intro i j e z hz
  cases i
  cases j
  have he : ⇑e = id := funext (fun z => (L).apply_symm_apply z)
  have hh := onFrame_metric _ _ ((g₁).symmetric ()) ((g₁).positive ()) z hz.1
  refine ⟨(g₁).tensor () z,?_,?_⟩
  · rw [he]; exact hh
  · rw [he,fderiv_id]; exact hh

#print axioms entry_book
end Knot036.Tail
end
