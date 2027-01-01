import K036CapSquareReads
import K036TargetAllOrders
import NeckPieces
import OutputRoundtrip
import Observation
import SelectedKeys
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1950000
set_option maxRecDepth 9600
open Set Function Filter Topology
open scoped ContDiff
namespace Knot036.SelectedOutput
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001


open Geometry.GG02 P037BandFields P037PairedSourceMetric P037Hodge P030ExactHodge
open ASDCharacteristicNumbers ASDNormalConventions P026OriginalContext
open P043RotationFullOrderedSection
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7

variable (v : SourceSection x d n S hn w.Q.D7.charts.beta
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
    (Normalized809Index x d n S) id)
  (h0 : ∀ i, ContDiffOn ℝ ∞ (v.scalar i)
    (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (h2 : ∀ i, ContDiffOn ℝ ∞ (v.two i)
    (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hd : ∀ i z, z ∈ (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain →
    calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS i z) 1 (v.two i z) = v.two i z)
local notation "core" => P043RotationSelectedTarget.core x d n S hS hAb anchor hn w pos hR v h0 h2 hd


theorem observation_of_core (i : Normalized809Index x d n S) (z : E4)
    (hz : z ∈ (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
    (u : Fin 2 → E4) :
    observation x d n S hS hAb anchor hn w pos hR (core) i z u =
    (((P043RotationFullOrderedSection.scalar v h0).value i z) Fin.elim0, ((P043RotationFullOrderedSection.two v h2).value i z) u) := by
  have h := rebuild x d n S hS hAb anchor hn w pos hR v h0 h2 hd i z hz
  have h₀ := scalarData_read x d n S hS hAb anchor hn w pos hR (core) i z Fin.elim0
  have h₂ := twoData_read x d n S hS hAb anchor hn w pos hR (core) i z u
  have e₀ := P043RotationFullOrderedSection.scalar_read v h0 i z Fin.elim0
  have e₂ := P043RotationFullOrderedSection.two_read v h2 i z u
  apply Prod.ext
  · k036_done h₀.trans (h.1.trans e₀.symm)
  · k036_done h₂.trans ((congrArg (fun a : NativeAlternating 4 2 AdjointModel => a u) h.2).trans e₂.symm)

#print axioms observation_of_core
end Knot036.SelectedOutput
end
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
open Set Function Filter Topology
open scoped ContDiff
namespace Knot036.SelectedOutput
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001


open Geometry.GG02 P037BandFields P037PairedSourceMetric P037Hodge P030ExactHodge
open ASDCharacteristicNumbers ASDNormalConventions P026OriginalContext
open P043RotationFullOrderedSection
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (s : P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR)
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7


local notation "target" => P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR
local notation "J" => Normalized809Index x d n S
local notation "chart₀" => normalized809Family x d n S hn w.Q.D7.charts.beta

open P043RotationCanonicalSection
local notation "Obs" => observation x d n S hS hAb anchor hn w pos hR
local notation "Pt" => ActualTwoCapAttachment x d S.completion
universe v

private theorem map_pair_weight {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Y ≃ₗᵢ[ℝ] Y) (a b d e' : Y × Y) (r t : ℝ)
    (ha : d = Prod.map L L a) (hb : e' = Prod.map L L b)
    (h : d = t • t • e') (hr : t = r) : a = r • r • b := by
  subst t d e'
  apply Prod.ext
  · apply L.injective
    simpa using congrArg Prod.fst h
  · apply L.injective
    simpa using congrArg Prod.snd h

private theorem weight_zero {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {a b : Y} {r : ℝ} (ha : a = 0) (hr : r = 0) : a = r • r • b := by
  rw [ha, hr, zero_smul]

private theorem weight_sum {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {a b c y : Y} {r t : ℝ} (hc : c = a + b)
    (ha : a = r • r • y) (hb : b = t • t • y) (h : r ^ 2 + t ^ 2 = 1) : c = y := by
  rw [hc, ha, hb, smul_smul, smul_smul, ← add_smul, ← sq, ← sq, h, one_smul]

theorem extend_square (t : target)
    {I : Type v} (ι : I → J) (f : Pt → ℝ)
    (hs : ∀ i z, z ∈ (chart₀ i).domain → (chart₀ i).projection z ∈ tsupport f →
      z ∈ sourceDomain (hn:=hn) (β:=w.Q.D7.charts.beta) ι i)
    (h0 : ∀ i z, z ∈ (chart₀ i).domain → f ((chart₀ i).projection z) = 0 →
        ∀ v, (Obs) s i z v = 0)
    (h1 : ∀ j z, z ∈ (chart₀ (ι j)).domain → ∀ v,
      (Obs) s (ι j) z v =
        f ((chart₀ (ι j)).projection z) • f ((chart₀ (ι j)).projection z) • (Obs) t (ι j) z v)
    (i : J) (z : E4) (hz : z ∈ (chart₀ i).domain) (v : Fin 2 → E4) :
    (Obs) s i z v = f ((chart₀ i).projection z) • f ((chart₀ i).projection z) • (Obs) t i z v := by
  by_cases h : f ((chart₀ i).projection z) = 0
  · exact weight_zero (b := (Obs) t i z v) (h0 i z hz h v) h
  have cover : ∃ (j : I) (A : Arrow x d n S hn w.Q.D7.charts.beta i (ι j)),
      z ∈ A.base.source := hs i z hz (subset_tsupport f h)
  let j := cover.choose
  let A := cover.choose_spec.choose
  have hA : z ∈ A.base.source := cover.choose_spec.choose_spec
  have ha := along_arrow x d n S hS hAb anchor hn w pos hR s A z hA v
  have hb := along_arrow x d n S hS hAb anchor hn w pos hR t A z hA v
  have he := h1 j (A.base z) (A.target (A.base.map_source hA))
    (fun l => fderiv ℝ A.base z (v l))
  k036_done map_pair_weight ((QF).E A z) _ _ _ _ _ _ ha hb he (congrArg f (A.projection z hA))

theorem sum_of_squares (t a b : target)
    (f g : Pt → ℝ) (hfg : ∀ p, f p ^ 2 + g p ^ 2 = 1)
    (hU : ∀ i z, z ∈ w.Q.D7.native.domain i → ∀ v : Fin 2 → E4,
      t.1.val i z Fin.elim0 = a.1.val i z Fin.elim0 + b.1.val i z Fin.elim0 ∧
      t.2.val.val i z v = a.2.val.val i z v + b.2.val.val i z v)
    (ha : ∀ i z, z ∈ (chart₀ i).domain → ∀ v, (Obs) a i z v =
      f ((chart₀ i).projection z) • f ((chart₀ i).projection z) • (Obs) s i z v)
    (hb : ∀ i z, z ∈ (chart₀ i).domain → ∀ v, (Obs) b i z v =
      g ((chart₀ i).projection z) • g ((chart₀ i).projection z) • (Obs) s i z v) : t = s := by
  apply observation_ext x d n S hS hAb anchor hn w pos hR t s
  intro i z hz v
  have hc := propagate_add x d n S hS hAb anchor hn w pos hR t a b hU i z hz v
  k036_done weight_sum hc (ha i z hz v) (hb i z hz v) (hfg ((chart₀ i).projection z))

#print axioms extend_square
#print axioms sum_of_squares
end Knot036.SelectedOutput
end