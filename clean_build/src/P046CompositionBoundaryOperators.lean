import P046CompositionBoundaryInverse
import P046SymbolFinite
import P046CompositionSymbolRegularity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261125.P003
open P038Geometry P037OriginalFlat P046.ExteriorSymbol
open P046.BoundaryExteriorCoordinates P046.SymbolFourier I07FourierCore
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "g" => BoundaryActualMetric.metric S hS side
local notation "F0" => InitialFibre x d S hS hAb anchor

open P038.Cutoffs P046.SymbolFinite P046.SymbolBounds
local notation "BC" => boundaryComplexLeading x d S hS side
local notation "ρ" => P046.CutoffGeometry.highFrequency 3

/-- Finite E17 inverse jets for the full graded physical rank24 boundary
symbol, in the original fixed boundary chart. -/
theorem boundary_inverse_finite_jet_bound (i : (A).Chart) {K : Set (A).Model}
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ M, ∀ z ∈ K, ∀ ξ : (A).Model, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ m (fun y => (p1dag (BC i) y ξ)⁻¹) z‖ ≤ B * ‖ξ‖⁻¹ := by
  apply inverse_finite_jet_bound (BC i) ((A).domain_open i) hK hKU
  · exact boundaryComplexLeading_smooth x d S hS side i
  · intro z hz ξ hξ
    exact (Matrix.isUnit_iff_isUnit_det _).mp (boundary_p1dag_isUnit x d S hS side i z ξ hξ)

/-- E18 uses all spatial jets of the actual boundary q and the same E16
middle cutoff, retaining the original radial highpass. -/
theorem boundary_middle_q_finite_jet_bound (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ M, ∀ z ξ : (A).Model,
      ‖iteratedFDeriv ℝ m (fun y => q (BC i) c.middle.value ρ y ξ) z‖ ≤
        B * P046.FourierWeights.bracket ξ ^ (-1 : ℤ) := by
  apply q_finite_global_jet_bound (BC i) c.middle.value ((A).domain_open i)
    c.middle.compact_carrier c.middle.carrier_subset c.middle.smooth c.middle.support_subset
  · exact boundaryComplexLeading_smooth x d S hS side i
  · intro z hz ξ hξ
    exact (Matrix.isUnit_iff_isUnit_det _).mp (boundary_p1dag_isUnit x d S hS side i z ξ hξ)

/-- Full graded physical boundary q as the exact all-signed E22 operator. -/
def boundary_middle_qFinite (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (s : ℤ) : P046.SymbolOperator.FiniteSymbol 3 24 24 s :=
  qFinite (boundaryRealLeading x d S hS side i) c.middle.value
    ((A).domain_open i) c.middle.compact_carrier c.middle.carrier_subset
    c.middle.smooth c.middle.support_subset
    (boundaryComplexLeading_smooth x d S hS side i)
    (fun z _ ξ hξ => (Matrix.isUnit_iff_isUnit_det _).mp
      (boundary_p1dag_isUnit x d S hS side i z ξ hξ)) s

/-- Adapter for the exact lower-order coefficient, to be supplied by the
full graded differential readback; it does not replace that obligation. -/
def boundary_middle_bFiniteWithZero (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (C₀ : (A).Model → Matrix (Fin 24) (Fin 24) ℝ)
    (hC₀ : ContDiffOn ℝ ∞ (fun y => complexifyMatrix (C₀ y)) ((A).domain i))
    (s : ℤ) : P046.SymbolOperator.FiniteSymbol 3 24 24 s :=
  bFinite (boundaryRealLeading x d S hS side i) c.middle.value
    ((A).domain_open i) c.middle.compact_carrier c.middle.carrier_subset
    c.middle.smooth c.middle.support_subset
    (boundaryComplexLeading_smooth x d S hS side i)
    (fun z _ ξ hξ => (Matrix.isUnit_iff_isUnit_det _).mp
      (boundary_p1dag_isUnit x d S hS side i z ξ hξ)) C₀ hC₀ s

theorem boundary_middle_qFinite_value (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (s : ℤ) (z ξ : (A).Model) :
    (boundary_middle_qFinite x d S hS side i c s).value z ξ =
      P046.Composition.action 24 (q (BC i) c.middle.value ρ z ξ) := rfl

theorem boundary_middle_bFiniteWithZero_value (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (C₀ : (A).Model → Matrix (Fin 24) (Fin 24) ℝ)
    (hC₀ : ContDiffOn ℝ ∞ (fun y => complexifyMatrix (C₀ y)) ((A).domain i))
    (s : ℤ) (z ξ : (A).Model) :
    (boundary_middle_bFiniteWithZero x d S hS side i c C₀ hC₀ s).value z ξ =
      P046.Composition.action 24
        (b (BC i) (fun y => complexifyMatrix (C₀ y)) c.middle.value ρ z ξ) := rfl

def boundary_E16_qFinite (i : (A).Chart) (K : Set (A).Model)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (s : ℤ) :
    P046.SymbolOperator.FiniteSymbol 3 24 24 s :=
  boundary_middle_qFinite x d S hS side i
    (boundaryNestedCutoffs S hS side i K hK hKU) s

/-- Complete integral composition for the actual full-graded boundary
principal symbol and a literal lower-order coefficient. -/
theorem boundary_middle_matrix_composition (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (C₀ : (A).Model → Mat 24)
    (u : SchwartzMap (A).Model (EuclideanSpace ℂ (Fin 24)))
    (z : (A).Model) (hz : z ∈ (A).domain i) :
    P046.Composition.differential (BC i) C₀ (OpQ (BC i) c.middle.value ρ u) z =
      (c.middle.value z : ℂ) • Op (fun _ ξ => (ρ ξ : ℂ) • (1 : Mat 24)) u z +
        OpB (BC i) C₀ c.middle.value ρ u z := by
  apply P046.CompositionSymbolRegularity.original_q_composition (BC i) c.middle.value
    ((A).domain_open i) c.middle.compact_carrier c.middle.carrier_subset
    c.middle.smooth c.middle.support_subset
  · exact boundaryComplexLeading_smooth x d S hS side i
  · intro y _ ξ hξ
    exact (Matrix.isUnit_iff_isUnit_det _).mp (boundary_p1dag_isUnit x d S hS side i y ξ hξ)
  · exact hz

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
