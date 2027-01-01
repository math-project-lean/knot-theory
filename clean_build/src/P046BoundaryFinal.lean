import P046CompositionBoundaryDeRham
import P046CutoffWeakApplication
import P046IncomingE27

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise InnerProductSpace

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
local notation "F0" => InitialFibre x d S hS hAb anchor

open P038.Cutoffs P046.SymbolFinite P046.SymbolBounds
local notation "BC" => boundaryComplexLeading x d S hS side
local notation "ρ" => P046.CutoffGeometry.highFrequency 3

open P046.SymbolOperator P038.SignedFourier NativeFiniteFourier
local notation "BC₀" => boundaryDeRhamComplexZero x d S hS hAb anchor side
local notation "RC" => boundaryRealLeading x d S hS side
local notation "RC₀" => boundaryDeRhamRealZero x d S hS hAb anchor side
local notation "hRC" => boundaryRealLeading_smooth x d S hS side
local notation "hRC₀" => boundaryDeRhamRealZero_smooth x d S hS hAb anchor side

def boundary_middle_bFinite (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (s : ℤ) : FiniteSymbol 3 24 24 s :=
  boundary_middle_bFiniteWithZero x d S hS side i c (RC₀ i)
    (boundaryDeRhamComplexZero_smooth x d S hS hAb anchor side i) s

def boundary_E16_bFinite (i : (A).Chart) (K : Set (A).Model)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (s : ℤ) : FiniteSymbol 3 24 24 s :=
  boundary_middle_bFinite x d S hS hAb anchor side i
    (boundaryNestedCutoffs S hS side i K hK hKU) s

theorem boundary_middle_bFinite_value (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (s : ℤ) (z ξ : (A).Model) :
    (boundary_middle_bFinite x d S hS hAb anchor side i c s).value z ξ =
      P046.Composition.action 24 (b (BC i) (BC₀ i) c.middle.value ρ z ξ) := rfl

theorem boundary_b_finite_jet_bound (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ M, ∀ z ξ : (A).Model,
      ‖iteratedFDeriv ℝ m (fun y => b (BC i) (BC₀ i) c.middle.value ρ y ξ) z‖ ≤
        B * P046.FourierWeights.bracket ξ ^ (-1 : ℤ) := by
  apply b_finite_global_jet_bound (BC i) (BC₀ i) c.middle.value ((A).domain_open i)
    c.middle.compact_carrier c.middle.carrier_subset c.middle.smooth c.middle.support_subset
  · exact boundaryComplexLeading_smooth x d S hS side i
  · exact boundaryDeRhamComplexZero_smooth x d S hS hAb anchor side i
  · intro z _ ξ hξ
    exact (Matrix.isUnit_iff_isUnit_det _).mp (boundary_p1dag_isUnit x d S hS side i z ξ hξ)

/-- Actual original fullgraded rank24 E22; source and target use the original
signed graph/StrongDual charts, and both tests remain real. -/
theorem boundary_q_E22_original_distribution (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (s : ℤ) (f g : P046.SignedTests.Test 3 24) :
    P046.SignedTests.distribution 3 24 (s+1)
      ((boundary_middle_qFinite x d S hS side i c s).operator
        (P046.SignedTests.insertion 3 24 s f)) g =
      (∫ z, inner ℂ (OpQ (BC i) c.middle.value ρ (complexTest 3 24 f) z)
        (complexTest 3 24 g z)).re :=
  (boundary_middle_qFinite x d S hS side i c s).operator_distribution_I07 _ rfl f g

theorem boundary_b_E22_original_distribution (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (s : ℤ) (f g : P046.SignedTests.Test 3 24) :
    P046.SignedTests.distribution 3 24 (s+1)
      ((boundary_middle_bFinite x d S hS hAb anchor side i c s).operator
        (P046.SignedTests.insertion 3 24 s f)) g =
      (∫ z, inner ℂ (OpB (BC i) (BC₀ i) c.middle.value ρ (complexTest 3 24 f) z)
        (complexTest 3 24 g z)).re :=
  (boundary_middle_bFinite x d S hS hAb anchor side i c s).operator_distribution_I07 _ rfl f g

/-- The differential in E23 is literally the original normalized d+δ,
including the true adjoint's metric/frame/density lower-order coefficients. -/
theorem boundary_original_real_composition (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (u : P046.SignedTests.Test 3 24)
    (z : (A).Model) (hz : z ∈ (A).domain i) :
    normalizedDeRham x d S hS hAb anchor side i
      (fun y => coefficientRealPart 24 (OpQ (BC i) c.middle.value ρ (complexifySchwartz 3 24 u) y)) z =
      c.middle.value z • coefficientRealPart 24
        (Op (fun _ ξ => (ρ ξ : ℂ) • (1 : Mat 24)) (complexifySchwartz 3 24 u) z) +
      coefficientRealPart 24 (OpB (BC i) (BC₀ i) c.middle.value ρ (complexifySchwartz 3 24 u) z) := by
  let v := OpQ (BC i) c.middle.value ρ (complexifySchwartz 3 24 u)
  have hv : DifferentiableAt ℝ v z :=
    (P046.CompositionSymbolRegularity.original_OpQ_hasFDerivAt (BC i) c.middle.value
      ((A).domain_open i) c.middle.compact_carrier c.middle.carrier_subset
      c.middle.smooth c.middle.support_subset
      (boundaryComplexLeading_smooth x d S hS side i)
      (fun y _ ξ hξ => (Matrix.isUnit_iff_isUnit_det _).mp
        (boundary_p1dag_isUnit x d S hS side i y ξ hξ)) (complexifySchwartz 3 24 u) z).differentiableAt
  have hreal := P046.Composition.differential_realPart (RC i) (RC₀ i) v z hv
  have hphys := normalizedDeRham_realDifferential x d S hS hAb anchor side i
    (fun y => coefficientRealPart 24 (v y)) z hz
    ((coefficientRealPart 24).differentiableAt.comp z hv)
  have hcomp := boundary_middle_matrix_composition x d S hS side i c (BC₀ i)
    (complexifySchwartz 3 24 u) z hz
  apply hphys.trans
  apply hreal.symm.trans
  apply (congrArg (coefficientRealPart 24) hcomp).trans
  rw [map_add]
  congr 1
  exact P046.Composition.realPart_ofReal_smul 24 _ _

def boundaryTestTranspose (i : (A).Chart) {K : Set (A).Model} (c : NestedCutoffs A i K) :
    P046.SignedTests.Test 3 24 →L[ℝ] P046.SignedTests.Test 3 24 :=
  P046.CutoffWeak.actualTestTranspose c (RC i) (hRC i) (RC₀ i) (hRC₀ i)

theorem boundary_weak_signed_composition (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (s : ℤ) (u : Chart 3 24 s) (g : P046.SignedTests.Test 3 24) :
    P046.SignedTests.distribution 3 24 (s+1)
      ((boundary_middle_qFinite x d S hS side i c s).operator u)
      (boundaryTestTranspose x d S hS hAb anchor side i c g) =
      P046.SignedTests.distribution 3 24 s
        ((P046.CutoffHighpass.ofNativeCutoff c.middle).operator 24 s u) g +
      P046.SignedTests.distribution 3 24 (s+1)
        ((boundary_middle_bFinite x d S hS hAb anchor side i c s).operator u) g :=
  P046.CutoffWeak.weak_signed_composition c (RC i) (hRC i)
    (fun z _ ξ hξ => (Matrix.isUnit_iff_isUnit_det _).mp
      (boundary_p1dag_isUnit x d S hS side i z ξ hξ)) (RC₀ i) (hRC₀ i) s u g

def boundaryE27Input (i : (A).Chart) {K : Set (A).Model} (c : NestedCutoffs A i K)
    (s : ℤ) : P046.E27Input.Incoming 3 24 s where
  q := boundary_middle_qFinite x d S hS side i c s
  b := boundary_middle_bFinite x d S hS hAb anchor side i c s
  main := (P046.CutoffHighpass.ofNativeCutoff c.middle).operator 24 s
  testTranspose := boundaryTestTranspose x d S hS hAb anchor side i c
  composition := boundary_weak_signed_composition x d S hS hAb anchor side i c s

theorem boundary_E23_to_E27_actual_receiver (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (s : ℤ) (u : Chart 3 24 s) (g : P046.SignedTests.Test 3 24) :
    P046.SignedTests.distribution 3 24 (s+1)
      ((boundaryE27Input x d S hS hAb anchor side i c s).q.operator u)
      ((boundaryE27Input x d S hS hAb anchor side i c s).testTranspose g) =
      P046.SignedTests.distribution 3 24 s
        ((boundaryE27Input x d S hS hAb anchor side i c s).main u) g +
      P046.SignedTests.distribution 3 24 (s+1)
        ((boundaryE27Input x d S hS hAb anchor side i c s).b.operator u) g :=
  (boundaryE27Input x d S hS hAb anchor side i c s).consume_E23 u g

theorem boundary_E24_to_E27_actual_receiver (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (s : ℤ) (f w : Chart 3 24 s) (g : P046.SignedTests.Test 3 24) :
    P046.SignedTests.distribution 3 24 (s+1)
      ((boundaryE27Input x d S hS hAb anchor side i c s).consume f w) g =
      P046.Transpose.realPair 3 24 s (-s) f
        ((boundaryE27Input x d S hS hAb anchor side i c s).q.oppositeOperator
          (P046.SignedTests.insertion 3 24 (-s-1) g)) -
      P046.Transpose.realPair 3 24 s (-s) w
        ((boundaryE27Input x d S hS hAb anchor side i c s).b.oppositeOperator
          (P046.SignedTests.insertion 3 24 (-s-1) g)) :=
  (boundaryE27Input x d S hS hAb anchor side i c s).consume_E24 f w g

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
