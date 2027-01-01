import P053E29PhysicalNormSpec
import P053E29AuxiliaryInvariantPairing
import P053AuxiliaryPhysicalQuotient

/-! The actual four physical norms are constructed, not assumed. The
same global signed core, original physical quotient measure, all covariant
slots, single 1/n normalization and exterior 1/q! are retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
set_option maxErrors 1
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open GG41Original GG41Product P037OriginalFlat P037ActualNative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open NativeSobolevCompletion

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor) (part : AuxiliaryComponent)

local notation "A" => atlas x d S hS anchor hn G part
local notation "π" => physicalProjection x d hn part
local notation "hπ" => physicalProjection_quotient x d hn part
local notation "μ" => nativeMeasure x d S hS anchor hn G part

theorem nativePairingField_fibre (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G part q)
    (p r : Carrier x d hn part) (h : π p = π r) :
    nativePairingField x d S hS hAb anchor D26 hn G part q m a b p =
      nativePairingField x d S hS hAb anchor D26 hn G part q m a b r := by
  obtain ⟨k,hk⟩ := physicalProjection_fibre x d S hS anchor hn G part p r h
  rw [← hk]
  exact (nativePairingField_globalDeck x d S hS hAb anchor D26 hn G part q m a b k p).symm

def physicalPairingField (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G part q) : PhysicalCarrier x d part → ℝ :=
  P053.PhysicalQuotientPairing.descend π (hπ).surjective
    (nativePairingField x d S hS hAb anchor D26 hn G part q m a b)

theorem physicalPairingField_read (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G part q)
    (i : (A).Chart) (z : (A).Model) (hz : z ∈ (A).domain i) :
    physicalPairingField x d S hS hAb anchor D26 hn G part q m a b (π ((A).projection i z)) =
      nativePhysicalPairing x d S hS hAb anchor D26 hn G part q m a b i z :=
  (P053.PhysicalQuotientPairing.descend_readback π (hπ).surjective
    (nativePairingField x d S hS hAb anchor D26 hn G part q m a b)
    (nativePairingField_fibre x d S hS hAb anchor D26 hn G part q m a b) ((A).projection i z)).trans
      (nativePairingField_read x d S hS hAb anchor D26 hn G part q m a b i z hz)

theorem physicalPairingField_integrable (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G part q) :
    Integrable (physicalPairingField x d S hS hAb anchor D26 hn G part q m a b)
      (physicalMeasure x d S hS anchor hn G part) := by
  rw [physicalMeasure_eq_normalized_native]
  exact P053.PhysicalQuotientPairing.integrable_normalized_descend π hπ μ (n : ℝ≥0∞)⁻¹
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast hn.ne'))
    (nativePairingField x d S hS hAb anchor D26 hn G part q m a b)
    (nativePairingField_fibre x d S hS hAb anchor D26 hn G part q m a b)
    (nativePairingField_continuous x d S hS hAb anchor D26 hn G part q m a b)
    (nativePairingField_integrable x d S hS hAb anchor D26 hn G part q m a b)

theorem auxiliaryUnweightedForm_inner_physical (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G part q) :
    (auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part q m).inner a b =
      ∫ p, physicalPairingField x d S hS hAb anchor D26 hn G part q m a b p
        ∂(physicalMeasure x d S hS anchor hn G part) := by
  rw [auxiliaryUnweightedForm_inner_native,physicalMeasure_eq_normalized_native]
  exact (P053.PhysicalQuotientPairing.integral_normalized_cover π hπ μ n
    (nativePairingField x d S hS hAb anchor D26 hn G part q m a b)
    (nativePairingField_fibre x d S hS hAb anchor D26 hn G part q m a b)
    (nativePairingField_continuous x d S hS hAb anchor D26 hn G part q m a b)).symm

/-- One constructor, specialized by the existing four original component
constructors. It contains no new form, quotient pairing or existence input. -/
def actualPhysicalNorm (q : ℕ) : PhysicalNorm x d S hS hAb anchor D26 hn G part q where
  toRawPhysicalNorm := {
    weight := fun _ => 1
    weightCore := LinearMap.id
    form := auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part q
    physicalPairing := physicalPairingField x d S hS hAb anchor D26 hn G part q }
  weight_positive := by intro p; exact zero_lt_one
  weight_readback := by intro a i z; simp only [LinearMap.id_apply,one_smul]
  physical_pairing_readback := by
    intro m a b i z hz
    exact physicalPairingField_read x d S hS hAb anchor D26 hn G part q m a b i z hz
  physical_pairing_integrable := physicalPairingField_integrable x d S hS hAb anchor D26 hn G part q
  physical_inner := auxiliaryUnweightedForm_inner_physical x d S hS hAb anchor D26 hn G part q

theorem actualPhysicalNorm_form (q m : ℕ) :
    (actualPhysicalNorm x d S hS hAb anchor D26 hn G part q).form m =
      auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part q m := rfl

theorem actualPhysicalNorm_unweighted (q : ℕ) :
    (actualPhysicalNorm x d S hS hAb anchor D26 hn G part q).weight = fun _ => 1 := rfl

theorem actualPhysicalNorm_nonempty (q : ℕ) :
    Nonempty (PhysicalNorm x d S hS hAb anchor D26 hn G part q) :=
  ⟨actualPhysicalNorm x d S hS hAb anchor D26 hn G part q⟩

#print axioms nativePairingField_fibre
#print axioms auxiliaryUnweightedForm_inner_physical
#print axioms actualPhysicalNorm
#print axioms actualPhysicalNorm_nonempty
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
