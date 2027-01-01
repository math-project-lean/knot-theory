import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualHomotopyEquivalence
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 200000
set_option quotPrecheck false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC07
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Vr" => (fun j : ℕ => (Erel x d n hn j : Type))
local notation "Vc" => (fun j : ℕ => (OmegaC x d n hn j : Type))
local instance sc08PkgRG : ∀ j, AddCommGroup (Vr j) := SC01.relativeGroups x d n hn
local instance sc08PkgRM : ∀ j, Module ℂ (Vr j) := SC01.relativeMods x d n hn
local instance sc08PkgCG : ∀ j, AddCommGroup (Vc j) := SC01.compactGroups x d n hn
local instance sc08PkgCM : ∀ j, Module ℂ (Vc j) := SC01.compactModules x d n hn
local notation "Vf" => (fun j : ℕ => (OmegaF x d n hn j : Type))
local notation "Vo" => (fun j : ℕ => (OmegaO x d n hn j : Type))
local instance sc08PkgFG : ∀ j, AddCommGroup (Vf j) := SC01.filledGroups x d n hn
local instance sc08PkgFM : ∀ j, Module ℂ (Vf j) := SC01.filledMods x d n hn
local instance sc08PkgOG : ∀ j, AddCommGroup (Vo j) := SC01.ordinaryGroups x d n hn
local instance sc08PkgOM : ∀ j, Module ℂ (Vo j) := SC01.ordinaryModules x d n hn
local notation "dc" => (dCompact x d n hn)
local notation "dr" => (dRel x d n hn)
local notation "hc" => (dCompact_sq x d n hn)
local notation "hr" => (dRel_sq x d n hn)

abbrev CompactRelativeMaps := ∀ k, Vc k →ₗ[ℂ] Vr k
abbrev RelativeCompactMaps := ∀ k, Vr k →ₗ[ℂ] Vc k

def ZrLaw (Z : CompactRelativeMaps x d n hn) (r : RelativeCompactMaps x d n hn) : Type :=
  EndpointCochainHomotopy (V := Vr) (W := Vr) dr dr
    (fun k => (Z k).comp (r k)) (fun _ => LinearMap.id)

def rZLaw (Z : CompactRelativeMaps x d n hn) (r : RelativeCompactMaps x d n hn) : Type :=
  EndpointCochainHomotopy (V := Vc) (W := Vc) dc dc
    (fun k => (r k).comp (Z k)) (fun _ => LinearMap.id)

def Zchain (Z : CompactRelativeMaps x d n hn) : Prop :=
  ∀ k, (dr k).comp (Z k) = (Z (k+1)).comp (dc k)

def rchain (r : RelativeCompactMaps x d n hn) : Prop :=
  ∀ k, (dc k).comp (r k) = (r (k+1)).comp (dr k)

def ZHclass (Z : CompactRelativeMaps x d n hn) (hZ : Zchain x d n hn Z) (k : ℕ) :
    Hc x d n hn k →ₗ[ℂ] HRel x d n hn k :=
  inducedCohomologyMap (V := Vc) (W := Vr) dc dr hc hr Z hZ k

def rHclass (r : RelativeCompactMaps x d n hn) (hr' : rchain x d n hn r) (k : ℕ) :
    HRel x d n hn k →ₗ[ℂ] Hc x d n hn k :=
  inducedCohomologyMap (V := Vr) (W := Vc) dr dc hr hc r hr' k

def Zliteral (Z : CompactRelativeMaps x d n hn) : Prop :=
  ∀ (k : ℕ) (a : OmegaC x d n hn k),
    filledInteriorRestriction x d n hn k (Z k a).val = a.val ∧
    supportedInside x d n hn k (Z k a).val

def compactPrimitiveSupported
    (Z : CompactRelativeMaps x d n hn) (r : RelativeCompactMaps x d n hn) (K : rZLaw x d n hn Z r) : Prop :=
  ∀ (k : ℕ) (a : OmegaC x d n hn (k+1)), supportedInside x d n hn k (Z k (K.lower k a)).val

def HCompactRelEquivs : Type := ∀ k, Hc x d n hn k ≃ₗ[ℂ] HRel x d n hn k

def ForgetSquare (E : HCompactRelEquivs x d n hn) : Prop :=
  ∀ k, ((sc07Data x d n hn).equivalence k).toLinearMap.comp
    ((forgetRelative x d n hn k).comp (E k).toLinearMap) = compactForgetH x d n hn k

def HEqExact (Z : CompactRelativeMaps x d n hn) (r : RelativeCompactMaps x d n hn)
    (hZ : Zchain x d n hn Z) (hr' : rchain x d n hn r) (E : HCompactRelEquivs x d n hn) : Prop :=
  ∀ k, (E k).toLinearMap = ZHclass x d n hn Z hZ k ∧
    (E k).symm.toLinearMap = rHclass x d n hn r hr' k

structure ChainCore (ZT rT : Type) (Zr rZ : ZT → rT → Type) where
  Z : ZT
  r : rT
  relative_homotopy : Zr Z r
  compact_homotopy : rZ Z r

abbrev ChainPackage :=
  ChainCore (CompactRelativeMaps x d n hn) (RelativeCompactMaps x d n hn)
    (ZrLaw x d n hn) (rZLaw x d n hn)

def actualChainPackage : ChainPackage x d n hn :=
  ⟨zeroExtendRelative x d n hn,regularizeCompact x d n hn,
    actualZrPrism x d n hn,actualRZPrism x d n hn⟩

theorem actualPackage_Z_chain : Zchain x d n hn (actualChainPackage x d n hn).Z :=
  zeroExtendRelative_chain x d n hn

theorem actualPackage_r_chain : rchain x d n hn (actualChainPackage x d n hn).r :=
  regularizeCompact_chain x d n hn

theorem actualPackage_zero_extension : Zliteral x d n hn (actualChainPackage x d n hn).Z :=
  fun k a => ⟨zeroExtend_restrict_ordinary x d n hn k a,zeroExtend_hasCompactInteriorBound x d n hn k a⟩

theorem actualPackage_compact_support :
    compactPrimitiveSupported x d n hn (actualChainPackage x d n hn).Z (actualChainPackage x d n hn).r
      (actualChainPackage x d n hn).compact_homotopy := fun k _ => zeroExtend_hasCompactInteriorBound x d n hn k _

theorem actualPackage_equivalence_exact :
    HEqExact x d n hn (actualChainPackage x d n hn).Z (actualChainPackage x d n hn).r
      (actualPackage_Z_chain x d n hn) (actualPackage_r_chain x d n hn)
      (actualCompactRelativeEquivalence x d n hn) :=
  fun k => ⟨actualCompactRelativeEquivalence_forward x d n hn k,
    actualCompactRelativeEquivalence_inverse x d n hn k⟩

theorem actualPackage_forget :
    ForgetSquare x d n hn (actualCompactRelativeEquivalence x d n hn) := zeroExtendH_forget_square x d n hn

#print axioms actualChainPackage
#print axioms actualPackage_zero_extension
#print axioms actualPackage_compact_support
#print axioms actualPackage_equivalence_exact
#print axioms actualPackage_forget
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
