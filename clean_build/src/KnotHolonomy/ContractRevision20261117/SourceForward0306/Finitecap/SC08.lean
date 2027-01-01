import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualChainPackage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualCollarConnectionRepresentative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ExactConnectingSquare
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 3500
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC05 SC06 SC07 SC08 GC01

structure SC08CoreData (Chain EqH Boundary : Type) (Cert : Chain → EqH → Boundary → Prop) where
  chain : Chain
  equivalence : EqH
  boundaryConnecting : Boundary
  certificate : Cert chain equivalence boundaryConnecting

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Vr" => (fun j : ℕ => (Erel x d n hn j : Type))
local notation "Vc" => (fun j : ℕ => (OmegaC x d n hn j : Type))
local notation "Vb" => (fun j : ℕ => (OmegaB x d n hn j : Type))
local notation "Vo" => (fun j : ℕ => (OmegaO x d n hn j : Type))
local instance sc08CanonRG : ∀ j, AddCommGroup (Vr j) := SC01.relativeGroups x d n hn
local instance sc08CanonRM : ∀ j, Module ℂ (Vr j) := SC01.relativeMods x d n hn
local instance sc08CanonCG : ∀ j, AddCommGroup (Vc j) := SC01.compactGroups x d n hn
local instance sc08CanonCM : ∀ j, Module ℂ (Vc j) := SC01.compactModules x d n hn
local instance sc08CanonBG : ∀ j, AddCommGroup (Vb j) := SC01.boundaryGroups x d n hn
local instance sc08CanonBM : ∀ j, Module ℂ (Vb j) := SC01.boundaryMods x d n hn
local instance sc08CanonOG : ∀ j, AddCommGroup (Vo j) := SC01.ordinaryGroups x d n hn
local instance sc08CanonOM : ∀ j, Module ℂ (Vo j) := SC01.ordinaryModules x d n hn
local instance sc08CanonHRG : ∀ j, AddCommGroup (R x d n hn j) := fun _ => inferInstance
local instance sc08CanonHRM : ∀ j, Module ℂ (R x d n hn j) := fun _ => inferInstance
local notation "A" => (actualNativeCollarData x d n hn)

def SC08BoundaryMaps : Type := ∀ k, HB x d n hn k →ₗ[ℂ] HRel x d n hn (k+1)

def SC08ConnectingLaw (E : HCompactRelEquivs x d n hn) (B : SC08BoundaryMaps x d n hn) : Prop :=
  ∀ k, ((E (k+1)).toLinearMap).comp (originalCompactBoundaryConnecting x d n hn k) = B k

def SC08Cert (S : ChainPackage x d n hn) (E : HCompactRelEquivs x d n hn)
    (B : SC08BoundaryMaps x d n hn) : Prop :=
  ∃ (hZ : Zchain x d n hn S.Z) (hr' : rchain x d n hn S.r),
    Zliteral x d n hn S.Z ∧ compactPrimitiveSupported x d n hn S.Z S.r S.compact_homotopy ∧
    HEqExact x d n hn S.Z S.r hZ hr' E ∧ ForgetSquare x d n hn E ∧ SC08ConnectingLaw x d n hn E B

abbrev SC08Data := SC08CoreData (ChainPackage x d n hn) (HCompactRelEquivs x d n hn)
  (SC08BoundaryMaps x d n hn) (SC08Cert x d n hn)

def actualSC08Data : SC08Data x d n hn :=
  ⟨actualChainPackage x d n hn,actualCompactRelativeEquivalence x d n hn,
    actualRelativeBoundaryConnecting x d n hn,
    ⟨actualPackage_Z_chain x d n hn,actualPackage_r_chain x d n hn,
      actualPackage_zero_extension x d n hn,actualPackage_compact_support x d n hn,
      actualPackage_equivalence_exact x d n hn,actualPackage_forget x d n hn,
      actualSC08_exact_connecting x d n hn⟩⟩

#print axioms actualSC08Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
