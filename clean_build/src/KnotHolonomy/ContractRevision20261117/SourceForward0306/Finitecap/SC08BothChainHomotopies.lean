import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08RelativeChainHomotopy
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualZeroExtension
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC07
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Z" => (zeroExtendRelative x d n hn)
local notation "r" => (regularizeCompact x d n hn)
local notation "R" => (restrictSupported x d n hn)
local notation "KF" => (actualCollapsePrism x d n hn)
local notation "DC" => (dCompact x d n hn)
local notation "DR" => (dRel x d n hn)
local notation "Vr" => (fun j : ℕ => (Erel x d n hn j : Type))
local notation "Vc" => (fun j : ℕ => (OmegaC x d n hn j : Type))
local instance sc08BothRG : ∀ j, AddCommGroup (Vr j) := SC01.relativeGroups x d n hn
local instance sc08BothRM : ∀ j, Module ℂ (Vr j) := SC01.relativeMods x d n hn
local instance sc08BothCG : ∀ j, AddCommGroup (Vc j) := SC01.compactGroups x d n hn
local instance sc08BothCM : ∀ j, Module ℂ (Vc j) := SC01.compactModules x d n hn

theorem regularizeRelative_eq_Zr (k : ℕ) : regularizeRelative x d n hn k = (Z k).comp (r k) := by
  apply LinearMap.ext
  intro a
  exact congrArg (supportedToRelative x d n hn k)
    (zeroExtend_restrictSupported x d n hn k (regularizeFilled x d n hn k a)).symm

def actualZrPrism :
    EndpointCochainHomotopy (V := Vr) (W := Vr) DR DR
      (fun k => (Z k).comp (r k)) (fun _ => LinearMap.id) where
  lower := (actualRelativePrism x d n hn).lower
  degreeZero := by
    rw [← regularizeRelative_eq_Zr]
    exact (actualRelativePrism x d n hn).degreeZero
  degreeSucc k := by
    rw [← regularizeRelative_eq_Zr]
    exact (actualRelativePrism x d n hn).degreeSucc k

def compactPrismLower (k : ℕ) : OmegaC x d n hn (k+1) →ₗ[ℂ] OmegaC x d n hn k :=
  (R k).comp ((supportedPrismLower x d n hn k).comp (zeroExtendSupported x d n hn (k+1)))

theorem compactPrism_filled_readback (k : ℕ) (a : OmegaC x d n hn (k+1)) :
    zeroExtendSupported x d n hn k (compactPrismLower x d n hn k a) =
      supportedPrismLower x d n hn k (zeroExtendSupported x d n hn (k+1) a) :=
  zeroExtend_restrictSupported x d n hn k _

def actualRZPrism :
    EndpointCochainHomotopy (V := Vc) (W := Vc) DC DC
      (fun k => (r k).comp (Z k)) (fun _ => LinearMap.id) where
  lower := compactPrismLower x d n hn
  degreeZero := by
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    let F := (zeroExtendSupported x d n hn 0 a).val
    let Res := filledInteriorRestriction x d n hn 0
    let H := (actualCollapsePrism x d n hn).lower
    have h := LinearMap.congr_fun (actualCollapsePrism x d n hn).degreeZero F
    change collapseEndpoint x d n hn 0 F - F = H 0 (dFilled x d n hn 0 F) at h
    have hD := LinearMap.congr_fun (zeroExtendSupported_chain x d n hn 0) a
    have hd : dFilled x d n hn 0 F = (zeroExtendSupported x d n hn 1 (DC 0 a)).val :=
      congrArg Subtype.val hD
    have he := congrArg Res h
    have h0 : Res F = a.val := zeroExtend_restrict_ordinary x d n hn 0 a
    change (r 0 (Z 0 a)).val - a.val = (compactPrismLower x d n hn 0 (DC 0 a)).val
    exact (congrArg (fun u => Res (collapseEndpoint x d n hn 0 F) - u) h0).symm.trans
      ((map_sub Res _ _).symm.trans (he.trans (congrArg (fun u => Res (H 0 u)) hd)))
  degreeSucc k := by
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    let F := (zeroExtendSupported x d n hn (k+1) a).val
    let Res := filledInteriorRestriction x d n hn (k+1)
    let H := (actualCollapsePrism x d n hn).lower
    have h := LinearMap.congr_fun ((actualCollapsePrism x d n hn).degreeSucc k) F
    change collapseEndpoint x d n hn (k+1) F - F =
      dFilled x d n hn k (H k F) + H (k+1) (dFilled x d n hn (k+1) F) at h
    have hD := LinearMap.congr_fun (zeroExtendSupported_chain x d n hn (k+1)) a
    have hd : dFilled x d n hn (k+1) F = (zeroExtendSupported x d n hn (k+2) (DC (k+1) a)).val :=
      congrArg Subtype.val hD
    have he := congrArg Res h
    have h0 : Res F = a.val := zeroExtend_restrict_ordinary x d n hn (k+1) a
    have hR1 : Res (dFilled x d n hn k (H k F)) =
        (DC k (compactPrismLower x d n hn k a)).val :=
      LinearMap.congr_fun (filledInteriorRestriction_chain x d n hn k).symm (H k F)
    have hR2 : Res (H (k+1) (dFilled x d n hn (k+1) F)) =
        (compactPrismLower x d n hn (k+1) (DC (k+1) a)).val :=
      congrArg (fun u => Res (H (k+1) u)) hd
    change (r (k+1) (Z (k+1) a)).val - a.val =
      (DC k (compactPrismLower x d n hn k a)).val +
        (compactPrismLower x d n hn (k+1) (DC (k+1) a)).val
    exact (congrArg (fun u => Res (collapseEndpoint x d n hn (k+1) F) - u) h0).symm.trans
      ((map_sub Res _ _).symm.trans (he.trans ((map_add Res _ _).trans (congrArg₂ (· + ·) hR1 hR2))))

#print axioms actualZrPrism
#print axioms actualRZPrism
#print axioms compactPrism_filled_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
