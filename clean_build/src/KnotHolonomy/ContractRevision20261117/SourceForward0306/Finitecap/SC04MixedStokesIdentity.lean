import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04CompactWedgeTrace
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261114 ActualCapComplexLinearDifferential030
open SC01 SC02 SC03

def remaining3_eq_shift (p : Fin 4) : 3-p.val = 4-p.succ.val := by
  change 3-p.val = 4-(p.val+1)
  omega

def remaining3_succ_eq (p : Fin 4) : (3-p.val)+1 = 4-p.castSucc.val := by
  change (3-p.val)+1 = 4-p.val
  have hp := p.isLt
  omega

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "K" => OmegaC x d n hn
local notation "D" => capComplexDLinear x d n hn
local notation "S" => retainedSupport x d n hn
local notation "Top" => actualCompactNativeTopForms x d n hn
local notation "T" => SupportedAtlasTraceData.Tplus (actualSC02 x d n hn)
local notation "W" => compactWedgeTrace x d n hn
local notation "Dc" => dCompact x d n hn

theorem nativeMixedStokes_identity (p : Fin 4) (a : K p.val) (b : Forms (3-p.val)) :
    W p.succ (Dc p.val a)
        (cast (congrArg (fun j : ℕ => (↥(Forms j) : Type)) (remaining3_eq_shift p)) b) +
      (-1 : ℂ) ^ p.val * W p.castSucc a
        (cast (congrArg (fun j : ℕ => (↥(Forms j) : Type)) (remaining3_succ_eq p)) (D (3-p.val) b)) = 0 := by
  let R := actualSC03 x d n hn
  let w := firstPairingWedge₃ x d n hn p a.val b
  have hw : IsCompact (S 3 w) :=
    a.property.of_isClosed_subset (retainedSupport_isClosed x d n hn 3 _)
      ((R.wedge₃_support p a.val b).trans inter_subset_left)
  obtain ⟨hD,hT⟩ := R.compactStokes w hw
  let b₁ := cast (congrArg (fun j : ℕ => (↥(Forms j) : Type)) (remaining3_eq_shift p)) b
  let b₂ := cast (congrArg (fun j : ℕ => (↥(Forms j) : Type)) (remaining3_succ_eq p)) (D (3-p.val) b)
  let A := compactWedge₄ x d n hn p.succ (Dc p.val a) b₁
  let B := compactWedge₄ x d n hn p.castSucc a b₂
  have hEq : (⟨D 3 w,hD⟩ : Top) = A + (-1 : ℂ)^p.val • B := by
    apply Subtype.ext
    exact R.firstLeibniz p a.val b
  rw [hEq,map_add,map_smul] at hT
  exact hT

theorem nativeForms_cast_zero {i j : ℕ} (h : i = j) :
    cast (congrArg (fun k : ℕ => (↥(Forms k) : Type)) h) (0 : Forms i) = (0 : Forms j) := by
  subst j
  rfl

theorem nativeMixed_firstExact (p : Fin 4) (a : K p.val) (b : Forms (3-p.val))
    (hb : D (3-p.val) b = 0) :
    W p.succ (Dc p.val a)
        (cast (congrArg (fun j : ℕ => (↥(Forms j) : Type)) (remaining3_eq_shift p)) b) = 0 := by
  have h := nativeMixedStokes_identity x d n hn p a b
  rw [hb,nativeForms_cast_zero x d n hn (remaining3_succ_eq p),map_zero,mul_zero,add_zero] at h
  exact h

theorem nativeMixed_secondExact (p : Fin 4) (a : K p.val) (b : Forms (3-p.val))
    (ha : Dc p.val a = 0) :
    W p.castSucc a
        (cast (congrArg (fun j : ℕ => (↥(Forms j) : Type)) (remaining3_succ_eq p)) (D (3-p.val) b)) = 0 := by
  have h := nativeMixedStokes_identity x d n hn p a b
  rw [ha,map_zero,LinearMap.zero_apply,zero_add] at h
  have hsgn : (-1 : ℂ)^p.val ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp h).resolve_left hsgn

#print axioms nativeMixedStokes_identity
#print axioms nativeMixed_firstExact
#print axioms nativeMixed_secondExact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
