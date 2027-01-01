import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03RetainedNativeLeibnizOneTwo
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03RetainedScalarWedgeLeibniz
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075 ActualCapComplexLinearDifferential030
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "W₀" => retainedWedge₀ x d n hn
local notation "W₁" => retainedWedge₁ x d n hn
local notation "W₂₂" => retainedWedge₂₂ x d n hn
local notation "S" => retainedSupport x d n hn
local notation "J" => retainedConj x d n hn
local notation "D" => capComplexDLinear x d n hn

theorem retainedWedge₀_conj (k : ℕ) (a : Forms 0) (b : Forms k) :
    J k (W₀ k a b) = W₀ k (J 0 a) (J k b) := by
  apply Subtype.ext
  funext p
  exact complexWedge₀_conj (E := E4) k (a.val p) (b.val p)

theorem retainedWedge₁_conj (k : ℕ) (a : Forms 1) (b : Forms k) :
    J (k+1) (W₁ k a b) = W₁ k (J 1 a) (J k b) := by
  apply Subtype.ext
  funext p
  exact complexWedge₁_conj (E := E4) k (a.val p) (b.val p)

theorem retainedWedge₂₂_conj (a b : Forms 2) :
    J 4 (W₂₂ a b) = W₂₂ (J 2 a) (J 2 b) := by
  apply Subtype.ext
  funext p
  exact complexWedge₂₂_conj (a.val p) (b.val p)

theorem retainedWedge₂₂_comm (a b : Forms 2) : W₂₂ a b = W₂₂ b a := by
  apply Subtype.ext
  funext p
  exact complexWedge₂₂_comm (a.val p) (b.val p)

def firstPairingWedge₃ (p : Fin 4) : Forms p.val → Forms (3-p.val) → Forms 3 :=
  match p with
  | ⟨0,_⟩ => W₀ 3
  | ⟨1,_⟩ => W₁ 2
  | ⟨2,_⟩ => fun a b => W₁ 2 b a
  | ⟨3,_⟩ => fun a b => W₀ 3 b a
  | ⟨Nat.succ (Nat.succ (Nat.succ (Nat.succ j))),h⟩ => False.elim (by omega)

def firstPairingWedge₄ (p : Fin 5) : Forms p.val → Forms (4-p.val) → Forms 4 :=
  match p with
  | ⟨0,_⟩ => W₀ 4
  | ⟨1,_⟩ => W₁ 3
  | ⟨2,_⟩ => W₂₂
  | ⟨3,_⟩ => fun a b => -W₁ 3 b a
  | ⟨4,_⟩ => fun a b => W₀ 4 b a
  | ⟨Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ j)))),h⟩ => False.elim (by omega)

theorem retainedNeg_support (k : ℕ) (a : Forms k) :
    S k (-a) = S k a := by
  unfold retainedSupport
  congr 1
  ext p
  change -(a.val p) ≠ 0 ↔ a.val p ≠ 0
  simp

theorem firstPairingWedge₃_support (p : Fin 4) (a : Forms p.val) (b : Forms (3-p.val)) :
    S 3 (firstPairingWedge₃ x d n hn p a b) ⊆ S p.val a ∩ S (3-p.val) b := by
  fin_cases p
  · exact retainedWedge₀_support x d n hn 3 a b
  · exact retainedWedge₁_support x d n hn 2 a b
  · exact (retainedWedge₁_support x d n hn 2 b a).trans (Set.inter_comm _ _).subset
  · exact (retainedWedge₀_support x d n hn 3 b a).trans (Set.inter_comm _ _).subset

theorem firstPairingWedge₄_support (p : Fin 5) (a : Forms p.val) (b : Forms (4-p.val)) :
    S 4 (firstPairingWedge₄ x d n hn p a b) ⊆ S p.val a ∩ S (4-p.val) b := by
  fin_cases p
  · exact retainedWedge₀_support x d n hn 4 a b
  · exact retainedWedge₁_support x d n hn 3 a b
  · exact retainedWedge₂₂_support x d n hn a b
  · change S 4 (-W₁ 3 b a) ⊆ S 3 a ∩ S 1 b
    rw [retainedNeg_support]
    exact (retainedWedge₁_support x d n hn 3 b a).trans (Set.inter_comm _ _).subset
  · exact (retainedWedge₀_support x d n hn 4 b a).trans (Set.inter_comm _ _).subset

theorem retainedConj_neg (k : ℕ) (a : Forms k) : J k (-a) = -(J k a) := by
  apply Subtype.ext
  funext p
  ext v
  change star (-(a.val p v)) = -(star (a.val p v))
  exact map_neg (starRingEnd ℂ) _

theorem firstPairingWedge₄_conj (p : Fin 5) (a : Forms p.val) (b : Forms (4-p.val)) :
    J 4 (firstPairingWedge₄ x d n hn p a b) =
      firstPairingWedge₄ x d n hn p (J p.val a) (J (4-p.val) b) := by
  fin_cases p
  · exact retainedWedge₀_conj x d n hn 4 a b
  · exact retainedWedge₁_conj x d n hn 3 a b
  · exact retainedWedge₂₂_conj x d n hn a b
  · change J 4 (-W₁ 3 b a) = -W₁ 3 (J 1 b) (J 3 a)
    rw [retainedConj_neg,retainedWedge₁_conj]
  · exact retainedWedge₀_conj x d n hn 4 b a

#print axioms firstPairingWedge₃_support
#print axioms firstPairingWedge₄_conj
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
