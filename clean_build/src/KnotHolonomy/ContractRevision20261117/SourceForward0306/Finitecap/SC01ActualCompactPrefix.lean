import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01Ordinary
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ExactDifferentialSupport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC03
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

abbrev Ho (k : ℕ) := Cohomology (V := fun j => ↥(OmegaO x d n hn j)) (dOrdinary x d n hn) (ordinary_D_squared x d n hn) k

theorem retainedSupport_add (k : ℕ) (a b : OmegaO x d n hn k) :
    retainedSupport x d n hn k (a+b) ⊆
      retainedSupport x d n hn k a ∪ retainedSupport x d n hn k b := by
  unfold retainedSupport
  rw [← closure_union]
  apply closure_mono
  intro p hp
  by_cases ha : a.val p = 0
  · by_cases hb : b.val p = 0
    · exfalso
      apply hp
      change a.val p + b.val p = 0
      rw [ha, hb, zero_add]
    · exact Or.inr hb
  · exact Or.inl ha

theorem retainedSupport_smul (k : ℕ) (c : ℂ) (a : OmegaO x d n hn k) :
    retainedSupport x d n hn k (c • a) ⊆ retainedSupport x d n hn k a := by
  unfold retainedSupport
  apply closure_mono
  intro p hp ha
  apply hp
  change c • a.val p = 0
  change a.val p = 0 at ha
  rw [ha]
  apply ContinuousAlternatingMap.ext
  intro v
  exact mul_zero c

def OmegaC (k : ℕ) : Submodule ℂ (OmegaO x d n hn k) where
  carrier := {a | IsCompact (retainedSupport x d n hn k a)}
  zero_mem' := by
    change IsCompact (closure {p | (0 : OmegaO x d n hn k).val p ≠ 0})
    simp
  add_mem' := by
    intro a b ha hb
    exact (ha.union hb).of_isClosed_subset isClosed_closure (retainedSupport_add x d n hn k a b)
  smul_mem' := by
    intro c a ha
    exact ha.of_isClosed_subset isClosed_closure (retainedSupport_smul x d n hn k c a)

theorem compactTop_eq_SC02 :
    OmegaC x d n hn 4 = SC02.actualCompactNativeTopForms x d n hn := by
  ext a
  rfl

def dCompact (k : ℕ) : OmegaC x d n hn k →ₗ[ℂ] OmegaC x d n hn (k+1) :=
  ((dOrdinary x d n hn k).comp (OmegaC x d n hn k).subtype).codRestrict
    (OmegaC x d n hn (k+1)) (fun a =>
      a.property.of_isClosed_subset isClosed_closure (retainedD_support x d n hn k a.val))

theorem dCompact_sq (k : ℕ) :
    (dCompact x d n hn (k+1)).comp (dCompact x d n hn k) = 0 := by
  ext a : 1
  exact Subtype.ext (LinearMap.congr_fun (ordinary_D_squared x d n hn k) a.val)

theorem compactInclusion_chain (k : ℕ) :
    (dOrdinary x d n hn k).comp (OmegaC x d n hn k).subtype =
      ((OmegaC x d n hn (k+1)).subtype).comp (dCompact x d n hn k) := rfl

#print axioms compactTop_eq_SC02
#print axioms compactInclusion_chain
#print axioms dCompact_sq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
