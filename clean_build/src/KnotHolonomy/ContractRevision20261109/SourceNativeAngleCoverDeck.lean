import KnotHolonomy.ContractRevision20261109.SourceNativeAngleCoverTopology
import KnotHolonomy.ContractRevision20261109.SourceFiniteFourier

/-!
The whole fiber of the ORIGINAL radius-preserving q_n is parameterized once
by the actual positive deck rotations exp(2*pi*I*k/n), for every positive n.
This includes n=1 and nonprimitive/order-two characters; no coprime filter
is used. The actual global cap/character is a separate construction.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Filter Topology
open scoped InnerProductSpace ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceNativeAngleCoverDeck
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceActualCapNativeCoverTransition SourceNativeAngleCoverTopology SourceFiniteFourier

theorem positiveDeckRoot_norm (n : ℕ) : ‖deckRoot n‖=1 := by
  simp [deckRoot,Complex.norm_exp,Complex.div_re]

def nativeDeckPower (n : ℕ) (k : Fin n) (v : E2) : E2 :=
  nativeNormalRotation ((deckRoot n)^k.val) v

theorem nativeDeckPower_norm (n : ℕ) (k : Fin n) (v : E2) :
    ‖nativeDeckPower n k v‖=‖v‖ := by
  apply nativeNormalRotation_norm
  rw [norm_pow,positiveDeckRoot_norm,one_pow]

theorem nativeDeckPower_complex (n : ℕ) (k : Fin n) (v : E2) :
    normalComplexCLM (nativeDeckPower n k v)=
      Complex.exp (2*(Real.pi : ℂ)*Complex.I*((k.val : ℂ)/(n : ℂ)))*normalComplexCLM v := by
  rw [nativeDeckPower,nativeNormalRotation_complex,deckRoot_pow_eq_exp]

theorem nativeDeckPower_cover (n : ℕ) (hn : 0<n) (k : Fin n) (v : E2) :
    coverMap n (nativeDeckPower n k v)=coverMap n v := by
  have hu : ‖(deckRoot n)^k.val‖=1 := by rw [norm_pow,positiveDeckRoot_norm,one_pow]
  have hp : ((deckRoot n)^k.val)^n=1 := by
    rw [←pow_mul,Nat.mul_comm k.val n,pow_mul,(deckRoot_isPrimitiveRoot hn).pow_eq_one,one_pow]
  rw [nativeDeckPower,actualAngleCover_native_rotation n _ hu,hp,nativeNormalRotation_one]

theorem nativeDeckPower_injective_index (n : ℕ) (hn : 0<n) (v : E2) (hv : v≠0) :
    Injective (fun k : Fin n => nativeDeckPower n k v) := by
  intro i j h
  apply Fin.ext
  exact (deckRoot_isPrimitiveRoot hn).pow_inj i.isLt j.isLt
    (nativeNormalRotation_free hv _ _ h)

/-- Every original fiber point is included, and each index is used once. -/
theorem actualAngleCover_fiber_iff_deck (n : ℕ) (hn : 0<n) (u v : E2) (hv : v≠0) :
    coverMap n u=coverMap n v ↔ ∃ k : Fin n, u=nativeDeckPower n k v := by
  letI : NeZero n := ⟨hn.ne'⟩
  constructor
  · intro h
    obtain ⟨a,-,ha,hu⟩ := (actualAngleCover_fiber_iff n u v hv).mp h
    obtain ⟨k,hk,hka⟩ := (deckRoot_isPrimitiveRoot hn).eq_pow_of_pow_eq_one ha
    refine ⟨⟨k,hk⟩,?_⟩
    change u=nativeNormalRotation ((deckRoot n)^k) v
    rwa [hka]
  · rintro ⟨k,rfl⟩
    exact nativeDeckPower_cover n hn k v

theorem actualAngleCover_fiber_unique_deck (n : ℕ) (hn : 0<n) (u v : E2) (hv : v≠0)
    (h : coverMap n u=coverMap n v) : ∃! k : Fin n, u=nativeDeckPower n k v := by
  obtain ⟨k,hk⟩ := (actualAngleCover_fiber_iff_deck n hn u v hv).mp h
  refine ⟨k,hk,?_⟩
  intro j hj
  exact nativeDeckPower_injective_index n hn v hv (hj.symm.trans hk)

def actualAngleCoverFiberEquiv (n : ℕ) (hn : 0<n) (v : E2) (hv : v≠0) :
    Fin n ≃ {u : E2 // coverMap n u=coverMap n v} :=
  Equiv.ofBijective (fun k => ⟨nativeDeckPower n k v,nativeDeckPower_cover n hn k v⟩) (by
    constructor
    · intro i j h
      exact nativeDeckPower_injective_index n hn v hv (congrArg Subtype.val h)
    · intro u
      obtain ⟨k,hk⟩ := (actualAngleCover_fiber_iff_deck n hn u.val v hv).mp u.property
      exact ⟨k,Subtype.ext hk.symm⟩)

theorem actualAngleCoverFiberEquiv_value (n : ℕ) (hn : 0<n) (v : E2) (hv : v≠0) (k : Fin n) :
    (actualAngleCoverFiberEquiv n hn v hv k).val=nativeDeckPower n k v := rfl

theorem actualAngleCover_fiber_card (n : ℕ) (hn : 0<n) (v : E2) (hv : v≠0) :
    Nat.card {u : E2 // coverMap n u=coverMap n v}=n := by
  rw [←Nat.card_congr (actualAngleCoverFiberEquiv n hn v hv),Nat.card_fin]

#print axioms actualAngleCover_fiber_unique_deck
#print axioms actualAngleCoverFiberEquiv
#print axioms actualAngleCover_fiber_card
end KnotHolonomy.ContractRevision20261109.SourceNativeAngleCoverDeck
