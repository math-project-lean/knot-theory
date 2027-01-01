import KnotHolonomy.ContractRevision20261110.SourceNativeNonlinearLift

/-! The explicit SAME radius-preserving normal lift is equivariant for
the ORIGINAL positive deck circle, including the normal axis. The fixed
coefficient root and the positive ratio root are not reselected. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceNativeLiftDeck
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open SourceNativeComplexCover SourceNativeNonlinearLift

theorem nativeComplexCover_circle (n : ℕ) (c : Circle) :
    nativeComplexCover n (c : ℂ) = (c : ℂ)^n := by
  simp [nativeComplexCover_formula]

theorem originalDeckCircle_pow (n : ℕ) (hn : 0<n) (k : ℤ) :
    deckCircle n k ^ n = 1 := by
  rw [deckCircle, ←Circle.exp_natCast_mul]
  have hn' : (n : ℝ)≠0 := by exact_mod_cast hn.ne'
  convert Circle.exp_two_pi_mul_int k using 1
  congr 1
  field_simp

theorem nativeComplexCover_originalDeckCircle (n : ℕ) (hn : 0<n) (k : ℤ) :
    nativeComplexCover n (deckCircle n k : ℂ) = 1 := by
  rw [nativeComplexCover_circle]
  simpa only [Circle.coe_pow,Circle.coe_one] using
    congrArg (fun c : Circle => (c : ℂ)) (originalDeckCircle_pow n hn k)

variable {X : Type*}

theorem normalLiftRatio_mul_of_cover_one (n : ℕ) (a : ℂ)
    (f : X × ℂ → ℂ) (u : X) (c w : ℂ)
    (hc : nativeComplexCover n c = 1) :
    normalLiftRatio n a f (u,c*w) = normalLiftRatio n a f (u,w) := by
  simp only [normalLiftRatio,nativeComplexCover_mul,hc,one_mul]

theorem normalLift_mul_of_cover_one (n : ℕ) (hn : 0<n) (a : ℂ)
    (f : X × ℂ → ℂ) (u : X) (c w : ℂ)
    (hc : nativeComplexCover n c = 1) :
    normalLift n hn a f (u,c*w) = c*normalLift n hn a f (u,w) := by
  simp only [normalLift,normalLiftRatio_mul_of_cover_one n a f u c w hc]
  ring

theorem normalLift_original_deck (n : ℕ) (hn : 0<n) (a : ℂ)
    (f : X × ℂ → ℂ) (k : ℤ) (q : X × ℂ) :
    normalLift n hn a f (q.1,(deckCircle n k : ℂ)*q.2) =
      (deckCircle n k : ℂ)*normalLift n hn a f q := by
  exact normalLift_mul_of_cover_one n hn a f q.1 _ q.2
    (nativeComplexCover_originalDeckCircle n hn k)

end KnotHolonomy.ContractRevision20261110.SourceNativeLiftDeck
