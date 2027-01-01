import Registry809Phase
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceNormalDeckAlgebra SourceNormalCoverDeckFiber
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GG02
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness

def retained949Deck (n:ℕ) (a:ZMod n) : Model 4 ≃L[ℝ] Model 4 :=
 (actualDeckIsometry n (a.val:ℤ)).toContinuousLinearEquiv

theorem retained949_deck_cast (n:ℕ) (hn:0<n) (k:ℤ) (z:Model 4) :
 retained949Deck n (k:ZMod n) z=deckCoordinates n k z := by
 change deckCoordinates n (((k:ZMod n).val):ℤ) z=deckCoordinates n k z
 unfold deckCoordinates
 rw [show deckCircle n (((k:ZMod n).val):ℤ)=deckCircle n k from actual958_phase_cast n hn k]

theorem retained949_deck_zero (n:ℕ) (z:Model 4) : retained949Deck n 0 z=z := by
 change deckCoordinates n ((0:ZMod n).val:ℤ) z=z
 simpa using actualDeckCoordinates_zero n z

theorem retained949_deck_add (n:ℕ) (hn:0<n) (a b:ZMod n) (z:Model 4) :
 retained949Deck n (a+b) z=retained949Deck n a (retained949Deck n b z) := by
 let : NeZero n := ⟨hn.ne'⟩
 have h:(((a.val:ℤ)+(b.val:ℤ):ℤ):ZMod n)=a+b := by simp
 rw [←h,retained949_deck_cast n hn,actualDeckCoordinates_add]
 rfl

theorem retained949_full_normal_fibre (n:ℕ) (hn:0<n) (z w:Model 4)
 (h:normalUniformizingCoordinates n w=normalUniformizingCoordinates n z) :
 ∃a:ZMod n,retained949Deck n a z=w := by
 by_cases hz:normalProjection z=0
 · have he:coverMap n (normalProjection w)=0 := by
    have he:=congrArg normalProjection h
    simpa [normalProjection_normalUniformizingCoordinates,hz,coverMap] using he
   have hw:normalProjection w=0 := by
    apply norm_eq_zero.mp
    rw [←coverMap_norm n (normalProjection w),he,norm_zero]
   have ht:tangentialProjection w=tangentialProjection z := by
    simpa only [tangentialProjection_normalUniformizingCoordinates] using congrArg tangentialProjection h
   have eq:w=z := by
    calc
     w=tangentialProjection w+normalInclusion (normalProjection w):=(tangential_add_normal w).symm
     _=tangentialProjection z+normalInclusion (normalProjection z):=by rw [ht,hw,hz]
     _=z:=tangential_add_normal z
   exact ⟨0,(retained949_deck_zero n z).trans eq.symm⟩
 · obtain ⟨k,hk⟩:=actualNormalUniformizingCoordinates_fiber n hn z w hz h
   exact ⟨k,(retained949_deck_cast n hn k z).trans hk.symm⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
