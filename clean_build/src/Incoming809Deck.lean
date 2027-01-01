import Incoming809Topology
noncomputable section
set_option autoImplicit false
open Function Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261109.SourceNormalDeckAlgebra
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingMetricDeck001 SourceActualIncomingUnknotCollar001 SourceActualIncomingNativeCapDescent001 SourceActualIncomingBallCover001 SourceActualIncomingBallNative001 SourceActualIncomingGlobalMetric001

def actual958Phase (n:ℕ) (a:ZMod n):Circle:=deckCircle n (a.val:ℤ)

theorem actual958_phase_cast (n:ℕ) (hn:0<n) (k:ℤ):
 actual958Phase n (k:ZMod n)=deckCircle n k:=by
 let : NeZero n:=⟨hn.ne'⟩
 have h:Function.Periodic (deckCircle n) (n:ℤ):=fun x=>by rw [deckCircle_add,deckCircle_order n hn,mul_one]
 have h2:deckCircle n ((k%(n:ℤ))+(k/(n:ℤ))*(n:ℤ))=deckCircle n (k%(n:ℤ)):=h.int_mul (k/(n:ℤ)) _
 rw [mul_comm (k/(n:ℤ)),Int.emod_add_mul_ediv] at h2
 unfold actual958Phase
 rw [ZMod.val_intCast]; exact h2.symm

theorem actual958_phase_zero (n:ℕ):actual958Phase n 0=1:=by
 simp only [actual958Phase,ZMod.val_zero,Nat.cast_zero,deckCircle_zero]

theorem actual958_phase_add (n:ℕ) (hn:0<n) (a b:ZMod n):
 actual958Phase n (a+b)=actual958Phase n a * actual958Phase n b:=by
 let : NeZero n:=⟨hn.ne'⟩
 have hc:(((a.val:ℤ)+(b.val:ℤ):ℤ):ZMod n)=a+b:=by simp
 rw [←hc,actual958_phase_cast n hn,deckCircle_add]
 rfl

def actual958Ambient (n:ℕ) (a:ZMod n): E4 ≃ₗᵢ[ℝ] E4 :=
 incomingMetricRotationIsometry (actual958Phase n a)
def actual958AmbientCLE (n:ℕ) (a:ZMod n): E4 ≃L[ℝ] E4 :=
 (actual958Ambient n a).toContinuousLinearEquiv

theorem actual958_native_value (n:ℕ) (a:ZMod n) (q:incomingCapBall):
 actual958Ambient n a q.val=(incomingMetricDeck n (a.val:ℤ) q).val:=rfl

theorem actual958_native_cast (n:ℕ) (hn:0<n) (k:ℤ) (q:incomingCapBall):
 actual958Ambient n (k:ZMod n) q.val=(incomingMetricDeck n k q).val:=by
 unfold actual958Ambient
 rw [actual958_phase_cast n hn];rfl

theorem actual958_norm (n:ℕ) (a:ZMod n) (v:E4):
 ‖actual958Ambient n a v‖=‖v‖:=(actual958Ambient n a).norm_map _

theorem actual958_preserves_ball (n:ℕ) (a:ZMod n) (q:incomingCapBall):
 actual958Ambient n a q.val∈incomingCapBall:=(incomingMetricDeck n (a.val:ℤ) q).property

theorem actual958_smooth (n:ℕ) (a:ZMod n) : ContDiff ℝ ∞ (actual958AmbientCLE n a) :=
 (actual958AmbientCLE n a).contDiff

theorem actual958_derivative (n:ℕ) (a:ZMod n) (U:Set E4) (hU:IsOpen U) (p:E4) (hp:p∈U):
 (actual958AmbientCLE n a).toContinuousLinearMap = fderivWithin ℝ (actual958AmbientCLE n a) U p:=by
 exact ((actual958AmbientCLE n a).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hU.uniqueDiffOn p hp)).symm

theorem actual958_orbits (n:ℕ) (hn:0<n) (a b:incomingCapBall):
 incomingNativeBallMap n b=incomingNativeBallMap n a ↔ ∃ g:ZMod n, actual958Ambient n g a.val=b.val:=by
 rw [actualIncomingBallProjection_fibre_int n hn]
 constructor
 · rintro ⟨k,rfl⟩; exact ⟨k,actual958_native_cast n hn k a⟩
 · rintro ⟨g,hg⟩; exact ⟨g.val,Subtype.ext ((actual958_native_value n g a).symm.trans hg).symm⟩
#print axioms actual958_orbits
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming809
