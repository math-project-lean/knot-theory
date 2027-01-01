import Retained809ProjectorV4
noncomputable section
set_option autoImplicit false
open Function Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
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

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
