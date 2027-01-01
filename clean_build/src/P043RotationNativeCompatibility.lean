import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I01
import P026GG29TensorPackage

/-! The actual deck-arrow law converts full native arrow covariance into
both I01 compatibility fields. This is dependent-fibre groupoid algebra. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCompatibility
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M) (L : NativeAtlasLaws A)
  (H : A.Chart→Type v) [∀ i,NormedAddCommGroup (H i)] [∀ i,NormedSpace ℝ (H i)]
  (R : NativeLinearTransport A H)
  (RL : GG29Construction.TransportLaws A L H R)
  (s : ∀ i,A.Model→H i)

theorem cast_value {i j : A.Chart} (h : i=j) (z : A.Model) :
    nativeFibreCast H h (s i z)=s j z := by cases h; rfl

theorem cast_cancel {i j : A.Chart} (h : i=j) (v : H j) :
    nativeFibreCast H h (nativeFibreCast H h.symm v)=v := by cases h; rfl

include L RL in
theorem compatible_of_arrows
    (hs : ∀ a z,z∈A.arrowDomain a→
      s (A.targetChart a) (A.arrow a z)=R.overlap a z (s (A.sourceChart a) z)) :
    NativeCompactCore.Compatible A H R s := by
  refine ⟨?_,hs⟩
  intro i k z hz
  have hd : z∈A.arrowDomain (L.deckArrow i k) := (L.deckArrow_domain i k).symm ▸ hz
  have h := congrArg (nativeFibreCast H (L.deckArrow_target i k)) (hs (L.deckArrow i k) z hd)
  rw [cast_value A H s (L.deckArrow_target i k),L.deckArrow_apply i k z hz] at h
  have hin : s (A.sourceChart (L.deckArrow i k)) z=
      nativeFibreCast H (L.deckArrow_source i k).symm (s i z) :=
    (cast_value A H s (L.deckArrow_source i k).symm z).symm
  rw [hin,RL.deckArrow i k z hz,cast_cancel A H (L.deckArrow_target i k)] at h
  exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCompatibility
