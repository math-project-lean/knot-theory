import NativeInner
/-! Travel for a native channel, tested solely on raw measurements. -/
noncomputable section
namespace Knot036.NativeGraph
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalTargetDensity P043NativeChannelCores P039OriginalChannelDensity
open P053N12OriginalChannelDifferential
open Knot036.Excision Knot036.Excision.Piece Filter
open scoped RealInnerProductSpace InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {E T : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup T] [Module ℝ T]
  (A : OriginalNativeAnalyticChannel)
  (B : NativeAdjointLaws A.atlas A.atlasLaws A.colour A.adjoint)

def moving (L : E ≃ₗ[ℝ] A.SourceCore) (K : T ≃ₗ[ℝ] A.TargetCore)
    (U : ℝ → E ≃ₗ[ℝ] E) (V : ℝ → T ≃ₗ[ℝ] T)
    (M : E → E → ℝ) (N : T → T → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hU : ∀ r x, U r (U (-r) x) = x)
    (hV : ∀ r x, V r (V (-r) x) = x)
    (hD : ∀ r x, nativeCore A B (L (U r x)) = moved K V r (nativeCore A B (L x)))
    (hM : ∀ x y, (sourceForm A).inner (L x) (L y) = M x y)
    (hN : ∀ x y, (targetForm A).inner (K x) (K y) = N x y)
    (hs : ∀ r x, M (U r x) (U r x) ≤ C ^ 2 * M x x)
    (ht : ∀ r x, N (V r x) (V r x) ≤ C ^ 2 * N x x)
    (has : ∀ x y, ∀ᶠ n : ℕ in atTop, M (U (n:ℝ) x) y = 0)
    (hat : ∀ x y, ∀ᶠ n : ℕ in atTop, N (V (n:ℝ) x) y = 0) :
    Travels (piece A B) C :=
  travelsOfCore (piece A B) L K U V M N C hC hU hV hD (core_norm A B)
    (fun x y => (source_read A B _ _).trans (hM x y))
    (fun x y => (target_read A B _ _).trans (hN x y)) hs ht has hat

theorem avoid (K : T ≃ₗ[ℝ] A.TargetCore) (V : ℝ → T ≃ₗ[ℝ] T)
    (N : T → T → ℝ) (C : ℝ) (W : Travels (piece A B) C)
    (hN : ∀ x y, (targetForm A).inner (K x) (K y) = N x y)
    (hw : ∀ (n : ℕ) a, W.undoT n (K a) = K (V (n:ℝ) a))
    (P : T → Prop) (hat : ∀ y, ∀ᶠ n : ℕ in atTop, ∀ x, P x → N (V (n:ℝ) x) y = 0)
    (b : A.TargetCore) :
    ∀ᶠ n : ℕ in atTop, ∀ a, P (K.symm a) →
      ⟪(piece A B).tgt (W.undoT n a), (piece A B).tgt b⟫_ℝ = 0 := by
  obtain ⟨y,rfl⟩ := K.surjective b
  filter_upwards [hat y] with n hn
  intro a ha
  obtain ⟨x,rfl⟩ := K.surjective a
  rw [LinearEquiv.symm_apply_apply] at ha
  rw [hw,target_read,hN]
  exact hn x ha

#print axioms moving
#print axioms avoid
end Knot036.NativeGraph
end
