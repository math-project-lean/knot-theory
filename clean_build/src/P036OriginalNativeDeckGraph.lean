import P036OriginalDeckGraphSmoothing
import P053E29RawOriginalNativePhysicalCore

/-! The original full-native chart deck maps are exactly the literal E07
rotations on normal charts and the identity on regular charts. Their
actual pullbacks therefore preserve convergence in the adopted E03 graph
space. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.P036OriginalNativeDeckGraph
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactMultipliers NativeInvariantSmoothing
open P036OriginalCoefficientSmoothing P036OriginalDeckGraphSmoothing
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

/-- Same native chart deck pullback on the original Schwartz graph core. -/
def nativeDeckCore (r m : ℕ) (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (f : SchwartzGraphCore 4 r m) :
    SchwartzGraphCore 4 r m :=
  match i, g with
  | Sum.inl _, g => literalDeckCore r m nu (g.val : ℤ) f
  | Sum.inr _, _ => f

theorem nativeDeckCore_value (r m : ℕ) (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (f : SchwartzGraphCore 4 r m) (x : Model 4) :
    schwartzReadout 4 r m (nativeDeckCore S r m i g f) x =
      schwartzReadout 4 r m f (originalNativeDeck S i g x) := by
  cases i with
  | inl p =>
    letI : NeZero nu := ⟨Nat.ne_of_gt ((originalNativeAtlas S).order_pos (Sum.inl p))⟩
    change schwartzReadout 4 r m (literalDeckCore r m nu (g.val : ℤ) f) x =
      schwartzReadout 4 r m f (originalNativeDeckLinear nu g x)
    rw [literalDeckCore_value]
    congr 1
    have h := originalNativeDeckLinear_intCast nu (g.val : ℤ) x
    have hg : ((g.val : ℤ) : ZMod nu) = g := by
      rw [Int.cast_natCast]
      exact ZMod.natCast_zmod_val (n := nu) g
    rw [hg] at h
    exact h.symm
  | inr q => rfl

theorem nativeDeckCore_tendsto (r m : ℕ) (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i))
    (f : ℕ → SchwartzGraphCore 4 r m) (z : SchwartzGraphCore 4 r m)
    (h : Tendsto (fun j => (f j : SchwartzGraphCompletion 4 r m)) atTop
      (𝓝 (z : SchwartzGraphCompletion 4 r m))) :
    Tendsto (fun j => (nativeDeckCore S r m i g (f j) : SchwartzGraphCompletion 4 r m))
      atTop (𝓝 (nativeDeckCore S r m i g z : SchwartzGraphCompletion 4 r m)) := by
  cases i with
  | inl p => exact literalDeckCore_tendsto r m nu (g.val : ℤ) f z h
  | inr q => exact h

/-- Actual native-deck pullback followed by a generated compact matrix
converges in every original finite ordinary derivative slot. -/
theorem nativeDeck_matrix_tendsto (r out m : ℕ) (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i))
    (f : ℕ → SchwartzGraphCore 4 r m) (z : SchwartzGraphCore 4 r m)
    (h : Tendsto (fun j => (f j : SchwartzGraphCompletion 4 r m)) atTop
      (𝓝 (z : SchwartzGraphCompletion 4 r m)))
    (Q : Set (NativeE 4)) (hQ : IsCompact Q)
    (P : NativeE 4 → NativeE r →L[ℝ] NativeE out)
    (hPQ : tsupport P ⊆ Q) (hP : ContDiff ℝ (m : ℕ∞) P) :
    Tendsto
      (fun j => completedMatrixCLM 4 r out m Q hQ P hPQ hP
        (nativeDeckCore S r m i g (f j) : SchwartzGraphCompletion 4 r m))
      atTop
      (𝓝 (completedMatrixCLM 4 r out m Q hQ P hPQ hP
        (nativeDeckCore S r m i g z : SchwartzGraphCompletion 4 r m))) :=
  (completedMatrixCLM 4 r out m Q hQ P hPQ hP).continuous.tendsto _ |>.comp
    (nativeDeckCore_tendsto S r m i g f z h)

theorem nativeDeck_matrix_ae (r out m : ℕ) (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (f : SchwartzGraphCore 4 r m)
    (Q : Set (NativeE 4)) (hQ : IsCompact Q)
    (P : NativeE 4 → NativeE r →L[ℝ] NativeE out)
    (hPQ : tsupport P ⊆ Q) (hP : ContDiff ℝ (m : ℕ∞) P)
    (n : Fin (m+1)) :
    (fun x => (completedMatrixCLM 4 r out m Q hQ P hPQ hP
      (nativeDeckCore S r m i g f : SchwartzGraphCompletion 4 r m) n :
        NativeE 4 → TensorCoefficientHilbert 4 out n) x) =ᵐ[volume]
      fun x => tensorCoefficientCLM 4 out n
        (iteratedFDeriv ℝ n
          (fun y => P y (schwartzReadout 4 r m f (originalNativeDeck S i g y))) x) := by
  have h := completedMatrixCLM_core_ae 4 r out m Q hQ P hPQ hP
    (nativeDeckCore S r m i g f) n
  have hv : (schwartzReadout 4 r m (nativeDeckCore S r m i g f) : NativeE 4 → NativeE r) =
      fun y => schwartzReadout 4 r m f (originalNativeDeck S i g y) :=
    funext (nativeDeckCore_value S r m i g f)
  rw [hv] at h
  exact h

#print axioms nativeDeckCore_value
#print axioms nativeDeckCore_tendsto
#print axioms nativeDeck_matrix_tendsto
#print axioms nativeDeck_matrix_ae
end KnotHolonomy.P036OriginalNativeDeckGraph

