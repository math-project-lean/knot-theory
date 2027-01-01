import P037GlobalSignedCore
import P037FiniteDeckFromPeriod

/-! Literal coordinate formula for a boundary action that preserves the
real cylinder clock. The formula is insensitive to a simultaneous real
translation of the two chart labels. All derivative readouts are obtained
from equality on the actual open action domain. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ProductAction
open P037NativeAtlas P037OriginalFlat

universe u v w
variable {Y : Type u} [TopologicalSpace Y]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : ℕ} (L : (F × ℝ) ≃L[ℝ] NativeE m)

def expression (e f : OpenPartialHomeomorph Y F) (a b : ℝ) (r : Y → Y)
    (z : NativeE m) : NativeE m :=
  L (f (r (e.symm (L.symm z).1)), (L.symm z).2-a+b)

theorem expression_shift (e f : OpenPartialHomeomorph Y F) (a b c : ℝ) (r : Y → Y) :
    expression L e f (a+c) (b+c) r = expression L e f a b r := by
  funext z
  unfold expression
  congr 2
  ring

section Actual
variable {M : Type w} [TopologicalSpace M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  (C D : PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (π : M → Y × ℝ) (e f : OpenPartialHomeomorph Y F) (a b : ℝ)

/-- The inverse retains both the original boundary coordinate and raw time. -/
theorem actual_inverse_coordinates
    (source : ∀ p ∈ C.source, (π p).1 ∈ e.source)
    (value : ∀ p ∈ C.source, C p=L (e (π p).1,(π p).2+a))
    (z : NativeE m) (hz : z ∈ C.target) :
    π (C.symm z)=(e.symm (L.symm z).1,(L.symm z).2-a) := by
  have hp := C.map_target hz
  have he := congrArg L.symm ((value (C.symm z) hp).symm.trans (C.right_inv hz))
  rw [L.symm_apply_apply] at he
  apply Prod.ext
  · have h := congrArg (fun v : F × ℝ => e.symm v.1) he
    exact (e.left_inv (source _ hp)).symm.trans h
  · have h := congrArg Prod.snd he
    dsimp only at h
    linarith

theorem actual_action_value (g : Diffeomorph I I M M ∞) (r : Y → Y)
    (source : ∀ p ∈ C.source, (π p).1 ∈ e.source)
    (valueC : ∀ p ∈ C.source, C p=L (e (π p).1,(π p).2+a))
    (valueD : ∀ p ∈ D.source, D p=L (f (π p).1,(π p).2+b))
    (action : ∀ p ∈ C.source, g p ∈ D.source → π (g p)=(r (π p).1,(π p).2))
    (z : NativeE m)
    (hz : z ∈ ((C.symm.trans g.toPartialDiffeomorph).trans D).source) :
    ((C.symm.trans g.toPartialDiffeomorph).trans D) z=expression L e f a b r z := by
  have hp := C.map_target hz.1.1
  change D (g (C.symm z))=expression L e f a b r z
  rw [valueD (g (C.symm z)) hz.2,action (C.symm z) hp hz.2,actual_inverse_coordinates L I C π e a source valueC z hz.1.1]
  rfl

theorem actual_action_derivative (g : Diffeomorph I I M M ∞) (r : Y → Y)
    (source : ∀ p ∈ C.source, (π p).1 ∈ e.source)
    (valueC : ∀ p ∈ C.source, C p=L (e (π p).1,(π p).2+a))
    (valueD : ∀ p ∈ D.source, D p=L (f (π p).1,(π p).2+b))
    (action : ∀ p ∈ C.source, g p ∈ D.source → π (g p)=(r (π p).1,(π p).2))
    (z : NativeE m)
    (hz : z ∈ ((C.symm.trans g.toPartialDiffeomorph).trans D).source) :
    fderiv ℝ ((C.symm.trans g.toPartialDiffeomorph).trans D) z =
      fderiv ℝ (expression L e f a b r) z := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [((C.symm.trans g.toPartialDiffeomorph).trans D).open_source.mem_nhds hz] with q hq
  exact actual_action_value L I C D π e f a b g r source valueC valueD action q hq
end Actual

section ProductIteration
variable {T : Type*} [TopologicalSpace T] {n : ℕ}

theorem nativeFinite_product (f : Y ≃ₜ Y) (k : ZMod n) (p : Y × T) :
    nativeFiniteDeck (f.prodCongr (Homeomorph.refl T)) k p=(nativeFiniteDeck f k p.1,p.2) := by
  simp only [nativeFiniteDeck,nativeIterateHomeomorph_apply]
  apply Prod.ext
  · exact (show Semiconj (Prod.fst : Y × T → Y) (f.prodCongr (Homeomorph.refl T)) f
      from fun _ => rfl).iterate_right k.val p
  · have h := (show Semiconj (Prod.snd : Y × T → T) (f.prodCongr (Homeomorph.refl T)) id
      from fun _ => rfl).iterate_right k.val p
    simpa using h
end ProductIteration

#print axioms actual_action_derivative
#print axioms expression_shift
#print axioms nativeFinite_product
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ProductAction
