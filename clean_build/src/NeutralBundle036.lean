import FastBound
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG37

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace Knot036.Trivial
open KnotHolonomy.ContractRevision20261117.SourceForward0306
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 11500
universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)
local notation "C" => Geometry.GG37.nativeColour A V B

def transfer (i j : A.Chart) : V i ≃L[ℝ] V j :=
  (((C) i).trans ((C) j).symm).toContinuousLinearEquiv

theorem colour_read (i j : A.Chart) (v : V i) : (C) j (transfer B i j v) = (C) i v :=
  ((C) j).apply_symm_apply _

theorem colour_cast {i j : A.Chart} (h : i = j) (v : V i) :
    (C) j (nativeFibreCast V h v) = (C) i v := by
  cases h
  rfl

theorem transfer_trans (i j k : A.Chart) (v : V i) :
    transfer B j k (transfer B i j v) = transfer B i k v := by
  apply ((C) k).injective
  rw [colour_read,colour_read,colour_read]

def fixed_chart (i : A.Chart) := Classical.choice (show Nonempty A.Chart from ⟨i⟩)

def frameVolume (i : A.Chart) : V i [⋀^Fin 3]→L[ℝ] ℝ :=
  (B.orientationForm (fixed_chart (A:=A) i)).compContinuousLinearMap
    (transfer B i (fixed_chart (A:=A) i)).toContinuousLinearMap

theorem frameVolume_nonzero (i : A.Chart) : frameVolume B i ≠ 0 := by
  intro h
  let k := fixed_chart (A:=A) i
  apply B.orientation_nonzero k
  apply ContinuousAlternatingMap.ext
  intro q
  have z := congrArg (fun G : V i [⋀^Fin 3]→L[ℝ] ℝ =>
    G (fun l => (transfer B i k).symm (q l))) h
  change B.orientationForm k
    (fun j => transfer B i k ((transfer B i k).symm (q j))) = 0 at z
  simp only [ContinuousLinearEquiv.apply_symm_apply] at z
  k036_done z

theorem frameVolume_trans (i j : A.Chart) (v : Fin 3 → V i) :
    frameVolume B j (fun l => transfer B i j (v l)) = frameVolume B i v := by
  let k := fixed_chart (A:=A) i
  change B.orientationForm k (fun l => transfer B j k (transfer B i j (v l))) =
    B.orientationForm k (fun l => transfer B i k (v l))
  simp only [transfer_trans]

def neutral : NativeAdjointData A V where
  finiteDimensional := B.finiteDimensional
  dimension := B.dimension
  bracket := fun _ => 0
  bracket_skew := by intros; simp
  bracket_jacobi := by intros; simp
  deck := fun _ _ => ContinuousLinearEquiv.refl ℝ _
  deck_zero := by intros; rfl
  deck_add := by intros; rfl
  deck_inner := by intros; rfl
  deck_bracket := by intros; rfl
  orientationForm := frameVolume B
  orientation_nonzero := frameVolume_nonzero B
  deck_orientation := by intros; rfl
  transition := fun a _ => transfer B (A.sourceChart a) (A.targetChart a)
  transition_smooth := by intros; exact contDiffOn_const
  transition_inner := by
    intro a x hx v w
    exact LinearIsometryEquiv.inner_map_map
      (((C) (A.sourceChart a)).trans ((C) (A.targetChart a)).symm) v w
  transition_bracket := by intros; simp

theorem neutral_laws (L : NativeAtlasLaws A) : NativeAdjointLaws A L V (neutral B) := by
  constructor
  · intro i x hx v
    apply ((C) _).injective
    simp only [neutral,colour_read,colour_cast]
  · intro a x hx v
    apply ((C) _).injective
    simp only [neutral,colour_read,colour_cast]
  · intro a b h x hx hy v
    apply ((C) _).injective
    simp only [neutral,colour_read,colour_cast]
  · intro i g x hx v
    apply ((C) _).injective
    simp only [neutral,colour_read,colour_cast]
    rfl
  · intro a x hx v
    exact frameVolume_trans B _ _ v
#print axioms transfer
#print axioms colour_read
#print axioms colour_cast
#print axioms transfer_trans
#print axioms fixed_chart
#print axioms frameVolume
#print axioms frameVolume_nonzero
#print axioms frameVolume_trans
#print axioms neutral
#print axioms neutral_laws
end Knot036.Trivial
end
