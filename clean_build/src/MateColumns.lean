import FrameGreen
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

open Filter MeasureTheory
open scoped NNReal

namespace Knot036.ShortIndex

private theorem timeFamily_ext {α H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u v : TimeFamily μ H} (h : ∀ t p, u.val t p = v.val t p) : u = v := by
  rcases u with ⟨f, hf⟩
  rcases v with ⟨g, hg⟩
  have he : f = g := funext fun t => funext fun p => h t p
  cases he
  rfl

theorem mate_columns {ι κ α : Type*} [AddCommGroup ι] [Module ℝ ι]
    [AddCommGroup κ] [Module ℝ κ] [MeasurableSpace α] {μ : Measure α}
    (P : Knot036.Excision.Piece ι κ) (u : TimeFamily μ P.H) (v : TimeFamily μ P.Y)
    (h : ∀ (t : ℝ) (p : α), ∃ x : P.X, P.J x = u.val t p ∧ P.D x = v.val t p) :
    ∃ a : TimeFamily μ P.X, a.image P.J = u ∧ a.image P.D = v := by
  let Joint := WithLp 2 (P.H × P.Y)
  let toJoint : (P.H × P.Y) ≃L[ℝ] Joint :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ P.H P.Y).symm
  let L : P.X →L[ℝ] Joint := toJoint.toContinuousLinearMap.comp (P.J.prod P.D)
  have hBound (x : P.X) : ‖x‖ ≤ 2 * ‖L x‖ := calc
    ‖x‖ ≤ ‖P.J x‖ + ‖P.D x‖ := P.control x
    _ ≤ ‖L x‖ + ‖L x‖ :=
      add_le_add (WithLp.norm_fst_le (α:=P.H) (β:=P.Y) (x:=L x)) (WithLp.norm_snd_le (α:=P.H) (β:=P.Y) (x:=L x))
    _ = 2 * ‖L x‖ := (two_mul _).symm
  have hAnti : AntilipschitzWith (2 : ℝ≥0) L :=
    L.antilipschitz_of_bound (by simpa using hBound)
  have hClosed : IsClosed (Set.range L) := hAnti.isClosed_range L.uniformContinuous
  let Range := L.range
  letI : CompleteSpace Range := hClosed.completeSpace_coe
  let toRange : P.X →L[ℝ] Range := L.codRestrict Range (fun x => ⟨x, rfl⟩)
  have hInj : Function.Injective toRange := by
    intro x y hxy
    exact hAnti.injective (congrArg (fun q : Range => (q : Joint)) hxy)
  have hSurj : Function.Surjective toRange := by
    intro q
    obtain ⟨x, hx⟩ := q.property
    exact ⟨x, Subtype.ext hx⟩
  let e : P.X ≃L[ℝ] Range :=
    ContinuousLinearEquiv.ofBijective toRange (LinearMap.ker_eq_bot.mpr hInj)
      (LinearMap.range_eq_top.mpr hSurj)
  let G : (P.H × P.Y) →L[ℝ] P.X :=
    e.symm.toContinuousLinearMap.comp (Range.orthogonalProjectionOnto.comp toJoint.toContinuousLinearMap)
  have hLeft (x : P.X) : G (P.J x, P.D x) = x := by
    change e.symm (Range.orthogonalProjectionOnto (↑(toRange x) : Joint)) = x
    rw [Range.orthogonalProjectionOnto_mem_subspace_eq_self (toRange x)]
    exact e.symm_apply_apply x
  have hPair (t : ℝ) (ht : 0 < t) : MemLp (fun p => (u.val t p, v.val t p)) 2 μ := by
    have hu := (u.mem t ht).continuousLinearMap_comp (ContinuousLinearMap.inl ℝ P.H P.Y)
    have hv := (v.mem t ht).continuousLinearMap_comp (ContinuousLinearMap.inr ℝ P.H P.Y)
    exact (hu.add hv).ae_eq (Eventually.of_forall (fun p => by
      change (u.val t p, 0) + (0, v.val t p) = (u.val t p, v.val t p)
      simp))
  let a : TimeFamily μ P.X := {
    val := fun t p => G (u.val t p, v.val t p)
    mem := fun t ht => (hPair t ht).continuousLinearMap_comp G }
  have hAt (t : ℝ) (p : α) : P.J (a.val t p) = u.val t p ∧ P.D (a.val t p) = v.val t p := by
    obtain ⟨x, hxJ, hxD⟩ := h t p
    have hPairEq : (u.val t p, v.val t p) = (P.J x, P.D x) := Prod.ext hxJ.symm hxD.symm
    have hx : a.val t p = x := (congrArg G hPairEq).trans (hLeft x)
    exact ⟨(congrArg P.J hx).trans hxJ, (congrArg P.D hx).trans hxD⟩
  exact ⟨a, timeFamily_ext (fun t p => (hAt t p).1), timeFamily_ext (fun t p => (hAt t p).2)⟩

#print axioms mate_columns

end Knot036.ShortIndex
