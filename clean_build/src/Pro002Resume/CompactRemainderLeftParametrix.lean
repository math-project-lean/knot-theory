import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section
open Set Function ContinuousLinearMap
open scoped Topology NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 100000

namespace Pro002Resume.CompactRemainderLeftParametrix

/-- A compact-remainder estimate constructs a bounded left parametrix on
the existing Hilbert source. No extension of an arbitrary local physical
inverse into a native source core is used. The estimate itself remains an
explicit premise; this lemma does not assert it for the original ASD Q. -/
theorem compact_remainder_estimate_supplies_a_bounded_left_parametrix
    {X Y Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (Q : X →L[ℝ] Y) (K : X →L[ℝ] Z) (hK : IsCompactOperator K)
    (c : ℝ) (hc : 0 < c)
    (hEstimate : ∀ x : X, ‖x‖ ≤ c * (‖Q x‖ + ‖K x‖)) :
    ∃ (L : Y →L[ℝ] X) (D : X →L[ℝ] X),
      ContinuousLinearMap.id ℝ X - L.comp Q = D ∧ IsCompactOperator D := by
  let W := WithLp 2 (Y × Z)
  let pack : (Y × Z) →L[ℝ] W :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Y Z).symm.toContinuousLinearMap
  let F : X →L[ℝ] W := pack.comp (Q.prod K)
  let C : ℝ≥0 := ⟨2 * c, by positivity⟩
  have hBound (x : X) : ‖x‖ ≤ (C : ℝ) * ‖F x‖ := by
    have hQ : ‖Q x‖ ≤ ‖F x‖ := WithLp.norm_fst_le Y (F x)
    have hKx : ‖K x‖ ≤ ‖F x‖ := WithLp.norm_snd_le Y (F x)
    calc
      ‖x‖ ≤ c * (‖Q x‖ + ‖K x‖) := hEstimate x
      _ ≤ c * (‖F x‖ + ‖F x‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hQ hKx) hc.le
      _ = (C : ℝ) * ‖F x‖ := by
        change c * (‖F x‖ + ‖F x‖) = (2 * c) * ‖F x‖
        ring
  have hAnti : AntilipschitzWith C F := F.antilipschitz_of_bound hBound
  have hClosed : IsClosed (F.range : Set W) := hAnti.isClosed_range F.uniformContinuous
  letI : CompleteSpace F.range := hClosed.isComplete.completeSpace_coe
  let e : X ≃L[ℝ] F.range := ContinuousLinearEquiv.ofBijective F.rangeRestrict
    (LinearMap.ker_eq_bot.mpr (by
      intro x y hxy
      exact hAnti.injective (congrArg Subtype.val hxy)))
    (LinearMap.range_eq_top.mpr (by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := hy
      refine ⟨x, ?_⟩
      exact Subtype.ext hx))
  let ret : W →L[ℝ] X := e.symm.toContinuousLinearMap.comp F.range.orthogonalProjectionOnto
  have hRet (x : X) : ret (F x) = x := by
    change e.symm (F.range.orthogonalProjectionOnto (F x)) = x
    have hp : F.range.orthogonalProjectionOnto (F x) = e x :=
      F.range.orthogonalProjectionOnto_mem_subspace_eq_self (e x)
    rw [hp, e.symm_apply_apply]
  let iy : Y →L[ℝ] W := pack.comp (ContinuousLinearMap.inl ℝ Y Z)
  let iz : Z →L[ℝ] W := pack.comp (ContinuousLinearMap.inr ℝ Y Z)
  let L : Y →L[ℝ] X := ret.comp iy
  let B : Z →L[ℝ] X := ret.comp iz
  have hSplit (x : X) : F x = iy (Q x) + iz (K x) := by
    change pack (Q x, K x) = pack (Q x, 0) + pack (0, K x)
    rw [← map_add]
    congr 1
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  have hIdentity (x : X) : x = L (Q x) + B (K x) := by
    calc
      x = ret (F x) := (hRet x).symm
      _ = ret (iy (Q x) + iz (K x)) := congrArg ret (hSplit x)
      _ = ret (iy (Q x)) + ret (iz (K x)) := map_add ret _ _
      _ = L (Q x) + B (K x) := rfl
  refine ⟨L, B.comp K, ?_, hK.clm_comp B⟩
  apply ContinuousLinearMap.ext
  intro x
  change x - L (Q x) = B (K x)
  exact sub_eq_iff_eq_add.mpr ((hIdentity x).trans (add_comm _ _))

end Pro002Resume.CompactRemainderLeftParametrix
