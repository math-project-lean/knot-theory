import Pro002Resume.CompactRemainderClosedRange

noncomputable section
open Set Function ContinuousLinearMap
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

namespace Pro002V004.OriginalCompactReferenceGarding

/-- A proved compact remainder estimate and the original injective zero read
give the reference graph estimate with that same zero read. Compactness is
used to prove closed range of the pair; it is never replaced by a claimed
bound for the compact operator in the zero-read norm. -/
theorem same_compact_estimate_and_injective_zero_give_reference_garding
    {X Y H Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (P : X →L[ℝ] Y) (value : X →L[ℝ] H) (hValue : Injective value)
    (K : X →L[ℝ] Z) (hK : IsCompactOperator K)
    (c : ℝ) (hc : 0 < c)
    (hEstimate : ∀ x : X, ‖x‖ ≤ c * (‖P x‖ + ‖K x‖)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : X,
      ‖x‖ ≤ C * (‖P x‖ + ‖value x‖) := by
  let W := WithLp 2 (Y × H)
  let pack : (Y × H) →L[ℝ] W :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Y H).symm.toContinuousLinearMap
  let Q : X →L[ℝ] W := pack.comp (P.prod value)
  have hPairEstimate (x : X) : ‖x‖ ≤ c * (‖Q x‖ + ‖K x‖) := by
    have hp : ‖P x‖ ≤ ‖Q x‖ := WithLp.norm_fst_le Y (Q x)
    exact (hEstimate x).trans (mul_le_mul_of_nonneg_left
      (add_le_add hp (le_refl ‖K x‖)) hc.le)
  have hInjective : Injective Q := by
    intro x y hxy
    apply hValue
    exact congrArg (fun z : W => (WithLp.ofLp z).2) hxy
  obtain ⟨_,hClosed⟩ :=
    Pro002Resume.CompactRemainderClosedRange.compact_remainder_estimate_has_finite_kernel_and_closed_range
      Q K hK c hc hPairEstimate
  letI : CompleteSpace Q.range := hClosed.isComplete.completeSpace_coe
  let e : X ≃L[ℝ] Q.range := ContinuousLinearEquiv.ofBijective Q.rangeRestrict
    (LinearMap.ker_eq_bot.mpr (fun x y hxy => hInjective (congrArg Subtype.val hxy)))
    (LinearMap.range_eq_top.mpr (by
      rintro ⟨y,hy⟩
      obtain ⟨x,hx⟩ := hy
      exact ⟨x,Subtype.ext hx⟩))
  let a := ‖e.symm.toContinuousLinearMap‖
  let b := ‖pack‖
  have ha : 0 ≤ a := norm_nonneg e.symm.toContinuousLinearMap
  have hb : 0 ≤ b := norm_nonneg pack
  refine ⟨(a+1)*(b+1),mul_pos (by dsimp only [a]; positivity)
    (by dsimp only [b]; positivity),?_⟩
  intro x
  have hRet : ‖x‖ ≤ a * ‖Q x‖ := by
    have h := e.symm.toContinuousLinearMap.le_opNorm (e x)
    change ‖e.symm (e x)‖ ≤ a * ‖(e x : W)‖ at h
    have he : (e x : W) = Q x := rfl
    rw [e.symm_apply_apply,he] at h
    exact h
  have hPair : ‖(P x,value x)‖ ≤ ‖P x‖ + ‖value x‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  have hQ : ‖Q x‖ ≤ b * (‖P x‖ + ‖value x‖) :=
    (pack.le_opNorm (P x,value x)).trans
      (mul_le_mul_of_nonneg_left hPair (norm_nonneg pack))
  calc
    ‖x‖ ≤ a * ‖Q x‖ := hRet
    _ ≤ a * (b * (‖P x‖ + ‖value x‖)) :=
      mul_le_mul_of_nonneg_left hQ ha
    _ ≤ ((a+1)*(b+1)) * (‖P x‖ + ‖value x‖) := by
      have hab : a*b ≤ (a+1)*(b+1) := by nlinarith
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hab
        (add_nonneg (norm_nonneg _) (norm_nonneg _))

end Pro002V004.OriginalCompactReferenceGarding

-- Resumed for the actual mixed ordinary/axis finite-strip estimate in the same original Hilbert norm.
