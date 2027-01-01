import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03TailIntegral
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeWeakJetFaithfulness
open NativeEuclideanL2 NativeCompactMultipliers NativeMollifiers NativeMollifierApproximation

/-- Norm-squared readback for actual L2 elements with specified a.e.
representatives; no pointwise evaluation of a Hilbert completion is assumed. -/
theorem actualL2_difference_norm_sq (d r : ℕ) (u v : ChartL2 d r)
    (f g : NativeE d → NativeE r) (hu : u =ᵐ[volume] f) (hv : v =ᵐ[volume] g) :
    ‖u-v‖^2 = ∫x, ‖f x-g x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v,hu,hv] with x hx hux hvx
  simpa only [hx, Pi.sub_apply, hux, hvx, real_inner_self_eq_norm_sq]

theorem mollifiedCutoff_slot_tail_integral (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (J : WeakJetData d r m) (n : ℕ) (hn : n ≤ m) (a : Fin n → Fin d) :
    Tendsto (fun k : ℕ => ∫x, ‖weakSchwartzSlot d r n a
      (mollifiedCutoffSchwartz d r m ε hε (k+1 : ℝ) (by positivity) J) x -
        smoothTest d r ε hε (J.slot ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩) x‖^2) atTop (𝓝 0) := by
  let f := smoothTest d r ε hε (J.slot (zeroJetIndex d m))
  let g := smoothTest d r ε hε (J.slot ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩)
  let L := NativeFiniteJets.orderedEvaluation (V := NativeE r) (reverseBasisTuple d n a)
  have hf : ContDiff ℝ ∞ f := smoothTest_contDiff d r ε hε (J.slot (zeroJetIndex d m))
    ((Lp.memLp (J.slot (zeroJetIndex d m))).locallyIntegrable (by norm_num))
  have hg : Continuous g := (smoothTest_contDiff d r ε hε
    (J.slot ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩)
    ((Lp.memLp (J.slot ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩)).locallyIntegrable (by norm_num))).continuous
  obtain ⟨C,hC,hb⟩ := scaledCoreCutoff_uniform_finite_bounds d m
  let B := fun x => ‖L‖^2 * cutoffTensorMajorant d r n C f x
  have hbi : Integrable B volume :=
    (mollified_cutoff_majorant_integrable d r m ε hε J n hn C).const_mul _
  have hbound : ∀ k : ℕ, ∀ x,
      ‖weakSchwartzSlot d r n a (mollifiedCutoffSchwartz d r m ε hε (k+1 : ℝ) (by positivity) J) x - g x‖^2 ≤ B x := by
    intro k x
    let T := iteratedFDeriv ℝ n (mollifiedCutoffSchwartz d r m ε hε (k+1 : ℝ) (by positivity) J) x -
      iteratedFDeriv ℝ n f x
    have he : weakSchwartzSlot d r n a
        (mollifiedCutoffSchwartz d r m ε hε (k+1 : ℝ) (by positivity) J) x - g x = L T := by
      dsimp only [g]
      rw [weakSchwartzSlot_tensor_readback, smoothTest_orderedJet_readback d r m ε hε J n hn a x]
      rfl
    rw [he]
    have hL := L.le_opNorm T
    have hs : ‖L T‖^2 ≤ ‖L‖^2 * ‖T‖^2 := by
      nlinarith [norm_nonneg (L T), norm_nonneg L, norm_nonneg T]
    have ht : ‖T‖^2 ≤ cutoffTensorMajorant d r n C f x :=
      cutoffTensorMajorant_bound d r m C hC hb f hf (k+1 : ℝ)
        (by have := Nat.cast_nonneg (α := ℝ) k; linarith) n hn x
    exact hs.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  have hd := tendsto_integral_of_dominated_convergence B
    (fun k => (((weakSchwartzSlot d r n a
      (mollifiedCutoffSchwartz d r m ε hε (k+1 : ℝ) (by positivity) J)).continuous.sub hg).norm.pow 2).aestronglyMeasurable)
    hbi (fun k => Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbound k x))
    (Eventually.of_forall (fun x => show Tendsto (fun k : ℕ =>
      ‖weakSchwartzSlot d r n a (mollifiedCutoffSchwartz d r m ε hε (k+1 : ℝ) (by positivity) J) x - g x‖^2)
      atTop (𝓝 (0 : ℝ)) from by
        apply tendsto_const_nhds.congr'
        filter_upwards [mollifiedCutoff_slot_eventually d r m ε hε J n hn a x] with k hk
        simp only [hk, g, sub_self, norm_zero, zero_pow (by omega : (2:ℕ) ≠ 0)]))
  simpa only [integral_zero, Pi.sub_apply, Pi.pow_apply, g] using hd

/-- Actual global L2 convergence of EACH weak slot of the SAME constructed
compact Schwartz/core family to the mollifier of the original weak slot. -/
theorem mollifiedCutoff_slot_L2_tendsto (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (J : WeakJetData d r m) (a : JetIndex d m) :
    Tendsto (fun k : ℕ => (schwartzWeakJet d r m
      (mollifiedCutoffSchwartz d r m ε hε (k+1 : ℝ) (by positivity) J)).slot a)
      atTop (𝓝 (l2Mollify d r ε hε (J.slot a))) := by
  have hn := Nat.le_of_lt_succ a.1.isLt
  have hi := mollifiedCutoff_slot_tail_integral d r m ε hε J a.1.val hn a.2
  have he : ∀k : ℕ, ‖(schwartzWeakJet d r m
      (mollifiedCutoffSchwartz d r m ε hε (k+1 : ℝ) (by positivity) J)).slot a -
        l2Mollify d r ε hε (J.slot a)‖^2 =
      ∫x, ‖weakSchwartzSlot d r a.1.val a.2
        (mollifiedCutoffSchwartz d r m ε hε (k+1 : ℝ) (by positivity) J) x -
        smoothTest d r ε hε (J.slot a) x‖^2 := by
    intro k
    exact actualL2_difference_norm_sq d r _ _ _ _
      ((weakSchwartzSlot d r a.1.val a.2
        (mollifiedCutoffSchwartz d r m ε hε (k+1 : ℝ) (by positivity) J)).coeFn_toLp 2 volume)
      (l2Mollify_ae_smoothTest d r ε hε (J.slot a))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hi
  simpa only [Function.comp_def, ← he, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs

end NativeWeakJetFaithfulness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.actualL2_difference_norm_sq
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.mollifiedCutoff_slot_tail_integral
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.mollifiedCutoff_slot_L2_tendsto
