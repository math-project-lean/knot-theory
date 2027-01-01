import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03TailL2
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeWeakJetFaithfulness
open NativeEuclideanL2 NativeCompactMultipliers NativeMollifiers NativeMollifierApproximation

def mollifiedWeakTuple (d r m : ℕ) (J : WeakJetData d r m) (j : ℕ) :
    (a : JetIndex d m) → ChartL2 d r :=
  fun a => l2Mollify d r (approximationRadius 1 j) (approximationRadius_pos 1 zero_lt_one j) (J.slot a)

def cutoffWeakTuple (d r m : ℕ) (J : WeakJetData d r m) (j k : ℕ) :
    (a : JetIndex d m) → ChartL2 d r :=
  (schwartzWeakJet d r m (mollifiedCutoffSchwartz d r m (approximationRadius 1 j)
    (approximationRadius_pos 1 zero_lt_one j) (k+1 : ℝ) (by positivity) J)).slot

theorem cutoffWeakTuple_tendsto (d r m : ℕ) (J : WeakJetData d r m) (j : ℕ) :
    Tendsto (cutoffWeakTuple d r m J j) atTop (𝓝 (mollifiedWeakTuple d r m J j)) := by
  apply tendsto_pi_nhds.mpr
  intro a
  exact mollifiedCutoff_slot_L2_tendsto d r m _ _ J a

theorem mollifiedWeakTuple_tendsto (d r m : ℕ) (J : WeakJetData d r m) :
    Tendsto (mollifiedWeakTuple d r m J) atTop (𝓝 J.slot) := by
  apply tendsto_pi_nhds.mpr
  intro a
  exact l2Mollify_tendsto d r 1 zero_lt_one (J.slot a)

/-- One radius is chosen for ALL finitely many weak slots, with the actual
positive shrinking error budget. This is a proved approximation choice,
not a supplied density or onto hypothesis. -/
theorem exists_cutoff_diagonal_radius (d r m : ℕ) (J : WeakJetData d r m) (j : ℕ) :
    ∃k : ℕ, ‖cutoffWeakTuple d r m J j k - mollifiedWeakTuple d r m J j‖ <
      approximationRadius 1 j := by
  have ht := (cutoffWeakTuple_tendsto d r m J j).sub (tendsto_const_nhds (x := mollifiedWeakTuple d r m J j))
  have hh := (ht.norm).eventually (gt_mem_nhds (by simpa only [sub_self, norm_zero] using approximationRadius_pos 1 zero_lt_one j))
  simpa only [sub_self, norm_zero] using hh.exists

def cutoffDiagonalRadius (d r m : ℕ) (J : WeakJetData d r m) (j : ℕ) : ℕ :=
  Classical.choose (exists_cutoff_diagonal_radius d r m J j)

def weakJetDiagonalSchwartz (d r m : ℕ) (J : WeakJetData d r m) (j : ℕ) :
    SchwartzMap (NativeE d) (NativeE r) :=
  mollifiedCutoffSchwartz d r m (approximationRadius 1 j)
    (approximationRadius_pos 1 zero_lt_one j) (cutoffDiagonalRadius d r m J j + 1 : ℝ)
    (by positivity) J

def weakJetDiagonalCore (d r m : ℕ) (J : WeakJetData d r m) (j : ℕ) :
    SchwartzGraphCore d r m := weakJetDiagonalSchwartz d r m J j

theorem weakJetDiagonal_tuple_tendsto (d r m : ℕ) (J : WeakJetData d r m) :
    Tendsto (fun j => (schwartzWeakJet d r m (weakJetDiagonalSchwartz d r m J j)).slot)
      atTop (𝓝 J.slot) := by
  have hsmall : Tendsto (fun j => cutoffWeakTuple d r m J j (cutoffDiagonalRadius d r m J j) -
      mollifiedWeakTuple d r m J j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun j => norm_nonneg _) _ (approximationRadius_tendsto 1)
    intro j
    exact le_of_lt (Classical.choose_spec (exists_cutoff_diagonal_radius d r m J j))
  have hh := hsmall.add (mollifiedWeakTuple_tendsto d r m J)
  simpa only [sub_add_cancel, zero_add, cutoffWeakTuple, weakJetDiagonalSchwartz] using hh

theorem weakJetDiagonal_slot_tendsto (d r m : ℕ) (J : WeakJetData d r m) (a : JetIndex d m) :
    Tendsto (fun j => (schwartzWeakJet d r m (weakJetDiagonalSchwartz d r m J j)).slot a)
      atTop (𝓝 (J.slot a)) :=
  (tendsto_pi_nhds.mp (weakJetDiagonal_tuple_tendsto d r m J)) a

theorem weakJetDiagonal_completed_core_tendsto (d r m : ℕ) (J : WeakJetData d r m)
    (a : JetIndex d m) :
    Tendsto (fun j => (completedWeakJet d r m
      (weakJetDiagonalCore d r m J j : SchwartzGraphCompletion d r m)).slot a)
      atTop (𝓝 (J.slot a)) := by
  have he : ∀j, completedWeakJet d r m
      (weakJetDiagonalCore d r m J j : SchwartzGraphCompletion d r m) =
      schwartzWeakJet d r m (weakJetDiagonalSchwartz d r m J j) := by
    intro j
    rw [completedWeakJet_core]
    rfl
  simpa only [he] using weakJetDiagonal_slot_tendsto d r m J a

end NativeWeakJetFaithfulness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.exists_cutoff_diagonal_radius
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.weakJetDiagonal_tuple_tendsto
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.weakJetDiagonal_completed_core_tendsto
