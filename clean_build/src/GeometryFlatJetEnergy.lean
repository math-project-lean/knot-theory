import FourierCompletionEnergy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 700000
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeCompactMultipliers NativeWeakJetFaithfulness
open KnotHolonomy.Dots.Development.SingularAnalysis
namespace P038.FlatJetEnergy

/-- Every ordered ordinary derivative, with the exact native reverse tuple
convention and multiplicity. -/
def energy (d r m : ℕ) (f : NativeE d → NativeE r) (x : NativeE d) : ℝ :=
  ∑ a : JetIndex d m, ‖iteratedFDeriv ℝ a.1.val f x (reverseBasisTuple d a.1.val a.2)‖^2

theorem energy_nonneg (d r m : ℕ) (f : NativeE d → NativeE r) (x : NativeE d) :
    0 ≤ energy d r m f x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem schwartz_slot_integrable (d r m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r))
    (a : JetIndex d m) :
    Integrable (fun x => ‖iteratedFDeriv ℝ a.1.val (fun y => f y) x (reverseBasisTuple d a.1.val a.2)‖^2)
      (volume : Measure (NativeE d)) := by
  let φ := weakSchwartzSlot d r a.1.val a.2 f
  have h := (memLp_two_iff_integrable_sq_norm φ.continuous.aestronglyMeasurable).1 (φ.memLp 2 volume)
  simpa only [φ,weakSchwartzSlot_tensor_readback] using h

theorem schwartz_energy_integrable (d r m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r)) :
    Integrable (energy d r m (fun y => f y)) (volume : Measure (NativeE d)) :=
  integrable_finset_sum Finset.univ (fun a _ => schwartz_slot_integrable d r m f a)

theorem original_core_energy (d r m : ℕ) (f : SchwartzGraphCore d r m) :
    (∑ a : JetIndex d m, ‖(completedWeakJet d r m (f : SchwartzGraphCompletion d r m)).slot a‖^2) =
      ∫ x, energy d r m (fun y => (schwartzReadout d r m f) y) x := by
  classical
  let f0 := schwartzReadout d r m f
  have hn (a : JetIndex d m) :
      ‖(completedWeakJet d r m (f : SchwartzGraphCompletion d r m)).slot a‖^2 =
        ∫ x, ‖iteratedFDeriv ℝ a.1.val (fun y => f0 y) x (reverseBasisTuple d a.1.val a.2)‖^2 := by
    change ‖completedWeakSlot d r m a (f : SchwartzGraphCompletion d r m)‖^2 = _
    rw [completedWeakSlot_core]
    change ‖(weakSchwartzSlot d r a.1.val a.2 f0).toLp 2 volume‖^2 = _
    rw [FourierCoefficientMap.lp_norm_sq_eq_integral volume]
    apply integral_congr_ae
    filter_upwards [(weakSchwartzSlot d r a.1.val a.2 f0).coeFn_toLp 2 volume] with x hx
    rw [hx,weakSchwartzSlot_tensor_readback]
  simp_rw [hn]
  exact (integral_finset_sum Finset.univ (fun a _ => schwartz_slot_integrable d r m f0 a)).symm

theorem original_core_bounds (d r m : ℕ) (f : SchwartzGraphCore d r m) :
    ‖(f : SchwartzGraphCompletion d r m)‖^2 ≤
        (∫ x, energy d r m (fun y => (schwartzReadout d r m f) y) x) ∧
      (∫ x, energy d r m (fun y => (schwartzReadout d r m f) y) x) ≤
        (m+1 : ℕ) * ‖(f : SchwartzGraphCompletion d r m)‖^2 := by
  rw [← original_core_energy]
  exact P038.FourierCompletionEnergy.completedWeakJet_energy_bounds d r m _

end P038.FlatJetEnergy
