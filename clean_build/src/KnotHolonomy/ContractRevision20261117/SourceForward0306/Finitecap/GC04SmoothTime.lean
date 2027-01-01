import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04UnitTimeExp
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
theorem smooth_time {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hs : ∀ p ∈ inner, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : ∀ p ∈ inner, (g p).det ≠ 0) (z : Coord m × Coord m)
    (hz : z ∈ Metric.thickening D.radius (phaseZero K)) :
    ContDiffOn ℝ ∞ (D.flow z) (Ioo (-D.time) D.time) := by
  let I := Ioo (-D.time) D.time
  have HD (t : ℝ) (ht : t ∈ I) := D.equation z hz t ⟨ht.1.le,ht.2.le⟩
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr (fun t ht => (HD t ht).continuousAt.continuousWithinAt)
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one]
    apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
    refine ⟨fun t ht => (HD t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have smooth : ContDiffOn ℝ n ((spray g) ∘ D.flow z) I := by
      intro t ht
      have hi := D.chart_bound z hz t ⟨ht.1.le,ht.2.le⟩
      have h := (spray_contDiffAt g (D.flow z t) (hs _ hi) (hn _ hi)).of_le
        (show (n : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)
      exact h.comp_contDiffWithinAt t (ih t ht)
    exact smooth.congr fun t ht => (HD t ht).deriv
#print axioms smooth_time
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
