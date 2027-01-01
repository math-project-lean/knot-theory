import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04SmoothTime
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
def timeJet {m : ℕ} (g : MetricCoeff m) : ℕ → (Coord m × Coord m) → Coord m × Coord m
  | 0 => id
  | n+1 => fun z => fderiv ℝ (timeJet g n) z (spray g z)
theorem timeJet_smooth {m : ℕ} (g : MetricCoeff m) (z : Coord m × Coord m)
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) z.1) (hn : (g z.1).det ≠ 0) (n : ℕ) :
    ContDiffAt ℝ ∞ (timeJet g n) z := by
  induction n with
  | zero => exact contDiffAt_id
  | succ n ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply (spray_contDiffAt g z hs hn)
theorem actual_iterated_time_deriv {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hs : ∀ p ∈ inner, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : ∀ p ∈ inner, (g p).det ≠ 0) (z : Coord m × Coord m)
    (hz : z ∈ Metric.thickening D.radius (phaseZero K)) (n : ℕ) :
    EqOn (iteratedDeriv n (D.flow z)) (fun t => timeJet g n (D.flow z t)) (Ioo (-D.time) D.time) := by
  induction n with
  | zero => intro t ht; simp [iteratedDeriv_zero,timeJet]
  | succ n ih =>
    intro t ht
    have hh : (fun s => timeJet g n (D.flow z s)) =ᶠ[𝓝 t] iteratedDeriv n (D.flow z) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun y hy => (ih hy).symm
    have hi := D.chart_bound z hz t ⟨ht.1.le,ht.2.le⟩
    have hd := ((timeJet_smooth g (D.flow z t) (hs _ hi) (hn _ hi) n).differentiableAt (by simp)).hasFDerivAt
    rw [iteratedDeriv_succ]
    exact hh.deriv_eq.symm.trans ((hd.comp_hasDerivAt t (D.equation z hz t ⟨ht.1.le,ht.2.le⟩)).deriv)
#print axioms timeJet_smooth
#print axioms actual_iterated_time_deriv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
