import KnotHolonomy.ContractRevision20261030.WeakTransposeTimeEnergy

/-!
SOURCE_ONLY until the exact kernel-on receipt passes.

Only the graph-core closure direction needed for actual separated end
tests.  Compact scalar tests against a locally integrable Hilbert field
define continuous functionals of the SAME graph pair.  The original
graph closure therefore extends these tests without any derivative or
graph-domain premise on the rough unknown.  The real shift is retained
inside the second component, so both original end signs can be used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff

namespace KnotHolonomy.ContractRevision20261030.WeakTransposeGraphCoreClosure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem integral_compact_smul_inner
    (U : ℝ → H) (hU : LocallyIntegrable U volume)
    (theta : ℝ → ℝ) (htheta : Continuous theta) (hc : HasCompactSupport theta)
    (v : H) :
    (∫ t, theta t * inner ℝ (U t) v) =
      inner ℝ (∫ t, theta t • U t) v := by
  have hi : Integrable (fun t => theta t • U t) volume :=
    hU.integrable_smul_left_of_hasCompactSupport htheta hc
  calc
    (∫ t, theta t * inner ℝ (U t) v) =
        ∫ t, inner ℝ v (theta t • U t) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by
        change theta t * inner ℝ (U t) v = inner ℝ v (theta t • U t)
        rw [real_inner_smul_right,real_inner_comm v])
    _ = inner ℝ v (∫ t, theta t • U t) := integral_inner hi v
    _ = _ := real_inner_comm _ _

/-- Extend only the weak separated equation along the existing graph
closure.  No maximal/minimal domain identity is needed. -/
theorem shifted_transpose_test_of_graph_core_closure
    (C : Set (H × H)) (sigma shift : ℝ)
    (U F : ℝ → H) (hU : LocallyIntegrable U volume) (hF : LocallyIntegrable F volume)
    (theta : ℝ → ℝ) (htheta : ContDiff ℝ ∞ theta) (hc : HasCompactSupport theta)
    (hw : ∀ (v w : H), (v,w) ∈ C →
        -(∫ t, deriv theta t * inner ℝ (U t) v) +
          sigma * (∫ t, theta t * inner ℝ (U t) (w - shift • v)) =
            ∫ t, theta t * inner ℝ (F t) v) :
    ∀ (v w : H), (v,w) ∈ closure C →
        -(∫ t, deriv theta t * inner ℝ (U t) v) +
          sigma * (∫ t, theta t * inner ℝ (U t) (w - shift • v)) =
            ∫ t, theta t * inner ℝ (F t) v := by
  intro v w hvw
  have hA (a : H) : (∫ t, deriv theta t * inner ℝ (U t) a) =
      inner ℝ (∫ t, deriv theta t • U t) a :=
    integral_compact_smul_inner U hU (deriv theta)
      (htheta.continuous_deriv (by simp)) hc.deriv a
  have hB (a : H) : (∫ t, theta t * inner ℝ (U t) a) =
      inner ℝ (∫ t, theta t • U t) a :=
    integral_compact_smul_inner U hU theta htheta.continuous hc a
  have hD (a : H) : (∫ t, theta t * inner ℝ (F t) a) =
      inner ℝ (∫ t, theta t • F t) a :=
    integral_compact_smul_inner F hF theta htheta.continuous hc a
  have hclosed : IsClosed {p : H × H |
      -(∫ t, deriv theta t * inner ℝ (U t) p.1) +
        sigma * (∫ t, theta t * inner ℝ (U t) (p.2 - shift • p.1)) =
          ∫ t, theta t * inner ℝ (F t) p.1} := by
    simp_rw [hA,hB,hD]
    exact isClosed_eq
      ((continuous_const.inner continuous_fst).neg.add
        (continuous_const.mul (continuous_const.inner
          (continuous_snd.sub (continuous_const.smul continuous_fst)))))
      (continuous_const.inner continuous_fst)
  exact closure_minimal
    (fun p hp => hw p.1 p.2 hp) hclosed hvw

#print axioms integral_compact_smul_inner
#print axioms shifted_transpose_test_of_graph_core_closure
end KnotHolonomy.ContractRevision20261030.WeakTransposeGraphCoreClosure
end
