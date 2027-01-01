import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences

/-!
SOURCE_ONLY until a matching complete kernel-on receipt exists.

The finite-dimensional correction needed only for genuine smooth forcing.
A dense linear core already surjects onto a finite Hausdorff quotient.
Choose a continuous right inverse whose values remain in that core, then
correct a core sequence without changing its limit in the high target norm.
No elliptic regularity, original core admission or range lift is assumed
to have been completed by this elementary construction.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter
open scoped Topology

namespace KnotHolonomy.ContractRevision20261030.DenseCoreFiniteCokernelCorrection

variable {Y Q : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- A finite quotient has an actual continuous section taking its values
in the prescribed dense linear core, rather than arbitrary target vectors. -/
theorem exists_dense_core_rightInverse
    (C : Submodule ℝ Y) (hC : DenseRange C.subtypeL)
    (F : Y →L[ℝ] Q) (hF : DenseRange F) :
    ∃ E : Q →L[ℝ] Y, (∀ q, E q ∈ C) ∧ ∀ q, F (E q) = q := by
  let G : C →L[ℝ] Q := F.comp C.subtypeL
  have hGdense : DenseRange G := hF.comp hC F.continuous
  have hGclosed : IsClosed (G.range : Set Q) := G.range.closed_of_finiteDimensional
  have hGtop : G.range = ⊤ := by
    apply top_unique
    intro q _
    have hq := hGdense q
    change q ∈ closure (G.range : Set Q) at hq
    rw [hGclosed.closure_eq] at hq
    exact hq
  obtain ⟨R,hR⟩ := G.exists_rightInverse_of_surjective hGtop
  refine ⟨C.subtypeL.comp R,?_,?_⟩
  · intro q
    exact (R q).property
  · intro q
    have h := congrArg (fun L : Q →L[ℝ] Q => L q) hR
    exact h

/-- Only the zero-quotient target is approximated. The sequence consists
of the SAME core and lies exactly in the quotient kernel at every stage. -/
theorem exists_dense_core_kernel_sequence
    (C : Submodule ℝ Y) (hC : DenseRange C.subtypeL)
    (F : Y →L[ℝ] Q) (hF : DenseRange F)
    (y : Y) (hy : F y = 0) :
    ∃ a : ℕ → Y, (∀ n, a n ∈ C) ∧ (∀ n, F (a n) = 0) ∧
      Tendsto a atTop (𝓝 y) := by
  obtain ⟨E,hEC,hE⟩ := exists_dense_core_rightInverse C hC F hF
  obtain ⟨b,hb,hby⟩ := mem_closure_iff_seq_limit.mp (hC y)
  have hbC (n : ℕ) : b n ∈ C := by
    obtain ⟨c,hc⟩ := hb n
    rw [← hc]
    exact c.property
  let a : ℕ → Y := fun n => b n-E (F (b n))
  refine ⟨a,?_,?_,?_⟩
  · intro n
    exact C.sub_mem (hbC n) (hEC _)
  · intro n
    change F (b n-E (F (b n))) = 0
    rw [map_sub,hE,sub_self]
  · have he0 : Tendsto (fun n => E (F (b n))) atTop (𝓝 (0 : Y)) := by
      simpa only [Function.comp_def,hy,map_zero] using
        (E.continuous.tendsto (F y)).comp ((F.continuous.tendsto y).comp hby)
    simpa only [sub_zero] using hby.sub he0

#print axioms exists_dense_core_rightInverse
#print axioms exists_dense_core_kernel_sequence
end KnotHolonomy.ContractRevision20261030.DenseCoreFiniteCokernelCorrection
end
