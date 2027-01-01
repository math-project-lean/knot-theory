import P029ComparisonAlgebra

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false

namespace P029FiniteFiltration
variable (A B : ℕ → Type*) [∀ q, AddCommGroup (A q)] [∀ q, AddCommGroup (B q)]
variable (dA : ∀ q, A q →+ A (q+1)) (dB : ∀ q, B q →+ B (q+1))
variable (e : ∀ q, A q ≃+ B q)

/-- Coordinate isomorphisms supply the representative-level comparison.
The actual application uses the exact ordered AD05 cell equivalences. -/
theorem comparison_of_equiv
    (comm : ∀ q a, dB q (e q a) = e (q+1) (dA q a)) :
    ComparisonWitness A B dA dB (fun q => (e q).toAddMonoidHom) where
  lift_zero b hb := by
    refine ⟨(e 0).symm b, ?_, (e 0).apply_symm_apply b⟩
    apply (e 1).injective
    rw [map_zero, ← comm, (e 0).apply_symm_apply, hb]
  lift_succ q b hb := by
    refine ⟨(e (q+1)).symm b, 0, ?_, ?_⟩
    · apply (e ((q+1)+1)).injective
      rw [map_zero, ← comm, (e (q+1)).apply_symm_apply, hb]
    · change b - e (q+1) ((e (q+1)).symm b) = dB q 0
      rw [(e (q+1)).apply_symm_apply, sub_self, map_zero]
  kernel_zero a _ ha := by
    apply (e 0).injective
    exact ha.trans (map_zero (e 0)).symm
  kernel_succ q a c _ hc := by
    refine ⟨(e q).symm c, ?_⟩
    apply (e (q+1)).injective
    rw [← comm, (e q).apply_symm_apply]
    exact hc.symm

end P029FiniteFiltration
