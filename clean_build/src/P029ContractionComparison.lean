import P029FiniteFiltration

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
namespace P029FiniteFiltration

/-- A small additive normalization lemma keeps native geometric definitions
opaque when applying a previously checked homotopy identity. -/
theorem remove_zero_middle {X : Type*} [AddZeroClass X] {u v w z : X}
    (hv : v=0) (h : u+v+w=z) : u+w=z := by
  rwa [hv,add_zero] at h

variable (A B : ℕ → Type*) [∀ q, AddCommGroup (A q)] [∀ q, AddCommGroup (B q)]
variable (dA : ∀ q, A q →+ A (q+1)) (dB : ∀ q, B q →+ B (q+1))
variable (f : ∀ q, A q →+ B q) (g : ∀ q, B q →+ A q)
variable (h : ∀ q, B (q+1) →+ B q)

/-- An actual graded contraction provides the four representative equations
without assuming any global cohomology comparison. -/
theorem comparison_of_contraction
    (g_chain : ∀ q b, dA q (g q b) = g (q+1) (dB q b))
    (gf : ∀ q a, g q (f q a) = a)
    (hom_zero : ∀ b, f 0 (g 0 b) + h 0 (dB 0 b) = b)
    (hom_succ : ∀ q b,
      f (q+1) (g (q+1) b) + dB q (h q b) + h (q+1) (dB (q+1) b) = b) :
    ComparisonWitness A B dA dB f where
  lift_zero b hb := by
    refine ⟨g 0 b, ?_, ?_⟩
    · rw [g_chain,hb,map_zero]
    · have he := hom_zero b
      rw [hb,map_zero,add_zero] at he
      exact he
  lift_succ q b hb := by
    refine ⟨g (q+1) b,h q b,?_,?_⟩
    · rw [g_chain,hb,map_zero]
    · have he := hom_succ q b
      rw [hb,map_zero,add_zero] at he
      exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using he.symm)
  kernel_zero a _ ha := by
    have he := gf 0 a
    rw [ha,map_zero] at he
    exact he.symm
  kernel_succ q a c _ hc := by
    refine ⟨g q c,?_⟩
    rw [g_chain,←hc,gf]

end P029FiniteFiltration
