import P029FiniteFiltration

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false

namespace P029FiniteFiltration

variable (A B A' B' : ℕ → Type*)
variable [∀ q, AddCommGroup (A q)] [∀ q, AddCommGroup (B q)]
variable [∀ q, AddCommGroup (A' q)] [∀ q, AddCommGroup (B' q)]
variable (dA : ∀ q, A q →+ A (q+1)) (dB : ∀ q, B q →+ B (q+1))
variable (dA' : ∀ q, A' q →+ A' (q+1)) (dB' : ∀ q, B' q →+ B' (q+1))
variable (f : ∀ q, A q →+ B q) (f' : ∀ q, A' q →+ B' q)

/-- Transport exact cocycle equations through the actual degreewise
identifications, with their differential and integration squares fixed. -/
theorem comparison_transport
    (eA : ∀ q, A q ≃+ A' q) (eB : ∀ q, B q ≃+ B' q)
    (hA : ∀ q a, eA (q+1) (dA q a) = dA' q (eA q a))
    (hB : ∀ q b, eB (q+1) (dB q b) = dB' q (eB q b))
    (hf : ∀ q a, eB q (f q a) = f' q (eA q a))
    (h : ComparisonWitness A' B' dA' dB' f') :
    ComparisonWitness A B dA dB f where
  lift_zero b hb := by
    have hb' : dB' 0 (eB 0 b) = 0 := by rw [← hB,hb,map_zero]
    obtain ⟨a,ha,hfa⟩ := h.lift_zero (eB 0 b) hb'
    refine ⟨(eA 0).symm a, ?_, ?_⟩
    · apply (eA 1).injective
      rw [hA, AddEquiv.apply_symm_apply, ha,map_zero]
    · apply (eB 0).injective
      rw [hf,AddEquiv.apply_symm_apply,hfa]
  lift_succ q b hb := by
    have hb' : dB' (q+1) (eB (q+1) b) = 0 := by rw [← hB,hb,map_zero]
    obtain ⟨a,c,ha,hc⟩ := h.lift_succ q (eB (q+1) b) hb'
    refine ⟨(eA (q+1)).symm a,(eB q).symm c,?_,?_⟩
    · apply (eA (q+2)).injective
      rw [hA,AddEquiv.apply_symm_apply,ha,map_zero]
    · apply (eB (q+1)).injective
      rw [map_sub,hf,hB,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,hc]
  kernel_zero a ha hfa := by
    apply (eA 0).injective
    rw [map_zero]
    apply h.kernel_zero
    · rw [← hA,ha,map_zero]
    · rw [← hf,hfa,map_zero]
  kernel_succ q a c ha hfa := by
    have ha' : dA' (q+1) (eA (q+1) a) = 0 := by rw [← hA,ha,map_zero]
    have hfa' : f' (q+1) (eA (q+1) a) = dB' q (eB q c) := by
      rw [← hf,← hB,hfa]
    obtain ⟨b,hb⟩ := h.kernel_succ q (eA (q+1) a) (eB q c) ha' hfa'
    refine ⟨(eA q).symm b,?_⟩
    apply (eA (q+1)).injective
    rw [hA,AddEquiv.apply_symm_apply,hb]

end P029FiniteFiltration
