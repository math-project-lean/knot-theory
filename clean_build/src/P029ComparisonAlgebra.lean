import P029FiniteFiltration

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
namespace P029FiniteFiltration

variable (A B C : ℕ → Type*)
variable [∀ q, AddCommGroup (A q)] [∀ q, AddCommGroup (B q)] [∀ q, AddCommGroup (C q)]
variable (dA : ∀ q, A q →+ A (q+1)) (dB : ∀ q, B q →+ B (q+1))
  (dC : ∀ q, C q →+ C (q+1))
variable (f : ∀ q, A q →+ B q) (g : ∀ q, B q →+ C q)
variable (hf : ∀ q a, dB q (f q a) = f (q+1) (dA q a))
variable (hg : ∀ q a, dC q (g q a) = g (q+1) (dB q a))

include hf hg

/-- Composition preserves the actual representative/primitive equations. -/
theorem comparison_comp
    (hF : ComparisonWitness A B dA dB f)
    (hG : ComparisonWitness B C dB dC g) :
    ComparisonWitness A C dA dC (fun q => (g q).comp (f q)) where
  lift_zero c hc := by
    obtain ⟨b,hb,hgb⟩ := hG.lift_zero c hc
    obtain ⟨a,ha,hfa⟩ := hF.lift_zero b hb
    exact ⟨a,ha,by change g 0 (f 0 a)=c; rw [hfa,hgb]⟩
  lift_succ q c hc := by
    obtain ⟨b,v,hb,hgb⟩ := hG.lift_succ q c hc
    obtain ⟨a,u,ha,hfa⟩ := hF.lift_succ q b hb
    refine ⟨a,v+g q u,ha,?_⟩
    change c - g (q+1) (f (q+1) a) = _
    rw [map_add, hg]
    have h := congrArg (g (q+1)) hfa
    rw [map_sub] at h
    rw [← h, ← hgb]
    abel
  kernel_zero a ha hgf := by
    apply hF.kernel_zero a ha
    apply hG.kernel_zero (f 0 a)
    · rw [hf,ha,map_zero]
    · exact hgf
  kernel_succ q a c ha hc := by
    obtain ⟨b,hb⟩ := hG.kernel_succ q (f (q+1) a) c
      (by rw [hf,ha,map_zero]) hc
    exact hF.kernel_succ q a b ha hb.symm

/-- Cancellation through a genuine target comparison.  This is used on the
actual augmentation square, and assumes no global de Rham equivalence. -/
theorem comparison_cancel_target
    (hGF : ComparisonWitness A C dA dC (fun q => (g q).comp (f q)))
    (hG : ComparisonWitness B C dB dC g) :
    ComparisonWitness A B dA dB f where
  lift_zero b hb := by
    obtain ⟨a,ha,hgf⟩ := hGF.lift_zero (g 0 b) (by rw [hg,hb,map_zero])
    refine ⟨a,ha,?_⟩
    have hz : f 0 a - b = 0 := hG.kernel_zero (f 0 a - b)
      (by rw [map_sub,hf,ha,map_zero,hb,sub_self])
      (by rw [map_sub]; exact sub_eq_zero.mpr hgf)
    exact sub_eq_zero.mp hz
  lift_succ q b hb := by
    obtain ⟨a,c,ha,hgf⟩ := hGF.lift_succ q (g (q+1) b)
      (by rw [hg,hb,map_zero])
    obtain ⟨u,hu⟩ := hG.kernel_succ q (b-f (q+1) a) c
      (by rw [map_sub,hb,hf,ha,map_zero,sub_self])
      (by rw [map_sub]; exact hgf)
    exact ⟨a,u,ha,hu.symm⟩
  kernel_zero a ha hfa := by
    apply hGF.kernel_zero a ha
    change g 0 (f 0 a) = 0
    rw [hfa,map_zero]
  kernel_succ q a c ha hc := by
    apply hGF.kernel_succ q a (g q c) ha
    change g (q+1) (f (q+1) a) = dC q (g q c)
    rw [hc,hg]

end P029FiniteFiltration
