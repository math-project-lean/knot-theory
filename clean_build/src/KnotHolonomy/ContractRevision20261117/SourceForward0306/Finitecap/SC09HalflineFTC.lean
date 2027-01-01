import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.IF03
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09

/-- One-sided compact-support FTC without taking a derivative of a zero
extension through the boundary. The negative sign is the lower-face sign. -/
theorem halflineFTC
    (f g : ℝ → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hf : ContinuousOn f (Icc 0 R))
    (hg : ∀ t ∈ Ioo 0 R, HasDerivAt f (g t) t)
    (hi : IntervalIntegrable g volume 0 R)
    (hEnd : f R = 0) (hTail : ∀ t > R, g t = 0) :
    (∫ t in Ioi (0 : ℝ), g t) = -f 0 := by
  have hset : Ioc (0 : ℝ) R ∪ Ioi R = Ioi 0 := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hR.trans_lt h
    · intro ht
      by_cases htR : t ≤ R
      · exact Or.inl ⟨ht,htR⟩
      · exact Or.inr (lt_of_not_ge htR)
  have hdisj : Disjoint (Ioc (0 : ℝ) R) (Ioi R) :=
    disjoint_left.mpr (fun _ h k => not_lt_of_ge h.2 k)
  have hh : IntegrableOn g (Ioi R) volume :=
    (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Ioi R) volume).congr_fun
      (fun t ht => (hTail t ht).symm) measurableSet_Ioi
  have hz : (∫ t in Ioi R, g t ∂volume) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun t ht => hTail t ht)
  rw [← hset, setIntegral_union hdisj measurableSet_Ioi hi.1 hh,
    hz,add_zero,
    ← intervalIntegral.integral_of_le hR]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hf hg hi,hEnd,zero_sub]

#print axioms halflineFTC
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
