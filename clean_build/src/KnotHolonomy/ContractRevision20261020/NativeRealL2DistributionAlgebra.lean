import KnotHolonomy.ContractRevision20261020.NativeWeakFourierDerivative

/-! Exact algebra of the canonical L² distribution of actual real scalar
functions. All identities are proved through the original integral pairing
and genuine L²×L² integrability; no representative is selected anew. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform
open scoped Topology ContDiff ENNReal SchwartzMap LineDeriv BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n : ℕ}

theorem nativeRealL2Distribution_zero (h : MemLp (0 : Model n → ℝ) 2 volume) :
    nativeRealL2Distribution 0 h = 0 := by
  ext test
  change nativeRealL2Distribution 0 h test = 0
  rw [nativeRealL2Distribution_apply]
  simp

/-- Pointwise addition of the actual L² functions commutes with the
canonical embedding into tempered distributions. -/
theorem nativeRealL2Distribution_add
    (f g : Model n → ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    nativeRealL2Distribution (f+g) (hf.add hg) =
      nativeRealL2Distribution f hf + nativeRealL2Distribution g hg := by
  ext test
  change nativeRealL2Distribution (f+g) (hf.add hg) test =
    nativeRealL2Distribution f hf test + nativeRealL2Distribution g hg test
  rw [nativeRealL2Distribution_apply, nativeRealL2Distribution_apply,
    nativeRealL2Distribution_apply]
  have hfc : MemLp (fun z => (f z : ℂ)) 2 volume := hf.ofReal
  have hgc : MemLp (fun z => (g z : ℂ)) 2 volume := hg.ofReal
  have hI1 : Integrable (fun z => test z*(f z : ℂ)) := by
    convert (test.memLp 2 (volume : Measure (Model n))).integrable_mul hfc using 1 <;> rfl
  have hI2 : Integrable (fun z => test z*(g z : ℂ)) := by
    convert (test.memLp 2 (volume : Measure (Model n))).integrable_mul hgc using 1 <;> rfl
  simp only [Pi.add_apply, Complex.ofReal_add, mul_add]
  exact integral_add hI1 hI2

theorem nativeRealL2Distribution_neg
    (f : Model n → ℝ) (hf : MemLp f 2 volume) :
    nativeRealL2Distribution (-f) hf.neg = -nativeRealL2Distribution f hf := by
  ext test
  change nativeRealL2Distribution (-f) hf.neg test =
    -(nativeRealL2Distribution f hf test)
  rw [nativeRealL2Distribution_apply, nativeRealL2Distribution_apply]
  simp only [Pi.neg_apply, Complex.ofReal_neg, mul_neg, integral_neg]

theorem nativeRealL2Distribution_sub
    (f g : Model n → ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    nativeRealL2Distribution (f-g) (hf.sub hg) =
      nativeRealL2Distribution f hf - nativeRealL2Distribution g hg := by
  have hfg : f-g = f+(-g) := sub_eq_add_neg f g
  have hd := nativeRealL2Distribution_ae_congr (f-g) (f+(-g))
    (hf.sub hg) (hf.add hg.neg) (Eventually.of_forall (fun z => congrFun hfg z))
  rw [hd, nativeRealL2Distribution_add f (-g) hf hg.neg,
    nativeRealL2Distribution_neg g hg, sub_eq_add_neg]

/-- Finite sums of actual functions commute with the same canonical
L² distribution embedding. -/
theorem nativeRealL2Distribution_finsetSum {ι : Type*}
    (t : Finset ι) (f : ι → Model n → ℝ)
    (hf : ∀ i, MemLp (f i) 2 volume) :
    nativeRealL2Distribution (fun z => ∑ i ∈ t, f i z)
      (memLp_finsetSum t (fun i _ => hf i)) =
        ∑ i ∈ t, nativeRealL2Distribution (f i) (hf i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      change nativeRealL2Distribution (0 : Model n → ℝ) _ = 0
      exact nativeRealL2Distribution_zero _
  | @insert i t hi ih =>
      have hfun : (fun z => ∑ j ∈ insert i t, f j z) =
          f i + (fun z => ∑ j ∈ t, f j z) := by
        funext z
        simp only [Finset.sum_insert hi, Pi.add_apply]
      have hd := nativeRealL2Distribution_ae_congr
        (fun z => ∑ j ∈ insert i t, f j z)
        (f i+(fun z => ∑ j ∈ t, f j z))
        (memLp_finsetSum (insert i t) (fun j _ => hf j))
        ((hf i).add (memLp_finsetSum t (fun j _ => hf j)))
        (Eventually.of_forall (fun z => congrFun hfun z))
      rw [hd, nativeRealL2Distribution_add (f i) (fun z => ∑ j ∈ t, f j z)
        (hf i) (memLp_finsetSum t (fun j _ => hf j)), ih, Finset.sum_insert hi]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
