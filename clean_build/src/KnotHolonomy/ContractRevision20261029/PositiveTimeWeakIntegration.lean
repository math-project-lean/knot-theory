import KnotHolonomy.ContractRevision20261029.ActualEndTensorRealTime
import KnotHolonomy.ContractRevision20261029.L2WeakPairingLimit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Genuine positive-time integration by parts and Fubini on the exact
original tail measure. The hypotheses on differentiability here concern
the actual smooth cores and the chosen tests; the subsequent L2 limit
does not assume differentiability of the weak curvature. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.PositiveTimeWeakIntegration
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualEndTensorRealTime L2WeakPairingLimit

theorem positiveTimeTail_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : ℝ → V) (hzero : ∀ t, t ∉ Ioi (1 : ℝ) → H t = 0) :
    (∫ t : Completion.PositiveTime, H t.val ∂nativeEndTailTimeMeasure) = ∫ t : ℝ, H t := by
  have hmp : MeasurePreserving (Subtype.val : Completion.PositiveTime → ℝ)
      nativeEndTailTimeMeasure ((volume : Measure ℝ).restrict (Ioi 1)) :=
    ⟨measurable_subtype_coe,nativeEndTailTimeMeasure_map⟩
  exact (hmp.integral_comp (MeasurableEmbedding.subtype_coe measurableSet_Ioi) H).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero)

theorem positiveTimeTail_integrable {V : Type*} [NormedAddCommGroup V]
    (H : ℝ → V) (hzero : ∀ t, t ∉ Ioi (1 : ℝ) → H t = 0)
    (hI : Integrable (fun t : Completion.PositiveTime => H t.val) nativeEndTailTimeMeasure) :
    Integrable H := by
  have hmp : MeasurePreserving (Subtype.val : Completion.PositiveTime → ℝ)
      nativeEndTailTimeMeasure ((volume : Measure ℝ).restrict (Ioi 1)) :=
    ⟨measurable_subtype_coe,nativeEndTailTimeMeasure_map⟩
  have hIo : IntegrableOn H (Ioi 1) :=
    (hmp.integrable_comp_emb (MeasurableEmbedding.subtype_coe measurableSet_Ioi)).mp hI
  apply (integrableOn_iff_integrable_of_support_subset (s := Ioi (1 : ℝ)) ?_).mp hIo
  intro t ht
  by_contra hn
  exact ht (hzero t hn)

variable {X V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (mu : Measure X) [SFinite mu]

/-- Every genuine smooth-core temporal identity passes to original
product-measure test integrals. Both pairings and the auxiliary product
are proved integrable from the actual L2 fields and the actual L2 tests. -/
theorem positiveTime_product_weak_derivative
    (f d : X × Completion.PositiveTime → V)
    (hf : MemLp f 2 (mu.prod nativeEndTailTimeMeasure))
    (hd : MemLp d 2 (mu.prod nativeEndTailTimeMeasure))
    (hTime : ∀ (x : X) (t : Completion.PositiveTime), 1 < t.val →
      HasDerivAt (positiveTimeExtension (fun s => f (x,s))) (d (x,t)) t.val)
    (g gTime : X × ℝ → V)
    (hg : MemLp (fun p : X × Completion.PositiveTime => g (p.1,p.2.val)) 2
      (mu.prod nativeEndTailTimeMeasure))
    (hgTime : MemLp (fun p : X × Completion.PositiveTime => gTime (p.1,p.2.val)) 2
      (mu.prod nativeEndTailTimeMeasure))
    (hTest : ∀ x t, HasDerivAt (fun s => g (x,s)) (gTime (x,t)) t)
    (hTail : ∀ x, tsupport (fun t => g (x,t)) ⊆ Ioi (1 : ℝ)) :
    (∫ p, inner ℝ (d p) (g (p.1,p.2.val)) ∂mu.prod nativeEndTailTimeMeasure) =
      -(∫ p, inner ℝ (f p) (gTime (p.1,p.2.val)) ∂mu.prod nativeEndTailTimeMeasure) := by
  have hDg := memLp_two_inner_integrable _ hd hg
  have hFgTime := memLp_two_inner_integrable _ hf hgTime
  have hFg := memLp_two_inner_integrable _ hf hg
  rw [integral_prod _ hDg,integral_prod _ hFgTime,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hDg.prod_right_ae,hFgTime.prod_right_ae,hFg.prod_right_ae]
    with x hxDg hxFgTime hxFg
  let F := positiveTimeExtension (fun t => f (x,t))
  let D := positiveTimeExtension (fun t => d (x,t))
  have hg0 (t : ℝ) (ht : t ∉ Ioi (1 : ℝ)) : g (x,t) = 0 := by
    have hn : t ∉ tsupport (fun s => g (x,s)) := fun h => ht (hTail x h)
    exact (notMem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds
  have hgTime0 (t : ℝ) (ht : t ∉ Ioi (1 : ℝ)) : gTime (x,t) = 0 := by
    have hn : t ∉ tsupport (fun s => g (x,s)) := fun h => ht (hTail x h)
    have he := (notMem_tsupport_iff_eventuallyEq.mp hn).deriv_eq
    simpa only [(hTest x t).deriv,deriv_zero,Pi.zero_apply] using he
  have hzDg (t : ℝ) (ht : t ∉ Ioi (1 : ℝ)) : inner ℝ (D t) (g (x,t)) = 0 := by
    rw [hg0 t ht,inner_zero_right]
  have hzFgTime (t : ℝ) (ht : t ∉ Ioi (1 : ℝ)) : inner ℝ (F t) (gTime (x,t)) = 0 := by
    rw [hgTime0 t ht,inner_zero_right]
  have hzFg (t : ℝ) (ht : t ∉ Ioi (1 : ℝ)) : inner ℝ (F t) (g (x,t)) = 0 := by
    rw [hg0 t ht,inner_zero_right]
  have hIDg := positiveTimeTail_integrable (fun t => inner ℝ (D t) (g (x,t))) hzDg
    (by simpa only [D,positiveTimeExtension_atPositive] using hxDg)
  have hIFgTime := positiveTimeTail_integrable (fun t => inner ℝ (F t) (gTime (x,t))) hzFgTime
    (by simpa only [F,positiveTimeExtension_atPositive] using hxFgTime)
  have hIFg := positiveTimeTail_integrable (fun t => inner ℝ (F t) (g (x,t))) hzFg
    (by simpa only [F,positiveTimeExtension_atPositive] using hxFg)
  have hFD (t : ℝ) (ht : t ∈ tsupport (fun s => g (x,s))) : HasDerivAt F (D t) t := by
    have ht1 : 1 < t := hTail x ht
    let tp : Completion.PositiveTime := ⟨t,lt_trans zero_lt_one ht1⟩
    have h := hTime x tp ht1
    have he : D t = d (x,tp) := positiveTimeExtension_atPositive _ tp
    exact he.symm ▸ h
  have hparts := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := innerSL ℝ) hFD (fun t _ => hTest x t) hIFgTime hIDg hIFg
  change (∫ t : ℝ, inner ℝ (F t) (gTime (x,t))) =
    -(∫ t : ℝ, inner ℝ (D t) (g (x,t))) at hparts
  have heD := positiveTimeTail_integral (fun t => inner ℝ (D t) (g (x,t))) hzDg
  have heF := positiveTimeTail_integral (fun t => inner ℝ (F t) (gTime (x,t))) hzFgTime
  simp only [D,F,positiveTimeExtension_atPositive] at heD heF
  rw [heD,heF]
  change (∫ t : ℝ, inner ℝ (D t) (g (x,t))) =
    -(∫ t : ℝ, inner ℝ (F t) (gTime (x,t)))
  simpa only [neg_neg] using (congrArg (fun a : ℝ => -a) hparts).symm

#print axioms positiveTime_product_weak_derivative
end KnotHolonomy.ContractRevision20261029.PositiveTimeWeakIntegration
end
