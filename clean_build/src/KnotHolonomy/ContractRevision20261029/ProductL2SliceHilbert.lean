import KnotHolonomy.ContractRevision20261029.ActualElectricKernelIntegrability
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The actual L2 class of a product-L2 slice is strongly measurable in
its time variable. This is proved from its literal fixed-vector pairings,
using a countable Hilbert basis. It supplies the missing Bochner step;
no time measurability of the slice class is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter MeasureTheory
open scoped Topology BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ProductL2SliceHilbert
open ProductL2SliceConvergence ActualElectricKernelIntegrability L2WeakPairingLimit

private theorem hilbertBasis_index_countable
    {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [TopologicalSpace.SeparableSpace V] (b : HilbertBasis I ℝ V) : Countable I := by
  have hd : Pairwise (Disjoint on (fun i => Metric.ball (b i) (1/2 : ℝ))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have he : ‖b i-b j‖^2 = 2 := by
      rw [norm_sub_sq_real,b.orthonormal.norm_eq_one i,b.orthonormal.norm_eq_one j,
        b.orthonormal.inner_eq_zero hij]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (b i-b j)]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i,by simp⟩)

/-- A real separable Hilbert-valued map is strongly measurable whenever
all literal fixed-vector inner products are strongly measurable. -/
theorem hilbert_aestronglyMeasurable_of_pairings
    {T V : Type*} [MeasurableSpace T] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    (eta : Measure T) (f : T → V)
    (hf : ∀ xi : V, AEStronglyMeasurable (fun t => inner ℝ (f t) xi) eta) :
    AEStronglyMeasurable f eta := by
  classical
  obtain ⟨w,b,hb⟩ := exists_hilbertBasis ℝ V
  haveI : Countable w := hilbertBasis_index_countable b
  have hm (i : w) : AEStronglyMeasurable (fun t => b.repr (f t) i • b i) eta := by
    have hc : AEStronglyMeasurable (fun t => b.repr (f t) i) eta := by
      simpa only [b.repr_apply_apply,real_inner_comm] using hf (b i)
    exact hc.smul_const (b i)
  have hs (s : Finset w) : AEStronglyMeasurable
      (fun t => ∑ i ∈ s, b.repr (f t) i • b i) eta := by
    induction s using Finset.induction_on with
    | empty => simpa using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : T => (0 : V)) eta)
    | @insert i s hi ih =>
      convert (hm i).add ih using 1
      funext t
      rw [Finset.sum_insert hi]
      rfl
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset w)) hs
  filter_upwards with t
  exact b.hasSum_repr (f t)

section Slice
variable {X T V : Type*} [MeasurableSpace X] [MeasurableSpace T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (mu : Measure X) (eta : Measure T) [SFinite mu] [SFinite eta]

/-- The SAME spatial slice's L2 class where it exists, zero on the null
exceptional times. Its good-time value is independent of the MemLp proof. -/
def productL2Slice (f : X × T → V) (t : T) : Lp V 2 mu := by
  classical
  exact if h : MemLp (fun x => f (x,t)) 2 mu then h.toLp (fun x => f (x,t)) else 0

theorem productL2Slice_eq {f : X × T → V} {t : T}
    (ht : MemLp (fun x => f (x,t)) 2 mu) :
    productL2Slice mu f t = ht.toLp (fun x => f (x,t)) := by
  simp only [productL2Slice,dite_eq_left ht]

theorem productL2Slice_inner_ae {f : X × T → V}
    (hf : MemLp f 2 (mu.prod eta)) (xi : Lp V 2 mu) :
    ∀ᵐ t ∂eta, inner ℝ (productL2Slice mu f t) xi =
      ∫ x, inner ℝ (f (x,t)) (xi x) ∂mu := by
  filter_upwards [product_memLp_two_slices mu eta hf] with t ht
  rw [productL2Slice_eq mu ht]
  simpa only [Lp.toLp_coeFn] using toLp_inner_eq mu ht (Lp.memLp xi)

theorem productL2Slice_norm_ae {f : X × T → V}
    (hf : MemLp f 2 (mu.prod eta)) :
    ∀ᵐ t ∂eta, ‖productL2Slice mu f t‖ =
      (eLpNorm (fun x => f (x,t)) 2 mu).toReal := by
  filter_upwards [product_memLp_two_slices mu eta hf] with t ht
  rw [productL2Slice_eq mu ht,Lp.norm_toLp]

theorem productL2Slice_aestronglyMeasurable [CompleteSpace V]
    [TopologicalSpace.SeparableSpace (Lp V 2 mu)]
    {f : X × T → V} (hf : MemLp f 2 (mu.prod eta)) :
    AEStronglyMeasurable (productL2Slice mu f) eta := by
  apply hilbert_aestronglyMeasurable_of_pairings eta (productL2Slice mu f)
  intro xi
  apply (fixedPairing_memLp_two mu eta hf xi).aestronglyMeasurable.congr
  filter_upwards [productL2Slice_inner_ae mu eta hf xi] with t ht
  exact ht.symm

/-- Literal mixed-norm integrability gives Bochner integrability of the
same spatial L2 slice class, with measurability proved above. -/
theorem productL2Slice_integrable [CompleteSpace V]
    [TopologicalSpace.SeparableSpace (Lp V 2 mu)]
    {f : X × T → V} (hf : MemLp f 2 (mu.prod eta))
    (hL1 : Integrable (fun t => (eLpNorm (fun x => f (x,t)) 2 mu).toReal) eta) :
    Integrable (productL2Slice mu f) eta := by
  apply hL1.mono' (productL2Slice_aestronglyMeasurable mu eta hf)
  filter_upwards [productL2Slice_norm_ae mu eta hf] with t ht
  exact ht.le
end Slice

#print axioms hilbert_aestronglyMeasurable_of_pairings
#print axioms productL2Slice_inner_ae
#print axioms productL2Slice_aestronglyMeasurable
#print axioms productL2Slice_integrable
end KnotHolonomy.ContractRevision20261029.ProductL2SliceHilbert
end
