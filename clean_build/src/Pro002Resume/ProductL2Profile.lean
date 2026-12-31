import Pro002Resume.ProductL2Slices
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 600000

namespace Pro002Resume.ProductL2Profile

/-- Weak measurability in a separable real Hilbert space implies strong
measurability, using a countable Hilbert expansion. -/
theorem aestronglyMeasurable_of_real_inner
    {T H : Type*} [MeasurableSpace T] {τ : Measure T}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {v : T → H}
    (hv : ∀ h : H, AEStronglyMeasurable (fun t => inner ℝ h (v t)) τ) :
    AEStronglyMeasurable v τ := by
  classical
  obtain ⟨w,b,_hb⟩ := exists_hilbertBasis ℝ H
  have hdis : Pairwise (Disjoint on (fun i : w => Metric.ball (b i) (1/2 : ℝ))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hnorm : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, b.orthonormal.norm_eq_one i,
        b.orthonormal.norm_eq_one j, b.orthonormal.inner_eq_zero hij]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (b i - b j)]
  letI : Countable w := hdis.countable_of_isOpen_disjoint
    (fun _ => Metric.isOpen_ball) (fun _ => Metric.nonempty_ball.mpr (by norm_num))
  have hsum : AEStronglyMeasurable
      (fun t => ∑' i : w, (inner ℝ (b i) (v t)) • b i) τ :=
    AEStronglyMeasurable.tsum (fun i => (hv (b i)).smul_const (b i))
  apply hsum.congr
  exact Eventually.of_forall fun t => by
    simpa only [b.repr_apply_apply] using (b.hasSum_repr (v t)).tsum_eq

/-- The literal norm of an L2 equivalence class is the integral of the
squared norm of any of its representatives. -/
theorem toLp_norm_sq
    {B E : Type*} [MeasurableSpace B] {μ : Measure B}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : B → E}
    (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ b, ‖f b‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with b hb
  rw [hb, real_inner_self_eq_norm_sq]

/-- Use the actual boundary L2 class of each integrable slice, and zero on
the null exceptional set. This does not choose a new physical coefficient. -/
def boundaryProfile
    {B T E : Type*} [MeasurableSpace B] [NormedAddCommGroup E]
    (μ : Measure B) (f : B × T → E) (t : T) : Lp E 2 μ := by
  classical
  exact if h : MemLp (fun b => f (b,t)) 2 μ then h.toLp (fun b => f (b,t)) else 0

/-- Literal product L2 data has a strongly measurable time profile in the
same boundary L2 space, with the same total energy. No native preferred-frame
measurability is postulated. -/
theorem literal_product_L2_has_its_same_boundary_profile
    {B T E : Type*} [MeasurableSpace B] [MeasurableSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    {μ : Measure B} {τ : Measure T} [SFinite μ] [SFinite τ] [IsSeparable μ]
    {f : B × T → E} (hf : MemLp f 2 (μ.prod τ)) :
    let v := boundaryProfile μ f
    MemLp v 2 τ ∧
    (∀ᵐ t ∂τ, (fun b => v t b) =ᵐ[μ] fun b => f (b,t)) ∧
    (∫ t, ‖v t‖ ^ 2 ∂τ) = ∫ z, ‖f z‖ ^ 2 ∂μ.prod τ := by
  classical
  intro v
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  obtain ⟨hSlices,hEnergy,hFubini⟩ :=
    ProductL2Slices.literal_product_L2_has_boundary_slices hf
  have hRead : ∀ᵐ t ∂τ, (fun b => v t b) =ᵐ[μ] fun b => f (b,t) := by
    filter_upwards [hSlices] with t ht
    change (fun b => (boundaryProfile μ f t) b) =ᵐ[μ] _
    rw [boundaryProfile, dif_pos ht]
    exact ht.coeFn_toLp
  have hWeak (u : Lp E 2 μ) : AEStronglyMeasurable (fun t => inner ℝ u (v t)) τ := by
    have hJoint : AEStronglyMeasurable
        (fun z : B × T => inner ℝ (u z.1) (f z)) (μ.prod τ) :=
      (Lp.aestronglyMeasurable u).comp_fst.inner hf.aestronglyMeasurable
    have hInt : AEStronglyMeasurable
        (fun t => ∫ b, inner ℝ (u b) (f (b,t)) ∂μ) τ :=
      hJoint.prod_swap.integral_prod_right'
    apply hInt.congr
    filter_upwards [hRead] with t ht
    rw [L2.inner_def]
    exact integral_congr_ae (ht.mono fun b hb =>
      congrArg (fun z => inner ℝ (u b) z) hb.symm)
  have hMeas : AEStronglyMeasurable v τ := aestronglyMeasurable_of_real_inner hWeak
  have hNorm : (fun t => ‖v t‖ ^ 2) =ᵐ[τ]
      fun t => ∫ b, ‖f (b,t)‖ ^ 2 ∂μ := by
    filter_upwards [hSlices] with t ht
    change ‖boundaryProfile μ f t‖ ^ 2 = _
    rw [boundaryProfile, dif_pos ht]
    exact toLp_norm_sq ht
  exact ⟨(memLp_two_iff_integrable_sq_norm hMeas).mpr (hEnergy.congr hNorm.symm),
    hRead, (integral_congr_ae hNorm).trans hFubini.symm⟩

end Pro002Resume.ProductL2Profile
