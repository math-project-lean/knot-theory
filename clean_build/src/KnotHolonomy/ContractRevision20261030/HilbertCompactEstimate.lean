import KnotHolonomy.ContractRevision20261030.PublicHilbertCompactOperatorAudit
import KnotHolonomy.ContractRevision20261030.HilbertFiniteCokernel
import KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-!
SOURCE_ONLY until a matching full kernel-on receipt exists.

Only the compact-estimate direction needed for the actual closed pair
space: ||x|| <= C (||T x|| + ||K x||), with K compact, gives finite kernel
and closed range. The actual Hilbert-adjoint finite-kernel supplier then
gives Fredholmness. These remain intermediate receivers; no compactness,
physical adjoint identification or range-lift is assumed in final Input.

Reuses the unmodified, previously kernel-checked EllipticPDE source by
Alejandro Soto Franco, Apache-2.0, commit
0ccb4cf910ea8f14c63247869d2f640203e03a4f,
lean/EllipticPdes/Fredholm/CompactOperator.lean,
SHA256 b2e3a34d0e8d34fe93fd0772b8b2ed889103d0c43ddf58f8ce583ed8e7cf86bc.
Only its unit-vector normalization and closed-range-from-lower-bound
lemmas are used here. Public source/native/cache are not repackaged.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology
open scoped InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.HilbertCompactEstimate
open KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
open KnotHolonomy.ContractRevision20261030.HilbertFiniteCokernel

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem estimate_prod_antilipschitz
    (T : X →L[ℝ] Y) (K : X →L[ℝ] Z) (C : ℝ) (hC : 0 < C)
    (hbound : ∀ x, ‖x‖ ≤ C*(‖T x‖+‖K x‖)) :
    AntilipschitzWith (2*C).toNNReal (T.prod K) := by
  apply (T.prod K).antilipschitz_of_bound
  intro x
  rw [Real.coe_toNNReal _ (by positivity)]
  calc
    ‖x‖ ≤ C*(‖T x‖+‖K x‖) := hbound x
    _ ≤ C*(‖(T.prod K) x‖+‖(T.prod K) x‖) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (norm_fst_le ((T.prod K) x)) (norm_snd_le ((T.prod K) x))) hC.le
    _ = (2*C)*‖(T.prod K) x‖ := by ring

/-- The compact estimate yields a positive lower bound only on the
orthogonal complement of the actual kernel. -/
theorem exists_pos_bound_orthogonal_kernel_of_compact_estimate
    (T : X →L[ℝ] Y) (K : X →L[ℝ] Z) (hK : IsCompactOperator K)
    (C : ℝ) (hC : 0 < C)
    (hbound : ∀ x, ‖x‖ ≤ C*(‖T x‖+‖K x‖)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ T.kerᗮ, c*‖x‖ ≤ ‖T x‖ := by
  by_contra hcon
  choose y hymem hy1 hylt using fun n : ℕ =>
    exists_unit_mem_norm_apply_lt hcon (ε := 1/(n+1)) (by positivity)
  have hT0 : Tendsto (fun n => T (y n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hylt n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hmem : ∀ n, K (y n) ∈ closure (K.toLinearMap '' Metric.closedBall 0 1) :=
    fun n => subset_closure ⟨y n, by simpa using (hy1 n).le, rfl⟩
  obtain ⟨w, _hwmem, f, hf, hw⟩ :=
    (hK.isCompact_closure_image_closedBall 1).tendsto_subseq hmem
  let H : X →L[ℝ] Y × Z := T.prod K
  have hanti : AntilipschitzWith (2*C).toNNReal H :=
    estimate_prod_antilipschitz T K C hC hbound
  have hHlim : Tendsto (H ∘ y ∘ f) atTop (𝓝 (0,w)) := by
    exact (hT0.comp hf.tendsto_atTop).prodMk_nhds hw
  have hm : (0,w) ∈ range H :=
    (hanti.isClosed_range H.uniformContinuous).mem_of_tendsto hHlim
      (.of_forall fun n => mem_range_self (y (f n)))
  obtain ⟨z, hz⟩ := hm
  have hlim : Tendsto (y ∘ f) atTop (𝓝 z) := by
    apply (hanti.isEmbedding H.continuous).tendsto_nhds_iff.mpr
    simpa only [hz, Function.comp_assoc] using hHlim
  have hz1 : ‖z‖ = 1 := tendsto_nhds_unique hlim.norm
    (tendsto_const_nhds.congr fun n => (hy1 (f n)).symm)
  have hzN : z ∈ T.ker := by
    change T z = 0
    exact congrArg Prod.fst hz
  have hzNp : z ∈ T.kerᗮ :=
    (Submodule.isClosed_orthogonal T.ker).mem_of_tendsto hlim
      (.of_forall fun n => hymem (f n))
  have hz0 : z = 0 :=
    (Submodule.orthogonal_disjoint T.ker).le_bot (Submodule.mem_inf.mpr ⟨hzN,hzNp⟩)
  simpa [hz0] using hz1

/-- No finite-cokernel premise is used in this kernel/closed-range step. -/
theorem finite_kernel_closed_range_of_compact_estimate
    (T : X →L[ℝ] Y) (K : X →L[ℝ] Z) (hK : IsCompactOperator K)
    (C : ℝ) (hC : 0 < C)
    (hbound : ∀ x, ‖x‖ ≤ C*(‖T x‖+‖K x‖)) :
    FiniteDimensional ℝ T.ker ∧ IsClosed (range T) := by
  haveI : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  let K0 : T.ker →L[ℝ] Z := K.comp T.ker.subtypeL
  have hK0 : IsCompactOperator K0 := hK.comp_clm T.ker.subtypeL
  have hnorm (x : T.ker) : ‖(ContinuousLinearMap.id ℝ T.ker) x‖ ≤ C*‖K0 x‖ := by
    have h := hbound (x : X)
    have hx : T x = 0 := x.property
    change ‖(x : X)‖ ≤ C*‖K (x : X)‖
    simpa only [hx, norm_zero, zero_add] using h
  have hid : IsCompactOperator (ContinuousLinearMap.id ℝ T.ker) :=
    isCompactOperator_of_norm_le_compact K0 (ContinuousLinearMap.id ℝ T.ker)
      hK0 C hC.le hnorm
  have hfinite : FiniteDimensional ℝ T.ker :=
    FiniteDimensional.of_isCompactOperator_id (𝕜 := ℝ) hid
  obtain ⟨c,hc,hcbd⟩ :=
    exists_pos_bound_orthogonal_kernel_of_compact_estimate T K hK C hC hbound
  exact ⟨hfinite,T.isClosed_range_of_le_norm_on_orthogonal_ker hc hcbd⟩

section Cokernel
variable [CompleteSpace Y]

/-- Only the actual bounded-Hilbert adjoint kernel is used here. Its
physical PDE interpretation remains an obligation of the actual caller. -/
theorem fredholm_of_compact_estimate_and_adjoint_kernel
    (T : X →L[ℝ] Y) (K : X →L[ℝ] Z) (hK : IsCompactOperator K)
    (C : ℝ) (hC : 0 < C)
    (hbound : ∀ x, ‖x‖ ≤ C*(‖T x‖+‖K x‖))
    (hAdj : FiniteDimensional ℝ (ContinuousLinearMap.adjoint T).ker) :
    T.IsFredholm := by
  obtain ⟨hker,hclosed⟩ := finite_kernel_closed_range_of_compact_estimate T K hK C hC hbound
  have hcoker := finiteDimensional_cokernel_of_adjoint_kernel T hclosed hAdj
  letI : CompleteSpace T.range := hclosed.completeSpace_coe
  letI : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  refine ⟨?_, hclosed, hker, hcoker, T.ker.isTopCompl_orthogonal.closedComplemented⟩
  change IsQuotientMap T.rangeRestrict
  have hsurj : Surjective T.rangeRestrict := T.toLinearMap.surjective_rangeRestrict
  exact (T.rangeRestrict.isOpenMap hsurj).isQuotientMap T.rangeRestrict.continuous hsurj
end Cokernel

#print axioms exists_unit_mem_norm_apply_lt
#print axioms ContinuousLinearMap.isClosed_range_of_le_norm_on_orthogonal_ker
#print axioms exists_pos_bound_orthogonal_kernel_of_compact_estimate
#print axioms finite_kernel_closed_range_of_compact_estimate
#print axioms fredholm_of_compact_estimate_and_adjoint_kernel
end KnotHolonomy.ContractRevision20261030.HilbertCompactEstimate
end
