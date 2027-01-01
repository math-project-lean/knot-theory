import KnotHolonomy.ContractRevision20261029.ActualLowerJetCompactRestriction
import KnotHolonomy.ContractRevision20261029.ActualRegularWholeGraph
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

set_option maxHeartbeats 8000000

/-!
The actual compact lower-jet remainder for the ORIGINAL Regular graph.
The compact map is constructed from the original completed jet and measure.
The functional-analytic implication from a coercive estimate to a finite
kernel and closed range is proved without assuming either conclusion.

The global coercive estimate, finite cokernel, first index formula, and
the original large-nu/small-delta uniformity are NOT supplied here.
In particular the estimate below is an explicitly remaining premise of
an implication, not an extra field of the original contract.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261029.ActualRegularCompactRemainder
open KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction

/-- Peetre's finite-kernel implication, with an actual compact remainder.
Neither Fredholmness nor the finite-dimensional conclusion is an input. -/
theorem finiteDimensional_ker_of_compact_remainder
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : X →L[ℝ] Y) (J : X →L[ℝ] Z) (hJ : IsCompactOperator J)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖x‖ ≤ C * (‖L x‖ + ‖J x‖)) :
    FiniteDimensional ℝ L.ker := by
  letI : CompleteSpace L.ker := L.isClosed_ker.completeSpace_coe
  let A : L.ker →L[ℝ] Z := J.comp L.ker.subtypeL
  have hA : IsCompactOperator A := hJ.comp_clm L.ker.subtypeL
  have hid : IsCompactOperator (ContinuousLinearMap.id ℝ L.ker) := by
    apply isCompactOperator_of_norm_le_compact A (ContinuousLinearMap.id ℝ L.ker) hA C hC
    intro x
    have hx : L x.val = 0 := x.property
    simpa [A, hx] using hbound x.val
  exact FiniteDimensional.of_isCompactOperator_id hid

/-- On an injective complete domain, a compact-remainder estimate already
gives a genuine lower bound. The proof extracts only the compact remainder
subsequence; it does not assume compactness of the source unit ball. -/
theorem antilipschitz_of_injective_compact_remainder
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : X →L[ℝ] Y) (J : X →L[ℝ] Z) (hJ : IsCompactOperator J)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖x‖ ≤ C * (‖L x‖ + ‖J x‖)) (hinj : Injective L) :
    ∃ D, AntilipschitzWith D L := by
  let T : X →L[ℝ] Y × Z := L.prod J
  have hTbound (x : X) : ‖x‖ ≤ ((⟨2 * C, by positivity⟩ : ℝ≥0) : ℝ) * ‖T x‖ := by
    have hL : ‖L x‖ ≤ ‖T x‖ := by
      change ‖L x‖ ≤ max ‖L x‖ ‖J x‖
      exact le_max_left _ _
    have hJ' : ‖J x‖ ≤ ‖T x‖ := by
      change ‖J x‖ ≤ max ‖L x‖ ‖J x‖
      exact le_max_right _ _
    have hb := hbound x
    change ‖x‖ ≤ (2 * C) * ‖T x‖
    nlinarith
  have hTclosed : IsClosed (range T) :=
    (T.antilipschitz_of_bound hTbound).isClosed_range T.uniformContinuous
  rw [antilipschitzWith_iff_exists_mul_le_norm]
  by_contra! hn
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ x, ‖x‖ = 1 ∧ ‖L x‖ < ε := by
    obtain ⟨x, hx⟩ := hn ε hε
    have hx0 : x ≠ 0 := by
      intro h
      simpa [h] using hx
    have hn0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · simp [norm_smul, norm_inv, norm_norm, hn0.ne']
    · rw [map_smul, norm_smul, norm_inv, norm_norm]
      calc
        ‖x‖⁻¹ * ‖L x‖ < ‖x‖⁻¹ * (ε * ‖x‖) :=
          mul_lt_mul_of_pos_left hx (inv_pos.mpr hn0)
        _ = ε := by field_simp
  obtain ⟨φ, _, hφpos, hφ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose x hxnorm hxbound using (fun n : ℕ => hsmall (φ n) (hφpos n))
  have hxlim : Tendsto (fun n => L (x n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hxbound n).le) hφ
  obtain ⟨K, hK, hKimage⟩ := hJ.image_closedBall_subset_compact 1
  obtain ⟨z, _, ψ, hψ, hz⟩ := hK.tendsto_subseq
    (x := fun n => J (x n)) (fun n => hKimage ⟨x n, by simp [hxnorm], rfl⟩)
  have hTlim : Tendsto (fun n => T (x (ψ n))) atTop (𝓝 ((0 : Y), z)) :=
    (hxlim.comp hψ.tendsto_atTop).prodMk_nhds hz
  obtain ⟨v, hv⟩ := hTclosed.mem_of_tendsto hTlim
    (Eventually.of_forall (fun n => mem_range_self (x (ψ n))))
  have hLv : L v = 0 := congrArg Prod.fst hv
  have hv0 : v = 0 := hinj (hLv.trans (L.map_zero).symm)
  have hz0 : z = 0 := by
    have h := congrArg Prod.snd hv
    simpa [T, hv0] using h.symm
  have hzero : Tendsto (fun n => C * (‖L (x (ψ n))‖ + ‖J (x (ψ n))‖))
      atTop (𝓝 0) := by
    have h := ((hxlim.comp hψ.tendsto_atTop).norm.add hz.norm).const_mul C
    simpa [hz0] using h
  have hbad : (1 : ℝ) ≤ 0 := ge_of_tendsto hzero
    (Eventually.of_forall (fun n => by simpa [hxnorm] using hbound (x (ψ n))))
  norm_num at hbad

/-- On the original Hilbert source, the compact-remainder estimate gives
closed range by applying the lower-bound result on the orthogonal kernel. -/
theorem isClosed_range_of_compact_remainder
    {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : X →L[ℝ] Y) (J : X →L[ℝ] Z) (hJ : IsCompactOperator J)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖x‖ ≤ C * (‖L x‖ + ‖J x‖)) :
    IsClosed (range L) := by
  let N := L.ker
  letI : CompleteSpace N := L.isClosed_ker.completeSpace_coe
  let L0 : Nᗮ →L[ℝ] Y := L.comp Nᗮ.subtypeL
  let J0 : Nᗮ →L[ℝ] Z := J.comp Nᗮ.subtypeL
  have hJ0 : IsCompactOperator J0 := hJ.comp_clm Nᗮ.subtypeL
  have hL0 : Injective L0 := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp N.orthogonal_disjoint
    · change L (x.val - y.val) = 0
      change L x.val = L y.val at hxy
      rw [map_sub, hxy, sub_self]
    · exact Nᗮ.sub_mem x.property y.property
  obtain ⟨D, hD⟩ := antilipschitz_of_injective_compact_remainder
    L0 J0 hJ0 C hC (fun x => hbound x.val) hL0
  have hclosed : IsClosed (range L0) := hD.isClosed_range L0.uniformContinuous
  have hrange : range L0 = range L := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨k, hk, z, hz, hx⟩ := N.exists_add_mem_mem_orthogonal x
      refine ⟨⟨z, hz⟩, ?_⟩
      have hk0 : L k = 0 := hk
      change L z = L x
      rw [hx, map_add, hk0, zero_add]
  exact hrange ▸ hclosed

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.ContractRevision20261020.NativeTimeSlabCover
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualLowerJetCompactRestriction
open KnotHolonomy.ContractRevision20261029.ActualRegularWholeGraph

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The existing physical lower-jet restriction at an arbitrary positive
original order. Only the natural-number equality `(k-1)+1=k` is transported. -/
def actualSlabLowerJetAtOrder (degree k n : ℕ) (hk : 0 < k) :
    ActualSobolev S degree k →L[ℝ]
      JetL2 (n := 4) (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
        (S.measure.restrict (actualTimeSlab S.completion n)) degree (k-1) := by
  cases k with
  | zero => omega
  | succ m => exact actualLowerJetRestrict S degree m (actualTimeSlab S.completion n)

theorem actualSlabLowerJetAtOrder_isCompact (hS : S.GeometryConditions)
    (degree k n : ℕ) (hk : 0 < k) :
    IsCompactOperator (actualSlabLowerJetAtOrder S degree k n hk) := by
  cases k with
  | zero => omega
  | succ m =>
    simpa [actualSlabLowerJetAtOrder] using
      actualLowerJetRestrict_timeSlab_isCompact S hS n degree m

/-- Same source order, original metric coefficients, original measure and
actual finite time slab. No end-weight/profile restriction is imposed. -/
def actualRegularSlabRemainder (hS : S.GeometryConditions) (n : ℕ) :=
  actualSlabLowerJetAtOrder S 1 S.order n (by have h := hS.order_admissible; omega)

theorem actualRegularSlabRemainder_isCompact (hS : S.GeometryConditions) (n : ℕ) :
    IsCompactOperator (actualRegularSlabRemainder S hS n) :=
  actualSlabLowerJetAtOrder_isCompact S hS 1 S.order n _

/-- Exact original graph carriers. This is the NONCIRCULAR consequence
of the still-required global coercive estimate with the constructed slab
remainder. It does not assert that this analytic estimate has been proved. -/
theorem actualRegular_kernel_closedRange_of_slab_estimate
    (hS : S.GeometryConditions)
    (L : revisedSourceSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order →L[ℝ]
        revisedTargetSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint S.order)
    (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖x‖ ≤ C * (‖L x‖ + ‖actualRegularSlabRemainder S hS n x‖)) :
    FiniteDimensional ℝ L.ker ∧ IsClosed (range L) := by
  letI : CompleteSpace (revisedSourceSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order) :=
    (revisedSourceSubmodule_isClosed S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order).completeSpace_coe
  exact ⟨finiteDimensional_ker_of_compact_remainder L
    (actualRegularSlabRemainder S hS n) (actualRegularSlabRemainder_isCompact S hS n) C hC hbound,
    isClosed_range_of_compact_remainder L
    (actualRegularSlabRemainder S hS n) (actualRegularSlabRemainder_isCompact S hS n) C hC hbound⟩

/-- The SAME unconditional original Regular-graph realization comes with
its constructed physical compact remainders and the proved implication
from the outstanding estimate. The constants in the existing upper bound
remain before the original background and every physical representative.
This is not a first Fredholm or index theorem. -/
theorem actualRegular_wholeGraph_with_compact_remainder
    (hS : S.GeometryConditions) {reducible : Bool → Prop} {delta : Bool → ℝ}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      S.bundle S.atlas reducible delta S.weight) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ C0 C1 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧
      ∀ (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
        (a : ASDAdjoint.CovariantTensor S.bundle 1),
        KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order u a →
        ∃ L : revisedSourceSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint S.order →L[ℝ]
            revisedTargetSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference S.nativeAdjoint S.order,
          KnotHolonomy.ContractRevision20261021.ASDLinearization.Realizes
            S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference S.nativeAdjoint S.order S.weight a
            (revisedSourceSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference S.nativeAdjoint S.order)
            (revisedTargetSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference S.nativeAdjoint S.order) L ∧
          (∀ x, ‖L x‖ ≤ (C0 + C1 * ‖u.val‖) * ‖x‖) ∧
          ∀ n : ℕ, IsCompactOperator (actualRegularSlabRemainder S hS n) ∧
            ∀ C : ℝ, 0 ≤ C →
              (∀ x, ‖x‖ ≤ C * (‖L x‖ + ‖actualRegularSlabRemainder S hS n x‖)) →
              FiniteDimensional ℝ L.ker ∧ IsClosed (range L) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨C0, C1, hC0, hC1, hL⟩ := actualRegular_wholeGraph_realizes S hS hphi
  refine ⟨C0, C1, hC0, hC1, ?_⟩
  intro u a ha
  obtain ⟨L, hreal, hnorm⟩ := hL u a ha
  refine ⟨L, hreal, hnorm, ?_⟩
  intro n
  exact ⟨actualRegularSlabRemainder_isCompact S hS n, fun C hC hbound =>
    actualRegular_kernel_closedRange_of_slab_estimate S hS L n C hC hbound⟩

#print axioms finiteDimensional_ker_of_compact_remainder
#print axioms antilipschitz_of_injective_compact_remainder
#print axioms isClosed_range_of_compact_remainder
#print axioms actualSlabLowerJetAtOrder_isCompact
#print axioms actualRegularSlabRemainder_isCompact
#print axioms actualRegular_kernel_closedRange_of_slab_estimate
#print axioms actualRegular_wholeGraph_with_compact_remainder

end KnotHolonomy.ContractRevision20261029.ActualRegularCompactRemainder
end
