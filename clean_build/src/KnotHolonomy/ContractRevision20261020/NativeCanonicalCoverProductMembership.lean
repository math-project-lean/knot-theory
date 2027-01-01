import KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverFourierSobolev
import KnotHolonomy.ContractRevision20261020.NativeLocalWeakFourMembership
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierContinuity

/-! Exact local Holder membership for pairs from the SAME canonical
full-cover jet family. At the terminal order, the other factor is the
same zero jet and its proved H3-to-Linfty bound supplies the endpoint.
No Linfty convergence of the original smooth approximants is presumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverWeakPartials
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeCoverProductMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeCoverProductBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem originalSobolev_canonicalCoverScalar_compact_memLp_top
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin (k+1)) (hj : j.val+3 ≤ k)
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (C : Set (Model 4)) (hC : IsCompact C)
    (hCU : C ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    MemLp (nativeCanonicalCoverScalarCoefficient S s degree k u.val j index out)
      ⊤ (volume.restrict C) := by
  let U : Set (Model 4) := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  have hreg := originalSobolev_canonicalCoverScalar_localFourierSobolev S hS q₀ s degree k u
    3 j hj index out
  obtain ⟨R,hR,hae,B,hB⟩ := nativeLocalFourierSobolev_compact_continuous_representative U hU
    (nativeCanonicalCoverScalarCoefficient S s degree k u.val j index out) 3 (by norm_num)
    hreg C hC hCU
  have hmeas := (originalSobolev_canonicalCoverScalar_locallyL2 S hS q₀ s degree k u j index out
    C hC hCU).aestronglyMeasurable
  apply memLp_top_of_bound hmeas B
  filter_upwards [hae] with z hz
  rw [hz,Real.norm_eq_abs]
  exact hB z

include hS in
/-- Every actual product within the original derivative budget is
locally L2 on the full cover, including either terminal-zero ordering. -/
theorem originalSobolev_canonicalCoverScalar_product_locallyL2
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ) (hk : 3 ≤ k)
    (u : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j l : Fin (k+1)) (hbudget : j.val+l.val ≤ k)
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (index' : Fin (tensorRank degree l.val) → Fin 4) (out' : Fin ASDDomains.coefficientDimension) :
    LocallyL2 (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (fun z => nativeCanonicalCoverScalarCoefficient S s degree k u.val j index out z*
        nativeCanonicalCoverScalarCoefficient S s degree k u.val l index' out' z) := by
  intro C hC hCU
  letI : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ by norm_num)
    simpa only [ENNReal.coe_add,ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),ENNReal.coe_ofNat] using h⟩
  by_cases hj : j.val < k
  · by_cases hl : l.val < k
    · have hfj : MemLp (nativeCanonicalCoverScalarCoefficient S s degree k u.val j index out)
          4 (volume.restrict C) :=
        originalSobolev_canonicalCoverScalar_compact_memLp_four S hS q₀ s degree k u
          ⟨j.val,hj⟩ index out C hC hCU
      have hfl : MemLp (nativeCanonicalCoverScalarCoefficient S s degree k u.val l index' out')
          4 (volume.restrict C) :=
        originalSobolev_canonicalCoverScalar_compact_memLp_four S hS q₀ s degree k u
          ⟨l.val,hl⟩ index' out' C hC hCU
      exact hfj.mul hfl
    · have hfj := originalSobolev_canonicalCoverScalar_compact_memLp_top S hS q₀ s degree k u
        j (by omega) index out C hC hCU
      exact hfj.mul (originalSobolev_canonicalCoverScalar_locallyL2 S hS q₀ s degree k u
        l index' out' C hC hCU)
  · have hfl := originalSobolev_canonicalCoverScalar_compact_memLp_top S hS q₀ s degree k u
      l (by omega) index' out' C hC hCU
    exact (originalSobolev_canonicalCoverScalar_locallyL2 S hS q₀ s degree k u
      j index out C hC hCU).mul hfl

end KnotHolonomy.ContractRevision20261020.NativeCanonicalCoverWeakPartials
