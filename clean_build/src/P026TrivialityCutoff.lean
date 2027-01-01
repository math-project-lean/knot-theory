import P026TrivialitySectionEmbedding
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A genuine smooth cutoff on the original manifold.  The closed set need
not be compact, so the same cutoff can equal one on both entire original
closed ends and every exceptional sphere. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option debug.skipKernelTC false
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality

universe u
variable {d : ℕ} {M : Type u}
  [TopologicalSpace M] [ChartedSpace (Model d) M] [IsManifold (𝓡 d) ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

theorem exists_smooth_cutoff_closed_open (A U : Set M)
    (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ φ : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ φ ∧
      EqOn φ 1 A ∧ tsupport φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1 := by
  have hdis : Disjoint Uᶜ A := by
    apply Set.disjoint_left.mpr
    intro x hxC hxA
    exact hxC (hAU hxA)
  obtain ⟨φ, hzero, hone, hbound⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 d)
      hU.isClosed_compl hA hdis (n := (⊤ : ℕ∞))
  refine ⟨φ, φ.contMDiff, ?_, ?_, hbound⟩
  · intro x hx
    exact hone.self_of_nhdsSet x hx
  · intro x hx
    by_contra hxU
    have hz : (φ : M → ℝ) =ᶠ[𝓝 x] 0 :=
      hzero.filter_mono (nhds_le_nhdsSet hxU)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx

#print axioms exists_smooth_cutoff_closed_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
