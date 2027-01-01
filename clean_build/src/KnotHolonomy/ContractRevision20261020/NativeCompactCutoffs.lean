import KnotHolonomy.ContractRevision20261020.NativeCutoffDerivativeEstimate
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Genuine smooth cutoffs around any compact part of an original chart,
and the resulting original four-dimensional local Sobolev estimate. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

theorem nativeCompactCutoff_exists {n : ℕ} (C U : Set (Model n))
    (hC : IsCompact C) (hU : IsOpen U) (hsub : C ⊆ U) :
    ∃ ψ : Model n → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ U ∧ (∀ z ∈ C, ψ z = 1) ∧ ∀ z, ψ z ∈ Icc 0 1 := by
  obtain ⟨D, hD, hCD, hDU⟩ := exists_compact_between hC hU hsub
  obtain ⟨ψ, hψone, hψzero, hψrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, Model n))
      hC.isClosed hCD (n := (⊤ : ℕ∞))
  have hsupp : tsupport (ψ : Model n → ℝ) ⊆ D := by
    apply closure_minimal _ hD.isClosed
    intro z hz
    by_contra hzD
    exact hz (hψzero z hzD)
  refine ⟨ψ, ?_, hD.of_isClosed_subset (isClosed_tsupport ψ) hsupp,
    hsupp.trans hDU, ?_, hψrange⟩
  · exact contMDiff_iff_contDiff.mp ψ.contMDiff
  · intro z hz
    exact hψone.self_of_nhdsSet z hz

/-- The compact set on the right and the finite constant are chosen BEFORE
the scalar coefficient, and thus work for a whole original core sequence. -/
theorem nativeCompact_local_L4_bound (C U : Set (Model 4))
    (hC : IsCompact C) (hU : IsOpen U) (hsub : C ⊆ U) :
    ∃ D : Set (Model 4), IsCompact D ∧ D ⊆ U ∧
      ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ f : Model 4 → ℝ, ContDiffOn ℝ ∞ f U →
        eLpNorm f 4 (volume.restrict C) ≤
          L * ∑ i : Fin 4,
            (eLpNorm (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i))
              2 (volume.restrict D) + eLpNorm f 2 (volume.restrict D)) := by
  obtain ⟨ψ, hψ, hsupp, hsU, hψone, hrange⟩ := nativeCompactCutoff_exists C U hC hU hsub
  obtain ⟨B, hB, hbound⟩ := nativeCutoff_uniform_L4_bound U hU ψ hψ hsupp hsU
  refine ⟨tsupport ψ, hsupp, hsU, nativeFourSobolevConstant * ENNReal.ofReal B,
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ?_⟩
  intro f hf
  have hEq : f =ᵐ[volume.restrict C] fun z => ψ z * f z := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    rw [hψone z hz, one_mul]
  calc
    _ = eLpNorm (fun z => ψ z * f z) 4 (volume.restrict C) := eLpNorm_congr_ae hEq
    _ ≤ eLpNorm (fun z => ψ z * f z) 4 volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ _ := by
      simpa only [Finset.mul_sum, mul_assoc] using hbound f hf

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
