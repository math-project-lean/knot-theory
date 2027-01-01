import ReadTop036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000

namespace Knot036.Tail

open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry
open SC01
open Manifold
open scoped Manifold

universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)
variable [MeasurableSpace M] [BorelSpace M]

theorem chart_subset (μ : Measure M) (h : volume_charts C ρ μ)
    (i : ι) (hd : ContinuousOn (ρ i) (C i).target) (hp : ∀ z ∈ (C i).target, 0 < ρ i z)
    (S : Set Plane) (hs : MeasurableSet S) (hsub : S ⊆ (C i).target)
    (F : M → ℝ) (hf : Continuous F) :
    (∫ p in (C i).symm '' S, F p ∂μ) = ∫ z in S, ρ i z * F ((C i).symm z) := by
  let e := C i
  let A : Set M := e.symm '' S
  let ν : Measure Plane := (volume.restrict e.target).withDensity
    (fun z => ENNReal.ofReal (ρ i z))
  let G := A.indicator F
  let g (z : Plane) : ℝ := ρ i z * F (e.symm z)
  have hASub : A ⊆ e.source := by
    rintro p ⟨z, hz, rfl⟩
    exact e.toPartialEquiv.map_target (hsub hz)
  let eOn : e.source → Plane := fun p => e p.val
  have hECont : Continuous eOn :=
    continuousOn_iff_continuous_restrict.mp e.contMDiffOn.continuousOn
  have hImage : (Subtype.val : e.source → M) '' (eOn ⁻¹' S) = A := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨e q.val, hq, e.toPartialEquiv.left_inv q.property⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨e.symm z, e.toPartialEquiv.map_target (hsub hz)⟩, ?_, rfl⟩
      change e (e.symm z) ∈ S
      rw [show e (e.symm z) = z from e.toPartialEquiv.right_inv (hsub hz)]
      exact hz
  have hA : MeasurableSet A := by
    rw [← hImage]
    exact (MeasurableEmbedding.subtype_coe e.open_source.measurableSet).measurableSet_image.mpr
      (hs.preimage hECont.measurable)
  have hTarget := e.open_target.measurableSet
  have hMap : Measure.map e.symm ν = μ.restrict e.source := h i
  have he : AEMeasurable e.symm ν :=
    (e.symm.contMDiffOn.continuousOn.aemeasurable (μ := volume) hTarget).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hPull (z : Plane) (hz : z ∈ e.target) : e.symm z ∈ A ↔ z ∈ S := by
    constructor
    · rintro ⟨y, hy, hEq⟩
      have hSame : y = z :=
        (e.toPartialEquiv.right_inv (hsub hy)).symm.trans
          ((congrArg (fun p : M => e p) hEq).trans (e.toPartialEquiv.right_inv hz))
      exact hSame ▸ hy
    · intro hzS
      exact ⟨z, hzS, rfl⟩
  change (∫ p in A, F p ∂μ) = ∫ z in S, g z
  calc
    _ = ∫ p, G p ∂(μ.restrict e.source) := by
      change (∫ p in A, F p ∂μ) = ∫ p, A.indicator F p ∂(μ.restrict e.source)
      rw [integral_indicator hA, Measure.restrict_restrict hA, inter_eq_left.mpr hASub]
    _ = ∫ z, G (e.symm z) ∂ν := by
      rw [← hMap]
      exact integral_map he (hf.measurable.indicator hA).aestronglyMeasurable
    _ = ∫ z in e.target, S.indicator g z := by
      dsimp only [ν]
      rw [integral_withDensity_eq_integral_toReal_smul₀
        (hd.aemeasurable hTarget).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply setIntegral_congr_fun hTarget
      intro z hz
      by_cases hzS : z ∈ S
      · have hzA := (hPull z hz).mpr hzS
        simp only [G, g, indicator_of_mem hzA, indicator_of_mem hzS,
          ENNReal.toReal_ofReal (hp z hz).le, smul_eq_mul]
      · have hzA : e.symm z ∉ A := fun hm => hzS ((hPull z hz).mp hm)
        simp only [G, indicator_of_notMem hzA, indicator_of_notMem hzS, smul_zero]
    _ = _ := by
      rw [integral_indicator hs, Measure.restrict_restrict hs, inter_eq_left.mpr hsub]

#print axioms chart_subset

end Knot036.Tail
end
