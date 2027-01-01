import KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverCutoff
import KnotHolonomy.ContractRevision20261020.NativeWeakGraphLocalizedRellich
import KnotHolonomy.ContractRevision20261020.NativeCompactCutoffs
import Mathlib.Analysis.Normed.Operator.Banach

/-! Actual local Rellich maps on the ORIGINAL completed Sobolev domain.
The full-cover weak derivative supplier proves that every genuine cutoff
of the same canonical coefficient is H1. Its H1 map is bounded by the
closed graph theorem, with closedness proved through the already bounded
same-value L2 map. Thus neither H1 bounds nor compactness are new inputs.
This is a local compactness theorem, not a first global Fredholm/index
formula or a uniform end spectral gap. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff Manifold ENNReal BesselPotentialSpace SchwartzMap

namespace KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverRellich
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.ContractRevision20261020.NativeRellich
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverCutoff

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

variable (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (degree k : ℕ) (j : Fin (k+1)) (hj : j.val+1 ≤ k)
  (index : Fin (tensorRank degree j.val) → Fin 4)
  (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
  (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi)
  (hsub : tsupport psi ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)

include q₀ hj

def actualCoverCutoffH1 (v : ActualSobolev S degree k) : H^{1}(Model 4,ℂ) := by
  have hf := originalSobolev_canonicalCoverScalar_localFourierSobolev S hS q₀ s
    degree k v 1 j hj index out
  simp only [Nat.cast_one] at hf
  have hm := actualCoverCutoffReal_memLp S hS q₀ s degree k j index out psi hpsi hc hsub v
  exact (hf.2 psi hpsi hc hsub hm).toBesselPotentialSpace

theorem actualCoverCutoffH1_value (v : ActualSobolev S degree k) :
    EuclideanDerivatives.value
        (actualCoverCutoffH1 S hS q₀ s degree k j hj index out psi hpsi hc hsub v) =
      actualCoverCutoffMap S hS q₀ s degree k j index out psi hpsi hc hsub v := by
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := ℂ) (μ := (volume : Measure (Model 4))) (p := 2))
  change (EuclideanDerivatives.value
    (actualCoverCutoffH1 S hS q₀ s degree k j hj index out psi hpsi hc hsub v) :
      𝓢'(Model 4,ℂ)) =
    (actualCoverCutoffMap S hS q₀ s degree k j index out psi hpsi hc hsub v :
      𝓢'(Model 4,ℂ))
  rw [EuclideanDerivatives.value_toDistribution]
  rfl

def actualCoverCutoffH1Linear : ActualSobolev S degree k →ₗ[ℝ] H^{1}(Model 4,ℂ) where
  toFun := actualCoverCutoffH1 S hS q₀ s degree k j hj index out psi hpsi hc hsub
  map_add' v w := by
    apply EuclideanDerivatives.value_injective
    rw [map_add,actualCoverCutoffH1_value,actualCoverCutoffH1_value,
      actualCoverCutoffH1_value,map_add]
  map_smul' c v := by
    apply EuclideanDerivatives.value_injective
    simp only [RingHom.id_apply]
    change (EuclideanDerivatives.value.restrictScalars ℝ) _ =
      (EuclideanDerivatives.value.restrictScalars ℝ) (c • _)
    rw [map_smul]
    change EuclideanDerivatives.value _ = c • EuclideanDerivatives.value _
    rw [actualCoverCutoffH1_value,actualCoverCutoffH1_value,map_smul]

def actualCoverCutoffH1Map : ActualSobolev S degree k →L[ℝ] H^{1}(Model 4,ℂ) := by
  letI : CompleteSpace (ActualSobolev S degree k) :=
    (revisedSobolevSubmodule_isClosed S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint degree k).completeSpace_coe
  let F := actualCoverCutoffH1Linear S hS q₀ s degree k j hj index out psi hpsi hc hsub
  refine ⟨F,F.continuous_of_seq_closed_graph ?_⟩
  intro v x y hv hF
  apply EuclideanDerivatives.value_injective
  have hy := (EuclideanDerivatives.value.continuous.tendsto y).comp hF
  have hx := ((actualCoverCutoffMap S hS q₀ s degree k j index out psi hpsi hc hsub).continuous.tendsto x).comp hv
  have hsame : (fun n => EuclideanDerivatives.value (F (v n))) =
      fun n => actualCoverCutoffMap S hS q₀ s degree k j index out psi hpsi hc hsub (v n) := by
    funext n
    exact actualCoverCutoffH1_value S hS q₀ s degree k j hj index out psi hpsi hc hsub (v n)
  change Tendsto (fun n => EuclideanDerivatives.value (F (v n))) atTop _ at hy
  rw [hsame] at hy
  change _ = EuclideanDerivatives.value
    (actualCoverCutoffH1 S hS q₀ s degree k j hj index out psi hpsi hc hsub x)
  rw [actualCoverCutoffH1_value]
  exact tendsto_nhds_unique hy hx

theorem actualCoverCutoffH1Map_value (v : ActualSobolev S degree k) :
    EuclideanDerivatives.value
        (actualCoverCutoffH1Map S hS q₀ s degree k j hj index out psi hpsi hc hsub v) =
      actualCoverCutoffMap S hS q₀ s degree k j index out psi hpsi hc hsub v :=
  actualCoverCutoffH1_value S hS q₀ s degree k j hj index out psi hpsi hc hsub v

theorem actualCoverCutoff_restriction_isCompact (C : Set (Model 4)) (hC : IsCompact C) :
    IsCompactOperator
      (nativeLpSubsetRestriction C hC.measurableSet ∘L
        actualCoverCutoffMap S hS q₀ s degree k j index out psi hpsi hc hsub) := by
  have he : nativeLpSubsetRestriction C hC.measurableSet ∘L
      actualCoverCutoffMap S hS q₀ s degree k j index out psi hpsi hc hsub =
      nativeBesselLocalizedInclusion C hC ∘L
        actualCoverCutoffH1Map S hS q₀ s degree k j hj index out psi hpsi hc hsub := by
    apply ContinuousLinearMap.ext
    intro v
    change nativeLpSubsetRestriction C hC.measurableSet
      (actualCoverCutoffMap S hS q₀ s degree k j index out psi hpsi hc hsub v) =
      nativeLpSubsetRestriction C hC.measurableSet
        ((nativeBesselInclusion 1 0 (by norm_num)
          (actualCoverCutoffH1Map S hS q₀ s degree k j hj index out psi hpsi hc hsub v)).toLp)
    rw [nativeBesselInclusion_zero_value,actualCoverCutoffH1Map_value]
  rw [he]
  exact (nativeBesselLocalizedInclusion_isCompact C hC).comp_clm _

omit psi hpsi hc hsub in
/-- Local Rellich for the actual ORIGINAL completed coefficient on every
compact FULL cover patch. The map, its bound, compactness, and its literal
a.e. physical coefficient are all conclusions of the original geometry. -/
theorem actualCanonicalCoverScalar_compact_map (C : Set (Model 4)) (hC : IsCompact C)
    (hCU : C ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    ∃ L : ActualSobolev S degree k →L[ℝ] Lp ℂ 2 (nativeCompactSubsetVolume C),
      IsCompactOperator L ∧ ∀ v : ActualSobolev S degree k,
        (L v : C → ℂ) =ᵐ[nativeCompactSubsetVolume C]
          (fun z => (canonicalCoverScalarCoefficient S hS s degree k v j index out z.val : ℂ)) := by
  obtain ⟨psi,hpsi,hc,hsub,hone,_⟩ := nativeCompactCutoff_exists C
    (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) hC
    (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart) hCU
  refine ⟨nativeLpSubsetRestriction C hC.measurableSet ∘L
    actualCoverCutoffMap S hS q₀ s degree k j index out psi hpsi hc hsub,
    actualCoverCutoff_restriction_isCompact S hS q₀ s degree k j hj index out psi hpsi hc hsub C hC,?_⟩
  intro v
  have h := nativeLpSubsetRestriction_ae C hC.measurableSet
    (actualCoverCutoffMap S hS q₀ s degree k j index out psi hpsi hc hsub v)
  have h' := (ae_restrict_iff_subtype hC.measurableSet).mp
    (ae_restrict_of_ae (actualCoverCutoffMap_ae S hS q₀ s degree k j index out psi hpsi hc hsub v))
  filter_upwards [h,h'] with z hz hz'
  exact hz.trans (hz'.trans (by rw [actualCoverCutoffReal,hone z.val z.property,one_mul]))

#print axioms actualCoverCutoffH1Map_value
#print axioms actualCoverCutoff_restriction_isCompact
#print axioms actualCanonicalCoverScalar_compact_map

end KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverRellich
end
