import KnotHolonomy.ContractRevision20261029.ActualCanonicalChartCutoff
import KnotHolonomy.ContractRevision20261020.NativeWeakGraphLocalizedRellich
import Mathlib.Analysis.Normed.Operator.Banach

/-! Actual local Rellich maps on the ORIGINAL completed Sobolev domain.
The ordinary-chart weak derivative supplier proves that every genuine cutoff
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

namespace KnotHolonomy.ContractRevision20261029.ActualCanonicalChartRellich
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.ContractRevision20261020.NativeRellich
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartCutoff

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

variable (q : ASDGeometry.Complement S.completion)
  (degree k : ℕ) (j : Fin (k+1)) (hj : j.val+1 ≤ k)
  (index : Fin (tensorRank degree j.val) → Fin 4)
  (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
  (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi)
  (hsub : tsupport psi ⊆ CovariantWeakSobolev.chartDomain AdjointModel (V := Fiber S.bundle) q)

include hj

def actualChartCutoffH1 (v : ActualSobolev S degree k) : H^{1}(Model 4,ℂ) := by
  have hf := actualCanonicalChartScalar_localFourierSobolev S hS q degree k j index out v 1 hj
  simp only [Nat.cast_one] at hf
  have hm := actualChartCutoffReal_memLp S hS q degree k j index out psi hpsi hc hsub v
  exact (hf.2 psi hpsi hc hsub hm).toBesselPotentialSpace

theorem actualChartCutoffH1_value (v : ActualSobolev S degree k) :
    EuclideanDerivatives.value
        (actualChartCutoffH1 S hS q degree k j hj index out psi hpsi hc hsub v) =
      actualChartCutoffMap S hS q degree k j index out psi hpsi hc hsub v := by
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := ℂ) (μ := (volume : Measure (Model 4))) (p := 2))
  change (EuclideanDerivatives.value
    (actualChartCutoffH1 S hS q degree k j hj index out psi hpsi hc hsub v) :
      𝓢'(Model 4,ℂ)) =
    (actualChartCutoffMap S hS q degree k j index out psi hpsi hc hsub v :
      𝓢'(Model 4,ℂ))
  rw [EuclideanDerivatives.value_toDistribution]
  rfl

def actualChartCutoffH1Linear : ActualSobolev S degree k →ₗ[ℝ] H^{1}(Model 4,ℂ) where
  toFun := actualChartCutoffH1 S hS q degree k j hj index out psi hpsi hc hsub
  map_add' v w := by
    apply EuclideanDerivatives.value_injective
    rw [map_add,actualChartCutoffH1_value,actualChartCutoffH1_value,
      actualChartCutoffH1_value,map_add]
  map_smul' c v := by
    apply EuclideanDerivatives.value_injective
    simp only [RingHom.id_apply]
    change (EuclideanDerivatives.value.restrictScalars ℝ) _ =
      (EuclideanDerivatives.value.restrictScalars ℝ) (c • _)
    rw [map_smul]
    change EuclideanDerivatives.value _ = c • EuclideanDerivatives.value _
    rw [actualChartCutoffH1_value,actualChartCutoffH1_value,map_smul]

def actualChartCutoffH1Map : ActualSobolev S degree k →L[ℝ] H^{1}(Model 4,ℂ) := by
  letI : CompleteSpace (ActualSobolev S degree k) :=
    (revisedSobolevSubmodule_isClosed S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint degree k).completeSpace_coe
  let F := actualChartCutoffH1Linear S hS q degree k j hj index out psi hpsi hc hsub
  refine ⟨F,F.continuous_of_seq_closed_graph ?_⟩
  intro v x y hv hF
  apply EuclideanDerivatives.value_injective
  have hy := (EuclideanDerivatives.value.continuous.tendsto y).comp hF
  have hx := ((actualChartCutoffMap S hS q degree k j index out psi hpsi hc hsub).continuous.tendsto x).comp hv
  have hsame : (fun n => EuclideanDerivatives.value (F (v n))) =
      fun n => actualChartCutoffMap S hS q degree k j index out psi hpsi hc hsub (v n) := by
    funext n
    exact actualChartCutoffH1_value S hS q degree k j hj index out psi hpsi hc hsub (v n)
  change Tendsto (fun n => EuclideanDerivatives.value (F (v n))) atTop _ at hy
  rw [hsame] at hy
  change _ = EuclideanDerivatives.value
    (actualChartCutoffH1 S hS q degree k j hj index out psi hpsi hc hsub x)
  rw [actualChartCutoffH1_value]
  exact tendsto_nhds_unique hy hx

theorem actualChartCutoffH1Map_value (v : ActualSobolev S degree k) :
    EuclideanDerivatives.value
        (actualChartCutoffH1Map S hS q degree k j hj index out psi hpsi hc hsub v) =
      actualChartCutoffMap S hS q degree k j index out psi hpsi hc hsub v :=
  actualChartCutoffH1_value S hS q degree k j hj index out psi hpsi hc hsub v

theorem actualChartCutoff_restriction_isCompact (C : Set (Model 4)) (hC : IsCompact C) :
    IsCompactOperator
      (nativeLpSubsetRestriction C hC.measurableSet ∘L
        actualChartCutoffMap S hS q degree k j index out psi hpsi hc hsub) := by
  have he : nativeLpSubsetRestriction C hC.measurableSet ∘L
      actualChartCutoffMap S hS q degree k j index out psi hpsi hc hsub =
      nativeBesselLocalizedInclusion C hC ∘L
        actualChartCutoffH1Map S hS q degree k j hj index out psi hpsi hc hsub := by
    apply ContinuousLinearMap.ext
    intro v
    change nativeLpSubsetRestriction C hC.measurableSet
      (actualChartCutoffMap S hS q degree k j index out psi hpsi hc hsub v) =
      nativeLpSubsetRestriction C hC.measurableSet
        ((nativeBesselInclusion 1 0 (by norm_num)
          (actualChartCutoffH1Map S hS q degree k j hj index out psi hpsi hc hsub v)).toLp)
    rw [nativeBesselInclusion_zero_value,actualChartCutoffH1Map_value]
  rw [he]
  exact (nativeBesselLocalizedInclusion_isCompact C hC).comp_clm _

omit psi hpsi hc hsub in
/-- Local Rellich for the actual ORIGINAL completed coefficient on every
compact ordinary chart patch. The map, its bound, compactness, and its literal
a.e. physical coefficient are all conclusions of the original geometry. -/
theorem actualCanonicalChartScalar_compact_map (C : Set (Model 4)) (hC : IsCompact C)
    (hCU : C ⊆ CovariantWeakSobolev.chartDomain AdjointModel (V := Fiber S.bundle) q) :
    ∃ L : ActualSobolev S degree k →L[ℝ] Lp ℂ 2 (nativeCompactSubsetVolume C),
      IsCompactOperator L ∧ ∀ v : ActualSobolev S degree k,
        (L v : C → ℂ) =ᵐ[nativeCompactSubsetVolume C]
          (fun z => (actualCanonicalChartScalar S hS q degree k j index out v z.val : ℂ)) := by
  obtain ⟨psi,hpsi,hc,hsub,hone,_⟩ := nativeCompactCutoff_exists C
    (CovariantWeakSobolev.chartDomain AdjointModel (V := Fiber S.bundle) q) hC
    (nativeWeakChartDomain_isOpen AdjointModel (V := Fiber S.bundle) q) hCU
  refine ⟨nativeLpSubsetRestriction C hC.measurableSet ∘L
    actualChartCutoffMap S hS q degree k j index out psi hpsi hc hsub,
    actualChartCutoff_restriction_isCompact S hS q degree k j hj index out psi hpsi hc hsub C hC,?_⟩
  intro v
  have h := nativeLpSubsetRestriction_ae C hC.measurableSet
    (actualChartCutoffMap S hS q degree k j index out psi hpsi hc hsub v)
  have h' := (ae_restrict_iff_subtype hC.measurableSet).mp
    (ae_restrict_of_ae (actualChartCutoffMap_ae S hS q degree k j index out psi hpsi hc hsub v))
  filter_upwards [h,h'] with z hz hz'
  exact hz.trans (hz'.trans (by rw [actualChartCutoffReal,hone z.val z.property,one_mul]))

#print axioms actualChartCutoffH1Map_value
#print axioms actualChartCutoff_restriction_isCompact
#print axioms actualCanonicalChartScalar_compact_map

end KnotHolonomy.ContractRevision20261029.ActualCanonicalChartRellich
end
