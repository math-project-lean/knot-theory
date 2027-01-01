import KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The actual ordinary canonical coefficient, multiplied by a genuine
compact cutoff, is a bounded linear L2 map on the ORIGINAL completion. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualCanonicalChartCutoff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

variable (q : ASDGeometry.Complement S.completion) (degree k : ℕ) (j : Fin (k+1))
  (index : Fin (tensorRank degree j.val) → Fin 4)
  (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
  (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi)
  (hsub : tsupport psi ⊆ CovariantWeakSobolev.chartDomain AdjointModel (V := Fiber S.bundle) q)

def actualChartCutoffReal (v : ActualSobolev S degree k) (z : Model 4) : ℝ :=
  psi z * actualCanonicalChartScalar S hS q degree k j index out v z

include hpsi hc hsub in
theorem actualChartCutoffReal_memLp (v : ActualSobolev S degree k) :
    MemLp (actualChartCutoffReal S hS q degree k j index out psi v) 2 volume :=
  nativeLocallyL2_compact_mul_memLp
    (CovariantWeakSobolev.chartDomain AdjointModel (V := Fiber S.bundle) q)
    (actualCanonicalChartScalar S hS q degree k j index out v) psi
    (fun P hP hPU => actualCanonicalChartScalar_memLp S hS q degree k j index out P hP hPU v)
    (tsupport psi) hc hsub hpsi.continuous.continuousOn
    (fun _ hz => image_eq_zero_of_notMem_tsupport hz)

include hsub in
theorem actualChartCutoffReal_add_ae (v w : ActualSobolev S degree k) :
    actualChartCutoffReal S hS q degree k j index out psi (v+w) =ᵐ[volume]
      actualChartCutoffReal S hS q degree k j index out psi v +
        actualChartCutoffReal S hS q degree k j index out psi w := by
  filter_upwards [actualCanonicalChartScalar_add_ae S hS q degree k j index out v w] with z hz
  by_cases hzin : z ∈ tsupport psi
  · simp only [actualChartCutoffReal,Pi.add_apply,hz (hsub hzin),mul_add]
  · simp [actualChartCutoffReal,image_eq_zero_of_notMem_tsupport hzin]

include hsub in
theorem actualChartCutoffReal_smul_ae (c : ℝ) (v : ActualSobolev S degree k) :
    actualChartCutoffReal S hS q degree k j index out psi (c • v) =ᵐ[volume]
      c • actualChartCutoffReal S hS q degree k j index out psi v := by
  filter_upwards [actualCanonicalChartScalar_smul_ae S hS q degree k j index out c v] with z hz
  by_cases hzin : z ∈ tsupport psi
  · simp only [actualChartCutoffReal,Pi.smul_apply,hz (hsub hzin),smul_eq_mul]
    ring
  · simp [actualChartCutoffReal,image_eq_zero_of_notMem_tsupport hzin]

def actualChartCutoffLp (v : ActualSobolev S degree k) : Lp ℂ 2 (volume : Measure (Model 4)) :=
  (actualChartCutoffReal_memLp S hS q degree k j index out psi hpsi hc hsub v).ofReal.toLp
    (fun z => (actualChartCutoffReal S hS q degree k j index out psi v z : ℂ))

theorem actualChartCutoffLp_ae (v : ActualSobolev S degree k) :
    (actualChartCutoffLp S hS q degree k j index out psi hpsi hc hsub v : Model 4 → ℂ)
      =ᵐ[volume] (fun z => (actualChartCutoffReal S hS q degree k j index out psi v z : ℂ)) :=
  MemLp.coeFn_toLp _

def actualChartCutoffLinear : ActualSobolev S degree k →ₗ[ℝ]
    Lp ℂ 2 (volume : Measure (Model 4)) where
  toFun := actualChartCutoffLp S hS q degree k j index out psi hpsi hc hsub
  map_add' v w := by
    apply Lp.ext
    filter_upwards [actualChartCutoffLp_ae S hS q degree k j index out psi hpsi hc hsub (v+w),
      actualChartCutoffLp_ae S hS q degree k j index out psi hpsi hc hsub v,
      actualChartCutoffLp_ae S hS q degree k j index out psi hpsi hc hsub w,
      actualChartCutoffReal_add_ae S hS q degree k j index out psi hsub v w,
      Lp.coeFn_add (actualChartCutoffLp S hS q degree k j index out psi hpsi hc hsub v)
        (actualChartCutoffLp S hS q degree k j index out psi hpsi hc hsub w)]
      with z hvw hv hw hadd hlp
    simp only [Pi.add_apply] at hadd hlp
    rw [hvw,hlp,hv,hw,hadd,Complex.ofReal_add]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [actualChartCutoffLp_ae S hS q degree k j index out psi hpsi hc hsub (c • v),
      actualChartCutoffLp_ae S hS q degree k j index out psi hpsi hc hsub v,
      actualChartCutoffReal_smul_ae S hS q degree k j index out psi hsub c v,
      Lp.coeFn_smul c (actualChartCutoffLp S hS q degree k j index out psi hpsi hc hsub v)]
      with z hcv hv hsmul hlp
    simp only [Pi.smul_apply] at hsmul hlp
    simp only [RingHom.id_apply]
    rw [hcv,hlp,hv,hsmul]
    simp only [smul_eq_mul,Complex.ofReal_mul,Complex.real_smul]

theorem actualChartCutoffLinear_exists_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ActualSobolev S degree k,
      ‖actualChartCutoffLinear S hS q degree k j index out psi hpsi hc hsub v‖ ≤ C * ‖v‖ := by
  obtain ⟨B,hB⟩ := hpsi.continuous.bounded_above_of_compact_support hc
  let D : ℝ := max B 0
  have hD : 0 ≤ D := le_max_right _ _
  have hpsiB (z : Model 4) : ‖psi z‖ ≤ D := (hB z).trans (le_max_left _ _)
  obtain ⟨C,hC,hbound⟩ := actualCanonicalChartScalar_eLpNorm_bound
    S hS q degree k j index out (tsupport psi) hc hsub
  refine ⟨D * C.toReal,mul_nonneg hD ENNReal.toReal_nonneg,?_⟩
  intro v
  let f := actualCanonicalChartScalar S hS q degree k j index out v
  have hm := actualChartCutoffReal_memLp S hS q degree k j index out psi hpsi hc hsub v
  have he : eLpNorm (fun z => (actualChartCutoffReal S hS q degree k j index out psi v z : ℂ))
      2 volume ≤ ‖D‖ₑ * eLpNorm f 2 (volume.restrict (tsupport psi)) := by
    calc
      _ ≤ eLpNorm (D • (tsupport psi).indicator f) 2 volume := by
        apply eLpNorm_mono hm.ofReal.aestronglyMeasurable
        intro z
        by_cases hz : z ∈ tsupport psi
        · rw [Pi.smul_apply,norm_smul,Set.indicator_of_mem hz,Real.norm_of_nonneg hD]
          change ‖((psi z * f z : ℝ) : ℂ)‖ ≤ D * ‖f z‖
          rw [Complex.norm_real,norm_mul]
          exact mul_le_mul_of_nonneg_right (hpsiB z) (norm_nonneg _)
        · simp [actualChartCutoffReal,image_eq_zero_of_notMem_tsupport hz,Set.indicator_of_notMem hz]
      _ = _ := by rw [eLpNorm_const_smul,eLpNorm_indicator_eq_eLpNorm_restrict hc.measurableSet]
  have hg := he.trans (_root_.mul_le_mul_right (hbound v) ‖D‖ₑ)
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top enorm_ne_top (ENNReal.mul_ne_top hC (Lp.memLp (v.val j)).ne)) hg
  change ‖actualChartCutoffLp S hS q degree k j index out psi hpsi hc hsub v‖ ≤ _
  rw [actualChartCutoffLp,Lp.norm_toLp]
  calc
    _ ≤ (D * C.toReal) * ‖v.val j‖ := by
      simpa only [ENNReal.toReal_mul,toReal_enorm,Real.norm_of_nonneg hD,Lp.norm_def,mul_assoc] using hr
    _ ≤ (D * C.toReal) * ‖v‖ := mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v.val j)
      (mul_nonneg hD ENNReal.toReal_nonneg)

def actualChartCutoffMap : ActualSobolev S degree k →L[ℝ]
    Lp ℂ 2 (volume : Measure (Model 4)) :=
  (actualChartCutoffLinear S hS q degree k j index out psi hpsi hc hsub).mkContinuous
    (Classical.choose (actualChartCutoffLinear_exists_bound S hS q degree k j index out psi hpsi hc hsub))
    (Classical.choose_spec (actualChartCutoffLinear_exists_bound S hS q degree k j index out psi hpsi hc hsub)).2

theorem actualChartCutoffMap_ae (v : ActualSobolev S degree k) :
    (actualChartCutoffMap S hS q degree k j index out psi hpsi hc hsub v : Model 4 → ℂ)
      =ᵐ[volume] (fun z => (actualChartCutoffReal S hS q degree k j index out psi v z : ℂ)) :=
  actualChartCutoffLp_ae S hS q degree k j index out psi hpsi hc hsub v

#print axioms actualChartCutoffLinear_exists_bound
#print axioms actualChartCutoffMap_ae

end KnotHolonomy.ContractRevision20261029.ActualCanonicalChartCutoff
end
