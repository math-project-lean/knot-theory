import KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

set_option synthInstance.maxHeartbeats 1000000

set_option maxHeartbeats 8000000

/-! Every actual smooth compact cutoff of a SAME canonical cover jet
defines a bounded map into its genuine Euclidean complex L2 class. The
complexification only supports the existing Fourier library; its value
is proved to be the original real coefficient at every almost-everywhere
step. The original global Sobolev domain is unchanged. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverCutoff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

local instance coverTensorNormedGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

local instance coverTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

variable (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (degree k : ℕ) (j : Fin (k+1))
  (index : Fin (tensorRank degree j.val) → Fin 4)
  (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
  (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi)
  (hsub : tsupport psi ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)

def actualCoverCutoffReal (v : ActualSobolev S degree k) (z : Model 4) : ℝ :=
  psi z * canonicalCoverScalarCoefficient S hS s degree k v j index out z

include q₀ hpsi hc hsub in
theorem actualCoverCutoffReal_memLp (v : ActualSobolev S degree k) :
    MemLp (actualCoverCutoffReal S hS s degree k j index out psi v) 2 volume :=
  nativeLocallyL2_compact_mul_memLp
    (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (canonicalCoverScalarCoefficient S hS s degree k v j index out) psi
    (originalSobolev_canonicalCoverScalar_locallyL2 S hS q₀ s degree k v j index out)
    (tsupport psi) hc hsub hpsi.continuous.continuousOn
    (fun z hz => image_eq_zero_of_notMem_tsupport hz)

include q₀ hc hsub in
theorem actualCoverCutoffReal_add_ae (v w : ActualSobolev S degree k) :
    actualCoverCutoffReal S hS s degree k j index out psi (v+w) =ᵐ[volume]
      actualCoverCutoffReal S hS s degree k j index out psi v +
        actualCoverCutoffReal S hS s degree k j index out psi w := by
  have ha := canonicalCoverTensor_add_ae S hS q₀ s (tsupport psi) hc hsub degree k j v w
  have ha' := (ae_restrict_iff' hc.measurableSet).mp ha
  filter_upwards [ha'] with z hz
  by_cases hzin : z ∈ tsupport psi
  · let L := nativeModelScalarTensorProjection
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis index out
    change psi z * L (canonicalCoverTensor S hS s degree k (v+w) j z) =
      psi z * L (canonicalCoverTensor S hS s degree k v j z) +
        psi z * L (canonicalCoverTensor S hS s degree k w j z)
    rw [hz hzin,Pi.add_apply,map_add,mul_add]
  · simp only [actualCoverCutoffReal,image_eq_zero_of_notMem_tsupport hzin,
      zero_mul,Pi.add_apply,add_zero]

include q₀ hc hsub in
theorem actualCoverCutoffReal_smul_ae (c : ℝ) (v : ActualSobolev S degree k) :
    actualCoverCutoffReal S hS s degree k j index out psi (c • v) =ᵐ[volume]
      c • actualCoverCutoffReal S hS s degree k j index out psi v := by
  have ha := canonicalCoverTensor_smul_ae S hS q₀ s (tsupport psi) hc hsub degree k j c v
  have ha' := (ae_restrict_iff' hc.measurableSet).mp ha
  filter_upwards [ha'] with z hz
  by_cases hzin : z ∈ tsupport psi
  · let L := nativeModelScalarTensorProjection
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis index out
    change psi z * L (canonicalCoverTensor S hS s degree k (c • v) j z) =
      c * (psi z * L (canonicalCoverTensor S hS s degree k v j z))
    rw [hz hzin,Pi.smul_apply,map_smul]
    simp only [smul_eq_mul]
    ring
  · simp only [actualCoverCutoffReal,image_eq_zero_of_notMem_tsupport hzin,
      zero_mul,Pi.smul_apply,smul_zero]

def actualCoverCutoffLp (v : ActualSobolev S degree k) : Lp ℂ 2 (volume : Measure (Model 4)) :=
  (actualCoverCutoffReal_memLp S hS q₀ s degree k j index out psi hpsi hc hsub v).ofReal.toLp
    (fun z => (actualCoverCutoffReal S hS s degree k j index out psi v z : ℂ))

theorem actualCoverCutoffLp_ae (v : ActualSobolev S degree k) :
    (actualCoverCutoffLp S hS q₀ s degree k j index out psi hpsi hc hsub v : Model 4 → ℂ)
      =ᵐ[volume] (fun z => (actualCoverCutoffReal S hS s degree k j index out psi v z : ℂ)) :=
  MemLp.coeFn_toLp _

def actualCoverCutoffLinear : ActualSobolev S degree k →ₗ[ℝ]
    Lp ℂ 2 (volume : Measure (Model 4)) where
  toFun := actualCoverCutoffLp S hS q₀ s degree k j index out psi hpsi hc hsub
  map_add' v w := by
    apply Lp.ext
    filter_upwards [actualCoverCutoffLp_ae S hS q₀ s degree k j index out psi hpsi hc hsub (v+w),
      actualCoverCutoffLp_ae S hS q₀ s degree k j index out psi hpsi hc hsub v,
      actualCoverCutoffLp_ae S hS q₀ s degree k j index out psi hpsi hc hsub w,
      actualCoverCutoffReal_add_ae S hS q₀ s degree k j index out psi hc hsub v w,
      Lp.coeFn_add (actualCoverCutoffLp S hS q₀ s degree k j index out psi hpsi hc hsub v)
        (actualCoverCutoffLp S hS q₀ s degree k j index out psi hpsi hc hsub w)]
      with z hvw hv hw hadd hlp
    simp only [Pi.add_apply] at hadd hlp
    rw [hvw,hlp,hv,hw,hadd,Complex.ofReal_add]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [actualCoverCutoffLp_ae S hS q₀ s degree k j index out psi hpsi hc hsub (c • v),
      actualCoverCutoffLp_ae S hS q₀ s degree k j index out psi hpsi hc hsub v,
      actualCoverCutoffReal_smul_ae S hS q₀ s degree k j index out psi hc hsub c v,
      Lp.coeFn_smul c (actualCoverCutoffLp S hS q₀ s degree k j index out psi hpsi hc hsub v)]
      with z hcv hv hsmul hlp
    simp only [Pi.smul_apply] at hsmul hlp
    simp only [RingHom.id_apply]
    rw [hcv,hlp,hv,hsmul]
    simp only [smul_eq_mul,Complex.ofReal_mul,Complex.real_smul]

theorem actualCoverCutoffLinear_exists_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ActualSobolev S degree k,
      ‖actualCoverCutoffLinear S hS q₀ s degree k j index out psi hpsi hc hsub v‖ ≤ C * ‖v‖ := by
  obtain ⟨B,hB⟩ := hpsi.continuous.bounded_above_of_compact_support hc
  let D : ℝ := max B 0
  have hD : 0 ≤ D := le_max_right _ _
  have hpsiB (z : Model 4) : ‖psi z‖ ≤ D := (hB z).trans (le_max_left _ _)
  let L := nativeModelScalarTensorProjection
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis index out
  let T := actualCoverJetLinear S hS q₀ s (tsupport psi) hc hsub degree k j
  obtain ⟨C,hC,hTbound⟩ := actualCoverJetLinear_exists_bound S hS q₀ s
    (tsupport psi) hc hsub degree k j
  refine ⟨(D * ‖L‖) * C,mul_nonneg (mul_nonneg hD (ContinuousLinearMap.opNorm_nonneg L)) hC,?_⟩
  intro v
  let F := canonicalCoverTensor S hS s degree k v j
  have hm := actualCoverCutoffReal_memLp S hS q₀ s degree k j index out psi hpsi hc hsub v
  have he : eLpNorm (fun z => (actualCoverCutoffReal S hS s degree k j index out psi v z : ℂ))
      2 volume ≤ ‖D * ‖L‖‖ₑ * eLpNorm F 2 (volume.restrict (tsupport psi)) := by
    calc
      _ ≤ eLpNorm ((D * ‖L‖) • (tsupport psi).indicator F) 2 volume := by
        apply eLpNorm_mono hm.ofReal.aestronglyMeasurable
        intro z
        by_cases hz : z ∈ tsupport psi
        · rw [Pi.smul_apply,norm_smul,Set.indicator_of_mem hz,
            Real.norm_of_nonneg (mul_nonneg hD (ContinuousLinearMap.opNorm_nonneg L))]
          change ‖((psi z * L (F z) : ℝ) : ℂ)‖ ≤ (D * ‖L‖) * ‖F z‖
          rw [Complex.norm_real,norm_mul]
          exact (mul_le_mul (hpsiB z) (L.le_opNorm (F z)) (norm_nonneg _) hD).trans_eq
            (mul_assoc _ _ _).symm
        · simp [actualCoverCutoffReal,image_eq_zero_of_notMem_tsupport hz,
            Set.indicator_of_notMem hz]
      _ = _ := by rw [eLpNorm_const_smul,eLpNorm_indicator_eq_eLpNorm_restrict hc.measurableSet]
  have hnorm : ‖actualCoverCutoffLinear S hS q₀ s degree k j index out psi hpsi hc hsub v‖ ≤
      (D * ‖L‖) * ‖T v‖ := by
    change ‖actualCoverCutoffLp S hS q₀ s degree k j index out psi hpsi hc hsub v‖ ≤ _
    rw [actualCoverCutoffLp,Lp.norm_toLp]
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top enorm_ne_top (canonicalCoverTensor_memLp S hS q₀ s
        (tsupport psi) hc hsub degree k v j).ne) he
    have hT : ‖T v‖ = (eLpNorm F 2 (volume.restrict (tsupport psi))).toReal := by
      change ‖actualCoverJetLp S hS q₀ s (tsupport psi) hc hsub degree k j v‖ = _
      rw [actualCoverJetLp,Lp.norm_toLp]
    simpa only [ENNReal.toReal_mul,toReal_enorm,
      Real.norm_of_nonneg (mul_nonneg hD (ContinuousLinearMap.opNorm_nonneg L)),hT] using hr
  exact hnorm.trans ((mul_le_mul_of_nonneg_left (hTbound v)
    (mul_nonneg hD (ContinuousLinearMap.opNorm_nonneg L))).trans_eq (mul_assoc _ _ _).symm)

def actualCoverCutoffMap : ActualSobolev S degree k →L[ℝ]
    Lp ℂ 2 (volume : Measure (Model 4)) :=
  (actualCoverCutoffLinear S hS q₀ s degree k j index out psi hpsi hc hsub).mkContinuous
    (Classical.choose (actualCoverCutoffLinear_exists_bound S hS q₀ s degree k j index out psi hpsi hc hsub))
    (Classical.choose_spec (actualCoverCutoffLinear_exists_bound S hS q₀ s degree k j index out psi hpsi hc hsub)).2

theorem actualCoverCutoffMap_ae (v : ActualSobolev S degree k) :
    (actualCoverCutoffMap S hS q₀ s degree k j index out psi hpsi hc hsub v : Model 4 → ℂ)
      =ᵐ[volume] (fun z => (actualCoverCutoffReal S hS s degree k j index out psi v z : ℂ)) :=
  actualCoverCutoffLp_ae S hS q₀ s degree k j index out psi hpsi hc hsub v

#print axioms actualCoverCutoffLinear_exists_bound
#print axioms actualCoverCutoffMap_ae

end KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverCutoff
end
