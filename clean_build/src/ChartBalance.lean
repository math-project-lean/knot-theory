import FastBound
import GeometryLocalizationFrames
import P053E29ClosedMeasure
import P053E28Compact

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 390000
set_option maxRecDepth 11500

open Set Function Filter MeasureTheory Topology
open scoped Topology BigOperators ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open P053E28 P038.Cutoffs

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle) (hn : 0 < n)

local notation "X" => ActualTwoCapAttachment x d S.completion
local instance : TopologicalSpace X := Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space X := actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace X := actualTwoCapAttachment_compactSpace x d S.completion
local instance : MeasurableSpace X := borel _
local instance : BorelSpace X := ⟨rfl⟩

variable (Q : P026OriginalContext.C0 x d n S hn anchor)
local notation "A" => Q.D7.native
local notation "K" => (Set.univ : Set X)
local notation "hK" => (isCompact_univ : IsCompact (K))
local notation "I" => P053E28.CompactAtlasIndex (A) (K) (hK)
local notation "i" a:arg => (GG39bNativeLocallyFinite.closures (A) (K) (hK)).chart a
local notation "χ" a:arg => P053E28.compactAtlasNativeChi (A) (K) (hK) a
local notation "χ₀" a:arg => P053E28.compactAtlasChi (A) (K) (hK) a
local notation "ρ" => Analytic.W04.originalDensity x d n S anchor hn Q


private theorem chi_continuous (a : (I)) : Continuous (χ₀ a) := by
  rw [continuous_def]
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨j, z, hz, rfl⟩ := (A).covers p
  let W := (A).domain j ∩ ((χ₀ a) ∘ (A).projection j) ⁻¹' U
  have hSmooth := P053E28.compactAtlasChi_smooth (A) (K) (hK) Q.D7.laws.lift_complete a j
  have hW : IsOpen W := (continuousOn_open_iff ((A).domain_open j)).mp hSmooth.continuousOn U hU
  have hImage : IsOpen ((A).projection j '' W) := (A).projection_open j W hW inter_subset_left
  have hzW : z ∈ W := ⟨hz, hp⟩
  refine mem_of_superset (hImage.mem_nhds (mem_image_of_mem ((A).projection j) hzW)) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hy.2


private theorem chart_integral (E : X → ℝ) (hc : Continuous E) (a : (I)) :
    (∫ z in (A).domain (i a), (χ a) z ^ 2 * ((ρ) (i a) z * E ((A).projection (i a) z))) =
      ∫ p, (χ₀ a) p ^ 2 * E p ∂Q.mu := by
  let j := i a
  let F : X → ℝ := fun p => (χ₀ a) p ^ 2 * E p
  have hF : Continuous F := ((chi_continuous x d n S anchor hn Q a).pow 2).mul hc
  have hSupport : ∀ p ∉ (A).projection j '' (A).domain j, F p = 0 := by
    intro p hp
    have hZero : (χ₀ a) p = 0 := by
      by_contra hnz
      obtain ⟨z, hz, hzp⟩ := P053E28.compactAtlasChi_support (A) (K) (hK) a
        (subset_tsupport (χ₀ a) hnz)
      have hz' := (P053E28.compactAtlasCutoffs (A) (K) (hK) a).inner.carrier_subset hz
      exact hp ⟨z, hz', hzp⟩
    simp only [F, hZero, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hRestrict : (∫ p, F p ∂Q.mu) = ∫ p in (A).projection j '' (A).domain j, F p ∂Q.mu := by
    rw [← setIntegral_univ (f := F) (μ := Q.mu)]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
      (subset_univ _) (fun p hp => hSupport p hp.2)
  have hr : ContinuousOn ((ρ) j) ((A).domain j) :=
    (P038Geometry.originalDensity_smooth x d n S anchor hn Q j).continuousOn
  have hr₀ : ∀ z ∈ (A).domain j, 0 ≤ (ρ) j z := by
    intro z hz
    exact (P038Geometry.originalDensity_pos x d n S anchor hn Q j z hz).le
  have hMap : Measure.map ((A).projection j)
      (P053.NativeChartMeasure.coordinateMeasure (A) j ((ρ) j)) =
        Q.mu.restrict ((A).projection j '' (A).domain j) := by
    k036_done P038Geometry.originalFullChart_measure x d n S anchor hn Q j
  have hTransport := P053.NativeChartMeasure.integral_of_pushforward (A) j Q.mu ((ρ) j)
    hr hr₀ hMap F hF
  refine Eq.trans ?_ (hTransport.symm.trans hRestrict.symm)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ((A).domain_open j).measurableSet] with z hz
  have hChi := P053E28.compactAtlasNativeChi_readback (A) (K) (hK) a z hz
  change (χ a) z ^ 2 * ((ρ) j z * E ((A).projection j z)) =
    (ρ) j z * ((χ₀ a) ((A).projection j z) ^ 2 * E ((A).projection j z))
  rw [hChi, ← mul_assoc, mul_comm ((χ₀ a) ((A).projection j z) ^ 2) ((ρ) j z), mul_assoc]


theorem chart_balance (E : X → ℝ) (hc : Continuous E) (he : ∀ p, 0 ≤ E p)
    (hi : Integrable E Q.mu) :
    (∑ a : (I), ∫ z in (A).domain (i a), (χ a) z ^ 2 * ((ρ) (i a) z * E ((A).projection (i a) z))) =
      ∫ p, E p ∂Q.mu := by
  let F (a : (I)) (p : X) : ℝ := (χ₀ a) p ^ 2 * E p
  have hInt (a : (I)) : Integrable (F a) Q.mu := by
    have hCont : Continuous (F a) := ((chi_continuous x d n S anchor hn Q a).pow 2).mul hc
    refine hi.mono' hCont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have hChi := P053E28.compactAtlasChi_range (A) (K) (hK) a p
    change ‖(χ₀ a) p ^ 2 * E p‖ ≤ E p
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (he p))]
    have hSq : (χ₀ a) p ^ 2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ hChi.1 zero_le_one).mpr hChi.2
    exact (mul_le_mul_of_nonneg_right hSq (he p)).trans_eq (one_mul _)
  calc
    _ = ∑ a : (I), ∫ p, F a p ∂Q.mu := by
      apply Finset.sum_congr rfl
      intro a _
      exact chart_integral x d n S anchor hn Q E hc a
    _ = ∫ p, ∑ a : (I), F a p ∂Q.mu :=
      (integral_finsetSum Finset.univ (fun a _ => hInt a)).symm
    _ = ∫ p, E p ∂Q.mu := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        simp only [F, ← Finset.sum_mul, P053E28.compactAtlasChi_square_sum (A) (K) (hK) p (mem_univ p),
          one_mul]

#print axioms chart_balance


end Knot036.Chart
end
