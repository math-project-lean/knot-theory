import SC25CalibrationCoefficient

/-! One actual compactly supported top form of strictly positive original
trace exists in every neighborhood of each original interior point. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open Set Function Manifold Topology Filter MeasureTheory
open scoped ContDiff Manifold Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry

/-- A positive value of a nonnegative continuous integrable coefficient
at an interior point gives a strictly positive real part of the integral. -/
theorem integral_re_pos_of_center (s : Set E4) (hs : MeasurableSet s)
    (z : E4) (hz : s ∈ 𝓝 z) (f : E4 → ℂ) (hf : IntegrableOn f s)
    (hc : ContinuousWithinAt f s z)
    (hnn : ∀ y ∈ s, 0 ≤ (f y).re) (hpos : 0 < (f z).re) :
    0 < (∫ y in s, f y).re := by
  have hr : ContinuousAt (fun y => (f y).re) z :=
    Filter.Tendsto.comp Complex.continuous_re.continuousAt (hc.continuousAt hz)
  have hP : {y | 0 < (f y).re} ∈ 𝓝 z :=
    hr.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos)
  obtain ⟨W, hWsub, hWopen, hzW⟩ := mem_nhds_iff.mp (inter_mem hz hP)
  have hWs : W ⊆ s := hWsub.trans inter_subset_left
  have hWsupport : W ⊆ support (fun y => (f y).re) := by
    intro y hy
    exact ne_of_gt (hWsub hy).2
  have hWpos : 0 < (volume.restrict s) W := by
    rw [Measure.restrict_apply hWopen.measurableSet, inter_eq_left.mpr hWs]
    exact hWopen.measure_pos volume ⟨z, hzW⟩
  have hsupport : 0 < (volume.restrict s) (support (fun y => (f y).re)) :=
    hWpos.trans_le (measure_mono hWsupport)
  have hnnAE : 0 ≤ᵐ[volume.restrict s] (fun y => (f y).re) := by
    filter_upwards [ae_restrict_mem hs] with y hy
    exact hnn y hy
  have hi := (integral_pos_iff_support_of_nonneg_ae hnnAE hf.re).mpr hsupport
  have hre : (∫ y in s, (f y).re) = (∫ y in s, f y).re := integral_re hf
  rwa [hre] at hi

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledCompact SourceCapFilledHausdorff
open SC01 SC09

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "IF" => 𝓡∂ 4
local instance : T2Space Fc := capFilled_t2Space x d n
local instance : ∀ k, AddCommGroup (OmegaF x d n hn k : Type) := filledGroups x d n hn
local instance : ∀ k, Module ℂ (OmegaF x d n hn k : Type) := filledMods x d n hn

/-- The calibration can be chosen inside any prescribed neighborhood,
so in particular strictly inside a smaller closed interior chart cube. -/
theorem exists_supported_topForm_trace_pos (p : Fc)
    (hp : p ∉ GC01.actualBoundary x d n hn) (U : Set Fc) (hU : U ∈ 𝓝 p) :
    letI := capFilledChartedSpace x d n hn
    ∃ (a : OmegaF x d n hn 4) (K : Set Fc),
      IsCompact K ∧ K ⊆ U ∧ K ⊆ (extChartAt IF p).source ∧
      (∀ y ∉ K, a.val y = 0) ∧ 0 < (actualTF x d n hn a).re := by
  classical
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capFilled_compactSpace x d n hn
  let e := extChartAt IF p
  let z := e p
  have hps : p ∈ e.source := mem_extChartAt_source p
  have hz : z ∈ e.target := e.map_source hps
  have hsrc : e.source ∈ 𝓝 p := (isOpen_extChartAt_source p).mem_nhds hps
  have htar : e.target ∈ 𝓝 z := interior_chart_target_nhds x d n hn p hp
  obtain ⟨f, _, _⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IF) p).mem_iff.mp
    (show (univ : Set Fc) ∈ 𝓝 p from univ_mem)
  let a₀ := calibratedChartForm x d n hn p f
  let c₀ := filledSignedCoefficient x d n hn p a₀
  have hc₀ : ContinuousAt c₀ z :=
    (signedCoefficient_continuousOn x d n hn p a₀ z hz).continuousAt htar
  have hcenter₀ : c₀ z = 1 := calibratedChartForm_coefficient_center x d n hn p f
  have hr₀ : ContinuousAt (fun v => (c₀ v).re) z :=
    Filter.Tendsto.comp Complex.continuous_re.continuousAt hc₀
  have hP : {v | 0 < (c₀ v).re} ∈ 𝓝 z :=
    hr₀.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by rw [hcenter₀]; norm_num))
  have he : ContinuousAt e p :=
    (contMDiffOn_extChartAt (I := IF) (x := p) (n := ∞)).continuousOn.continuousAt
      (by simpa only [e, extChartAt_source] using hsrc)
  obtain ⟨g, _, hg⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IF) p).mem_iff.mp
    (inter_mem (inter_mem hU hsrc) (he.preimage_mem_nhds hP))
  let K := tsupport (g : Fc → ℝ)
  let a := smoothWeight IF 4 g g.contMDiff a₀
  have hK : IsCompact K := g.hasCompactSupport
  have hKU : K ⊆ U := fun y hy => (hg hy).1.1
  have hKS : K ⊆ e.source := fun y hy => (hg hy).1.2
  have hzero : ∀ y ∉ K, a.val y = 0 := by
    intro y hy
    exact pointWeight_zero_off_support IF 4 g a₀.val y hy
  have hcoef (v : E4) : filledSignedCoefficient x d n hn p a v =
      g (e.symm v) • c₀ v := signedCoefficient_smoothWeight x d n hn p g g.contMDiff a₀ v
  have hI : IntegrableOn (filledSignedCoefficient x d n hn p a) e.target := by
    have heq : filledSignedCoefficient x d n hn p a =
        filledWeightedCoefficient x d n hn p g a₀ := by
      funext v
      exact signedCoefficient_smoothWeight x d n hn p g g.contMDiff a₀ v
    rw [heq]
    exact filledWeighted_integrable x d n hn p g g.continuous hKS a₀
  have hcenter : filledSignedCoefficient x d n hn p a z = 1 := by
    rw [hcoef, e.left_inv hps, g.eq_one, one_smul, hcenter₀]
  have hnn (v : E4) (hv : v ∈ e.target) :
      0 ≤ (filledSignedCoefficient x d n hn p a v).re := by
    rw [hcoef]
    by_cases hg0 : g (e.symm v) = 0
    · rw [hg0, zero_smul]; simp
    · have ht : e.symm v ∈ K := subset_tsupport _ hg0
      have hpos : 0 < (c₀ (e (e.symm v))).re := (hg ht).2
      rw [e.right_inv hv] at hpos
      simpa only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] using mul_nonneg (show 0 ≤ g (e.symm v) from g.nonneg) hpos.le
  refine ⟨a, K, hK, hKU, hKS, hzero, ?_⟩
  rw [actualTF_supported_chart x d n hn p a K hK hKS hzero]
  apply integral_re_pos_of_center e.target (filled_extendedTarget_measurable x d n hn p)
    z htar _ hI (signedCoefficient_continuousOn x d n hn p a z hz) hnn
  rw [hcenter]
  norm_num
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
