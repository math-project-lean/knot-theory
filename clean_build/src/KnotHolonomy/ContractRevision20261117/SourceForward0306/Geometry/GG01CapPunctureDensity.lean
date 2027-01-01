import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01FullCapDeckContinuity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube SourceActualCapLocalBaseRetraction
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceActualCapCyclicCover SourceCapLocalNativeLift
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

private def normalSeed (R : ℝ) : E2 := Complex.orthonormalBasisOneI.repr (R/2 : ℂ)
private theorem normalSeed_norm (R : ℝ) (hR : 0<R) : ‖normalSeed R‖=R/2 := by
  unfold normalSeed
  rw [Complex.orthonormalBasisOneI.repr.norm_map]
  simp [Complex.norm_real,abs_of_pos hR]

private def normalApproach (R : ℝ) (hR : 0<R) (k : ℕ) : ball (0:E2) R :=
  ⟨((1:ℝ)/((k:ℝ)+1)) • normalSeed R,by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0<(1:ℝ)/((k:ℝ)+1)),normalSeed_norm R hR]
    have hk : (1:ℝ)/((k:ℝ)+1)≤1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      norm_num
    have hh := mul_le_mul_of_nonneg_right hk (by linarith : 0≤R/2)
    linarith⟩

private theorem normalApproach_ne_zero (R : ℝ) (hR : 0<R) (k : ℕ) :
    (normalApproach R hR k).val≠0 := by
  apply smul_ne_zero (by positivity : (1:ℝ)/((k:ℝ)+1)≠0)
  intro hz
  have hh := normalSeed_norm R hR
  rw [hz,norm_zero] at hh
  linarith

private theorem normalApproach_tendsto (R : ℝ) (hR : 0<R) :
    Tendsto (normalApproach R hR) atTop (𝓝 (⟨0,mem_ball_self hR⟩ : ball (0:E2) R)) := by
  apply tendsto_subtype_rng.mpr
  have hs : Tendsto (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := hs.smul
    (tendsto_const_nhds : Tendsto (fun _ : ℕ=>normalSeed R) atTop (𝓝 (normalSeed R)))
  simpa [normalApproach] using h

theorem actualCapAxis_mem_closure_puncture (n : ℕ) (p : CapSurface x) :
    capBranchInclusion x d n p∈closure (range (capCoverInclusion x d n)) := by
  let R := capLocalNativeRadius x d
  have hR : 0<R := capLocalNativeRadius_pos x d
  let u := capContractibleChartPoint x d p
  have ht := (capFullChartMap_continuous x d n p).tendsto
    (u,⟨0,mem_ball_self hR⟩)
  have hp := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>u) atTop (𝓝 u)).prodMk
    (normalApproach_tendsto R hR)
  rw [← nhds_prod_eq] at hp
  have hg := ht.comp hp
  have hz : capFullChartMap x d n p (u,⟨0,mem_ball_self hR⟩)=capBranchInclusion x d n p :=
    capFullChartMap_axis x d n p u
  rw [hz] at hg
  apply mem_closure_of_tendsto hg
  filter_upwards [] with k
  let v := normalApproach R hR k
  have hv := normalApproach_ne_zero R hR k
  change capFullChartMap x d n p (u,v)∈range (capCoverInclusion x d n)
  unfold capFullChartMap
  rw [dif_neg hv]
  exact mem_range_self _

theorem actualCapPuncture_denseRange (n : ℕ) : DenseRange (capCoverInclusion x d n) := by
  intro e
  cases e with
  | inl a => exact subset_closure (mem_range_self a)
  | inr p => exact actualCapAxis_mem_closure_puncture x d n p

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualCapAxis_mem_closure_puncture
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualCapPuncture_denseRange
