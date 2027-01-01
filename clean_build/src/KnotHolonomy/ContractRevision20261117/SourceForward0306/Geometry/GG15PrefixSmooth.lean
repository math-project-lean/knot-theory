import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15PrefixDirections

/- Actual GG15 production starting point, not GG15 completion. This constructs
the native sequential candidate and consumes its actual original-B stage ODE.
Zero curvature, commuting the remaining derivatives, and all-direction
parallelism are NOT assumed or asserted here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance prefixSmoothEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance prefixSmoothEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


set_option maxHeartbeats 100000 in
theorem prefixClock_norm_le (a : Fin 4 → ℝ) (m : ℕ) :
    ‖prefixClock a m‖ ≤ ‖a‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
  intro i
  rw [prefixClock_apply]
  split_ifs
  · exact norm_le_pi_norm a i
  · simpa only [norm_zero] using norm_nonneg a

#print axioms prefixClock_norm_le

set_option maxHeartbeats 100000 in
theorem prefixClock_mem {δ : ℝ} {a : Fin 4 → ℝ}
    (ha : a ∈ fixedClockBox δ) (m : ℕ) : prefixClock a m ∈ fixedClockBox δ := by
  have hn : ‖a‖ < δ := by simpa only [fixedClockBox,Metric.mem_ball,dist_zero_right] using ha
  have h := lt_of_le_of_lt (prefixClock_norm_le a m) hn
  simpa only [fixedClockBox,Metric.mem_ball,dist_zero_right] using h

#print axioms prefixClock_mem

set_option maxHeartbeats 100000 in
theorem prefixClock_smooth (m : ℕ) : ContDiff ℝ ∞ (fun a : Fin 4 → ℝ => prefixClock a m) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i.val < m
  · simpa only [prefixClock,if_pos hi] using (contDiff_apply ℝ ℝ i)
  · simpa only [prefixClock,if_neg hi] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin 4 → ℝ => (0 : ℝ)))

#print axioms prefixClock_smooth

/- All four intermediate native production stages inherit joint smoothness
from the constructed GG14 family on the SAME radius, not an assumed frame. -/
set_option maxHeartbeats 200000 in
theorem actual_prefix_frame_joint_smooth
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (m : ℕ) :
    ContDiffOn ℝ ∞ (fun aQ : (Fin 4 → ℝ) × ActualModelEnd =>
      prefixFrame S hS p z aQ.2 m aQ.1)
      (fixedClockBox (GG14Data.ofActual S hS p z hz).clockRadius ×ˢ Set.univ) := by
  let D := GG14Data.ofActual S hS p z hz
  have hg : ContDiff ℝ ∞ (fun aQ : (Fin 4 → ℝ) × ActualModelEnd =>
      (prefixClock aQ.1 m,aQ.2)) :=
    ((prefixClock_smooth m).comp contDiff_fst).prodMk contDiff_snd
  have h := D.clock_smooth.comp hg.contDiffOn
    (fun (aQ : (Fin 4 → ℝ) × ActualModelEnd)
      (haQ : aQ ∈ fixedClockBox D.clockRadius ×ˢ (Set.univ : Set ActualModelEnd)) =>
        ⟨prefixClock_mem haQ.1 m,Set.mem_univ _⟩)
  exact h

#print axioms actual_prefix_frame_joint_smooth

def nativePrefixFrame (Q : ActualModelEnd) (m : ℕ) (x : Model 4) : ActualModelEnd :=
  prefixFrame S hS p z Q m ((nativeClockHomeomorph z).symm x)

set_option maxHeartbeats 200000 in
theorem actual_nativePrefixFrame_smooth
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (Q : ActualModelEnd) (m : ℕ) :
    ContDiffOn ℝ ∞ (nativePrefixFrame S hS p z Q m)
      (fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius) := by
  have hg : ContDiff ℝ ∞ (fun x : Model 4 => ((nativeClockHomeomorph z).symm x,Q)) :=
    (nativeClockInverse_smooth z).prodMk contDiff_const
  have h := (actual_prefix_frame_joint_smooth S hS p z hz m).comp hg.contDiffOn
    (fun (x : Model 4)
      (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius) =>
        ⟨fixedNativeBox_inverse_mem hx,Set.mem_univ _⟩)
  exact h

theorem prefixClock_four (a : Fin 4 → ℝ) : prefixClock a 4 = a := by
  funext i
  simp only [prefixClock_apply, i.isLt,if_true]

theorem nativePrefixFrame_four (Q : ActualModelEnd) (x : Model 4) :
    nativePrefixFrame S hS p z Q 4 x = nativeFourCoordinateFrame S hS p z (x,Q) := by
  simp only [nativePrefixFrame,prefixFrame,prefixClock_four,nativeFourCoordinateFrame]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_prefix_frame_joint_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_nativePrefixFrame_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.nativePrefixFrame_four
