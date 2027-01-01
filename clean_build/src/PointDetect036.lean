import WeakDivergence036
import LocalSmooth036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11900
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff RealInnerProductSpace Matrix
namespace Knot036.Harmonic
open Knot036.Chart
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261029
open ActualCoulombCoefficientLocalization
open ActualVariableCoulombWeakGain
open ActualFrozenCoulombWeakGain
open KnotHolonomy.ContractRevision20261030
open ActualAllFiniteLocalSmoothRepresentative
open ActualOrdinaryCoulombFiniteOrderGain
open ActualOffAxisCoulombLocalGain
open ActualCoulombCoordinateSymbol
open ActualLocalWeakPartialRegularity
open ActualOrdinaryCoulombWeakJetStep
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus
open ActualOrdinaryCoulombJetCommutation

theorem detect_zero {U : Set Plane} (hu : IsOpen U) (g : Plane → Fibre) (hg : ContinuousOn g U)
    (h : ∀ f : Plane → Fibre, TestIn U f → (∫ y in U, inner ℝ (g y) (f y)) = 0) :
    ∀ z ∈ U, g z = 0 := by
  intro z hz
  by_contra hne
  let a (y : Plane) : ℝ := inner ℝ (g y) (g z)
  have ha : ContinuousOn a U := hg.inner continuousOn_const
  have haz : 0 < a z := by
    change 0 < inner ℝ (g z) (g z)
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hne) 2
  have hNear : {y : Plane | y ∈ U ∧ 0 < a y} ∈ 𝓝 z :=
    (hu.eventually_mem hz).and
      ((ha.continuousAt (hu.mem_nhds hz)).tendsto.eventually (isOpen_Ioi.mem_nhds haz))
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let b : ContDiffBump z := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  have hSupp : tsupport (b : Plane → ℝ) ⊆ {y : Plane | y ∈ U ∧ 0 < a y} := by
    intro y hy
    rw [b.tsupport_eq] at hy
    exact hBall (Metric.closedBall_subset_ball (half_lt_self hε) hy)
  have hbu : tsupport (b : Plane → ℝ) ⊆ U := fun _ hy => (hSupp hy).1
  have hTest : TestIn U (fun y => b y • g z) :=
    packet_test (g z) b.contDiff b.hasCompactSupport hbu
  let F (y : Plane) : ℝ := b y * a y
  have hFsup : tsupport F ⊆ tsupport (b : Plane → ℝ) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra hy'
    exact hy (by simp only [F, image_eq_zero_of_notMem_tsupport hy', zero_mul])
  have hFcompact : HasCompactSupport F :=
    b.hasCompactSupport.of_isClosed_subset (isClosed_tsupport F) hFsup
  have hFcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ U
    · exact b.continuous.continuousAt.mul (ha.continuousAt (hu.mem_nhds hy))
    · have hOff : y ∉ tsupport F := fun hy' => hy (hbu (hFsup hy'))
      have hEvent : F =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport F).isOpen_compl.eventually_mem hOff] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      exact (continuousAt_const : ContinuousAt (fun _ : Plane => (0 : ℝ)) y).congr hEvent.symm
  have hFnonneg : 0 ≤ F := by
    intro y
    by_cases hy : y ∈ tsupport (b : Plane → ℝ)
    · exact mul_nonneg b.nonneg (hSupp hy).2.le
    · have hZero : F y = 0 := image_eq_zero_of_notMem_tsupport (fun hw => hy (hFsup hw))
      change (0:ℝ) ≤ F y
      rw [hZero]
  have hbz : b z = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hFz : F z ≠ 0 := by
    change b z * a z ≠ 0
    rw [hbz, one_mul]
    exact haz.ne'
  have hInt : (∫ y in U, F y) = 0 := by
    simpa only [F, a, real_inner_smul_right] using h (fun y => b y • g z) hTest
  have hWhole : (∫ y in U, F y) = ∫ y, F y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hy =>
      image_eq_zero_of_notMem_tsupport (fun hw => hy (hbu (hFsup hw))))
  have hPos : 0 < ∫ y, F y :=
    hFcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hFcompact hFnonneg hFz
  exact hPos.ne' (hWhole.symm.trans hInt)

#print axioms detect_zero

end Knot036.Harmonic
end
