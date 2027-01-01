import WeakLocalNul036
import PointDetect036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11900
open Set Filter Topology MeasureTheory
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


private theorem pde_rep_inner {U : Set Plane} {v : LocalL2} {g f : Plane → Fibre}
    (hg : representedHere U v g) (hf : TestIn U f) :
    inner ℝ v (bin f) = ∫ z in U, inner ℝ (g z) (f z) := by
  calc
    _ = ∫ z, inner ℝ (v z) ((bin f) z) := L2.inner_def _ _
    _ = ∫ z, inner ℝ (v z) (f z) :=
      integral_congr_ae (hf.rep.mono fun z hz => congrArg (inner ℝ (v z)) hz)
    _ = ∫ z in U, inner ℝ (v z) (f z) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hf.2.2 hm)), inner_zero_right]
    _ = _ := integral_congr_ae (hg.2.mono fun z hz =>
      congrArg (fun w : Fibre => inner ℝ w (f z)) hz)

private theorem pde_operate_smooth (U : Set Plane) (A : FirstMatrix) (B : ZeroMatrix)
    (hu : IsOpen U) (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U)
    (hB : ContDiffOn ℝ ∞ B U) (g : Plane → Fibre) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (operate A B g) U := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg.fderiv_of_isOpen hu (by simp)
  exact (hB.clm_apply hg).add (ContDiffOn.sum (fun j _ =>
    (hA j).clm_apply (hD.clm_apply contDiffOn_const)))

private theorem pde_cutoff {U : Set Plane} (hu : IsOpen U) {K : Set Plane}
    (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ b : Plane → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ U ∧
      ∀ z ∈ K, b =ᶠ[𝓝 z] (fun _ => 1) := by
  obtain ⟨δ, hδ, hδU⟩ := hk.exists_cthickening_subset_open hu hs
  obtain ⟨b, hb, _, hSupp, hOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) (s := Metric.thickening δ K) (t := Metric.cthickening (δ / 2) K)
    Metric.isOpen_thickening Metric.isClosed_cthickening
    (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  have hSb : tsupport b ⊆ Metric.cthickening δ K := by
    change closure (Function.support b) ⊆ Metric.cthickening δ K
    rw [hSupp]
    exact Metric.closure_thickening_subset_cthickening δ K
  refine ⟨b, hb, hk.cthickening.of_isClosed_subset (isClosed_tsupport b) hSb,
    hSb.trans hδU, ?_⟩
  intro z hz
  have hNear : z ∈ Metric.thickening (δ / 2) K :=
    Metric.self_subset_thickening (half_pos hδ) K hz
  exact Eventually.mono (Metric.isOpen_thickening.mem_nhds hNear) (fun y hy =>
    (hOne y).mp (Metric.thickening_subset_cthickening (δ / 2) K hy))

private theorem pde_cut_test {U : Set Plane} (hu : IsOpen U)
    {g : Plane → Fibre} (hg : ContDiffOn ℝ ∞ g U)
    {b : Plane → ℝ} (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b)
    (hs : tsupport b ⊆ U) :
    TestIn U (fun z => b z • g z) := by
  have hSupp : tsupport (fun z => b z • g z) ⊆ tsupport b := by
    apply closure_minimal _ (isClosed_tsupport b)
    intro z hz
    by_contra hout
    exact hz (by change b z • g z = 0; rw [image_eq_zero_of_notMem_tsupport hout, zero_smul])
  refine ⟨contDiff_iff_contDiffAt.mpr (fun z => ?_),
    hk.of_isClosed_subset (isClosed_tsupport _) hSupp, hSupp.trans hs⟩
  by_cases hz : z ∈ U
  · exact hb.contDiffAt.smul (hg.contDiffAt (hu.mem_nhds hz))
  · have hout : z ∉ tsupport b := fun hm => hz (hs hm)
    apply (contDiffAt_const (c := (0 : Fibre))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hout] with y hy
    change b y • g y = 0
    rw [show b y = 0 from hy, zero_smul]

private theorem pde_reverse_germ (A : FirstMatrix) (B : ZeroMatrix)
    {f g : Plane → Fibre} {z : Plane} (h : f =ᶠ[𝓝 z] g) :
    reverseOp A B f z = reverseOp A B g z := by
  have he (j : Fin 4) :
      (fun x => (A j x).adjoint (f x)) =ᶠ[𝓝 z] (fun x => (A j x).adjoint (g x)) :=
    h.mono fun x hx => congrArg (fun w : Fibre => (A j x).adjoint w) hx
  have hd (j : Fin 4) :
      fderiv ℝ (fun x => (A j x).adjoint (f x)) z =
        fderiv ℝ (fun x => (A j x).adjoint (g x)) z := (he j).fderiv_eq
  simp only [reverseOp, h.eq_of_nhds, hd]

theorem nul_dual (U : Set Plane) (A : FirstMatrix) (B : ZeroMatrix)
    (hu : IsOpen U) (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U)
    (hB : ContDiffOn ℝ ∞ B U) (v : LocalL2) (g : Plane → Fibre)
    (hg : representedHere U v g) (h : nul U A B v) :
    ∀ z ∈ U, reverseOp A B g z = 0 := by
  have hc : ContinuousOn (reverseOp A B g) U := by
    apply (pde_operate_smooth U (oppA A) (oppB A B) hu (oppA_smooth A U hu hA)
      (oppB_smooth A B U hu hA hB) g hg.1).continuousOn.congr
    exact fun z hz => reverse_apply A B U hu hA g hg.1 z hz
  apply detect_zero hu (reverseOp A B g) hc
  intro f hf
  obtain ⟨b, hb, hk, hs, hbOne⟩ := pde_cutoff hu hf.2.1 hf.2.2
  let G : Plane → Fibre := fun z => b z • g z
  have hG : TestIn U G := pde_cut_test hu hg.1 hb hk hs
  have hNear (z : Plane) (hz : z ∈ tsupport f) : G =ᶠ[𝓝 z] g := by
    filter_upwards [hbOne z hz] with y hy
    change b y • g y = g y
    rw [show b y = 1 from hy, one_smul]
  have hForward : TestIn U (operate A B f) := hf.forward A B hu hA hB
  calc
    _ = ∫ z in U, inner ℝ (f z) (reverseOp A B G z) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by
        dsimp only
        by_cases hz : z ∈ tsupport f
        · rw [pde_reverse_germ A B (hNear z hz)]
          exact real_inner_comm _ _
        · rw [image_eq_zero_of_notMem_tsupport hz, inner_zero_left, inner_zero_right])
    _ = ∫ z in U, inner ℝ (operate A B f z) (G z) :=
      (plane_adjoint A B f G U hu hA hB hf.1.contDiffOn hG.1 hG.2.1 hG.2.2).symm
    _ = ∫ z in U, inner ℝ (g z) (operate A B f z) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by
        dsimp only
        by_cases hz : z ∈ tsupport f
        · rw [(hNear z hz).eq_of_nhds]
          exact real_inner_comm _ _
        · have hzero : operate A B f z = 0 :=
            image_eq_zero_of_notMem_tsupport (fun hz' => hz (operate_support A B f hz'))
          rw [hzero, inner_zero_left, inner_zero_right])
    _ = inner ℝ v (bin (operate A B f)) := (pde_rep_inner hg hForward).symm
    _ = 0 := h f hf

theorem nul_primal (U : Set Plane) (A : FirstMatrix) (B : ZeroMatrix)
    (hu : IsOpen U) (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U)
    (hB : ContDiffOn ℝ ∞ B U) (v : LocalL2) (g : Plane → Fibre)
    (hg : representedHere U v g) (h : nul U (oppA A) (oppB A B) v) :
    ∀ z ∈ U, operate A B g z = 0 := by
  apply detect_zero hu (operate A B g) (pde_operate_smooth U A B hu hA hB g hg.1).continuousOn
  intro f hf
  have hF : TestIn U (operate (oppA A) (oppB A B) f) :=
    hf.forward (oppA A) (oppB A B) hu (oppA_smooth A U hu hA) (oppB_smooth A B U hu hA hB)
  calc
    _ = ∫ z in U, inner ℝ (g z) (reverseOp A B f z) :=
      plane_adjoint A B g f U hu hA hB hg.1 hf.1 hf.2.1 hf.2.2
    _ = ∫ z in U, inner ℝ (g z) (operate (oppA A) (oppB A B) f z) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hu.measurableSet] with z hz
      exact congrArg (inner ℝ (g z)) (reverse_apply A B U hu hA f hf.1.contDiffOn z hz)
    _ = inner ℝ v (bin (operate (oppA A) (oppB A B) f)) := (pde_rep_inner hg hF).symm
    _ = 0 := h f hf

#print axioms nul_dual
#print axioms nul_primal

end Knot036.Harmonic

end
