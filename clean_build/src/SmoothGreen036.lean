import PointPDE036
import SmoothLoad036
import SmoothHarmonic036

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

variable {U : Set Plane} {A : FirstMatrix} {B : ZeroMatrix} {R : Plane → Frame4}

private theorem green_rep_inner {v : LocalL2} {g t : Plane → Fibre}
    (hg : representedHere U v g) (ht : TestIn U t) :
    inner ℝ v (bin t) = ∫ z in U, inner ℝ (g z) (t z) := by
  calc
    _ = ∫ z, inner ℝ (v z) ((bin t) z) := L2.inner_def _ _
    _ = ∫ z, inner ℝ (v z) (t z) :=
      integral_congr_ae (ht.rep.mono fun z hz => congrArg (inner ℝ (v z)) hz)
    _ = ∫ z in U, inner ℝ (v z) (t z) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (ht.2.2 hm)), inner_zero_right]
    _ = _ := integral_congr_ae (hg.2.mono fun z hz =>
      congrArg (fun w : Fibre => inner ℝ w (t z)) hz)

private theorem green_test_integrable (hu : IsOpen U) {p t : Plane → Fibre}
    (hp : ContinuousOn p U) (ht : TestIn U t) :
    Integrable (fun z => inner ℝ (p z) (t z)) (volume.restrict U) := by
  have hc : Continuous (fun z => inner ℝ (p z) (t z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ tsupport t
    · exact (hp.continuousAt (hu.mem_nhds (ht.2.2 hz))).inner ht.1.continuous.continuousAt
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      change inner ℝ (p y) (t y) = 0
      rw [show t y = 0 from hy, inner_zero_right]
  have hk : HasCompactSupport (fun z => inner ℝ (p z) (t z)) := by
    apply ht.2.1.mono'
    intro z hz
    by_contra hout
    exact hz (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hout, inner_zero_right])
  exact (hc.integrable_of_hasCompactSupport hk).mono_measure Measure.restrict_le_self

theorem strong_source_load (hu : IsOpen U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    (hR : ContDiffOn ℝ ∞ (frameMap R) U)
    (ha : ∀ d, EqOn (A d) (frameSymbol primary (frameMap R) d) U)
    (v : LocalL2) (f : Plane → Fibre) (hf : ContDiffOn ℝ ∞ f U)
    (h : ∀ g, TestIn U g → inner ℝ v (bin (reverseOp A B g)) =
      ∫ z in U, inner ℝ (f z) (g z)) :
    ∃ g : Plane → Fibre, representedHere U v g ∧ EqOn (operate A B g) f U := by
  obtain ⟨g, hg⟩ := smooth_source_load hu hA hB hR ha v f hf h
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg.1.fderiv_of_isOpen hu (by simp)
  have hSmooth : ContDiffOn ℝ ∞ (operate A B g) U :=
    (hB.clm_apply hg.1).add (ContDiffOn.sum (fun j _ =>
      (hA j).clm_apply (hD.clm_apply contDiffOn_const)))
  have hZero : ∀ z ∈ U, operate A B g z - f z = 0 := by
    apply detect_zero hu (fun z => operate A B g z - f z)
      (hSmooth.continuousOn.sub hf.continuousOn)
    intro t ht
    have hPair : (∫ z in U, inner ℝ (operate A B g z) (t z)) =
        ∫ z in U, inner ℝ (f z) (t z) := by
      calc
        _ = ∫ z in U, inner ℝ (g z) (reverseOp A B t z) :=
          plane_adjoint A B g t U hu hA hB hg.1 ht.1 ht.2.1 ht.2.2
        _ = inner ℝ v (bin (reverseOp A B t)) :=
          (green_rep_inner hg (ht.reverse A B hu hA hB)).symm
        _ = _ := h t ht
    change (∫ z in U, inner ℝ (operate A B g z - f z) (t z)) = 0
    simp only [inner_sub_left]
    rw [integral_sub (green_test_integrable hu hSmooth.continuousOn ht)
      (green_test_integrable hu hf.continuousOn ht), hPair, sub_self]
  exact ⟨g, hg, fun z hz => sub_eq_zero.mp (hZero z hz)⟩

theorem strong_target_zero (hu : IsOpen U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    (hR : ContDiffOn ℝ ∞ (frameMap R) U)
    (ha : ∀ d, EqOn (A d) (frameSymbol primary (frameMap R) d) U)
    (v : LocalL2) (h : ∀ g, TestIn U g → inner ℝ v (bin (operate A B g)) = 0) :
    ∃ g : Plane → Fibre, representedHere U v g ∧ EqOn (reverseOp A B g) (fun _ => 0) U := by
  have hNul : nul U A B v := h
  have hSmooth : ∃ g : Plane → Fibre, representedHere U v g := by
    refine weak_smooth hu hA hB hR (-1) 1 (Or.inr rfl) ?_ v hNul
    intro r c d z hz w
    rw [ha d hz, one_mul]
    exact block_primary R r c d z w
  obtain ⟨g, hg⟩ := hSmooth
  exact ⟨g, hg, nul_dual U A B hu hA hB v g hg hNul⟩

#print axioms strong_source_load
#print axioms strong_target_zero

end Knot036.Harmonic
end
