import KnotHolonomy.ContractRevision20261030.ActualGenuineTargetLowSolutionSequence
import Mathlib.Topology.MetricSpace.Pseudo.Basic

set_option synthInstance.maxHeartbeats 1000000

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: no elaboration or kernel receipt exists.

The last completion step for the SAME original high source. It consumes
the actual uniform genuine-forcing lift and finite physical jet bound
that the local and translated estimates must still supply. That analytic
supplier is an intermediate output obligation, not a new final Input.

The already proved genuine-target low-solution sequence is reused.
Differences still have genuine scalar/self-dual forcing, and faithfulness
of the original zero jet identifies their high lifts. A single norm bound
therefore makes the high sequence Cauchy in the literal original complete
source. No maximal-domain identification, arbitrary high source density,
bounded linear choice of low solutions, or fresh adjoint calculation is
required. The auxiliary high forcing and every physical object are kept.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology

namespace KnotHolonomy.ContractRevision20261030.ActualGenuineTargetHighCompletion
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualGenuineTargetRangeApproximation ActualGenuineTargetLowSolutionSequence

private theorem samePair_limit_of_difference_bound
    {H X Y : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (E : H →L[ℝ] X) (D : H →L[ℝ] Y)
    (C : ℝ) (a : ℕ → Y) (b : ℕ → X) (u : ℕ → H)
    (hE : ∀ n, E (u n) = b n) (hD : ∀ n, D (u n) = a n)
    (hbound : ∀ n m, ‖u n-u m‖ ≤ C*(‖b n-b m‖+‖a n-a m‖))
    (x : X) (y : Y) (hb : Tendsto b atTop (𝓝 x))
    (ha : Tendsto a atTop (𝓝 y)) :
    ∃ w : H, E w = x ∧ D w = y := by
  have hbDist := cauchySeq_iff_tendsto_dist_atTop_0.mp hb.cauchySeq
  have haDist := cauchySeq_iff_tendsto_dist_atTop_0.mp ha.cauchySeq
  have hu : CauchySeq u := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    apply squeeze_zero (fun _ => dist_nonneg)
      (fun p : ℕ × ℕ => by simpa only [dist_eq_norm] using hbound p.1 p.2)
    simpa only [add_zero,mul_zero,dist_eq_norm] using
      (tendsto_const_nhds.mul (hbDist.add haDist) :
        Tendsto (fun p : ℕ × ℕ => C*(dist (b p.1) (b p.2)+dist (a p.1) (a p.2)))
          atTop (𝓝 (C*(0+0))))
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hu
  have hEw := (E.continuous.tendsto w).comp hw
  have hDw := (D.continuous.tendsto w).comp hw
  have hEfun : (fun n => E (u n)) = b := funext hE
  have hDfun : (fun n => D (u n)) = a := funext hD
  change Tendsto (fun n => E (u n)) atTop (𝓝 (E w)) at hEw
  change Tendsto (fun n => D (u n)) atTop (𝓝 (D w)) at hDw
  rw [hEfun] at hEw
  rw [hDfun] at hDw
  exact ⟨w,tendsto_nhds_unique hEw hb,tendsto_nhds_unique hDw ha⟩

private theorem samePair_sequence_lifts
    {H X Y W : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (E : H →L[ℝ] X) (D : H →L[ℝ] Y)
    (B : X →L[ℝ] W) (J : Y →L[ℝ] W) (P : Submodule ℝ Y)
    (hE : Function.Injective E) (hJ : Function.Injective J)
    (hcomm : ∀ v, B (E v) = J (D v))
    (C : ℝ)
    (hgenuine : ∀ y, y ∈ P → ∀ x, B x = J y →
      ∃ v : H, E v = x ∧ ‖v‖ ≤ C*(‖x‖+‖y‖))
    (a : ℕ → Y) (b : ℕ → X) (ha : ∀ n, a n ∈ P)
    (hba : ∀ n, B (b n) = J (a n))
    (x : X) (y : Y) (hbx : Tendsto b atTop (𝓝 x))
    (hay : Tendsto a atTop (𝓝 y)) :
    ∃ v : H, E v = x ∧ D v = y := by
  classical
  choose v hv hvbound using fun n => hgenuine (a n) (ha n) (b n) (hba n)
  have hvD (n : ℕ) : D (v n) = a n := by
    apply hJ
    exact (hcomm (v n)).symm.trans ((congrArg B (hv n)).trans (hba n))
  have hdiff (n m : ℕ) : ‖v n-v m‖ ≤ C*(‖b n-b m‖+‖a n-a m‖) := by
    have heq : B (b n-b m) = J (a n-a m) := by
      rw [map_sub,hba n,hba m,map_sub]
    obtain ⟨w,hw,hwbound⟩ :=
      hgenuine (a n-a m) (P.sub_mem (ha n) (ha m)) (b n-b m) heq
    have he : v n-v m = w := by
      apply hE
      exact (E.map_sub (v n) (v m)).trans
        ((congrArg₂ (fun p q : X => p-q) (hv n) (hv m)).trans hw.symm)
    rw [he]
    exact hwbound
  exact samePair_limit_of_difference_bound E D C a b v hv hvD hdiff x y hbx hay

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
/-- The actual original high completion is obtained from one uniform
genuine-forcing lift bound. The same low pair, including its physical
zero jet, is preserved. The analytic lift bound is still to be supplied
by the global finite-jet argument; this is its minimal limit consumer. -/
theorem actualGenuineTarget_highCompletion_of_uniform_lifts
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hclosed : IsClosed ((actualReferencePairOutput S D0).range :
      Set (actualAuxiliaryTarget S)))
    (hfinite : FiniteDimensional ℝ
      (actualAuxiliaryTarget S ⧸ (actualReferencePairOutput S D0).range))
    (C : ℝ)
    (hgenuine : ∀ (y : actualGraphTarget S), y ∈ actualGenuineHighTargetCore S →
      ∀ (x : actualReferencePairSpace S D0),
        actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
          ∃ v : actualGraphSource S, actualReferenceHighToPair S D0 v = x ∧
            ‖v‖ ≤ C*(‖x‖+‖y‖)) :
    ∀ (y : actualGraphTarget S) (x : actualReferencePairSpace S D0),
      actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
        ∃ v : actualGraphSource S,
          actualReferenceHighToPair S D0 v = x ∧ D0 v = y := by
  classical
  letI : CompleteSpace (actualGraphSource S) :=
    (revisedSourceSubmodule_isClosed S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order).completeSpace_coe
  obtain ⟨_,_,hsequence⟩ := actualGenuineTarget_lowSolution_sequence S D0 hclosed hfinite
  intro y x hout
  obtain ⟨a,b,ha,hba,hay,hbx,_⟩ := hsequence y x hout
  exact samePair_sequence_lifts (actualReferenceHighToPair S D0) D0
    (actualReferencePairOutput S D0) (actualHighToBaseTarget S)
    (actualGenuineHighTargetCore S) (actualReferenceHighToPair_injective S hS D0)
    (actualHighToBaseTarget_injective S hS)
    (actualReferencePairOutput_high S D0) C hgenuine a b ha hba x y hbx hay

#print axioms actualGenuineTarget_highCompletion_of_uniform_lifts
end KnotHolonomy.ContractRevision20261030.ActualGenuineTargetHighCompletion
end
