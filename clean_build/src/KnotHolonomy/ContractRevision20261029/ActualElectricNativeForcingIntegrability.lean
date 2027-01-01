import KnotHolonomy.ContractRevision20261029.ActualElectricNativeForcedEvolution

/-! The full actual forcing has a genuine L1 norm in original time
with values in the original native spatial L2 Hilbert carrier. The
four already proved Bianchi component estimates are combined in that
carrier's PiLp norm. The original auxiliary Regular profile condition
is exactly the one used by the existing component estimates. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff BigOperators ENNReal Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualElectricNativeForcingIntegrability
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2HilbertTrace SU2OneForm
open ProductL2SliceNorm ProductL2SliceConvergence

private theorem hilbertCoordinate_eLpNorm_fun_neg
    {X : Type*} [MeasurableSpace X] (mu : Measure X) (f : X → HilbertSU2) :
    eLpNorm (fun x => -f x) 2 mu = eLpNorm f 2 mu := eLpNorm_neg f 2 mu

private theorem realForm_L2_le_coordinates
    {X : Type*} [MeasurableSpace X] (mu : Measure X) (f : X → RealForm)
    (hf : MemLp f 2 mu) :
    (eLpNorm f 2 mu).toReal ≤ ∑ j : Fin 4, (eLpNorm (fun x => f x j) 2 mu).toReal := by
  have hnorm (v : RealForm) : ‖v‖ ≤ ∑ j : Fin 4, ‖v j‖ := by
    have he : v = ∑ j : Fin 4, PiLp.single 2 j (v j) := by
      apply WithLp.ofLp_injective 2
      simp only [WithLp.ofLp_sum,PiLp.ofLp_single,Finset.univ_sum_single]
    calc
      ‖v‖ = ‖∑ j : Fin 4, PiLp.single 2 j (v j)‖ := congrArg norm he
      _ ≤ ∑ j : Fin 4, ‖PiLp.single (β := fun _ : Fin 4 => HilbertSU2) 2 j (v j)‖ :=
        norm_sum_le Finset.univ (fun j => PiLp.single (β := fun _ : Fin 4 => HilbertSU2) 2 j (v j))
      _ = _ := by simp only [PiLp.norm_single]
  have he : eLpNorm f 2 mu ≤ ∑ j : Fin 4, eLpNorm (fun x => f x j) 2 mu := by
    have hmono : eLpNorm f 2 mu ≤ eLpNorm (∑ j : Fin 4, (fun x => ‖f x j‖)) 2 mu := by
      apply eLpNorm_mono_real hf.aestronglyMeasurable
      intro x
      simpa only [Finset.sum_apply] using hnorm (f x)
    refine hmono.trans ((eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_eq ?_)
    apply Finset.sum_congr rfl
    intro j _
    exact eLpNorm_norm _ (hf.eval_piLp j).aestronglyMeasurable
  have ht : (∑ j : Fin 4, eLpNorm (fun x => f x j) 2 mu) ≠ ⊤ := by
    exact ENNReal.sum_ne_top.mpr (fun j _ => (hf.eval_piLp j).eLpNorm_ne_top)
  have hr := ENNReal.toReal_mono ht he
  simpa only [ENNReal.toReal_sum (fun j _ => (hf.eval_piLp j).eLpNorm_ne_top)] using hr

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualWeakEndFirstJetL2 ActualWeakEndBianchiTimeForcing ActualElectricNativeForcedEvolution

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

include hphi in
/-- Each actual forcing coordinate has its original spatial L2 norm
integrable in original time, including the scalar Bianchi coordinate. -/
theorem actualNativeElectricBianchiForcing_coordinate_norm_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (j : Fin 4) :
    Integrable (fun t => (eLpNorm (fun x =>
      actualNativeElectricBianchiForcing S hS u z0 side (x,t) j) 2
      (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))).toReal)
      nativeEndTailTimeMeasure := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact actualEndBianchiCommutator_actual_L2_norm_integrable S hS hphi hAbelian u z0 side 1 2 3
  · have h := actualEndBianchiCommutator_actual_L2_norm_integrable S hS hphi hAbelian u z0 side
      0 (coneHodgeFirst i).succ (coneHodgeSecond i).succ
    cases side <;>
      simpa only [actualNativeElectricBianchiForcing,WithLp.ofLp_toLp,Fin.cases_succ,
        Bool.false_eq_true,ite_false,ite_true,one_smul,neg_one_smul,
        hilbertCoordinate_eLpNorm_fun_neg] using h

include hphi in
/-- Genuine full native L1_t(L2_x) forcing. The norm is the norm of the
original four-component Hilbert carrier, and no derivative, scalar
constraint, spectral assertion or new integrability input is assumed. -/
theorem actualNativeElectricBianchiForcing_L1_time_L2_space
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Integrable (fun t => (eLpNorm (fun x =>
      actualNativeElectricBianchiForcing S hS u z0 side (x,t)) 2
      (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))).toReal)
      nativeEndTailTimeMeasure := by
  let mu := patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
  let eta := nativeEndTailTimeMeasure
  let Q := actualNativeElectricBianchiForcing S hS u z0 side
  have hQ : MemLp Q 2 (mu.prod eta) :=
    actualNativeElectricBianchiForcing_memLp_two S hS hAbelian u z0 side
  let c : Fin 4 → Completion.PositiveTime → ℝ := fun j t =>
    (eLpNorm (fun x => Q (x,t) j) 2 mu).toReal
  have hc (j : Fin 4) : Integrable (c j) eta :=
    actualNativeElectricBianchiForcing_coordinate_norm_integrable S hS hphi hAbelian u z0 side j
  have hsum : Integrable (fun t => ∑ j : Fin 4, c j t) eta :=
    integrable_finsetSum Finset.univ (fun j _ => hc j)
  have hm : AEStronglyMeasurable (fun t => (eLpNorm (fun x => Q (x,t)) 2 mu).toReal) eta :=
    (productSliceL2Norm_aestronglyMeasurable mu eta hQ.aestronglyMeasurable).congr
      (productSliceL2Norm_eq_lpNorm_ae mu eta hQ)
  apply hsum.mono' hm
  filter_upwards [product_memLp_two_slices mu eta hQ] with t ht
  simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg,c] using
    realForm_L2_le_coordinates mu (fun x => Q (x,t)) ht

#print axioms actualNativeElectricBianchiForcing_coordinate_norm_integrable
#print axioms actualNativeElectricBianchiForcing_L1_time_L2_space
end KnotHolonomy.ContractRevision20261029.ActualElectricNativeForcingIntegrability
end
