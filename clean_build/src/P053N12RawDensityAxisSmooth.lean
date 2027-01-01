import P053N12RawDensityLocalSmooth

/-! The actual codimension-two weak extension and the derived inverse
Fourier regularity upgrade turn continuous scalar primitives of smooth
full-cover gradients into full-cover smooth scalars. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Set Function Filter MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.ActualOffAxisFluxDistribution

/-- A continuous full-cover scalar with smooth full-cover gradient readout
is genuinely smooth across the original normal axis. The weak extension
and all finite regularity gains are proved, rather than assumed. -/
theorem full_axis_smooth_of_smooth_gradient
    (U : Set (Model 4)) (hU : IsOpen U) (f : Model 4 → ℝ)
    (g : Fin 4 → Model 4 → ℝ) (hc : ContinuousOn f U)
    (hfoff : ContDiffOn ℝ ∞ f (U ∩ {z | ASDGeometry.normalProjection z ≠ 0}))
    (hgs : ∀ i, ContDiffOn ℝ ∞ (g i) U)
    (hg : ∀ i z, z ∈ U → ASDGeometry.normalProjection z ≠ 0 →
      g i z = fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) :
    ContDiffOn ℝ ∞ f U := by
  have hfl2 : CovariantWeakSobolev.LocallyL2 U f := by
    intro C hC hCU
    exact nativeContinuousOn_compact_memLp C hC f (hc.mono hCU)
  have hgl2 (i : Fin 4) : CovariantWeakSobolev.LocallyL2 U (g i) := by
    intro C hC hCU
    exact nativeContinuousOn_compact_memLp C hC (g i) ((hgs i).continuousOn.mono hCU)
  have hUoff : IsOpen (U ∩ {z | ASDGeometry.normalProjection z ≠ 0}) :=
    hU.inter (isOpen_compl_singleton.preimage ASDGeometry.normalProjection.continuous)
  have hw (i : Fin 4) (test : Model 4 → ℝ) (ht : ContDiff ℝ ∞ test)
      (hct : HasCompactSupport test) (hst : tsupport test ⊆ U) :
      (∫ z, g i z * test z) =
        -(∫ z, f z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
    have hfull := actualOffAxisFlux_full_test U (fun _ : Fin 1 => f) (g i)
      (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i) (fun _ => hfl2) (hgl2 i)
    have hoff (test : Model 4 → ℝ) (ht : ContDiff ℝ ∞ test)
        (hct : HasCompactSupport test)
        (hst : tsupport test ⊆ U ∩ {z | ASDGeometry.normalProjection z ≠ 0}) :
        (∫ z, g i z * test z) =
          -(∑ _ : Fin 1, ∫ z, f z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
      rw [Fin.sum_univ_one]
      have heq : (fun z => g i z * test z) =
          (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i) * test z) := by
        funext z
        by_cases hz : z ∈ tsupport test
        · rw [hg i z (hst hz).1 (hst hz).2]
        · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero]
      rw [heq]
      exact nativeLocalSmooth_partial_test_identity _ hUoff f hfoff
        (EuclideanSpace.basisFun (Fin 4) ℝ i) test ht hct hst
    simpa only [Fin.sum_univ_one] using hfull hoff test ht hct hst
  apply local_all_orders_continuous_is_smooth U hU f hc
  intro m
  induction m with
  | zero => simpa only [Nat.cast_zero] using nativeLocalFourierSobolev_order_zero U f hfl2
  | succ m ih =>
      have hgn (i : Fin 4) : nativeLocalFourierSobolev U (g i) (m:ℝ) :=
        nativeLocalFourierSobolev_of_contDiffOn U hU (g i) (hgs i) (m:ℝ)
      simpa only [Nat.cast_add,Nat.cast_one] using
        nativeLocalFourierSobolev_gain_of_weakPartials U f g (m:ℝ) ih hgn hw

#print axioms full_axis_smooth_of_smooth_gradient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
