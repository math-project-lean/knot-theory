import KnotHolonomy.ContractRevision20261031.ActualBoundaryWeakConstancy
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierDerivativeGain
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierGluing
import Mathlib.Topology.LocallyConstant.Basic

/-!
The exact analytic implication needed for the actual diagonal scalar:
local L2 plus the original zero weak partial identities on one connected
three-dimensional coordinate open imply equality a.e. to a constant.
The finite H5 and C1 witnesses are supplied internally, not added as
obligations on the actual kernel. SOURCE DRAFT until kernel-on receipt.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory TemperedDistribution
open scoped Topology ContDiff SchwartzMap

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryLocalConstant
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualBoundaryFiniteC1 ActualBoundaryWeakConstancy

private theorem zeroWeak_local_H5
    (U : Set (Model 3)) (f : Model 3 → ℝ) (hf : LocallyL2 U f)
    (hw : ∀ i : Fin 3, ∀ test : Model 3 → ℝ,
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ x, f x * fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i)) = 0) :
    nativeLocalFourierSobolev U f 5 := by
  have step (s : ℝ) (hs : nativeLocalFourierSobolev U f s) :
      nativeLocalFourierSobolev U f (s+1) := by
    apply nativeLocalFourierSobolev_gain_of_weakPartials U f (fun _ => 0) s hs
      (fun _ => nativeLocalFourierSobolev_zero U s)
    intro i test ht hc hsub
    rw [hw i test ht hc hsub]
    simp
  have h0 := nativeLocalFourierSobolev_order_zero U f hf
  have h5 := step _ (step _ (step _ (step _ (step _ h0))))
  convert h5 using 1 <;> norm_num

/-- The rough scalar itself is constant a.e.; finite regularity and its
representative are conclusions of the proof, never extra input hypotheses. -/
theorem localL2_zeroWeakPartials_ae_constant
    (U : Set (Model 3)) (hU : IsOpen U) (hconn : IsPreconnected U)
    (f : Model 3 → ℝ) (hf : LocallyL2 U f)
    (hw : ∀ i : Fin 3, ∀ test : Model 3 → ℝ,
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ x, f x * fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i)) = 0) :
    ∃ c : ℝ, f =ᵐ[volume.restrict U] (fun _ => c) := by
  have h5 := zeroWeak_local_H5 U f hf hw
  obtain ⟨g, hg, hfg⟩ := nativeLocalFourierSobolev_continuous_representative
    U hU f 5 (by norm_num) h5
  have hlocal : IsLocallyConstant (fun x : U => g x.val) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds x.property)
    have hBU : Metric.ball x.val r ⊆ U := Metric.ball_subset_closedBall.trans hball
    obtain ⟨chi, hchi, hc, hsub, hone, _hrange⟩ := nativeCompactCutoff_exists
      (Metric.closedBall x.val r) U (isCompact_closedBall x.val r) hU hball
    have hLp := nativeLocalFourierSobolev_cutoff_memLp h5 chi hchi hc hsub
    have hC : MemLp (fun z => ((chi z*f z : ℝ) : ℂ)) 2 volume := hLp.ofReal
    have hS := h5.2 chi hchi hc hsub hLp
    change MemSobolev 5 2
      (hC.toLp (fun z => ((chi z*f z : ℝ) : ℂ)) : 𝓢'(Model 3,ℂ)) at hS
    obtain ⟨G, hG, hchiG⟩ := real_H5_exists_C1 (fun z => chi z*f z) hC hS
    have hfG : f =ᵐ[volume.restrict (Metric.ball x.val r)] G := by
      filter_upwards [ae_restrict_of_ae hchiG,
        ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hzB
      simpa only [hone z (Metric.ball_subset_closedBall hzB), one_mul] using hz
    have hfgB : f =ᵐ[volume.restrict (Metric.ball x.val r)] g :=
      ae_restrict_of_ae_restrict_of_subset hBU hfg
    have hgG : EqOn g G (Metric.ball x.val r) :=
      Measure.eqOn_open_of_ae_eq
        (hfgB.symm.trans hfG)
        Metric.isOpen_ball (hg.mono hBU) hG.continuous.continuousOn
    obtain ⟨c, hcG, _hfconst⟩ := C1_constant_of_same_zero_weak_partials
      (Metric.ball x.val r) Metric.isOpen_ball (convex_ball x.val r).isPreconnected
      f G hG hfG (fun i test ht htc hts => hw i test ht htc (hts.trans hBU))
    refine ⟨Subtype.val ⁻¹' Metric.ball x.val r,
      Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hr, ?_⟩
    intro y hy
    exact (hgG hy).trans ((hcG y.val hy).trans
      ((hcG x.val (Metric.mem_ball_self hr)).symm.trans
        (hgG (Metric.mem_ball_self hr)).symm))
  letI : PreconnectedSpace U := Subtype.preconnectedSpace hconn
  obtain ⟨c, hc⟩ := hlocal.exists_eq_const
  refine ⟨c, hfg.trans ?_⟩
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  exact congrFun hc ⟨x,hx⟩

#print axioms localL2_zeroWeakPartials_ae_constant
end KnotHolonomy.ContractRevision20261031.ActualBoundaryLocalConstant
end
