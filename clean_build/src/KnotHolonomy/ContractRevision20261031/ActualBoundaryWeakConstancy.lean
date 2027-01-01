import KnotHolonomy.ContractRevision20261031.ActualBoundaryFiniteC1
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue

/-!
The single finite-regularity consequence needed for the actual diagonal
scalar route: a C1 representative of the same rough function inherits its
zero weak derivatives and is constant on a connected coordinate open.
No C1 representative of an actual kernel is assumed by the full contract.
SOURCE DRAFT until matching kernel-on verification.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryWeakConstancy
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

theorem C1_directional_zero_of_same_weak_function
    (U : Set (Model 3)) (hU : IsOpen U) (f g : Model 3 → ℝ)
    (hg : ContDiff ℝ 1 g) (hfg : f =ᵐ[volume.restrict U] g) (v : Model 3)
    (hw : ∀ test : Model 3 → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ x, f x * fderiv ℝ test x v) = 0) :
    ∀ x ∈ U, fderiv ℝ g x v = 0 := by
  have hdc : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hfg' : ∀ᵐ x ∂(volume : Measure (Model 3)), x ∈ U → f x = g x :=
    (ae_restrict_iff' hU.measurableSet).mp hfg
  have hzero : ∀ᵐ x ∂(volume : Measure (Model 3)), x ∈ U → fderiv ℝ g x v = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hdc.locallyIntegrable.locallyIntegrableOn U)
    intro test ht htc hsub
    have htd : Continuous (fun x => fderiv ℝ test x v) :=
      (ht.continuous_fderiv (by simp)).clm_apply continuous_const
    have h1 : Integrable (fun x => fderiv ℝ g x v * test x) volume :=
      (hdc.mul ht.continuous).integrable_of_hasCompactSupport htc.mul_left
    have h2 : Integrable (fun x => g x * fderiv ℝ test x v) volume :=
      (hg.continuous.mul htd).integrable_of_hasCompactSupport
        (htc.fderiv_apply ℝ v).mul_left
    have h3 : Integrable (fun x => g x * test x) volume :=
      (hg.continuous.mul ht.continuous).integrable_of_hasCompactSupport htc.mul_left
    have heq : (∫ x, g x * fderiv ℝ test x v) = 0 := by
      calc
        _ = ∫ x, f x * fderiv ℝ test x v := by
          apply integral_congr_ae
          filter_upwards [hfg'] with x hx
          by_cases hxu : x ∈ U
          · rw [hx hxu]
          · have hxs : x ∉ tsupport test := fun hs => hxu (hsub hs)
            rw [fderiv_of_notMem_tsupport ℝ hxs]
            simp
        _ = 0 := hw test ht htc hsub
    have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := g) (g := test) (v := v) h1 h2 h3
      (fun x _ => (hg.differentiable (by norm_num)) x)
      (fun x _ => (ht.differentiable (by simp)) x)
    rw [heq] at hb
    have hz : (∫ x, fderiv ℝ g x v * test x) = 0 := neg_eq_zero.mp hb.symm
    simpa only [smul_eq_mul, mul_comm] using hz
  have hz : (fun x => fderiv ℝ g x v) =ᵐ[volume.restrict U] (fun _ => 0) :=
    (ae_restrict_iff' hU.measurableSet).mpr hzero
  exact Measure.eqOn_open_of_ae_eq hz hU hdc.continuousOn continuous_const.continuousOn

/-- No derivative of the original rough function is assumed pointwise. -/
theorem C1_constant_of_same_zero_weak_partials
    (U : Set (Model 3)) (hU : IsOpen U) (hconn : IsPreconnected U)
    (f g : Model 3 → ℝ) (hg : ContDiff ℝ 1 g)
    (hfg : f =ᵐ[volume.restrict U] g)
    (hw : ∀ i : Fin 3, ∀ test : Model 3 → ℝ,
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ x, f x * fderiv ℝ test x (EuclideanSpace.basisFun (Fin 3) ℝ i)) = 0) :
    ∃ c : ℝ, (∀ x ∈ U, g x = c) ∧ f =ᵐ[volume.restrict U] (fun _ => c) := by
  have hd (x : Model 3) (hx : x ∈ U) : fderiv ℝ g x = 0 := by
    have he : (fderiv ℝ g x).toLinearMap = 0 := by
      apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      intro i
      exact C1_directional_zero_of_same_weak_function U hU f g hg hfg
        (EuclideanSpace.basisFun (Fin 3) ℝ i) (hw i) x hx
    apply ContinuousLinearMap.ext
    intro v
    exact LinearMap.congr_fun he v
  obtain ⟨c, hc⟩ := hU.exists_is_const_of_fderiv_eq_zero hconn
    (hg.differentiable (by norm_num)).differentiableOn hd
  refine ⟨c, hc, hfg.trans ?_⟩
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  exact hc x hx

#print axioms C1_directional_zero_of_same_weak_function
#print axioms C1_constant_of_same_zero_weak_partials
end KnotHolonomy.ContractRevision20261031.ActualBoundaryWeakConstancy
end
