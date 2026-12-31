import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set Function MeasureTheory Filter
open scoped Classical ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalAllSixWeakRowsForceTheDifferentialOfTheSameLocalRepresentativeToBeSymmetric

private abbrev V := EuclideanSpace ℝ (Fin 4)

private theorem supported_product {W : Set V} {ψ : V → ℝ}
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ W)
    {g : V → ℝ} (hg : ContinuousOn g W)
    (hz : ∀ z ∉ tsupport ψ, g z = 0) :
    Integrable g := by
  have hsub : support g ⊆ tsupport ψ := by
    intro z h
    by_contra hn
    exact (mem_support.mp h) (hz z hn)
  exact (integrableOn_iff_integrable_of_support_subset hsub).mp
    ((hg.mono hs).integrableOn_compact hc)

private theorem scalar_ibp {W : Set V} (hW : IsOpen W)
    {f ψ : V → ℝ} (hf : ContDiffOn ℝ ∞ f W)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ W) (v : V) :
    (∫ z, ψ z * fderiv ℝ f z v) = -(∫ z, f z * fderiv ℝ ψ z v) := by
  have hdψ : Continuous (fun z => fderiv ℝ ψ z v) :=
    (hψ.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have hdf : ContinuousOn (fun z => fderiv ℝ f z v) W :=
    (hf.fderiv_of_isOpen (m := 0) hW (by simp)).continuousOn.clm_apply continuousOn_const
  calc
    _ = -(∫ z, fderiv ℝ ψ z v * f z) := by
      apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      · refine supported_product hc hs (hdψ.continuousOn.mul hf.continuousOn) ?_
        intro z hz
        simp [fderiv_of_notMem_tsupport ℝ hz]
      · refine supported_product hc hs (hψ.continuous.continuousOn.mul hdf) ?_
        intro z hz
        simp [image_eq_zero_of_notMem_tsupport hz]
      · refine supported_product hc hs (hψ.continuous.continuousOn.mul hf.continuousOn) ?_
        intro z hz
        simp [image_eq_zero_of_notMem_tsupport hz]
      · exact fun z _ => hψ.differentiable (by simp) z
      · exact fun z hz =>
          ((hf z (hs hz)).contDiffAt (hW.mem_nhds (hs hz))).differentiableAt (by simp)
    _ = _ := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      exact Eventually.of_forall fun z => mul_comm _ _

private theorem component_ibp {W : Set V} (hW : IsOpen W)
    {a : V → V →L[ℝ] ℝ} (ha : ContDiffOn ℝ ∞ a W)
    {ψ : V → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ W) (v w : V) :
    (∫ z, ψ z * fderiv ℝ a z v w) = -(∫ z, a z w * fderiv ℝ ψ z v) := by
  let f := fun z => a z w
  have hf : ContDiffOn ℝ ∞ f W := ha.clm_apply contDiffOn_const
  refine Eq.trans ?_ (scalar_ibp hW hf hψ hc hs v)
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ tsupport ψ
  · have hd : DifferentiableAt ℝ a z :=
      ((ha z (hs hz)).contDiffAt (hW.mem_nhds (hs hz))).differentiableAt (by simp)
    have hw : DifferentiableAt ℝ (fun _ : V => w) z := differentiableAt_const _
    dsimp only [f]
    rw [fderiv_clm_apply hd hw, fderiv_const_apply]
    simp [ContinuousLinearMap.flip_apply]
  · simp [image_eq_zero_of_notMem_tsupport hz]

private theorem tested_equality {W : Set V} (hW : IsOpen W)
    {a : V → V →L[ℝ] ℝ} (ha : ContDiffOn ℝ ∞ a W) (v w : V)
    (h : ∀ ψ : V → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
      (∫ z, a z w * fderiv ℝ ψ z v) = (∫ z, a z v * fderiv ℝ ψ z w)) :
    ∀ x ∈ W, fderiv ℝ a x v w = fderiv ℝ a x w v := by
  let d := fun (u t z : V) => fderiv ℝ a z u t
  have hd (u t : V) : ContinuousOn (d u t) W :=
    ((ha.fderiv_of_isOpen (m := 0) hW (by simp)).continuousOn.clm_apply
      (continuousOn_const (c := u))).clm_apply (continuousOn_const (c := t))
  let g := fun z => d v w z - d w v z
  have hg : ContinuousOn g W := (hd v w).sub (hd w v)
  have hzero : ∀ᵐ z ∂volume, z ∈ W → g z = 0 := by
    refine hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg.locallyIntegrableOn hW.measurableSet) ?_
    intro ψ hψ hc hs
    have hi (u t : V) : Integrable (fun z => ψ z * d u t z) := by
      refine supported_product hc hs (hψ.continuous.continuousOn.mul (hd u t)) ?_
      intro z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
    simp only [g, smul_eq_mul, mul_sub]
    rw [integral_sub (hi v w) (hi w v)]
    dsimp only [d]
    rw [component_ibp hW ha hψ hc hs v w, component_ibp hW ha hψ hc hs w v,
      h ψ hψ hc hs, sub_self]
  have heq : g =ᵐ[volume.restrict W] (fun _ => (0 : ℝ)) :=
    (ae_restrict_iff' hW.measurableSet).mpr hzero
  intro x hx
  exact sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq heq hW hg continuousOn_const hx)

theorem all_six_weak_rows_force_the_differential_of_the_same_local_representative_to_be_symmetric :
  ∀ (W : Set (EuclideanSpace ℝ (Fin 4))), IsOpen W →
  ∀ (a : (EuclideanSpace ℝ (Fin 4)) → (EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ), ContDiffOn ℝ ∞ a W →
  (let e := EuclideanSpace.basisFun (Fin 4) ℝ;
    ∀ ψ : (EuclideanSpace ℝ (Fin 4)) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
      ∀ i j : Fin 4,
        (∫ z, a z (e j) * fderiv ℝ ψ z (e i)) =
        (∫ z, a z (e i) * fderiv ℝ ψ z (e j))) →
  ∀ x ∈ W, ∀ v w, fderiv ℝ a x v w = fderiv ℝ a x w v := by
  intro W hW a ha hweak x hx v w
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let B := fderiv ℝ a x
  have hentry (i j : Fin 4) : B (e i) (e j) = B (e j) (e i) := by
    refine tested_equality hW ha (e i) (e j) ?_ x hx
    exact fun ψ hψ hc hs => hweak ψ hψ hc hs i j
  have hrow (i : Fin 4) : (B (e i)).toLinearMap = (B.flip (e i)).toLinearMap := by
    apply e.toBasis.ext
    intro j
    exact hentry i j
  have hall : B.toLinearMap = B.flip.toLinearMap := by
    apply e.toBasis.ext
    intro i
    apply ContinuousLinearMap.ext
    intro t
    exact DFunLike.congr_fun (hrow i) t
  have hv : B v = B.flip v := DFunLike.congr_fun hall v
  exact DFunLike.congr_fun hv w

private theorem checkedExpected :
  ∀ (W : Set (EuclideanSpace ℝ (Fin 4))), IsOpen W →
  ∀ (a : (EuclideanSpace ℝ (Fin 4)) → (EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ), ContDiffOn ℝ ∞ a W →
  (let e := EuclideanSpace.basisFun (Fin 4) ℝ;
    ∀ ψ : (EuclideanSpace ℝ (Fin 4)) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
      ∀ i j : Fin 4,
        (∫ z, a z (e j) * fderiv ℝ ψ z (e i)) =
        (∫ z, a z (e i) * fderiv ℝ ψ z (e j))) →
  ∀ x ∈ W, ∀ v w, fderiv ℝ a x v w = fderiv ℝ a x w v := all_six_weak_rows_force_the_differential_of_the_same_local_representative_to_be_symmetric

end KnotHolonomy.ProofExecution20261113.OriginalAllSixWeakRowsForceTheDifferentialOfTheSameLocalRepresentativeToBeSymmetric
