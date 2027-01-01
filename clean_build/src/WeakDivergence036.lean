import HarmonicLow036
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
open ActualOrdinaryCoulombFiniteOrderGain
open ActualOffAxisCoulombLocalGain
open ActualCoulombCoordinateSymbol
open ActualLocalWeakPartialRegularity
open ActualOrdinaryCoulombWeakJetStep
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus
open ActualOrdinaryCoulombJetCommutation

theorem packet_test {U : Set Plane} {t : Plane → ℝ} (e : Fibre)
    (ht : ContDiff ℝ ∞ t) (hc : HasCompactSupport t) (hs : tsupport t ⊆ U) :
    TestIn U (fun z => t z • e) := by
  have hk : tsupport (fun z => t z • e) ⊆ tsupport t := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    exact subset_tsupport _ (by intro e'; exact hz (by simp [e']))
  exact ⟨ht.smul contDiff_const,hc.of_isClosed_subset (isClosed_tsupport _) hk,hk.trans hs⟩

theorem weak_rows {U : Set Plane} (hu : IsOpen U)
    {A : FirstMatrix} {B : ZeroMatrix}
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    {a : Block} (ha : ∀ r j d, ContDiffOn ℝ ∞ (a r j d) U)
    {ε : ℝ} (symb : ∀ r c d z, z ∈ U → ∀ w : Fibre,
      ε * inner ℝ w (A d z (vectorAt r c)) =
        ∑ j, a r j d z * blockRead w j c)
    (v : LocalL2) (hn : nul U A B v) (c : Fin 3) :
    divergence U a (localRows v c) (lowRows v B ε c) := by
  intro r t ht hc hs
  let e := vectorAt r c
  let g := fun z => t z • e
  have hg : TestIn U g := packet_test e ht hc hs
  have hh := hn g hg
  have hh' : (∫ z, inner ℝ (v z) (operate A B g z)) = 0 := by
    rw [L2.inner_def] at hh
    refine Eq.trans (integral_congr_ae ?_) hh
    filter_upwards [(hg.forward A B hu hA hB).rep] with z hz
    rw [hz]
  let f := localRows v c
  let F := fun p z => actualCoulombLocalFlux a f r p z *
      (fderiv ℝ t z (actualCoulombFluxDirections p))
  have heq (z : Plane) : ε * inner ℝ (v z) (operate A B g z) =
      lowRows v B ε c r z * t z + ∑ p, F p z := by
    have ht' : DifferentiableAt ℝ t z := ht.differentiable (by simp) z
    have hd (d : Fin 4) :
        fderiv ℝ g z (unit d) = (fderiv ℝ t z (unit d)) • e := by
      unfold g
      rw [fderiv_smul_const ht']
      rfl
    unfold operate
    change ε * inner ℝ (v z) (B z (t z • e) + ∑ d : Fin 4, A d z (fderiv ℝ g z (unit d))) = _
    rw [inner_add_right,map_smul,real_inner_smul_right,mul_add,inner_sum,Finset.mul_sum]
    congr 1
    · dsimp only [lowRows,e]
      ring
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun d _ => ?_
    have ht0 (j : Fin 4) : actualCoulombFluxDirections (j,d) = unit d :=
      EuclideanSpace.basisFun_apply _ _ _
    simp only [hd,map_smul,real_inner_smul_right,F,actualCoulombLocalFlux,ht0]
    rw [← Finset.sum_mul,mul_comm (fderiv ℝ t z (unit d)),← mul_assoc]
    by_cases hz : z ∈ U
    · rw [symb r c d z hz]
      rfl
    · have hz0 := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ t)
        (show z ∉ tsupport (fderiv ℝ t) from fun hh => hz (hs (tsupport_fderiv_subset ℝ hh)))
      simp [hz0]
  have hv (j : Fin 4) (b : Fin 3) : nativeLocalFourierSobolev U (localRows v b j) 0 :=
    nativeLocalFourierSobolev_order_zero _ _ (fun _ _ _ => (local_mem v b j).mono_measure
      Measure.restrict_le_self)
  have hw (p : Fin 4 × Fin 4) (_ : p ∈ Finset.univ) : Integrable (F p) volume := by
    have hq := nativeLocalFourierSobolev_mul_contDiffOn hu (hv p.1 c) (ha r p.1 p.2)
    exact derivative_product _ hq.1 _ ht hc hs _
  have h1 := low_integrable (low_sob hu hB v 0 hv ε c r).1 ht.continuous hc hs
  have h0 : (∫ z, ε * inner ℝ (v z) (operate A B g z)) = 0 := by
    rw [integral_const_mul,hh',mul_zero]
  simp_rw [heq] at h0
  rw [integral_add h1 (integrable_finsetSum _ hw),integral_finsetSum _ hw] at h0
  exact eq_neg_of_add_eq_zero_left h0

#print axioms packet_test
#print axioms weak_rows
end Knot036.Harmonic
end
