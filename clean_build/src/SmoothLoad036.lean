import FluxGain036
import WeakDivergence036
import LocalSmooth036
import FluxSymbol036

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

variable {U : Set Plane} {A : FirstMatrix} {B : ZeroMatrix} {R : Plane → Frame4}

private theorem one_local_sob (U : Set Plane) (k : ℕ) :
    nativeLocalFourierSobolev U (fun _ : Plane => (1 : ℝ)) (k : ℝ) := by
  induction k with
  | zero =>
      rw [Nat.cast_zero]
      apply nativeLocalFourierSobolev_order_zero
      intro K hK _
      letI : IsFiniteMeasure ((volume : Measure Plane).restrict K) :=
        isFiniteMeasure_restrict.mpr (hK.measure_lt_top (μ := (volume : Measure Plane))).ne
      exact memLp_const 1
  | succ k ih =>
      rw [Nat.cast_succ]
      refine nativeLocalFourierSobolev_gain_of_weakPartials U _ (fun _ => 0) (k : ℝ)
        ih (fun _ => nativeLocalFourierSobolev_zero U (k : ℝ)) ?_
      intro i t ht hc _
      let d := EuclideanSpace.basisFun (Fin 4) ℝ i
      have hdt : ContDiff ℝ ∞ (fun z => fderiv ℝ t z d) :=
        (ht.fderiv_right (by simp)).clm_apply contDiff_const
      have hdk : HasCompactSupport (fun z => fderiv ℝ t z d) :=
        hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ d)
      have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (μ := volume) (f := fun _ : Plane => (1 : ℝ)) (g := t) (v := d)
        (by simp) (by simpa only [one_mul] using hdt.continuous.integrable_of_hasCompactSupport hdk)
        (by simpa only [one_mul] using ht.continuous.integrable_of_hasCompactSupport hc)
        (fun _ _ => differentiableAt_const (1 : ℝ))
        (fun z _ => ht.differentiable (by simp) z)
      change (∫ z, (0 : ℝ) * t z) = -(∫ z, (1 : ℝ) * fderiv ℝ t z d)
      have hzero : (∫ z, fderiv ℝ t z d) = 0 := by simpa using hparts
      simp [hzero]

private def loadRows (f : Plane → Fibre) (ε : ℝ) (c : Fin 3) : ScalarRows :=
  fun r z => ε * inner ℝ (f z) (vectorAt r c)

private theorem load_sob (hu : IsOpen U) {f : Plane → Fibre}
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) (ε : ℝ) (c : Fin 3) (r : Fin 4) :
    nativeLocalFourierSobolev U (loadRows f ε c r) (k : ℝ) := by
  have hs : ContDiffOn ℝ ∞ (loadRows f ε c r) U :=
    contDiffOn_const.mul (ContDiffOn.inner ℝ hf contDiffOn_const)
  simpa only [mul_one] using nativeLocalFourierSobolev_mul_contDiffOn hu (one_local_sob U k) hs

theorem weak_rows_load (hu : IsOpen U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    {a : Block} (ha : ∀ r j d, ContDiffOn ℝ ∞ (a r j d) U)
    {ε : ℝ} (symb : ∀ r c d z, z ∈ U → ∀ w : Fibre,
      ε * inner ℝ w (A d z (vectorAt r c)) =
        ∑ j, a r j d z * blockRead w j c)
    (v : LocalL2) (f : Plane → Fibre) (hf : ContDiffOn ℝ ∞ f U)
    (h : ∀ g, TestIn U g → inner ℝ v (bin (operate A B g)) =
      ∫ z in U, inner ℝ (f z) (g z)) (c : Fin 3) :
    divergence U a (localRows v c) (fun r z => lowRows v B ε c r z - loadRows f ε c r z) := by
  intro r t ht hc hs
  let e := vectorAt r c
  let g := fun z => t z • e
  have hg : TestIn U g := packet_test e ht hc hs
  have hh := h g hg
  have hh' : (∫ z, inner ℝ (v z) (operate A B g z)) = ∫ z in U, inner ℝ (f z) (g z) := by
    rw [L2.inner_def] at hh
    refine Eq.trans (integral_congr_ae ?_) hh
    filter_upwards [(hg.forward A B hu hA hB).rep] with z hz
    rw [hz]
  let F := fun p z => actualCoulombLocalFlux a (localRows v c) r p z *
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
  have hlow := low_integrable (low_sob hu hB v 0 hv ε c r).1 ht.continuous hc hs
  have hload := low_integrable (load_sob hu hf 0 ε c r).1 ht.continuous hc hs
  have hwhole : (∫ z in U, inner ℝ (f z) (g z)) = ∫ z, inner ℝ (f z) (g z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hg.2.2 hm)), inner_zero_right])
  have h0 : (∫ z, ε * inner ℝ (v z) (operate A B g z)) = ∫ z, loadRows f ε c r z * t z := by
    rw [integral_const_mul, hh', hwhole, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by
      simp only [g, loadRows, e, real_inner_smul_right]
      ring)
  simp_rw [heq] at h0
  rw [integral_add hlow (integrable_finsetSum _ hw),integral_finsetSum _ hw] at h0
  change (∫ z, (lowRows v B ε c r z - loadRows f ε c r z) * t z) =
    -∑ p, ∫ z, F p z
  simp only [sub_mul]
  rw [integral_sub hlow hload]
  linarith

theorem all_orders_load (hu : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    {a : Block} (ha : ∀ r j d, ContDiffOn ℝ ∞ (a r j d) U)
    (v : LocalL2) (f : Plane → Fibre) (hf : ContDiffOn ℝ ∞ f U) (ε : ℝ)
    (h : ∀ c, divergence U a (localRows v c)
      (fun r z => lowRows v B ε c r z - loadRows f ε c r z))
    (y : Plane) (hy : y ∈ U) (h0 : ellipticAt a y) (k : ℕ) :
    ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧
      ∀ j c, nativeLocalFourierSobolev V (localRows v c j) k := by
  induction k with
  | zero =>
      refine ⟨U,hu,hy,Subset.rfl,fun j c => ?_⟩
      rw [Nat.cast_zero]
      exact nativeLocalFourierSobolev_order_zero _ _
        (fun _ _ _ => (local_mem v c j).mono_measure Measure.restrict_le_self)
  | succ k ih =>
      obtain ⟨Q,hq,hyq,hqu,hk⟩ := ih
      obtain ⟨V,hv,hyv,hvq,hg⟩ := flux_gain hq (fun r j d => (ha r j d).mono hqu) y hyq h0 k
      refine ⟨V,hv,hyv,hvq.trans hqu,fun j c => ?_⟩
      have hq' : divergence Q a (localRows v c)
          (fun r z => lowRows v B ε c r z - loadRows f ε c r z) :=
        fun r t ht hc hs => h c r t ht hc (hs.trans hqu)
      have hlow (r : Fin 4) : nativeLocalFourierSobolev Q
          (fun z => lowRows v B ε c r z - loadRows f ε c r z) (k : ℝ) :=
        nativeLocalFourierSobolev_sub (low_sob hq (hB.mono hqu) v k hk ε c r)
          (load_sob hq (hf.mono hqu) k ε c r)
      rw [Nat.cast_succ]
      exact hg _ _ (fun j => hk j c) hlow hq' j

theorem weak_smooth_load (hu : IsOpen U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    (hR : ContDiffOn ℝ ∞ (frameMap R) U)
    (σ ε : ℝ) (hs : σ = 1 ∨ σ = -1)
    (he : ∀ r c d z, z ∈ U → ∀ w : Fibre, ε * inner ℝ w (A d z (vectorAt r c)) =
        ∑ j, coeffs R σ r j d z * blockRead w j c)
    (v : LocalL2) (f : Plane → Fibre) (hf : ContDiffOn ℝ ∞ f U)
    (h : ∀ g, TestIn U g → inner ℝ v (bin (operate A B g)) =
      ∫ z in U, inner ℝ (f z) (g z)) : ∃ g : Plane → Fibre, representedHere U v g := by
  have ha := coeffs_smooth hR σ
  exact sob_represent v (fun y hy =>
    all_orders_load hu hB ha v f hf ε (weak_rows_load hu hA hB ha he v f hf h)
      y hy (coeffs_elliptic R σ hs y))

theorem smooth_source_load (hu : IsOpen U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    (hR : ContDiffOn ℝ ∞ (frameMap R) U)
    (ha : ∀ d, EqOn (A d) (frameSymbol primary (frameMap R) d) U)
    (v : LocalL2) (f : Plane → Fibre) (hf : ContDiffOn ℝ ∞ f U)
    (h : ∀ g, TestIn U g → inner ℝ v (bin (reverseOp A B g)) =
      ∫ z in U, inner ℝ (f z) (g z)) : ∃ g : Plane → Fibre, representedHere U v g := by
  refine weak_smooth_load hu (oppA_smooth A U hu hA) (oppB_smooth A B U hu hA hB)
    hR 1 (-1) (Or.inl rfl) ?_ v f hf ?_
  · intro r c d z hz w
    simp only [oppA,ha d hz,ContinuousLinearMap.neg_apply,inner_neg_right,neg_mul,one_mul,neg_neg]
    exact block_dual R r c d z w
  · intro g hg
    have hReverse : reverseOp A B g = operate (oppA A) (oppB A B) g := by
      funext z
      by_cases hz : z ∈ U
      · exact reverse_apply A B U hu hA g hg.1.contDiffOn z hz
      · have hs : z ∉ tsupport g := fun hm => hz (hg.2.2 hm)
        have hLeft : z ∉ tsupport (reverseOp A B g) :=
          fun hm => hs (reverseOp_support A B g hm)
        have hRight : z ∉ tsupport (operate (oppA A) (oppB A B) g) :=
          fun hm => hs (operate_support (oppA A) (oppB A B) g hm)
        exact (image_eq_zero_of_notMem_tsupport hLeft).trans
          (image_eq_zero_of_notMem_tsupport hRight).symm
    rw [← hReverse]
    exact h g hg

#print axioms one_local_sob
#print axioms load_sob
#print axioms weak_rows_load
#print axioms all_orders_load
#print axioms weak_smooth_load
#print axioms smooth_source_load

end Knot036.Harmonic
end