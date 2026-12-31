import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul

open Set Function MeasureTheory
open scoped BigOperators ContDiff ENNReal Classical InnerProductSpace
run_cmd Lean.logInfo "LOCAL_WEIGHTED_MATRIX_IBP:BEGIN_NOT_PASS"
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.LocalWeightedMatrixIBP

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def matrixAct {r s : ℕ} (A : Matrix (Fin s) (Fin r) ℝ) (v : E r) : E s :=
  WithLp.toLp 2 (A.mulVec (WithLp.ofLp v))

def localOperator {n r s : ℕ} (A : Fin n → E n → Matrix (Fin s) (Fin r) ℝ)
    (B : E n → Matrix (Fin s) (Fin r) ℝ) (f : E n → E r) : E n → E s :=
  fun x => (∑ i, matrixAct (A i x) (fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i))) +
    matrixAct (B x) (f x)

def localAdjoint {n r s : ℕ} (U : Set (E n)) (rho : E n → ℝ)
    (A : Fin n → E n → Matrix (Fin s) (Fin r) ℝ)
    (B : E n → Matrix (Fin s) (Fin r) ℝ) (psi : E n → E s) : E n → E r :=
  fun x => if x ∈ U then
    -(rho x)⁻¹ • (∑ i, fderiv ℝ (fun y => rho y • matrixAct (A i y).transpose (psi y)) x
      (EuclideanSpace.basisFun (Fin n) ℝ i)) + matrixAct (B x).transpose (psi x)
    else 0

def localWeightedVolume {n : ℕ} (U : Set (E n)) (rho : E n → ℝ) : Measure (E n) :=
  (volume.restrict U).withDensity (fun x => ENNReal.ofReal (rho x))

theorem matrixAct_value {r s : ℕ} :
    (matrixAct : Matrix (Fin s) (Fin r) ℝ → E r → E s) =
      fun A v => WithLp.toLp 2 (A.mulVec (WithLp.ofLp v)) := rfl

theorem localOperator_value {n r s : ℕ} :
    (localOperator : (Fin n → E n → Matrix (Fin s) (Fin r) ℝ) →
      (E n → Matrix (Fin s) (Fin r) ℝ) → (E n → E r) → E n → E s) =
    fun A B f x => (∑ i, matrixAct (A i x) (fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i))) +
      matrixAct (B x) (f x) := rfl

theorem localAdjoint_value {n r s : ℕ} :
    (localAdjoint : Set (E n) → (E n → ℝ) →
      (Fin n → E n → Matrix (Fin s) (Fin r) ℝ) →
      (E n → Matrix (Fin s) (Fin r) ℝ) → (E n → E s) → E n → E r) =
    fun U rho A B psi x => if x ∈ U then
      -(rho x)⁻¹ • (∑ i, fderiv ℝ (fun y => rho y • matrixAct (A i y).transpose (psi y)) x
        (EuclideanSpace.basisFun (Fin n) ℝ i)) + matrixAct (B x).transpose (psi x)
      else 0 := rfl

theorem localWeightedVolume_value {n : ℕ} :
    (localWeightedVolume : Set (E n) → (E n → ℝ) → Measure (E n)) =
      fun U rho => (volume.restrict U).withDensity (fun x => ENNReal.ofReal (rho x)) := rfl

run_cmd Lean.logInfo "LOCAL_WEIGHTED_MATRIX_IBP:DATA_NOT_PASS"

private theorem compact_cutoff {n : ℕ} {K U : Set (E n)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ chi : E n → ℝ, ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧
      tsupport chi ⊆ U ∧ ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, chi x = 1 := by
  obtain ⟨W, hWo, hKW, hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨V, hVo, hKV, hVW, hVc⟩ :=
    exists_open_between_and_isCompact_closure hK hWo hKW
  obtain ⟨chi, hchi, hchiRange, hchiSupport, hchiOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hWo isClosed_closure hVW
  refine ⟨chi, hchi, ?_, ?_, V, hVo, hKV, ?_⟩
  · change IsCompact (tsupport chi)
    rw [tsupport, hchiSupport]
    exact hWc
  · rw [tsupport, hchiSupport]
    exact hWU
  · intro x hx
    exact (hchiOne x).mp (subset_closure hx)

private theorem weighted_integral_eq {n : ℕ} (U : Set (E n)) (rho g : E n → ℝ)
    (hU : IsOpen U) (hrho : ContDiffOn ℝ ∞ rho U) (hpos : ∀ x ∈ U, 0 < rho x) :
    (∫ x, g x ∂(localWeightedVolume U rho)) = ∫ x in U, rho x * g x := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal (rho x)) (volume.restrict U) :=
    (hrho.continuousOn.aemeasurable hU.measurableSet).ennreal_ofReal
  rw [localWeightedVolume, integral_withDensity_eq_integral_toReal_smul₀ hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  simp [ENNReal.toReal_ofReal (le_of_lt (hpos x hx)), smul_eq_mul]

private theorem adjoint_tsupport_subset {n r s : ℕ} (U : Set (E n)) (rho : E n → ℝ)
    (A : Fin n → E n → Matrix (Fin s) (Fin r) ℝ)
    (B : E n → Matrix (Fin s) (Fin r) ℝ) (psi : E n → E s) :
    tsupport (localAdjoint U rho A B psi) ⊆ tsupport psi := by
  apply closure_minimal _ (isClosed_tsupport psi)
  intro x hx
  by_contra hxs
  have hp : psi =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxs
  have hp0 : psi x = 0 := hp.self_of_nhds
  have hd (i : Fin n) : fderiv ℝ (fun y => rho y • matrixAct (A i y).transpose (psi y)) x = 0 := by
    have he : (fun y => rho y • matrixAct (A i y).transpose (psi y)) =ᶠ[nhds x] 0 := by
      filter_upwards [hp] with y hy
      simp [hy, matrixAct, Matrix.mulVec_zero]
    simpa using he.fderiv_eq
  have hsum : (∑ i, fderiv ℝ (fun y => rho y • matrixAct (A i y).transpose (psi y)) x
      (EuclideanSpace.basisFun (Fin n) ℝ i)) = 0 := by
    simp only [hd, ContinuousLinearMap.zero_apply, Finset.sum_const_zero]
  have hz : localAdjoint U rho A B psi x = 0 := by
    by_cases hxU : x ∈ U
    · simp only [localAdjoint, if_pos hxU, hsum, smul_zero, neg_zero, zero_add, hp0]
      simp [matrixAct, Matrix.mulVec_zero]
    · simp [localAdjoint, hxU]
  exact hx hz

private theorem matrixAct_contDiffAt {n r s : ℕ} (C : E n → Matrix (Fin s) (Fin r) ℝ)
    (v : E n → E r) (x : E n)
    (hC : ∀ a b, ContDiffAt ℝ ∞ (fun y => C y a b) x)
    (hv : ContDiffAt ℝ ∞ v x) : ContDiffAt ℝ ∞ (fun y => matrixAct (C y) (v y)) x := by
  apply contDiffAt_piLp' 2
  intro a
  change ContDiffAt ℝ ∞ (fun y => ∑ b, C y a b * v y b) x
  exact ContDiffAt.sum fun b _ => (hC a b).mul ((contDiffAt_piLp 2).mp hv b)

private theorem adjoint_contDiff {n r s : ℕ} (U : Set (E n)) (rho : E n → ℝ)
    (A : Fin n → E n → Matrix (Fin s) (Fin r) ℝ)
    (B : E n → Matrix (Fin s) (Fin r) ℝ) (psi : E n → E s)
    (hU : IsOpen U) (hrho : ContDiffOn ℝ ∞ rho U) (hpos : ∀ x ∈ U, 0 < rho x)
    (hA : ∀ i a b, ContDiffOn ℝ ∞ (fun x => A i x a b) U)
    (hB : ∀ a b, ContDiffOn ℝ ∞ (fun x => B x a b) U)
    (hpsi : ContDiff ℝ ∞ psi) (hs : tsupport psi ⊆ U) :
    ContDiff ℝ ∞ (localAdjoint U rho A B psi) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · have hr : ContDiffAt ℝ ∞ rho x := (hrho x hx).contDiffAt (hU.mem_nhds hx)
    have ha (i : Fin n) : ContDiffAt ℝ ∞ (fun y => matrixAct (A i y).transpose (psi y)) x := by
      apply matrixAct_contDiffAt
      · intro a b
        exact (hA i b a x hx).contDiffAt (hU.mem_nhds hx)
      · exact hpsi.contDiffAt
    have hb : ContDiffAt ℝ ∞ (fun y => matrixAct (B y).transpose (psi y)) x := by
      apply matrixAct_contDiffAt
      · intro a b
        exact (hB b a x hx).contDiffAt (hU.mem_nhds hx)
      · exact hpsi.contDiffAt
    have hd (i : Fin n) : ContDiffAt ℝ ∞
        (fun y => fderiv ℝ (fun z => rho z • matrixAct (A i z).transpose (psi z)) y
          (EuclideanSpace.basisFun (Fin n) ℝ i)) x := by
      exact ((hr.smul (ha i)).fderiv_right (by simp)).clm_apply contDiffAt_const
    have hv : ContDiffAt ℝ ∞ (fun y => -(rho y)⁻¹ •
        (∑ i, fderiv ℝ (fun z => rho z • matrixAct (A i z).transpose (psi z)) y
          (EuclideanSpace.basisFun (Fin n) ℝ i)) + matrixAct (B y).transpose (psi y)) x := by
      exact ((hr.inv (ne_of_gt (hpos x hx))).neg.smul (ContDiffAt.sum fun i _ => hd i)).add hb
    apply hv.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [localAdjoint, hy]
  · have hxs : x ∉ tsupport psi := fun h => hx (hs h)
    have hzero : localAdjoint U rho A B psi =ᶠ[nhds x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hxs (adjoint_tsupport_subset U rho A B psi h))
    exact contDiffAt_const.congr_of_eventuallyEq hzero

private def cutoffExtend {n r : ℕ} (U : Set (E n)) (chi : E n → ℝ)
    (f : E n → E r) : E n → E r :=
  fun x => if x ∈ U then chi x • f x else 0

private theorem cutoffExtend_tsupport {n r : ℕ} (U : Set (E n)) (chi : E n → ℝ)
    (f : E n → E r) : tsupport (cutoffExtend U chi f) ⊆ tsupport chi := by
  apply closure_minimal _ (isClosed_tsupport chi)
  intro x hx
  by_contra hxs
  have hz : chi x = 0 := image_eq_zero_of_notMem_tsupport hxs
  have : cutoffExtend U chi f x = 0 := by simp [cutoffExtend, hz]
  exact hx this

private theorem cutoffExtend_smooth {n r : ℕ} (U : Set (E n)) (chi : E n → ℝ)
    (f : E n → E r) (hU : IsOpen U) (hchi : ContDiff ℝ ∞ chi)
    (hchiU : tsupport chi ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (cutoffExtend U chi f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · have hlocal := hchi.contDiffAt.smul ((hf x hx).contDiffAt (hU.mem_nhds hx))
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [cutoffExtend, hy]
  · have hxs : x ∉ tsupport chi := fun h => hx (hchiU h)
    have hzero : cutoffExtend U chi f =ᶠ[nhds x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hxs (cutoffExtend_tsupport U chi f h))
    exact contDiffAt_const.congr_of_eventuallyEq hzero

private theorem scalar_compact_ibp {n : ℕ} (f g : E n → ℝ) (v : E n)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∫ x, g x * fderiv ℝ f x v) = -∫ x, fderiv ℝ g x v * f x := by
  have hdf : Continuous (fun x => fderiv ℝ f x v) :=
    (hf.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have hdg : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (hdg.mul hf.continuous).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ v).mul_right)
  · exact (hg.continuous.mul hdf).integrable_of_hasCompactSupport hc.mul_right
  · exact (hg.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_right
  · intro x hx
    exact hg.differentiable (by simp) x
  · intro x hx
    exact hf.differentiable (by simp) x

private theorem inner_compact_left {n r : ℕ} (u v : E n → E r)
    (hu : HasCompactSupport u) : HasCompactSupport (fun x => ⟪u x, v x⟫_ℝ) := by
  apply hu.mono'
  intro x hx
  by_contra h
  have hz : u x = 0 := image_eq_zero_of_notMem_tsupport h
  exact hx (by simp [hz])

private theorem inner_compact_ibp {n r : ℕ} (f g : E n → E r) (v : E n)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∫ x, ⟪g x, fderiv ℝ f x v⟫_ℝ) = -∫ x, ⟪fderiv ℝ g x v, f x⟫_ℝ := by
  have hdf : Continuous (fun x => fderiv ℝ f x v) :=
    (hf.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have hdg : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have h1 : Integrable (fun x => ⟪fderiv ℝ g x v, f x⟫_ℝ) :=
    (hdg.inner hf.continuous).integrable_of_hasCompactSupport
      (inner_compact_left _ _ (hc.fderiv_apply ℝ v))
  have h2 : Integrable (fun x => ⟪g x, fderiv ℝ f x v⟫_ℝ) :=
    (hg.continuous.inner hdf).integrable_of_hasCompactSupport (inner_compact_left _ _ hc)
  have h3 : Integrable (fun x => ⟪g x, f x⟫_ℝ) :=
    (hg.continuous.inner hf.continuous).integrable_of_hasCompactSupport (inner_compact_left _ _ hc)
  simp_rw [← innerSL_apply_apply]
  exact (integral_bilinear_fderiv_right_eq_neg_left_of_integrable
      (μ := volume) (f := g) (g := f) (v := v) (B := innerSL ℝ)
      h1 h2 h3 (fun x _ => hg.differentiable (by simp) x)
      (fun x _ => hf.differentiable (by simp) x))

private theorem matrixAct_transpose_inner {r s : ℕ} (M : Matrix (Fin s) (Fin r) ℝ)
    (v : E r) (w : E s) : ⟪matrixAct M v, w⟫_ℝ = ⟪v, matrixAct M.transpose w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matrixAct,
    PiLp.toLp_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem local_weighted_matrix_ibp {n r s : ℕ} (U : Set (E n)) (rho : E n → ℝ)
    (A : Fin n → E n → Matrix (Fin s) (Fin r) ℝ)
    (B : E n → Matrix (Fin s) (Fin r) ℝ) (f : E n → E r) (psi : E n → E s)
    (hU : IsOpen U) (hrho : ContDiffOn ℝ ∞ rho U) (hpos : ∀ x ∈ U, 0 < rho x)
    (hA : ∀ i a b, ContDiffOn ℝ ∞ (fun x => A i x a b) U)
    (hB : ∀ a b, ContDiffOn ℝ ∞ (fun x => B x a b) U)
    (hf : ContDiffOn ℝ ∞ f U) (hpsi : ContDiff ℝ ∞ psi)
    (hc : HasCompactSupport psi) (hs : tsupport psi ⊆ U) :
    ContDiff ℝ ∞ (localAdjoint U rho A B psi) ∧
    HasCompactSupport (localAdjoint U rho A B psi) ∧
    tsupport (localAdjoint U rho A B psi) ⊆ tsupport psi ∧
    (∫ x, ⟪localOperator A B f x, psi x⟫_ℝ ∂(localWeightedVolume U rho)) =
      ∫ x, ⟪f x, localAdjoint U rho A B psi x⟫_ℝ ∂(localWeightedVolume U rho) := by
  have hsupport := adjoint_tsupport_subset U rho A B psi
  have hcompact : HasCompactSupport (localAdjoint U rho A B psi) :=
    hc.of_isClosed_subset (isClosed_tsupport _) hsupport
  refine ⟨?_, hcompact, hsupport, ?_⟩
  · exact adjoint_contDiff U rho A B psi hU hrho hpos hA hB hpsi hs
  · obtain ⟨chi, hchi, hchic, hchiU, V, hVo, hKV, hV⟩ := compact_cutoff hc hU hs
    let F : E n → E r := cutoffExtend U chi f
    have hF : ContDiff ℝ ∞ F := cutoffExtend_smooth U chi f hU hchi hchiU hf
    let G : Fin n → E n → E r := fun i y => rho y • matrixAct (A i y).transpose (psi y)
    have hG (i : Fin n) : ContDiffOn ℝ ∞ (G i) U := by
      intro x hx
      have hr : ContDiffAt ℝ ∞ rho x := (hrho x hx).contDiffAt (hU.mem_nhds hx)
      have ha : ContDiffAt ℝ ∞ (fun y => matrixAct (A i y).transpose (psi y)) x := by
        apply matrixAct_contDiffAt
        · intro a b
          exact (hA i b a x hx).contDiffAt (hU.mem_nhds hx)
        · exact hpsi.contDiffAt
      exact (hr.smul ha).contDiffWithinAt
    let T : Fin n → E n → E r := fun i => cutoffExtend U chi (G i)
    have hT (i : Fin n) : ContDiff ℝ ∞ (T i) := cutoffExtend_smooth U chi (G i) hU hchi hchiU (hG i)
    have hTc (i : Fin n) : HasCompactSupport (T i) :=
      hchic.of_isClosed_subset (isClosed_tsupport _) (cutoffExtend_tsupport U chi (G i))
    have hIBP (i : Fin n) :
        (∫ x, ⟪T i x, fderiv ℝ F x (EuclideanSpace.basisFun (Fin n) ℝ i)⟫_ℝ) =
        -∫ x, ⟪fderiv ℝ (T i) x (EuclideanSpace.basisFun (Fin n) ℝ i), F x⟫_ℝ :=
      inner_compact_ibp F (T i) (EuclideanSpace.basisFun (Fin n) ℝ i) hF (hT i) (hTc i)
    let G0 : E n → E r := fun y => rho y • matrixAct (B y).transpose (psi y)
    have hG0 : ContDiffOn ℝ ∞ G0 U := by
      intro x hx
      have hr : ContDiffAt ℝ ∞ rho x := (hrho x hx).contDiffAt (hU.mem_nhds hx)
      have hb : ContDiffAt ℝ ∞ (fun y => matrixAct (B y).transpose (psi y)) x := by
        apply matrixAct_contDiffAt
        · intro a b
          exact (hB b a x hx).contDiffAt (hU.mem_nhds hx)
        · exact hpsi.contDiffAt
      exact (hr.smul hb).contDiffWithinAt
    let T0 : E n → E r := cutoffExtend U chi G0
    have hT0 : ContDiff ℝ ∞ T0 := cutoffExtend_smooth U chi G0 hU hchi hchiU hG0
    have hT0c : HasCompactSupport T0 :=
      hchic.of_isClosed_subset (isClosed_tsupport _) (cutoffExtend_tsupport U chi G0)
    have hFnear (x : E n) (hx : x ∈ tsupport psi) : F =ᶠ[nhds x] f := by
      filter_upwards [hU.mem_nhds (hs hx), hVo.mem_nhds (hKV hx)] with y hyU hyV
      simp [F, cutoffExtend, hyU, hV y hyV]
    have hTnear (i : Fin n) (x : E n) (hx : x ∈ tsupport psi) : T i =ᶠ[nhds x] G i := by
      filter_upwards [hU.mem_nhds (hs hx), hVo.mem_nhds (hKV hx)] with y hyU hyV
      simp [T, cutoffExtend, hyU, hV y hyV]
    have hT0near (x : E n) (hx : x ∈ tsupport psi) : T0 =ᶠ[nhds x] G0 := by
      filter_upwards [hU.mem_nhds (hs hx), hVo.mem_nhds (hKV hx)] with y hyU hyV
      simp [T0, cutoffExtend, hyU, hV y hyV]
    have hTsup (i : Fin n) : tsupport (T i) ⊆ tsupport psi := by
      apply closure_minimal _ (isClosed_tsupport psi)
      intro x hx
      by_contra hp
      have hz : psi x = 0 := image_eq_zero_of_notMem_tsupport hp
      have hzT : T i x = 0 := by simp [T, cutoffExtend, G, hz, matrixAct, Matrix.mulVec_zero]
      exact hx hzT
    have hT0sup : tsupport T0 ⊆ tsupport psi := by
      apply closure_minimal _ (isClosed_tsupport psi)
      intro x hx
      by_contra hp
      have hz : psi x = 0 := image_eq_zero_of_notMem_tsupport hp
      have hzT : T0 x = 0 := by simp [T0, cutoffExtend, G0, hz, matrixAct, Matrix.mulVec_zero]
      exact hx hzT
    have hL (x : E n) (hxU : x ∈ U) :
        rho x * ⟪localOperator A B f x, psi x⟫_ℝ =
          (∑ i, ⟪T i x, fderiv ℝ F x (EuclideanSpace.basisFun (Fin n) ℝ i)⟫_ℝ) +
          ⟪T0 x, F x⟫_ℝ := by
      by_cases hx : x ∈ tsupport psi
      · have hfx : F x = f x := (hFnear x hx).self_of_nhds
        have hfd : fderiv ℝ F x = fderiv ℝ f x := (hFnear x hx).fderiv_eq
        have htx (i : Fin n) : T i x = G i x := (hTnear i x hx).self_of_nhds
        have ht0 : T0 x = G0 x := (hT0near x hx).self_of_nhds
        simp only [localOperator, inner_add_left, sum_inner, Finset.mul_sum, mul_add,
          htx, ht0, hfx, hfd, G, G0, real_inner_smul_left, matrixAct_transpose_inner,
          real_inner_comm]
        simp [Matrix.transpose_transpose, real_inner_smul_right, matrixAct_transpose_inner,
          real_inner_comm]
        left
        rw [real_inner_comm, matrixAct_transpose_inner]
      · have hp : psi x = 0 := image_eq_zero_of_notMem_tsupport hx
        have ht (i : Fin n) : T i x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hTsup i h))
        have ht0 : T0 x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hT0sup h))
        simp [hp, ht, ht0]
    have hR (x : E n) (hxU : x ∈ U) :
        rho x * ⟪f x, localAdjoint U rho A B psi x⟫_ℝ =
          -(∑ i, ⟪fderiv ℝ (T i) x (EuclideanSpace.basisFun (Fin n) ℝ i), F x⟫_ℝ) +
          ⟪T0 x, F x⟫_ℝ := by
      by_cases hx : x ∈ tsupport psi
      · have hfx : F x = f x := (hFnear x hx).self_of_nhds
        have htd (i : Fin n) : fderiv ℝ (T i) x = fderiv ℝ (G i) x := (hTnear i x hx).fderiv_eq
        have ht0 : T0 x = G0 x := (hT0near x hx).self_of_nhds
        simp only [localAdjoint, if_pos hxU, htd, hfx, ht0, G, G0,
          inner_add_right, inner_neg_right, real_inner_smul_right, inner_sum,
          matrixAct_transpose_inner, real_inner_smul_left, real_inner_comm]
        field_simp [ne_of_gt (hpos x hxU)]
      · have ha : localAdjoint U rho A B psi x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (hsupport h))
        have hd (i : Fin n) : fderiv ℝ (T i) x = 0 :=
          fderiv_of_notMem_tsupport ℝ (fun h => hx (hTsup i h))
        have ht0 : T0 x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hT0sup h))
        simp [ha, hd, ht0]
    have hLglob : (∫ x in U, rho x * ⟪localOperator A B f x, psi x⟫_ℝ) =
        ∫ x, (∑ i, ⟪T i x, fderiv ℝ F x (EuclideanSpace.basisFun (Fin n) ℝ i)⟫_ℝ) + ⟪T0 x, F x⟫_ℝ := by
      rw [← integral_indicator hU.measurableSet]
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ U
      · simpa [hx] using hL x hx
      · have ht (i : Fin n) : T i x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (hs (hTsup i h)))
        have ht0 : T0 x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs (hT0sup h)))
        simp [hx, ht, ht0]
    have hRglob : (∫ x in U, rho x * ⟪f x, localAdjoint U rho A B psi x⟫_ℝ) =
        ∫ x, -(∑ i, ⟪fderiv ℝ (T i) x (EuclideanSpace.basisFun (Fin n) ℝ i), F x⟫_ℝ) + ⟪T0 x, F x⟫_ℝ := by
      rw [← integral_indicator hU.measurableSet]
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ U
      · simpa [hx] using hR x hx
      · have hd (i : Fin n) : fderiv ℝ (T i) x = 0 :=
          fderiv_of_notMem_tsupport ℝ (fun h => hx (hs (hTsup i h)))
        have ht0 : T0 x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs (hT0sup h)))
        simp [hx, hd, ht0]
    have hLi (i : Fin n) : Integrable (fun x => ⟪T i x,
        fderiv ℝ F x (EuclideanSpace.basisFun (Fin n) ℝ i)⟫_ℝ) := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact (hT i).continuous.inner ((hF.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const)
      · exact inner_compact_left _ _ (hTc i)
    have hRi (i : Fin n) : Integrable (fun x => ⟪fderiv ℝ (T i) x
        (EuclideanSpace.basisFun (Fin n) ℝ i), F x⟫_ℝ) := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact (((hT i).fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const).inner hF.continuous
      · exact inner_compact_left _ _ ((hTc i).fderiv_apply ℝ _)
    have h0 : Integrable (fun x => ⟪T0 x, F x⟫_ℝ) :=
      (hT0.continuous.inner hF.continuous).integrable_of_hasCompactSupport (inner_compact_left _ _ hT0c)
    rw [weighted_integral_eq U rho (fun x => ⟪localOperator A B f x, psi x⟫_ℝ) hU hrho hpos,
      weighted_integral_eq U rho (fun x => ⟪f x, localAdjoint U rho A B psi x⟫_ℝ) hU hrho hpos,
      hLglob, hRglob]
    have hn : Integrable (fun x => -(∑ i, ⟪fderiv ℝ (T i) x
        (EuclideanSpace.basisFun (Fin n) ℝ i), F x⟫_ℝ)) := by
      have heq : (fun x => -(∑ i, ⟪fderiv ℝ (T i) x
          (EuclideanSpace.basisFun (Fin n) ℝ i), F x⟫_ℝ)) =
          -(fun x => ∑ i, ⟪fderiv ℝ (T i) x
            (EuclideanSpace.basisFun (Fin n) ℝ i), F x⟫_ℝ) := by
        funext x
        rfl
      rw [heq]
      exact (integrable_finsetSum Finset.univ (fun i _ => hRi i)).neg
    rw [integral_add (integrable_finsetSum _ (fun i _ => hLi i)) h0]
    rw [integral_add (f := fun x => -(∑ i, ⟪fderiv ℝ (T i) x
      (EuclideanSpace.basisFun (Fin n) ℝ i), F x⟫_ℝ)) hn h0]
    rw [integral_finsetSum _ (fun i _ => hLi i), integral_neg,
      integral_finsetSum _ (fun i _ => hRi i)]
    congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => hIBP i)

run_cmd Lean.logInfo "LOCAL_WEIGHTED_MATRIX_IBP:END_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.LocalWeightedMatrixIBP
