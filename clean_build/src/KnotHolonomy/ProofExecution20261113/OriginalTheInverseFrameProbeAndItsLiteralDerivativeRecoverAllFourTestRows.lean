import KnotHolonomy.ProofExecution20261113.OriginalEveryCompactCovariantProbeUsesTheSamePulledFirstRow
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open Filter MeasureTheory Set
open scoped _root_.Topology InnerProductSpace Classical ENNReal ContDiff

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "F₃" => (ℝ × EuclideanSpace ℝ (Fin 3))
local notation "ℍᵣ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheInverseFrameProbeAndItsLiteralDerivativeRecoverAllFourTestRows

open private covariant_memLp from
  KnotHolonomy.ProofExecution20261113.OriginalEveryCompactCovariantProbeUsesTheSamePulledFirstRow

private theorem inverse_frame_regular
    (V : Set E₄) (R : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ)
    (T : E₄ → ℍᵣ →L[ℝ] ℍᵣ)
    (hT : ContDiffOn ℝ 1 T V)
    (heq : ∀ z, T z = (R z : ℍᵣ →L[ℝ] ℍᵣ))
    (φ : E₄ → ℍᵣ) (hφ : ContDiff ℝ 1 φ) :
    ContDiffOn ℝ 1 (fun z => (R z).symm (φ z)) V := by
  let J : (ℍᵣ →L[ℝ] ℍᵣ) →L[ℝ] (ℍᵣ →L[ℝ] ℍᵣ) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := ℍᵣ) (F := ℍᵣ)).toLinearIsometry.toContinuousLinearMap
  have hJlin : ContDiff ℝ 1 (fun a : ℍᵣ →L[ℝ] ℍᵣ => J a) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℍᵣ →L[ℝ] ℍᵣ)
      (F := ℍᵣ →L[ℝ] ℍᵣ) (n := 1) (f := J)
  have hJ : ContDiffOn ℝ 1 (fun z => J (T z)) V :=
    ContDiff.fun_comp_contDiffOn (g := fun a => J a) (f := T) hJlin hT
  have hsymm : ∀ z, J (T z) = ((R z).symm : ℍᵣ →L[ℝ] ℍᵣ) := by
    intro z
    rw [heq z]
    exact (R z).adjoint_eq_symm
  refine (hJ.clm_apply hφ.contDiffOn).congr ?_
  intro z _
  exact congrArg (fun f : ℍᵣ →L[ℝ] ℍᵣ => f (φ z)) (hsymm z).symm

private theorem extend_inverse_probe
    (V : Set E₄) (hV : IsOpen V)
    (φ v : E₄ → ℍᵣ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ V)
    (hv : ContDiffOn ℝ 1 v V)
    (hzero : ∀ z, φ z = 0 → v z = 0) :
    ContDiff ℝ 1 v ∧ HasCompactSupport v ∧ tsupport v ⊆ tsupport φ := by
  have hsub : tsupport v ⊆ tsupport φ := by
    apply closure_mono
    intro z hz h
    exact hz (hzero z h)
  have hcompact : IsCompact (tsupport φ) := hk
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,
    hcompact.of_isClosed_subset (isClosed_tsupport v) hsub, hsub⟩
  intro z
  by_cases hz : z ∈ tsupport φ
  · exact hv.contDiffAt (hV.mem_nhds (hs hz))
  have heq : v =ᶠ[𝓝 z] fun _ => (0 : ℍᵣ) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
    exact hzero y (image_eq_zero_of_notMem_tsupport (show y ∉ tsupport φ from hy))
  exact contDiffAt_const.congr_of_eventuallyEq heq

private theorem literal_derivative
    (V : Set E₄) (χ : E₄ → F₃) (φ v : E₄ → ℍᵣ)
    (hv : ContDiff ℝ 1 v) (hsub : tsupport v ⊆ tsupport φ)
    (hinv : ∀ z ∈ V, (fderiv ℝ χ z).IsInvertible) :
    let L := fun z => (fderiv ℝ v z).comp (fderiv ℝ χ z).inverse
    (∀ z ∉ tsupport φ, L z = 0) ∧
    (∀ z ∈ V, HasFDerivAt v ((L z).comp (fderiv ℝ χ z)) z) := by
  intro L
  constructor
  · intro z hz
    have hzv : z ∉ tsupport v := fun h => hz (hsub h)
    have hd := fderiv_of_notMem_tsupport ℝ hzv
    apply ContinuousLinearMap.ext
    intro y
    change fderiv ℝ v z ((fderiv ℝ χ z).inverse y) = 0
    rw [hd]
    rfl
  · intro z hz
    have hcomp : (L z).comp (fderiv ℝ χ z) = fderiv ℝ v z := by
      apply ContinuousLinearMap.ext
      intro y
      change fderiv ℝ v z ((fderiv ℝ χ z).inverse (fderiv ℝ χ z y)) = _
      rw [(hinv z hz).inverse_apply_self]
    rw [hcomp]
    exact (hv.differentiable one_ne_zero z).hasFDerivAt

private theorem constant_column_derivative
    (T : E₄ → ℍᵣ →L[ℝ] ℍᵣ) (z e : E₄)
    (hT : DifferentiableAt ℝ T z) (x : ℍᵣ) :
    fderiv ℝ (fun w => T w x) z e = fderiv ℝ T z e x := by
  have hx : DifferentiableAt ℝ (fun _ : E₄ => x) z := differentiableAt_const x
  have hd := fderiv_clm_apply hT hx
  have he := congrArg (fun f : E₄ →L[ℝ] ℍᵣ => f e) hd
  change fderiv ℝ (fun w => T w x) z e =
    T z (fderiv ℝ (fun _ : E₄ => x) z e) + fderiv ℝ T z e x at he
  rw [fderiv_const_apply, zero_apply, map_zero, zero_add] at he
  exact he

private theorem moving_column_derivative
    (T : E₄ → ℍᵣ →L[ℝ] ℍᵣ) (φ v : E₄ → ℍᵣ)
    (z e : E₄) (c : ℍᵣ) (hT : DifferentiableAt ℝ T z)
    (hv : DifferentiableAt ℝ v z) (hval : ∀ w, T w (v w) = φ w)
    (hcol : ∀ x, fderiv ℝ (fun w => T w x) z e = T z x * c - c * T z x) :
    T z (fderiv ℝ v z e) = fderiv ℝ φ z e + c * φ z - φ z * c := by
  have hconst : fderiv ℝ T z e (v z) = φ z * c - c * φ z := by
    rw [← constant_column_derivative T z e hT (v z), hcol, hval]
  have hprod := fderiv_clm_apply hT hv
  have heq : (fun w => T w (v w)) = φ := funext hval
  rw [heq] at hprod
  have he := congrArg (fun f : E₄ →L[ℝ] ℍᵣ => f e) hprod
  change fderiv ℝ φ z e = T z (fderiv ℝ v z e) + fderiv ℝ T z e (v z) at he
  rw [hconst] at he
  rw [he]
  abel

private theorem transport_weighted_derivative
    (T : ℍᵣ →L[ℝ] ℍᵣ) (L : F₃ →L[ℝ] ℍᵣ)
    (D : Fin 4 → F₃) (m : Fin 4 → ℝ)
    (χ : E₄ → F₃) (v : E₄ → ℍᵣ) (z e : E₄)
    (hd : HasFDerivAt v (L.comp (fderiv ℝ χ z)) z)
    (hχ : fderiv ℝ χ z e = ∑ k, m k • D k) :
    (∑ k, m k • T (L (D k))) = T (fderiv ℝ v z e) := by
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, hχ]
  simp only [map_sum, map_smul]

private theorem transport_weighted_products
    (R : ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ)
    (hmul : ∀ x y, R (x * y) = R x * R y)
    (m : Fin 4 → ℝ) (d B A : Fin 4 → ℍᵣ)
    (v p : ℍᵣ) (hp : R v = p) :
    (∑ k, m k • R (d k + B k * v - v * A k)) =
      (∑ k, m k • R (d k)) + (∑ k, m k • R (B k)) * p -
        p * (∑ k, m k • R (A k)) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [map_sub, map_add, hmul, hmul, hp, smul_sub, smul_add,
    smul_mul_assoc, mul_smul_comm]

private theorem combine_frame_corrections
    (d c b a p u Bc Ac : ℍᵣ)
    (hd : d = u + c * p - p * c)
    (hb : c + b = Bc) (ha : c + a = Ac) :
    d + b * p - p * a = u + Bc * p - p * Ac := by
  rw [hd, ← hb, ← ha, add_mul, mul_add]
  abel

private theorem recover_row
    (R : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ)
    (T : E₄ → ℍᵣ →L[ℝ] ℍᵣ)
    (heq : ∀ w x, T w x = R w x)
    (χ : E₄ → F₃) (v φ : E₄ → ℍᵣ)
    (z e : E₄) (L : F₃ →L[ℝ] ℍᵣ)
    (D : Fin 4 → F₃) (m : Fin 4 → ℝ)
    (B A : Fin 4 → ℍᵣ) (c Bc Ac : ℍᵣ)
    (hT : DifferentiableAt ℝ T z)
    (hmul : ∀ x y, R z (x * y) = R z x * R z y)
    (hcol : ∀ x, fderiv ℝ (fun w => R w x) z e =
      R z x * c - c * R z x)
    (hval : ∀ w, R w (v w) = φ w)
    (hd : HasFDerivAt v (L.comp (fderiv ℝ χ z)) z)
    (hχ : fderiv ℝ χ z e = ∑ k, m k • D k)
    (hB : c + (∑ k, m k • R z (B k)) = Bc)
    (hA : c + (∑ k, m k • R z (A k)) = Ac) :
    (∑ k, m k • R z (L (D k) + B k * v z - v z * A k)) =
      fderiv ℝ φ z e + Bc * φ z - φ z * Ac := by
  have hTv : ∀ w, T w (v w) = φ w := fun w => (heq w _).trans (hval w)
  have hTc : ∀ x, fderiv ℝ (fun w => T w x) z e =
      T z x * c - c * T z x := by
    intro x
    simp only [heq]
    exact hcol x
  have hmove := moving_column_derivative T φ v z e c hT hd.differentiableAt hTv hTc
  have hsum := transport_weighted_derivative (T z) L D m χ v z e hd hχ
  have hdir : (∑ k, m k • R z (L (D k))) =
      fderiv ℝ φ z e + c * φ z - φ z * c := by
    simpa only [heq] using hsum.trans hmove
  refine (transport_weighted_products (R z) hmul m (fun k => L (D k))
    B A (v z) (φ z) (hval z)).trans ?_
  exact combine_frame_corrections _ _ _ _ _ _ _ _ hdir hB hA

theorem the_inverse_frame_probe_and_its_literal_derivative_recover_all_four_test_rows :
  ∀ (V : Set E₄), IsOpen V →
  ∀ (χ : E₄ → F₃) (D : Fin 4 → E₄ → F₃) (M : Fin 4 → Fin 4 → E₄ → ℝ)
    (R : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (B A Bc Ac C : Fin 4 → E₄ → ℍᵣ),
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    (∀ z ∈ V, (fderiv ℝ χ z).IsInvertible ∧
      ∀ i, fderiv ℝ χ z (e i) = ∑ k, M k i z • D k z) →
    (∀ x : ℍᵣ, ContDiffOn ℝ 1 (fun z => R z x) V) →
    (∀ z ∈ V, ∀ x y, R z (x * y) = R z x * R z y) →
    (∀ z ∈ V, ∀ x i, fderiv ℝ (fun w => R w x) z (e i) =
      R z x * C i z - C i z * R z x) →
    (∀ i, ContinuousOn (Ac i) V) → (∀ i, ContinuousOn (Bc i) V) →
    (∀ᵐ z ∂volume.restrict V, ∀ i,
      C i z + (∑ k, M k i z • R z (B k z)) = Bc i z ∧
      C i z + (∑ k, M k i z • R z (A k z)) = Ac i z) →
    ∀ φ : E₄ → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    let v := fun z => (R z).symm (φ z)
    let L := fun z => (fderiv ℝ v z).comp (fderiv ℝ χ z).inverse
    let W := fun k z => L z (D k z) + B k z * v z - v z * A k z
    let u := fun i z => fderiv ℝ φ z (e i) + Bc i z * φ z - φ z * Ac i z
    ContDiff ℝ 1 v ∧ HasCompactSupport v ∧ tsupport v ⊆ tsupport φ ∧
    (∀ z ∉ tsupport φ, L z = 0) ∧
    (∀ z ∈ V, HasFDerivAt v ((L z).comp (fderiv ℝ χ z)) z) ∧
    (∀ z, R z (v z) = φ z) ∧
    (∀ i, MemLp (u i) 2 (volume.restrict V)) ∧
    ∀ᵐ z ∂volume.restrict V, ∀ i, (∑ k, M k i z • R z (W k z)) = u i z := by
  intro V hV χ D M R B A Bc Ac C e hχ hR hmul hcol hAc hBc hcoeff φ hφ hk hs v L W u
  let T := fun z => (R z).toContinuousLinearEquiv.toContinuousLinearMap
  have hT : ContDiffOn ℝ 1 T V :=
    contDiffOn_clm_apply.mpr (fun x => hR x)
  have hvV : ContDiffOn ℝ 1 v V :=
    inverse_frame_regular V R T hT (fun _ => rfl) φ (hφ.of_le (by simp))
  have hzero : ∀ z, φ z = 0 → v z = 0 := by
    intro z hz
    change (R z).symm (φ z) = 0
    rw [hz, map_zero]
  obtain ⟨hv, hvk, hsub⟩ := extend_inverse_probe V hV φ v hk hs hvV hzero
  obtain ⟨hout, hd⟩ := literal_derivative V χ φ v hv hsub (fun z hz => (hχ z hz).1)
  have hval : ∀ z, R z (v z) = φ z := fun z => (R z).apply_symm_apply (φ z)
  refine ⟨hv, hvk, hsub, hout, hd, hval, ?_, ?_⟩
  · intro i
    exact covariant_memLp hV (Ac i) (Bc i) (hAc i) (hBc i) (e i) φ hφ hk hs
  have hmem : ∀ᵐ z ∂volume.restrict V, z ∈ V := ae_restrict_mem hV.measurableSet
  filter_upwards [hmem, hcoeff] with z hz hcoef
  intro i
  have hTz := (hT.contDiffAt (hV.mem_nhds hz)).differentiableAt one_ne_zero
  exact recover_row R T (fun _ _ => rfl) χ v φ z (e i) (L z)
    (fun k => D k z) (fun k => M k i z) (fun k => B k z) (fun k => A k z)
    (C i z) (Bc i z) (Ac i z) hTz (hmul z hz) (fun x => hcol z hz x i)
    hval (hd z hz) ((hχ z hz).2 i) (hcoef i).1 (hcoef i).2

private theorem checkedExpected :
  ∀ (V : Set E₄), IsOpen V →
  ∀ (χ : E₄ → F₃) (D : Fin 4 → E₄ → F₃) (M : Fin 4 → Fin 4 → E₄ → ℝ)
    (R : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (B A Bc Ac C : Fin 4 → E₄ → ℍᵣ),
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    (∀ z ∈ V, (fderiv ℝ χ z).IsInvertible ∧
      ∀ i, fderiv ℝ χ z (e i) = ∑ k, M k i z • D k z) →
    (∀ x : ℍᵣ, ContDiffOn ℝ 1 (fun z => R z x) V) →
    (∀ z ∈ V, ∀ x y, R z (x * y) = R z x * R z y) →
    (∀ z ∈ V, ∀ x i, fderiv ℝ (fun w => R w x) z (e i) =
      R z x * C i z - C i z * R z x) →
    (∀ i, ContinuousOn (Ac i) V) → (∀ i, ContinuousOn (Bc i) V) →
    (∀ᵐ z ∂volume.restrict V, ∀ i,
      C i z + (∑ k, M k i z • R z (B k z)) = Bc i z ∧
      C i z + (∑ k, M k i z • R z (A k z)) = Ac i z) →
    ∀ φ : E₄ → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    let v := fun z => (R z).symm (φ z)
    let L := fun z => (fderiv ℝ v z).comp (fderiv ℝ χ z).inverse
    let W := fun k z => L z (D k z) + B k z * v z - v z * A k z
    let u := fun i z => fderiv ℝ φ z (e i) + Bc i z * φ z - φ z * Ac i z
    ContDiff ℝ 1 v ∧ HasCompactSupport v ∧ tsupport v ⊆ tsupport φ ∧
    (∀ z ∉ tsupport φ, L z = 0) ∧
    (∀ z ∈ V, HasFDerivAt v ((L z).comp (fderiv ℝ χ z)) z) ∧
    (∀ z, R z (v z) = φ z) ∧
    (∀ i, MemLp (u i) 2 (volume.restrict V)) ∧
    ∀ᵐ z ∂volume.restrict V, ∀ i, (∑ k, M k i z • R z (W k z)) = u i z := the_inverse_frame_probe_and_its_literal_derivative_recover_all_four_test_rows

end KnotHolonomy.ProofExecution20261113.OriginalTheInverseFrameProbeAndItsLiteralDerivativeRecoverAllFourTestRows
