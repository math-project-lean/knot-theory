import KnotHolonomy.ProofExecution20261113.OriginalOneScalarDivergenceAndSixWeakCurlsGiveExactlyTheReflectedIntegrand

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped _root_.Topology ContDiff BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 500000

open OriginalOneScalarDivergenceAndSixWeakCurlsGiveExactlyTheReflectedIntegrand

namespace KnotHolonomy.ProofExecution20261113.OriginalTheClosedScalarRowsAndTheOneDensityTestAlreadyKillEverySignedColumn

private theorem skew_pairing
    (Q H : Fin 4 → Fin 4 → ℝ)
    (hQ : ∀ i j, Q i j = -Q j i)
    (hH : ∀ i j, H i j = H j i) :
    (∑ j, ∑ i, Q i j * H i j) = 0 := by
  have h : (∑ j, ∑ i, Q i j * H i j) = -(∑ j, ∑ i, Q i j * H i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQ j i, hH j i, neg_mul]
  exact eq_zero_of_neg_eq h.symm

private theorem curl_integral
    (μ : Measure V) (X : V → Fin 4 → ℝ) (D : Fin 4 → V → ℝ)
    (Q : Fin 4 → Fin 4 → ℝ) (hQ : ∀ i j, Q i j = -Q j i)
    (h : ∀ i j : Fin 4, Integrable (fun z => X z i * D j z) μ ∧
      (∫ z, X z i * D j z ∂μ) = ∫ z, X z j * D i z ∂μ) :
    let g := fun z => ∑ j, ∑ i, Q i j * X z i * D j z
    Integrable g μ ∧ (∫ z, g z ∂μ) = 0 := by
  intro g
  let F := fun j i z => Q i j * (X z i * D j z)
  let H := fun i j => ∫ z, X z i * D j z ∂μ
  have hF (j i : Fin 4) : Integrable (F j i) μ :=
    (h i j).1.const_mul (Q i j)
  have hrow (j : Fin 4) : Integrable (fun z => ∑ i, F j i z) μ :=
    integrable_finsetSum Finset.univ (f := F j) (fun i _ => hF j i)
  have hg : g = fun z => ∑ j, ∑ i, F j i z := by
    funext z
    simp only [g, F, mul_assoc]
  rw [hg]
  refine ⟨integrable_finsetSum Finset.univ (f := fun j z => ∑ i, F j i z)
    (fun j _ => hrow j), ?_⟩
  rw [integral_finsetSum Finset.univ (f := fun j z => ∑ i, F j i z)
    (fun j _ => hrow j)]
  refine Eq.trans ?_ (skew_pairing Q H hQ (fun i j => (h i j).2))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum Finset.univ (f := F j) (fun i _ => hF j i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_const_mul (Q i j) (fun z => X z i * D j z)

private theorem scalar_test
    (S : Set V) (v : V → C) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ S) (k : Fin 4) :
    let f := fun z => (v z).ofLp (0, k)
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ S ∧
      ∀ z w : V, fderiv ℝ f z w = (fderiv ℝ v z w).ofLp (0, k) := by
  intro f
  let p : C →L[ℝ] ℝ := EuclideanSpace.proj (0, k)
  refine ⟨p.contDiff.comp hv, hc.comp_left (map_zero p),
    (tsupport_comp_subset (map_zero p) v).trans hs, ?_⟩
  intro z w
  have h : HasFDerivAt f (p.comp (fderiv ℝ v z)) z :=
    p.hasFDerivAt.comp z ((hv.differentiable (by simp)) z).hasFDerivAt
  rw [h.fderiv]
  rfl

theorem the_closed_scalar_rows_and_the_one_density_test_already_kill_every_signed_column :
  ∀ (U Z : Set V) (A : V → G4), ContDiffOn ℝ ∞ A U →
    ∀ X : V → Fin 4 → ℝ,
    let μ := (volume : Measure V).restrict U
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (b j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ Z →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) μ ∧
        (∫ z, X z i * d f j z ∂μ) = ∫ z, X z j * d f i z ∂μ) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g μ ∧ (∫ z, g z ∂μ) = 0)) →
    let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1
    let Q := fun (i j k : Fin 4) => R i * signedRaw 1 (-(1 : ℝ)) i j k
    let T := fun (z : V) (i j k : Fin 4) => if k = 0 then A z j i else Q i j k
    let P := fun (z : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
      (fun u v => if u.1 = v.1 then R u.2 * T z u.2 j v.2 else 0)
    let Y : V → C := fun z => WithLp.toLp 2
      (fun h : I => if h.1 = 0 then R h.2 * X z h.2 else 0)
    (∀ j, ContDiffOn ℝ ∞ (fun z => P z j) U) ∧
    (∀ z, A z = 1 → ∀ j, P z j = signedPrincipal 1 (-1) j) ∧
    (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U \ Z →
      let g := fun z : V => ⟪∑ j, P z j (fderiv ℝ v z (b j)), Y z⟫_ℝ
      Integrable g μ ∧ (∫ z, g z ∂μ) = 0) := by
  intro U Z A hA X μ b d hw R Q T P Y
  have hp := one_scalar_divergence_and_six_weak_curls_give_exactly_the_reflected_integrand
  obtain ⟨hP, hflat, heval⟩ := hp.2.2 U A hA
  refine ⟨hP, hflat, ?_⟩
  intro v hv hc hs g
  let D := fun (z : V) (j : Fin 4) => fderiv ℝ v z (b j)
  let F := fun (k : Fin 4) (z : V) =>
    ∑ j, ∑ i, T z i j k * X z i * (D z j).ofLp (0, k)
  have hg : g = fun z => ∑ k, F k z := by
    funext z
    exact heval z (X z) (D z)
  have hcol (k : Fin 4) : Integrable (F k) μ ∧ (∫ z, F k z ∂μ) = 0 := by
    let f := fun z => (v z).ofLp (0, k)
    obtain ⟨hf, hfc, hfs, hdf⟩ := scalar_test (U \ Z) v hv hc hs k
    obtain ⟨hcurl, hdiv⟩ := hw f hf hfc hfs
    have hread (j : Fin 4) (z : V) : (D z j).ofLp (0, k) = d f j z :=
      (hdf z (b j)).symm
    have hF : F k = fun z => ∑ j, ∑ i, T z i j k * X z i * d f j z := by
      funext z
      simp only [F, hread]
    rw [hF]
    by_cases hk : k = 0
    · have ht (z : V) (i j : Fin 4) : T z i j k = A z j i := ite_eq_left hk
      simp only [ht]
      exact hdiv
    · have ht (z : V) (i j : Fin 4) : T z i j k = Q i j k := ite_eq_right hk
      simp only [ht]
      exact curl_integral μ X (d f) (fun i j => Q i j k) (hp.2.1 k hk) hcurl
  rw [hg]
  have hint : ∀ k ∈ Finset.univ, Integrable (F k) μ := fun k _ => (hcol k).1
  refine ⟨integrable_finsetSum Finset.univ hint, ?_⟩
  rw [integral_finsetSum Finset.univ hint]
  exact Finset.sum_eq_zero (fun k _ => (hcol k).2)

private theorem checkedExpected :
  ∀ (U Z : Set V) (A : V → G4), ContDiffOn ℝ ∞ A U →
    ∀ X : V → Fin 4 → ℝ,
    let μ := (volume : Measure V).restrict U
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (b j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ Z →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) μ ∧
        (∫ z, X z i * d f j z ∂μ) = ∫ z, X z j * d f i z ∂μ) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g μ ∧ (∫ z, g z ∂μ) = 0)) →
    let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1
    let Q := fun (i j k : Fin 4) => R i * signedRaw 1 (-(1 : ℝ)) i j k
    let T := fun (z : V) (i j k : Fin 4) => if k = 0 then A z j i else Q i j k
    let P := fun (z : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
      (fun u v => if u.1 = v.1 then R u.2 * T z u.2 j v.2 else 0)
    let Y : V → C := fun z => WithLp.toLp 2
      (fun h : I => if h.1 = 0 then R h.2 * X z h.2 else 0)
    (∀ j, ContDiffOn ℝ ∞ (fun z => P z j) U) ∧
    (∀ z, A z = 1 → ∀ j, P z j = signedPrincipal 1 (-1) j) ∧
    (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U \ Z →
      let g := fun z : V => ⟪∑ j, P z j (fderiv ℝ v z (b j)), Y z⟫_ℝ
      Integrable g μ ∧ (∫ z, g z ∂μ) = 0) := the_closed_scalar_rows_and_the_one_density_test_already_kill_every_signed_column

end KnotHolonomy.ProofExecution20261113.OriginalTheClosedScalarRowsAndTheOneDensityTestAlreadyKillEverySignedColumn
