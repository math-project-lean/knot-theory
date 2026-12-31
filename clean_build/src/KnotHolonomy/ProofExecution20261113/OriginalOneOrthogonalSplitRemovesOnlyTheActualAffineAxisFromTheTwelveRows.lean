import Pro002V004.OriginalActualBodyHigherAssembly
import Mathlib.Analysis.InnerProductSpace.ProdL2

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

open Module (finrank)
open OriginalCodimensionTwoSobolevExtension

namespace KnotHolonomy.ProofExecution20261113.OriginalOneOrthogonalSplitRemovesOnlyTheActualAffineAxisFromTheTwelveRows

private theorem recover_normal_coordinates (y : EuclideanSpace ℝ (Fin 2)) :
    ASDGeometry.normalProjection (ASDGeometry.normalInclusion y) = y := by
  have hread (z : V) :
      ASDGeometry.normalProjection z 0 = z 2 ∧
      ASDGeometry.normalProjection z 1 = z 3 := by
    simp [ASDGeometry.normalProjection, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  have hwrite :
      ASDGeometry.normalInclusion y 2 = y 0 ∧
      ASDGeometry.normalInclusion y 3 = y 1 := by
    simp [ASDGeometry.normalInclusion, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  ext i
  fin_cases i
  · exact (hread _).1.trans hwrite.1
  · exact (hread _).2.trans hwrite.2

/-- Pull back the two normal coordinates by the actual (possibly non-isometric)
linear part. Only surjectivity is needed to determine the dimensions. -/
private theorem dimensions_of_normal_kernel
    (P : V →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (hP : Surjective P) :
    finrank ℝ (LinearMap.ker P) = 2 ∧ finrank ℝ (LinearMap.ker P)ᗮ = 2 := by
  have hV : finrank ℝ V = 4 := finrank_euclideanSpace_fin
  have hT : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hfull : LinearMap.range P = ⊤ := LinearMap.range_eq_top.mpr hP
  have hrank := P.finrank_range_add_finrank_ker
  rw [hfull, finrank_top, hT, hV] at hrank
  have hk : finrank ℝ (LinearMap.ker P) = 2 := by omega
  have hsum := (LinearMap.ker P).finrank_add_finrank_orthogonal
  rw [hk, hV] at hsum
  exact ⟨hk, by omega⟩

/-- Use orthonormal coordinates on both summands. The complex coordinate
is only a real isometry of the orthogonal complement. -/
private theorem split_two_planes (K : Submodule ℝ V)
    (hK : finrank ℝ K = 2) (hN : finrank ℝ Kᗮ = 2) :
    ∃ split : V ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
      ∀ x : V, (WithLp.ofLp (split x)).2 = 0 ↔ x ∈ K := by
  let tang : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((stdOrthonormalBasis ℝ K).reindex (finCongr hK)).repr
  let norm : Kᗮ ≃ₗᵢ[ℝ] ℂ :=
    ((stdOrthonormalBasis ℝ Kᗮ).reindex
      (finCongr (hN.trans Complex.finrank_real_complex.symm))).repr.trans
        (stdOrthonormalBasis ℝ ℂ).repr.symm
  let pair := LinearIsometryEquiv.withLpProdCongr 2 tang norm
  let split := K.orthogonalDecomposition.trans pair
  refine ⟨split, ?_⟩
  intro x
  have hsnd :
      (WithLp.ofLp (split x)).2 = norm (Kᗮ.orthogonalProjectionOnto x) := by
    change norm (K.orthogonalDecomposition x).snd = _
    rw [Submodule.snd_orthogonalDecomposition_apply]
  rw [hsnd, map_eq_zero_iff norm norm.injective,
    Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]

private theorem actual_axis_split (c : V) (L : V ≃L[ℝ] V)
    (hc : ASDGeometry.normalProjection c = 0) :
    ∃ split : V ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
      {x : V | (WithLp.ofLp (split x)).2 = 0} =
        {x : V | ASDGeometry.normalProjection (c + L x) = 0} := by
  let P : V →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ASDGeometry.normalProjection.toLinearMap.comp L.toContinuousLinearMap.toLinearMap
  have hP : Surjective P := by
    intro y
    refine ⟨L.symm (ASDGeometry.normalInclusion y), ?_⟩
    change ASDGeometry.normalProjection (L (L.symm _)) = y
    rw [L.apply_symm_apply, recover_normal_coordinates]
  obtain ⟨hk, hn⟩ := dimensions_of_normal_kernel P hP
  obtain ⟨split, hsplit⟩ := split_two_planes (LinearMap.ker P) hk hn
  refine ⟨split, ?_⟩
  ext x
  change (WithLp.ofLp (split x)).2 = 0 ↔ ASDGeometry.normalProjection (c + L x) = 0
  rw [hsplit x, LinearMap.mem_ker]
  change ASDGeometry.normalProjection (L x) = 0 ↔ _
  rw [map_add, hc, zero_add]

/-- The first coefficient in the extension theorem acts on an entire
derivative. Its negative sign cancels the subtraction in the weak adjoint. -/
private def derivativeRow (A : V → Fin 4 → End) (z : V) :
    (V →L[ℝ] C) →L[ℝ] C :=
  -∑ j : Fin 4, (A z j).comp
    (ContinuousLinearMap.apply ℝ C (EuclideanSpace.basisFun (Fin 4) ℝ j))

private theorem derivativeRow_continuous (O : Set V) (A : V → Fin 4 → End)
    (hA : ∀ j, ContinuousOn (fun z => A z j) O) :
    ContinuousOn (derivativeRow A) O := by
  have hs : ContinuousOn (fun z : V => ∑ j : Fin 4, (A z j).comp
      (ContinuousLinearMap.apply ℝ C (EuclideanSpace.basisFun (Fin 4) ℝ j))) O := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact (hA j).clm_comp continuousOn_const
  exact hs.neg

private theorem derivativeRow_apply (A : V → Fin 4 → End)
    (z : V) (D : V →L[ℝ] C) :
    derivativeRow A z D =
      -∑ j, A z j (D (EuclideanSpace.basisFun (Fin 4) ℝ j)) := by
  change -((∑ j : Fin 4, (A z j).comp
    (ContinuousLinearMap.apply ℝ C (EuclideanSpace.basisFun (Fin 4) ℝ j))) D) = _
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]

private theorem flat_measure_as_unit_density (O : Set V) :
    ((volume : Measure V).withDensity fun _ : V => ENNReal.ofReal (1 : ℝ)).restrict O =
      (volume : Measure V).restrict O := by
  have h1 : (fun _ : V => ENNReal.ofReal (1 : ℝ)) = 1 := by
    funext _
    exact ENNReal.ofReal_one
  rw [h1, withDensity_one]

/-- Both integrability statements are part of the weak equation. Reversing
the equality exchanges their positions as well. This is pointwise in the
choice of test, so the same conversion works on both support domains. -/
private theorem convert_test (μ : Measure V)
    (A : V → Fin 4 → End) (B : V → End) (v H ψ : V → C) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let g := fun z : V => ⟪(∑ j, A z j (fderiv ℝ ψ z (b j))) + B z (ψ z), v z⟫_ℝ
    let a := fun z : V => ⟪ψ z, H z⟫_ℝ
    let adj := fun z : V => B z (ψ z) - derivativeRow A z (fderiv ℝ ψ z)
    let d := fun z : V => ⟪adj z, v z⟫_ℝ
    (Integrable g μ ∧ Integrable a μ ∧ (∫ z, g z ∂μ) = ∫ z, a z ∂μ) ↔
      (Integrable a μ ∧ Integrable d μ ∧ (∫ z, a z ∂μ) = ∫ z, d z ∂μ) := by
  intro b g a adj d
  have hadj (z : V) :
      adj z = (∑ j, A z j (fderiv ℝ ψ z (b j))) + B z (ψ z) := by
    dsimp only [adj, b]
    rw [derivativeRow_apply, sub_neg_eq_add, add_comm]
  have hd : d = g := by
    funext z
    exact congrArg (fun u : C => ⟪u, v z⟫_ℝ) (hadj z)
  rw [hd]
  constructor
  · rintro ⟨hg, ha, heq⟩
    exact ⟨ha, hg, heq.symm⟩
  · rintro ⟨ha, hg, heq⟩
    exact ⟨hg, ha, heq.symm⟩

/-- Away from the actual affine axis the given rows supply the only
required step in the weak jet. The measure in this statement is the full
restricted volume, including for tests supported off the axis. -/
private theorem extend_in_split_coordinates
    (split : V ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (O : Set V) (hO : IsOpen O)
    (A : V → Fin 4 → End) (B : V → End) (v H : V → C)
    (hA : ∀ j, ContinuousOn (fun z => A z j) O) (hB : ContinuousOn B O) :
    let Z := {x : V | (WithLp.ofLp (split x)).2 = 0}
    let μ := (volume : Measure V).restrict O
    let adj := fun (ψ : V → C) (z : V) => B z (ψ z) - derivativeRow A z (fderiv ℝ ψ z)
    let native := fun W : Set V =>
      ∀ ψ : V → C, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
        Integrable (fun z => ⟪ψ z, H z⟫_ℝ) μ ∧
        Integrable (fun z => ⟪adj ψ z, v z⟫_ℝ) μ ∧
        (∫ z, ⟪ψ z, H z⟫_ℝ ∂μ) = ∫ z, ⟪adj ψ z, v z⟫_ℝ ∂μ
    MemLp v 2 μ → MemLp H 2 μ → native (O \ Z) →
    μ Z = 0 ∧ native O ∧
      eLpNorm v 2 (μ.restrict (O \ Z)) = eLpNorm v 2 μ ∧
      eLpNorm H 2 (μ.restrict (O \ Z)) = eLpNorm H 2 μ := by
  intro Z μ adj native hv hH hdel
  let F : ℕ → Type := fun _ => C
  let principal : (j : ℕ) → V → (V →L[ℝ] F (j + 1)) →L[ℝ] F j :=
    fun _ => derivativeRow A
  let lower : (j : ℕ) → V → F (j + 1) →L[ℝ] F j := fun _ => B
  let w : (j : ℕ) → V → F j := fun j => if j = 0 then v else H
  have hcoeff : ∀ j, j < 1 → ContinuousOn (principal j) O ∧ ContinuousOn (lower j) O :=
    fun _ _ => ⟨derivativeRow_continuous O A hA, hB⟩
  have hmem : ∀ j, j ≤ 1 → MemLp (w j) 2 μ := by
    intro j _
    by_cases hj : j = 0
    · simpa only [w, hj, ↓reduceIte] using hv
    · simpa only [w, hj, ↓reduceIte] using hH
  have hμ := flat_measure_as_unit_density O
  have result := all_finite_native_weak_jets_extend_across_codimension_two.{0, 0}
    split O (fun _ => (1 : ℝ)) hO measurable_const continuousOn_const
    (fun _ _ => zero_lt_one) ℝ F principal lower 1 w hcoeff
    (fun j hj => by
      rw [hμ]
      exact hmem j hj)
    (fun j hj => by
      have hj0 := Nat.lt_one_iff.mp hj
      subst j
      intro ψ hψ hcompact hsupp
      rw [hμ]
      exact hdel ψ hψ hcompact hsupp)
  rw [hμ] at result
  obtain ⟨hnull, hweak, hnorm⟩ := result
  have hfull : native O := hweak 0 zero_lt_one
  have hnorm0 : eLpNorm v 2 (μ.restrict (O \ Z)) = eLpNorm v 2 μ :=
    hnorm 0 zero_le_one
  have hnorm1 : eLpNorm H 2 (μ.restrict (O \ Z)) = eLpNorm H 2 μ :=
    hnorm 1 le_rfl
  exact ⟨hnull, hfull, hnorm0, hnorm1⟩

/-- In the original affine chart the two-plane removed by the capacity
argument is exactly the zero set of the two original normal coordinates.
No condition on the action of the chart's linear part on that plane is needed. -/
theorem one_orthogonal_split_removes_only_the_actual_affine_axis_from_the_twelve_rows :
  ∀ (c : V) (L : V ≃L[ℝ] V), ASDGeometry.normalProjection c = 0 →
    let Z := {x : V | ASDGeometry.normalProjection (c + L x) = 0}
    ∀ O : Set V, IsOpen O →
    ∀ (A : V → Fin 4 → End) (B : V → End) (v H : V → C),
    let μ := (volume : Measure V).restrict O
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let weak := fun W : Set V =>
      ∀ ψ : V → C, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
        let g := fun z : V => ⟪(∑ j, A z j (fderiv ℝ ψ z (b j))) + B z (ψ z), v z⟫_ℝ
        let a := fun z : V => ⟪ψ z, H z⟫_ℝ
        Integrable g μ ∧ Integrable a μ ∧ (∫ z, g z ∂μ) = ∫ z, a z ∂μ
    (∀ j, ContinuousOn (fun z => A z j) O) → ContinuousOn B O →
    MemLp v 2 μ → MemLp H 2 μ → weak (O \ Z) →
    μ Z = 0 ∧ weak O ∧
      eLpNorm v 2 (μ.restrict (O \ Z)) = eLpNorm v 2 μ ∧
      eLpNorm H 2 (μ.restrict (O \ Z)) = eLpNorm H 2 μ := by
  intro c L hc Z O hO A B v H μ b weak hA hB hv hH hdel
  obtain ⟨split, haxis⟩ := actual_axis_split c L hc
  have result := extend_in_split_coordinates split O hO A B v H hA hB hv hH
  change {x : V | (WithLp.ofLp (split x)).2 = 0} = Z at haxis
  rw [haxis] at result
  obtain ⟨hnull, hfull, hvnorm, hHnorm⟩ := result (by
    intro ψ hψ hcompact hsupp
    exact (convert_test μ A B v H ψ).mp (hdel ψ hψ hcompact hsupp))
  refine ⟨hnull, ?_, hvnorm, hHnorm⟩
  intro ψ hψ hcompact hsupp
  exact (convert_test μ A B v H ψ).mpr (hfull ψ hψ hcompact hsupp)

private theorem checkedExpected :
  ∀ (c : V) (L : V ≃L[ℝ] V), ASDGeometry.normalProjection c = 0 →
    let Z := {x : V | ASDGeometry.normalProjection (c + L x) = 0}
    ∀ O : Set V, IsOpen O →
    ∀ (A : V → Fin 4 → End) (B : V → End) (v H : V → C),
    let μ := (volume : Measure V).restrict O
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let weak := fun W : Set V =>
      ∀ ψ : V → C, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
        let g := fun z : V => ⟪(∑ j, A z j (fderiv ℝ ψ z (b j))) + B z (ψ z), v z⟫_ℝ
        let a := fun z : V => ⟪ψ z, H z⟫_ℝ
        Integrable g μ ∧ Integrable a μ ∧ (∫ z, g z ∂μ) = ∫ z, a z ∂μ
    (∀ j, ContinuousOn (fun z => A z j) O) → ContinuousOn B O →
    MemLp v 2 μ → MemLp H 2 μ → weak (O \ Z) →
    μ Z = 0 ∧ weak O ∧
      eLpNorm v 2 (μ.restrict (O \ Z)) = eLpNorm v 2 μ ∧
      eLpNorm H 2 (μ.restrict (O \ Z)) = eLpNorm H 2 μ := one_orthogonal_split_removes_only_the_actual_affine_axis_from_the_twelve_rows

end KnotHolonomy.ProofExecution20261113.OriginalOneOrthogonalSplitRemovesOnlyTheActualAffineAxisFromTheTwelveRows
