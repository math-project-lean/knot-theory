import KnotHolonomy.ProofExecution20261113.OriginalTwoEndWeightedASDOperator
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

noncomputable section
open Set Function ContinuousLinearMap Topology Filter
open scoped BigOperators Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
universe u v w z

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"AGY13:{stage}:NOT_PASS {stamp}"
  IO.FS.withFile "AGY13_BOUNDARIES.log" .append fun out => do
    out.putStrLn message
    out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

-- Same real Hilbert argument as the read-only CompactParametrix module.
section HilbertParametrix
variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
private theorem finite_ker_of_left_compact (T : E →L[ℝ] F) (A : F →L[ℝ] E)
    (hK : IsCompactOperator (((ContinuousLinearMap.id ℝ E) - A.comp T) : E → E)) :
    FiniteDimensional ℝ T.ker := by
  let N := T.ker
  letI : CompleteSpace N := T.isClosed_ker.isComplete.completeSpace_coe
  let K := (ContinuousLinearMap.id ℝ E) - A.comp T
  have hc : IsCompactOperator (N.orthogonalProjectionOnto ∘ K ∘ N.subtypeL) :=
    (hK.comp_clm N.subtypeL).clm_comp N.orthogonalProjectionOnto
  have heq : (N.orthogonalProjectionOnto ∘ K ∘ N.subtypeL) = (id : N → N) := by
    funext x
    have hx : T (x : E) = 0 := x.property
    simp [K, hx]
  rw [heq] at hc
  exact FiniteDimensional.of_isCompactOperator_id hc


private theorem bounded_below_on_orthogonal (T : E →L[ℝ] F) (A : F →L[ℝ] E)
    (hK : IsCompactOperator (((ContinuousLinearMap.id ℝ E) - A.comp T) : E → E)) :
    ∃ c > 0, ∀ x : T.kerᗮ, c * ‖x‖ ≤ ‖T x‖ := by
  let X := T.kerᗮ
  let U : X →L[ℝ] F := T.comp X.subtypeL
  let K : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - A.comp T
  by_contra h
  push_neg at h
  have hsmall : ∀ ε > 0, ∃ x : X, ‖U x‖ < ε * ‖x‖ := by
    intro ε hε
    obtain ⟨x, hx⟩ := h ε hε
    exact ⟨x, hx⟩
  obtain ⟨C, hC⟩ := NormedField.exists_one_lt_norm ℝ
  have hshell : ∃ c > 0, ∀ ε > 0, ∃ x : X,
      ‖x‖ ≤ 1 ∧ c ≤ ‖x‖ ∧ ‖U x‖ < ε := by
    refine ⟨‖C‖⁻¹, by positivity, fun ε hε ↦ ?_⟩
    obtain ⟨x, hx⟩ := hsmall ε hε
    have hx0 : x ≠ 0 := by aesop
    obtain ⟨η, hη, h₁, h₂, h₃⟩ := rescale_to_shell hC (ε := 1) (by simp) hx0
    refine ⟨η • x, h₁.le, by simpa using h₂, ?_⟩
    grw [map_smul, norm_smul, hx, mul_left_comm, ← norm_smul]
    linear_combination ε * h₁
  obtain ⟨c, hc0, hc⟩ := hshell
  obtain ⟨φ, hφanti, hφpos, hφ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hxexist (n : ℕ) : ∃ x : X, ‖x‖ ≤ 1 ∧ c ≤ ‖x‖ ∧ ‖U x‖ < φ n :=
    hc (φ n) (hφpos n)
  choose x hxupper hxlower hxbound using hxexist
  have hU : Tendsto (fun n ↦ U (x n)) atTop (𝓝 0) :=
    squeeze_zero_norm (by grind) hφ
  have hK' : IsCompactOperator (K : E → E) := hK
  obtain ⟨S, hS, hSimage⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := K.toLinearMap) hK' 1
  have hin (n : ℕ) : K (x n : E) ∈ S := by
    apply hSimage
    refine ⟨(x n : E), ?_, rfl⟩
    simpa using hxupper n
  obtain ⟨z, hzS, ψ, hψ, hz⟩ := hS.tendsto_subseq hin
  have hAx : Tendsto (fun n ↦ A (U (x (ψ n)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using A.continuous.continuousAt.tendsto.comp (hU.comp hψ.tendsto_atTop)
  have hxlim : Tendsto (fun n ↦ (x (ψ n) : E)) atTop (𝓝 z) := by
    have hh := hAx.add hz
    simpa [K, U, Function.comp_def] using hh
  have hzX : z ∈ X := T.ker.isClosed_orthogonal.mem_of_tendsto hxlim (Filter.Eventually.of_forall fun n ↦ (x (ψ n)).property)
  have hzT : T z = 0 := by
    apply tendsto_nhds_unique _ (hU.comp hψ.tendsto_atTop)
    simpa [U, Function.comp_def] using T.continuous.continuousAt.tendsto.comp hxlim
  have hz0 : z = 0 := by
    have hzker : z ∈ T.ker := hzT
    exact Submodule.disjoint_def.mp T.ker.orthogonal_disjoint z hzker hzX
  have hnorm : Tendsto (fun n ↦ ‖(x (ψ n) : E)‖) atTop (𝓝 0) := by
    simpa [hz0, Function.comp_def] using continuous_norm.continuousAt.tendsto.comp hxlim
  have hevent := hnorm.eventually_lt_const hc0
  obtain ⟨n, hn⟩ := hevent.exists
  have := hxlower (ψ n)
  change ‖x (ψ n)‖ < c at hn
  linarith


private theorem closed_range_of_left_compact (T : E →L[ℝ] F) (A : F →L[ℝ] E)
    (hK : IsCompactOperator (((ContinuousLinearMap.id ℝ E) - A.comp T) : E → E)) :
    IsClosed (T.range : Set F) := by
  let N := T.ker
  letI : CompleteSpace N := T.isClosed_ker.isComplete.completeSpace_coe
  let X := Nᗮ
  letI : CompleteSpace X := N.isClosed_orthogonal.isComplete.completeSpace_coe
  let U : X →L[ℝ] F := T.comp X.subtypeL
  obtain ⟨c, hc, hbound⟩ := bounded_below_on_orthogonal T A hK
  have hanti : ∃ C, AntilipschitzWith C U := by
    rw [antilipschitzWith_iff_exists_mul_le_norm]
    exact ⟨c, hc, hbound⟩
  obtain ⟨C, hC⟩ := hanti
  have hclosed : IsClosed (Set.range U) := hC.isClosed_range U.uniformContinuous
  have hrange : U.range = T.range := by
    change (T.toLinearMap.domRestrict X).range = T.toLinearMap.range
    apply LinearMap.range_domRestrict_eq_range_iff.mpr
    exact N.isCompl_orthogonal.symm.codisjoint
  rw [← hrange]
  exact hclosed


private theorem cofg_range_of_right_compact (T : E →L[ℝ] F) (B : F →L[ℝ] E)
    (hR : IsClosed (T.range : Set F))
    (hL : IsCompactOperator (((ContinuousLinearMap.id ℝ F) - T.comp B) : F → F)) :
    T.range.CoFG := by
  let R := T.range
  letI : CompleteSpace R := hR.isComplete.completeSpace_coe
  let C := Rᗮ
  letI : CompleteSpace C := R.isClosed_orthogonal.isComplete.completeSpace_coe
  let L := ContinuousLinearMap.id ℝ F - T.comp B
  have hc : IsCompactOperator (C.orthogonalProjectionOnto ∘ L ∘ C.subtypeL) :=
    (hL.comp_clm C.subtypeL).clm_comp C.orthogonalProjectionOnto
  have heq : (C.orthogonalProjectionOnto ∘ L ∘ C.subtypeL) = (id : C → C) := by
    funext x
    have hx : T (B x) ∈ R := ⟨B x, rfl⟩
    have hproj : C.orthogonalProjectionOnto (T (B x)) = 0 :=
      R.orthogonalProjectionOnto_orthogonal_apply_eq_zero hx
    change C.orthogonalProjectionOnto ((x : F) - T (B x)) = x
    simp only [map_sub, hproj, sub_zero,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [heq] at hc
  letI : FiniteDimensional ℝ C := FiniteDimensional.of_isCompactOperator_id hc
  exact Submodule.FG.cofg_of_isCompl R.isCompl_orthogonal.symm Submodule.FG.of_finite


private theorem isFredholm_of_compact_parametrices (T : E →L[ℝ] F) (A B : F →L[ℝ] E)
    (hK : IsCompactOperator (((ContinuousLinearMap.id ℝ E) - A.comp T) : E → E))
    (hL : IsCompactOperator (((ContinuousLinearMap.id ℝ F) - T.comp B) : F → F)) :
    T.IsFredholm := by
  have hR := closed_range_of_left_compact T A hK
  letI : CompleteSpace T.range := hR.isComplete.completeSpace_coe
  letI : CompleteSpace T.ker := T.isClosed_ker.isComplete.completeSpace_coe
  refine ⟨?_, hR, finite_ker_of_left_compact T A hK,
    cofg_range_of_right_compact T B hR hL, ?_⟩
  · apply Topology.isStrictMap_iff_isQuotientMap_rangeFactorization.mpr
    exact T.rangeRestrict.isQuotientMap (by
      intro y
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩)
  · exact ⟨T.ker.orthogonalProjectionOnto, fun x ↦
      T.ker.orthogonalProjectionOnto_mem_subspace_eq_self x⟩

end HilbertParametrix

private theorem compact_finite_sum {E : Type*} {F : Type*} {ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (R : ι → E →L[ℝ] F) (hR : ∀ i, IsCompactOperator (R i : E → F)) :
    IsCompactOperator ((∑ i, R i : E →L[ℝ] F) : E → F) := by
  exact (compactOperator (RingHom.id ℝ) E F).sum_mem (fun i _ => hR i)

private theorem action_comp {E : Type*} {Γ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Group Γ]
    (ρ : Γ →* (E →L[ℝ] E)) (g h : Γ) :
    (ρ g).comp (ρ h) = ρ (g*h) := (map_mul ρ g h).symm

private theorem action_inv {E : Type*} {Γ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Group Γ]
    (ρ : Γ →* (E →L[ℝ] E)) (g : Γ) :
    (ρ g).comp (ρ g⁻¹) = ContinuousLinearMap.id ℝ E := by
  rw [action_comp, mul_inv_cancel, map_one]
  rfl

private theorem average_equivariant {X : Type*} {Y : Type*} {Γ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Group Γ] [Fintype Γ]
    (ρX : Γ →* (X →L[ℝ] X)) (ρY : Γ →* (Y →L[ℝ] Y))
    (R : Y →L[ℝ] X) (h : Γ) :
    (ρX h).comp (((Fintype.card Γ : ℝ)⁻¹) • (∑ g : Γ, (ρX g).comp (R.comp (ρY g⁻¹)))) =
    (((Fintype.card Γ : ℝ)⁻¹) • (∑ g : Γ, (ρX g).comp (R.comp (ρY g⁻¹)))).comp (ρY h) := by
  simp only [comp_smul, smul_comp, comp_finsetSum, finsetSum_comp]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft h)
  intro g
  simp only [Equiv.coe_mulLeft, ContinuousLinearMap.comp_assoc, ← action_comp]
  simp only [action_comp, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

private theorem average_compact {E : Type*} {Γ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Group Γ] [Fintype Γ]
    (ρ : Γ →* (E →L[ℝ] E)) (D : E →L[ℝ] E)
    (hD : IsCompactOperator (D : E → E)) :
    IsCompactOperator ((((Fintype.card Γ : ℝ)⁻¹) •
      (∑ g : Γ, (ρ g).comp (D.comp (ρ g⁻¹))) : E →L[ℝ] E) : E → E) := by
  exact (compact_finite_sum _ (fun g => (hD.comp_clm (ρ g⁻¹)).clm_comp (ρ g))).smul _

private theorem normalized_sum_sub {E : Type*} {Γ : Type*}
    [AddCommGroup E] [Module ℝ E] [Group Γ] [Fintype Γ] (a : E) (f : Γ → E) :
    ((Fintype.card Γ : ℝ)⁻¹) • (∑ g : Γ, (a - f g)) =
      a - ((Fintype.card Γ : ℝ)⁻¹) • (∑ g : Γ, f g) := by
  have hn : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul]


run_cmd recordBoundary "AGY13_DECL_0_BEGIN"

 theorem finite_localized_orbifold_average_preserves_both_actual_compact_defects :
∀ (X : Type u) (Y : Type v) (Γ : Type w)
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Group Γ] [Fintype Γ],
  ∀ (ρX : Γ →* (X →L[ℝ] X)) (ρY : Γ →* (Y →L[ℝ] Y))
    (P : X →L[ℝ] Y) (A B : Y →L[ℝ] X),
    (∀ g, P.comp (ρX g) = (ρY g).comp P) →
    IsCompactOperator ((ContinuousLinearMap.id ℝ X - A.comp P : X →L[ℝ] X) : X → X) →
    IsCompactOperator ((ContinuousLinearMap.id ℝ Y - P.comp B : Y →L[ℝ] Y) : Y → Y) →
    let avg := fun (R : Y →L[ℝ] X) =>
      ((Fintype.card Γ : ℝ)⁻¹) • (∑ g : Γ, (ρX g).comp (R.comp (ρY g⁻¹)));
    let avgX := fun (D : X →L[ℝ] X) =>
      ((Fintype.card Γ : ℝ)⁻¹) • (∑ g : Γ, (ρX g).comp (D.comp (ρX g⁻¹)));
    let avgY := fun (D : Y →L[ℝ] Y) =>
      ((Fintype.card Γ : ℝ)⁻¹) • (∑ g : Γ, (ρY g).comp (D.comp (ρY g⁻¹)));
    ((∀ h, (ρX h).comp (avg A) = (avg A).comp (ρY h)) ∧
      (∀ h, (ρX h).comp (avg B) = (avg B).comp (ρY h))) ∧
    ContinuousLinearMap.id ℝ X - (avg A).comp P = avgX (ContinuousLinearMap.id ℝ X - A.comp P) ∧
    ContinuousLinearMap.id ℝ Y - P.comp (avg B) = avgY (ContinuousLinearMap.id ℝ Y - P.comp B) ∧
    IsCompactOperator ((ContinuousLinearMap.id ℝ X - (avg A).comp P : X →L[ℝ] X) : X → X) ∧
    IsCompactOperator ((ContinuousLinearMap.id ℝ Y - P.comp (avg B) : Y →L[ℝ] Y) : Y → Y)
 := by
  intro X Y Γ iX sX iY sY iΓ fΓ ρX ρY P A B hP hA hB avg avgX avgY
  have hsX (g : Γ) :
      (ρX g).comp ((ContinuousLinearMap.id ℝ X - A.comp P).comp (ρX g⁻¹)) =
      ContinuousLinearMap.id ℝ X - ((ρX g).comp (A.comp (ρY g⁻¹))).comp P := by
    rw [sub_comp, ContinuousLinearMap.id_comp, comp_sub, action_inv]
    congr 1
    ext x
    exact congrArg (fun y => ρX g (A y)) (congrArg (fun F : X →L[ℝ] Y => F x) (hP g⁻¹))
  have hsY (g : Γ) :
      (ρY g).comp ((ContinuousLinearMap.id ℝ Y - P.comp B).comp (ρY g⁻¹)) =
      ContinuousLinearMap.id ℝ Y - P.comp ((ρX g).comp (B.comp (ρY g⁻¹))) := by
    rw [sub_comp, ContinuousLinearMap.id_comp, comp_sub, action_inv]
    congr 1
    ext y
    exact congrArg (fun F : X →L[ℝ] Y => F (B (ρY g⁻¹ y))) (hP g).symm
  have hX : ContinuousLinearMap.id ℝ X - (avg A).comp P =
      avgX (ContinuousLinearMap.id ℝ X - A.comp P) := by
    dsimp only [avgX, avg]
    simp_rw [hsX]
    rw [normalized_sum_sub]
    simp only [smul_comp, finsetSum_comp]
  have hY : ContinuousLinearMap.id ℝ Y - P.comp (avg B) =
      avgY (ContinuousLinearMap.id ℝ Y - P.comp B) := by
    dsimp only [avgY, avg]
    simp_rw [hsY]
    rw [normalized_sum_sub]
    simp only [comp_smul, comp_finsetSum]
  exact ⟨⟨average_equivariant ρX ρY A, average_equivariant ρX ρY B⟩,
    hX, hY, hX.symm ▸ average_compact ρX _ hA, hY.symm ▸ average_compact ρY _ hB⟩


run_cmd recordBoundary "AGY13_DECL_1_BEGIN"

 theorem original_finite_body_and_two_end_parametrices_glue_with_exact_compact_errors :
∀ (X : Type u) (Y : Type v) (ι : Type w) [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y],
  ∀ (XL YL : ι → Type z)
    [∀ i, NormedAddCommGroup (XL i)] [∀ i, NormedSpace ℝ (XL i)]
    [∀ i, NormedAddCommGroup (YL i)] [∀ i, NormedSpace ℝ (YL i)],
  ∀ (P₀ C : X →L[ℝ] Y) (P : (i : ι) → XL i →L[ℝ] YL i)
    (sIn : (i : ι) → X →L[ℝ] XL i) (sOut : (i : ι) → XL i →L[ℝ] X)
    (tIn : (i : ι) → Y →L[ℝ] YL i) (tOut : (i : ι) → YL i →L[ℝ] Y)
    (A B : (i : ι) → YL i →L[ℝ] XL i)
    (G : (i : ι) → X →L[ℝ] YL i) (H : (i : ι) → XL i →L[ℝ] Y),
    (∑ i : ι, (sOut i).comp (sIn i)) = ContinuousLinearMap.id ℝ X →
    (∑ i : ι, (tOut i).comp (tIn i)) = ContinuousLinearMap.id ℝ Y →
    (∀ i, (tIn i).comp P₀ = (P i).comp (sIn i) - G i) →
    (∀ i, P₀.comp (sOut i) = (tOut i).comp (P i) + H i) →
    (∀ i, IsCompactOperator ((G i) : X → YL i) ∧ IsCompactOperator ((H i) : XL i → Y)) →
    IsCompactOperator (C : X → Y) →
    let EX := fun i => ContinuousLinearMap.id ℝ (XL i) - (A i).comp (P i);
    let EY := fun i => ContinuousLinearMap.id ℝ (YL i) - (P i).comp (B i);
    (∀ i, IsCompactOperator ((EX i) : XL i → XL i) ∧
      IsCompactOperator ((EY i) : YL i → YL i)) →
    let A₀ := ∑ i : ι, (sOut i).comp ((A i).comp (tIn i));
    let B₀ := ∑ i : ι, (sOut i).comp ((B i).comp (tIn i));
    let DX := ContinuousLinearMap.id ℝ X - A₀.comp (P₀ + C);
    let DY := ContinuousLinearMap.id ℝ Y - (P₀ + C).comp B₀;
    DX = (∑ i : ι, ((sOut i).comp ((EX i).comp (sIn i)) +
      (sOut i).comp ((A i).comp (G i)))) - A₀.comp C ∧
    DY = (∑ i : ι, ((tOut i).comp ((EY i).comp (tIn i)) -
      (H i).comp ((B i).comp (tIn i)))) - C.comp B₀ ∧
    IsCompactOperator (DX : X → X) ∧ IsCompactOperator (DY : Y → Y)
 := by
  intro X Y ι fι iX sX iY sY XL YL iXL sXL iYL sYL
    P₀ C P sIn sOut tIn tOut A B G H hsource htarget hread hreturn hGH hC EX EY hE A₀ B₀ DX DY
  have hlocalX (i : ι) :
      (sOut i).comp ((EX i).comp (sIn i)) + (sOut i).comp ((A i).comp (G i)) =
      (sOut i).comp (sIn i) - ((sOut i).comp ((A i).comp (tIn i))).comp P₀ := by
    simp only [ContinuousLinearMap.comp_assoc]
    rw [hread i]
    ext x
    simp [EX, map_sub]
    abel
  have hlocalY (i : ι) :
      (tOut i).comp ((EY i).comp (tIn i)) - (H i).comp ((B i).comp (tIn i)) =
      (tOut i).comp (tIn i) - P₀.comp ((sOut i).comp ((B i).comp (tIn i))) := by
    rw [← ContinuousLinearMap.comp_assoc P₀, hreturn]
    ext y
    simp [EY, map_sub, map_add]
    abel
  have hX : DX = (∑ i : ι, ((sOut i).comp ((EX i).comp (sIn i)) +
      (sOut i).comp ((A i).comp (G i)))) - A₀.comp C := by
    simp_rw [hlocalX]
    rw [Finset.sum_sub_distrib, hsource, ← finsetSum_comp]
    simp only [DX, comp_add]
    abel
  have hY : DY = (∑ i : ι, ((tOut i).comp ((EY i).comp (tIn i)) -
      (H i).comp ((B i).comp (tIn i)))) - C.comp B₀ := by
    simp_rw [hlocalY]
    rw [Finset.sum_sub_distrib, htarget, ← comp_finsetSum]
    simp only [DY, add_comp]
    abel
  refine ⟨hX, hY, ?_, ?_⟩
  · rw [hX]
    exact (compact_finite_sum _ (fun i =>
      (((hE i).1.comp_clm (sIn i)).clm_comp (sOut i)).add
      (((hGH i).1.clm_comp (A i)).clm_comp (sOut i)))).sub (hC.clm_comp A₀)
  · rw [hY]
    exact (compact_finite_sum _ (fun i =>
      (((hE i).2.comp_clm (tIn i)).clm_comp (tOut i)).sub
      ((hGH i).2.comp_clm ((B i).comp (tIn i))))).sub (hC.comp_clm B₀)


run_cmd recordBoundary "AGY13_DECL_2_BEGIN"

 theorem same_global_real_asd_parametrices_supply_fredholm_and_weighted_index :
∀ (X : Type u) (Y : Type v) (Xw : Type w) (Yw : Type z)
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Xw] [NormedSpace ℝ Xw] [CompleteSpace Xw]
  [NormedAddCommGroup Yw] [NormedSpace ℝ Yw] [CompleteSpace Yw],
  ∀ (Q : X →L[ℝ] Y) (A B : Y →L[ℝ] X)
    (S : X ≃L[ℝ] Xw) (T : Y ≃L[ℝ] Yw),
    IsCompactOperator ((ContinuousLinearMap.id ℝ X - A.comp Q : X →L[ℝ] X) : X → X) →
    IsCompactOperator ((ContinuousLinearMap.id ℝ Y - Q.comp B : Y →L[ℝ] Y) : Y → Y) →
    let P := T.toContinuousLinearMap.comp (Q.comp S.symm.toContinuousLinearMap);
    let Aw := S.toContinuousLinearMap.comp (A.comp T.symm.toContinuousLinearMap);
    let Bw := S.toContinuousLinearMap.comp (B.comp T.symm.toContinuousLinearMap);
    Q.IsFredholm ∧ P.IsFredholm ∧ Q.index = P.index ∧
    IsCompactOperator ((ContinuousLinearMap.id ℝ Xw - Aw.comp P : Xw →L[ℝ] Xw) : Xw → Xw) ∧
    IsCompactOperator ((ContinuousLinearMap.id ℝ Yw - P.comp Bw : Yw →L[ℝ] Yw) : Yw → Yw)
 := by
  intro X Y Xw Yw iX sX cX iY sY cY iXw sXw cXw iYw sYw cYw Q A B S T hA hB P Aw Bw
  have hQ : Q.IsFredholm := isFredholm_of_compact_parametrices Q A B hA hB
  have hsame : T.symm.toContinuousLinearMap.comp (P.comp S.toContinuousLinearMap) = Q := by
    ext x
    simp [P]
  have hw := OriginalTwoEndWeightedASDOperator.same_two_sided_asd_parametrix_and_fredholm_index_transport_under_weight
    X Xw Y Yw S T P
  dsimp only at hw
  rw [hsame] at hw
  have hP : P.IsFredholm := hw.2.2.1.mp hQ
  exact ⟨hQ, hP, hw.2.2.2.1 hP, ((hw.2.2.2.2 A).2.2.1).mp hA,
    ((hw.2.2.2.2 B).2.2.2).mp hB⟩




run_cmd recordBoundary "AGY13_SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
