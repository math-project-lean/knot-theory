import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
open scoped Topology BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002LiteralFredholmAssembly
universe u v w z

private theorem literal_lp_square_sum
    {M F I : Type*} [MeasurableSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]
    (μ : Measure M) (χ : I → M → ℝ)
    (hχ : ∀ p, ∑ i, χ i p ^ 2 = 1) (f : Lp F 2 μ) (g : I → Lp F 2 μ)
    (hg : ∀ i, (fun p => g i p) =ᵐ[μ] fun p => χ i p ^ 2 • f p) :
    ∑ i, g i = f := by
  classical
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ g, ae_all_iff.mpr hg] with p hp hall
  calc
    (∑ i, g i) p = ∑ i, g i p := by simpa using hp
    _ = ∑ i, χ i p ^ 2 • f p := Finset.sum_congr rfl (fun i _ => hall i)
    _ = f p := by rw [← Finset.sum_smul, hχ, one_smul]

/-- Literal physical cutoff values and the two sharp-read core equations
give exactly the two global defects for the supplied Q.  The hypotheses
explicitly retain the actual local inverses and native returns still needed
by the geometric construction. -/
theorem same_literal_partition_and_core_commutators_assemble_the_given_Q
    {M : Type u} [MeasurableSpace M] (μ : Measure M)
    {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (X : Type v) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (q : ℕ) (XL YL : (Fin q ⊕ Bool) → Type z)
    [∀ i, NormedAddCommGroup (XL i)] [∀ i, NormedSpace ℝ (XL i)]
    [∀ i, NormedAddCommGroup (YL i)] [∀ i, NormedSpace ℝ (YL i)]
    (value : X →L[ℝ] Lp F 2 μ) (core : Set X) (coreL : ∀ i, Set (XL i))
    (hInjective : Function.Injective value) (hDense : Dense core)
    (hDenseL : ∀ i, Dense (coreL i))
    (χ : (Fin q ⊕ Bool) → M → ℝ) (hSquare : ∀ p, ∑ i, χ i p ^ 2 = 1)
    (P₀ Q C : X →L[ℝ] Lp F 2 μ) (hDifference : Q - P₀ = C)
    (P : ∀ i, XL i →L[ℝ] YL i)
    (sIn : ∀ i, X →L[ℝ] XL i) (sOut : ∀ i, XL i →L[ℝ] X)
    (tIn : ∀ i, Lp F 2 μ →L[ℝ] YL i) (tOut : ∀ i, YL i →L[ℝ] Lp F 2 μ)
    (A B : ∀ i, YL i →L[ℝ] XL i)
    (Jg : ∀ i, X →L[ℝ] Lp F 2 μ) (Jh : ∀ i, XL i →L[ℝ] Lp F 2 μ)
    (Dg : ∀ i, Lp F 2 μ →L[ℝ] YL i) (Dh : ∀ i, Lp F 2 μ →L[ℝ] Lp F 2 μ)
    (hSource : ∀ i x, x ∈ core → (fun p => value (sOut i (sIn i x)) p) =ᵐ[μ]
      fun p => χ i p ^ 2 • value x p)
    (hTarget : ∀ i f, (fun p => tOut i (tIn i f) p) =ᵐ[μ]
      fun p => χ i p ^ 2 • f p)
    (hLeft : ∀ i x, x ∈ core → tIn i (P₀ x) = P i (sIn i x) - Dg i (Jg i x))
    (hRight : ∀ i x, x ∈ coreL i → P₀ (sOut i x) = tOut i (P i x) + Dh i (Jh i x))
    (hJ : ∀ i, IsCompactOperator (Jg i) ∧ IsCompactOperator (Jh i))
    (hC : IsCompactOperator C) :
    let I := Fin q ⊕ Bool
    let EX := fun i => ContinuousLinearMap.id ℝ (XL i) - (A i).comp (P i)
    let EY := fun i => ContinuousLinearMap.id ℝ (YL i) - (P i).comp (B i)
    (∀ j : Fin q, IsCompactOperator (EX (.inl j)) ∧ IsCompactOperator (EY (.inl j))) →
    (∀ e : Bool, A (.inr e) = B (.inr e) ∧
      (A (.inr e)).comp (P (.inr e)) = ContinuousLinearMap.id ℝ (XL (.inr e)) ∧
      (P (.inr e)).comp (B (.inr e)) = ContinuousLinearMap.id ℝ (YL (.inr e))) →
    (∀ i, (tIn i).comp P₀ = (P i).comp (sIn i) - (Dg i).comp (Jg i) ∧
      P₀.comp (sOut i) = (tOut i).comp (P i) + (Dh i).comp (Jh i)) ∧
    (∀ x : X, ∑ i : I, sOut i (sIn i x) = x) ∧
    (∀ f : Lp F 2 μ, ∑ i : I, tOut i (tIn i f) = f) ∧
    let L := ∑ i : I, (sOut i).comp ((A i).comp (tIn i))
    let R := ∑ i : I, (sOut i).comp ((B i).comp (tIn i))
    let DL := ContinuousLinearMap.id ℝ X - L.comp Q
    let DR := ContinuousLinearMap.id ℝ (Lp F 2 μ) - Q.comp R
    DL = (∑ i : I, ((sOut i).comp ((EX i).comp (sIn i)) +
      (sOut i).comp ((A i).comp ((Dg i).comp (Jg i))))) - L.comp C ∧
    DR = (∑ i : I, ((tOut i).comp ((EY i).comp (tIn i)) -
      ((Dh i).comp (Jh i)).comp ((B i).comp (tIn i)))) - C.comp R ∧
    IsCompactOperator DL ∧ IsCompactOperator DR ∧ Q.IsFredholm := by
  classical
  intro I EX EY hBody hEnd
  have hSumCore (x : X) (hx : x ∈ core) :
      ∑ i : I, value (sOut i (sIn i x)) = value x :=
    literal_lp_square_sum μ χ hSquare (value x)
      (fun i => value (sOut i (sIn i x))) (fun i => hSource i x hx)
  have hS : (∑ i : I, (sOut i).comp (sIn i)) = ContinuousLinearMap.id ℝ X := by
    apply ContinuousLinearMap.ext_on (hDense.mono Submodule.subset_span)
    intro x hx
    apply hInjective
    simpa only [sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_sum]
      using hSumCore x hx
  have hTSum (f : Lp F 2 μ) : ∑ i : I, tOut i (tIn i f) = f :=
    literal_lp_square_sum μ χ hSquare f (fun i => tOut i (tIn i f)) (fun i => hTarget i f)
  have hT : (∑ i : I, (tOut i).comp (tIn i)) =
      ContinuousLinearMap.id ℝ (Lp F 2 μ) := by
    apply ContinuousLinearMap.ext
    intro f
    simpa only [sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using hTSum f
  have hL (i : I) : (tIn i).comp P₀ = (P i).comp (sIn i) - (Dg i).comp (Jg i) := by
    apply ContinuousLinearMap.ext_on (hDense.mono Submodule.subset_span)
    intro x hx
    exact hLeft i x hx
  have hR (i : I) : P₀.comp (sOut i) = (tOut i).comp (P i) + (Dh i).comp (Jh i) := by
    apply ContinuousLinearMap.ext_on ((hDenseL i).mono Submodule.subset_span)
    intro x hx
    exact hRight i x hx
  have hE (i : I) : IsCompactOperator (EX i) ∧ IsCompactOperator (EY i) := by
    cases i with
    | inl j => exact hBody j
    | inr e =>
      have hx : EX (.inr e) = 0 := by dsimp only [EX]; rw [(hEnd e).2.1,sub_self]
      have hy : EY (.inr e) = 0 := by dsimp only [EY]; rw [(hEnd e).2.2,sub_self]
      rw [hx,hy]
      exact ⟨isCompactOperator_zero,isCompactOperator_zero⟩
  have hPC : P₀ + C = Q := by rw [← hDifference]; abel
  have hData :=
    OriginalASDParametrixGlobalGluing.original_finite_body_and_two_end_parametrices_glue_with_exact_compact_errors
      X (Lp F 2 μ) I XL YL P₀ C P sIn sOut tIn tOut A B
      (fun i => (Dg i).comp (Jg i)) (fun i => (Dh i).comp (Jh i))
      hS hT hL hR
      (fun i => ⟨(hJ i).1.clm_comp (Dg i),(hJ i).2.clm_comp (Dh i)⟩) hC hE
  dsimp only at hData
  rw [hPC] at hData
  have hFred :=
    OriginalASDParametrixGlobalGluing.same_global_real_asd_parametrices_supply_fredholm_and_weighted_index
      X (Lp F 2 μ) X (Lp F 2 μ) Q
      (∑ i : I, (sOut i).comp ((A i).comp (tIn i)))
      (∑ i : I, (sOut i).comp ((B i).comp (tIn i)))
      (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ (Lp F 2 μ))
      hData.2.2.1 hData.2.2.2
  refine ⟨fun i => ⟨hL i,hR i⟩,?_,hTSum,hData.1,hData.2.1,
    hData.2.2.1,hData.2.2.2,hFred.1⟩
  intro x
  simpa only [sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
    using DFunLike.congr_fun hS x

#print axioms same_literal_partition_and_core_commutators_assemble_the_given_Q

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002LiteralFredholmAssembly
