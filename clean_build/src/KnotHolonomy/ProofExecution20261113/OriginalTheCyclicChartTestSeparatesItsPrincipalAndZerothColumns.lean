import KnotHolonomy.ProofExecution20261113.OriginalEveryCompactScalarProbeAnnihilatesTheSameChartCyclicDerivative

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open FirstCovariantTensor TrivialTensorChartSmoothness

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCyclicChartTestSeparatesItsPrincipalAndZerothColumns

open private exterior_coefficient_smooth_at from
  KnotHolonomy.ProofExecution20261113.OriginalEveryCompactScalarProbeAnnihilatesTheSameChartCyclicDerivative

/- Read an arbitrary ordered triple before specializing to the four
   cyclic rows. The middle deletion leaves the first and third entries
   in this order. Its minus sign comes from alternatization alone. -/
private theorem exterior_three_slots
    (B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (w x y z : Model 4) :
    extDeriv B w ![x,y,z] =
      fderiv ℝ B w x ![y,z] -
      fderiv ℝ B w y ![x,z] +
      fderiv ℝ B w z ![x,y] := by
  let v : Fin 3 → Model 4 := ![x,y,z]
  have h₀ : (0 : Fin 3).removeNth v = ![y,z] := by
    funext k
    fin_cases k <;> rfl
  have h₁ : (1 : Fin 3).removeNth v = ![x,z] := by
    funext k
    fin_cases k <;> rfl
  have h₂ : (2 : Fin 3).removeNth v = ![x,y] := by
    funext k
    fin_cases k <;> rfl
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ B w) v = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
  change ((-1 : ℤ) ^ 0) • fderiv ℝ B w x ((0 : Fin 3).removeNth v) +
    ((-1 : ℤ) ^ 1) • fderiv ℝ B w y ((1 : Fin 3).removeNth v) +
    ((-1 : ℤ) ^ 2) • fderiv ℝ B w z ((2 : Fin 3).removeNth v) = _
  rw [h₀, h₁, h₂, pow_zero, pow_one, show (-1 : ℤ) ^ 2 = 1 by norm_num,
    one_smul, neg_one_smul, one_smul, sub_eq_add_neg]

/- Differentiate the scalar times the two-form first. Evaluation at
   constant vectors then reads the two contributions without differentiating
   a frame or changing the order of the two arguments. -/
private theorem product_direction
    {ψ : Model 4 → ℝ}
    {B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ}
    {w : Model 4}
    (hψ : DifferentiableAt ℝ ψ w)
    (hB : DifferentiableAt ℝ B w)
    (x : Model 4) (t : Fin 2 → Model 4) :
    fderiv ℝ (fun q => ψ q • B q) w x t =
      ψ w * fderiv ℝ B w x t + fderiv ℝ ψ w x * B w t := by
  exact congrArg (fun D : Model 4 →L[ℝ] (Model 4 [⋀^Fin 2]→L[ℝ] ℝ) => D x t)
    (fderiv_smul hψ hB)

private theorem product_three_slots
    {ψ : Model 4 → ℝ}
    {B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ}
    {w : Model 4}
    (hψ : DifferentiableAt ℝ ψ w)
    (hB : DifferentiableAt ℝ B w)
    (x y z : Model 4) :
    extDeriv (fun q => ψ q • B q) w ![x,y,z] =
      ψ w * extDeriv B w ![x,y,z] +
      (fderiv ℝ ψ w x * B w ![y,z] -
       fderiv ℝ ψ w y * B w ![x,z] +
       fderiv ℝ ψ w z * B w ![x,y]) := by
  rw [exterior_three_slots, exterior_three_slots,
    product_direction hψ hB x, product_direction hψ hB y,
    product_direction hψ hB z]
  ring

/- An entry contains all three Kronecker factors. In particular no
   disjointness hypothesis about the three chosen indices is needed
   to represent the action of this row as a sum over Fin 4. -/
private def entry
    (T : Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (b : Fin 4 → Model 4) (l m n j : Fin 4) : ℝ :=
  (if j = l then T ![b m,b n] else 0) -
  (if j = m then T ![b l,b n] else 0) +
  (if j = n then T ![b l,b m] else 0)

private theorem select_factor
    (v : Fin 4 → ℝ) (k : Fin 4) (c : ℝ) :
    (∑ j : Fin 4, v j * (if j = k then c else 0)) = v k * c := by
  calc
    _ = ∑ j : Fin 4, if j = k then v j * c else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = k
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    _ = v k * c := by simp

private theorem contract_entry
    (v : Fin 4 → ℝ)
    (T : Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (b : Fin 4 → Model 4) (l m n : Fin 4) :
    (∑ j : Fin 4, v j * entry T b l m n j) =
      v l * T ![b m,b n] -
      v m * T ![b l,b n] +
      v n * T ![b l,b m] := by
  simp only [entry, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, select_factor]

private theorem product_as_row
    {ψ : Model 4 → ℝ}
    {B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ}
    {w : Model 4}
    (hψ : DifferentiableAt ℝ ψ w)
    (hB : DifferentiableAt ℝ B w)
    (b : Fin 4 → Model 4) (l m n : Fin 4) :
    extDeriv (fun q => ψ q • B q) w ![b l,b m,b n] =
      ψ w * extDeriv B w ![b l,b m,b n] +
      ∑ j : Fin 4, fderiv ℝ ψ w (b j) * entry (B w) b l m n j := by
  rw [product_three_slots hψ hB]
  exact congrArg (ψ w * extDeriv B w ![b l,b m,b n] + ·)
    (contract_entry (fun j => fderiv ℝ ψ w (b j)) (B w) b l m n).symm

/- Only the field B needs to be smooth on the chart. The selectors
   compare fixed indices and evaluation uses a constant pair. -/
private theorem selected_pair_smooth
    {U : Set (Model 4)}
    {B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ}
    (hB : ContDiffOn ℝ ∞ B U)
    (t : Fin 2 → Model 4) (j k : Fin 4) :
    ContDiffOn ℝ ∞ (fun w => if j = k then B w t else 0) U := by
  by_cases h : j = k
  · simp only [ite_eq_left h]
    let ev := ContinuousAlternatingMap.apply ℝ (Model 4) ℝ t
    exact ev.contDiff.comp_contDiffOn hB
  · simp only [ite_eq_right h]
    exact contDiffOn_const

private theorem entry_smooth
    {U : Set (Model 4)}
    {B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ}
    (hB : ContDiffOn ℝ ∞ B U)
    (b : Fin 4 → Model 4) (l m n j : Fin 4) :
    ContDiffOn ℝ ∞ (fun w => entry (B w) b l m n j) U := by
  have h₀ := selected_pair_smooth hB ![b m,b n] j l
  have h₁ := selected_pair_smooth hB ![b l,b n] j m
  have h₂ := selected_pair_smooth hB ![b l,b m] j n
  exact (h₀.sub h₁).add h₂

private theorem exterior_row_smooth
    {U : Set (Model 4)} (hU : IsOpen U)
    {B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ}
    (hB : ContDiffOn ℝ ∞ B U) (t : Fin 3 → Model 4) :
    ContDiffOn ℝ ∞ (fun w => extDeriv B w t) U := by
  intro w hw
  have hBw : ContDiffAt ℝ ∞ B w := hB.contDiffAt (hU.mem_nhds hw)
  exact (exterior_coefficient_smooth_at hBw t).contDiffWithinAt

theorem the_cyclic_chart_test_separates_its_principal_and_zeroth_columns :
∀ (U : Set (Model 4)), IsOpen U →
    ∀ B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ B U →
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let a : Fin 4 → Fin 4 := ![1,0,0,0];
  let d : Fin 4 → Fin 4 := ![2,3,1,2];
  let u : Fin 4 → Fin 4 := ![3,2,3,1];
  let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
    B ![f (a i),f (d i),f (u i)];
  let C := fun (w : Model 4) (i j : Fin 4) =>
    (if j = a i then B w ![b (d i),b (u i)] else 0) -
    (if j = d i then B w ![b (a i),b (u i)] else 0) +
    (if j = u i then B w ![b (a i),b (d i)] else 0);
  let L := fun (w : Model 4) (i : Fin 4) => W (extDeriv B w) b i;
  (∀ i j, ContDiffOn ℝ ∞ (fun w => C w i j) U) ∧
  (∀ i, ContDiffOn ℝ ∞ (fun w => L w i) U) ∧
  ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → ∀ w ∈ U, ∀ i,
    W (extDeriv (fun t => ψ t • B t) w) b i =
      ψ w * L w i + ∑ j : Fin 4, fderiv ℝ ψ w (b j) * C w i j := by
  intro U hU B hB b a d u W C L
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact entry_smooth hB b (a i) (d i) (u i) j
  · intro i
    exact exterior_row_smooth hU hB ![b (a i),b (d i),b (u i)]
  · intro ψ hψ w hw i
    have hBw : ContDiffAt ℝ ∞ B w := hB.contDiffAt (hU.mem_nhds hw)
    exact product_as_row (hψ.differentiable (by simp) w)
      (hBw.differentiableAt (by simp)) b (a i) (d i) (u i)

private theorem checkedExpected :
  ∀ (U : Set (Model 4)), IsOpen U →
    ∀ B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ B U →
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let a : Fin 4 → Fin 4 := ![1,0,0,0];
  let d : Fin 4 → Fin 4 := ![2,3,1,2];
  let u : Fin 4 → Fin 4 := ![3,2,3,1];
  let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
    B ![f (a i),f (d i),f (u i)];
  let C := fun (w : Model 4) (i j : Fin 4) =>
    (if j = a i then B w ![b (d i),b (u i)] else 0) -
    (if j = d i then B w ![b (a i),b (u i)] else 0) +
    (if j = u i then B w ![b (a i),b (d i)] else 0);
  let L := fun (w : Model 4) (i : Fin 4) => W (extDeriv B w) b i;
  (∀ i j, ContDiffOn ℝ ∞ (fun w => C w i j) U) ∧
  (∀ i, ContDiffOn ℝ ∞ (fun w => L w i) U) ∧
  ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → ∀ w ∈ U, ∀ i,
    W (extDeriv (fun t => ψ t • B t) w) b i =
      ψ w * L w i + ∑ j : Fin 4, fderiv ℝ ψ w (b j) * C w i j := the_cyclic_chart_test_separates_its_principal_and_zeroth_columns

end KnotHolonomy.ProofExecution20261113.OriginalTheCyclicChartTestSeparatesItsPrincipalAndZerothColumns
