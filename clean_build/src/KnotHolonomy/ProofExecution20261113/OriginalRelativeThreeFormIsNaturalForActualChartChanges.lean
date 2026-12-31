import KnotHolonomy.ProofExecution20261113.OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression
import KnotHolonomy.ProofExecution20261113.OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant
import KnotHolonomy.ProofExecution20261113.OriginalRelativeFormSuppliesTheActualThinAxisStokesCoefficients

noncomputable section
open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B904:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4999bcb3d8ea_B904_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B904" then
    IO.FS.withFile "B904_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

open scoped BigOperators

private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev KMat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev OneForm := Fin 4 → X → KMat
private abbrev Coefficients := Fin 4 → Fin 4 → Fin 4 → X → ℂ
private abbrev ThreeForm := X [⋀^Fin 3]→L[ℝ] ℂ
private abbrev b (i : Fin 4) : X := EuclideanSpace.single i (1 : ℝ)
private abbrev coord (i : Fin 4) : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i

private abbrev dir {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin 4) (f : X → Y) (x : X) : Y := fderiv ℝ f x (b i)

private abbrev skewDerivative (A : OneForm) (i j : Fin 4) (x : X) : KMat :=
  dir i (A j) x - dir j (A i) x

private abbrev curvature (A : OneForm) (i j : Fin 4) (x : X) : KMat :=
  skewDerivative A i j x + A i x * A j x - A j x * A i x

private abbrev difference (A B : OneForm) (i : Fin 4) (x : X) : KMat := A i x - B i x

private abbrev covariant (P B : OneForm) (i j : Fin 4) (x : X) : KMat :=
  skewDerivative P i j x + B i x * P j x - P j x * B i x - B j x * P i x + P i x * B j x

private abbrev cyclicPoint (P : Fin 4 → KMat) (Q : Fin 4 → Fin 4 → KMat)
    (i j k : Fin 4) : KMat := P i * Q j k + P j * Q k i + P k * Q i j

private abbrev cyclic (P : OneForm) (Q : Fin 4 → Fin 4 → X → KMat)
    (i j k : Fin 4) (x : X) : KMat := cyclicPoint (fun i => P i x) (fun i j => Q i j x) i j k

private abbrev commForm (P : OneForm) (i j : Fin 4) (x : X) : KMat := P i x * P j x - P j x * P i x

private abbrev relative (P B : OneForm) (i j k : Fin 4) (x : X) : ℂ :=
  Matrix.trace (2 • cyclic P (curvature B) i j k x + cyclic P (covariant P B) i j k x +
    (2 / 3 : ℂ) • cyclic P (commForm P) i j k x)

private abbrev wedgeDensity (A : OneForm) (x : X) : ℂ := (2 : ℂ) * Matrix.trace
  (curvature A 0 1 x * curvature A 2 3 x - curvature A 0 2 x * curvature A 1 3 x +
    curvature A 0 3 x * curvature A 1 2 x)

private theorem curvature_skew (A : OneForm) (i j : Fin 4) (x : X) :
    curvature A i j x = -curvature A j i x := by
  unfold curvature skewDerivative
  abel

private theorem covariant_skew (a M : OneForm) (i j : Fin 4) (x : X) :
    covariant a M i j x = -covariant a M j i x := by
  unfold covariant skewDerivative
  abel

private theorem comm_skew (a : OneForm) (i j : Fin 4) (x : X) :
    commForm a i j x = -commForm a j i x := by
  unfold commForm
  abel

private theorem cyclic_swap01 (a : OneForm) (F : Fin 4 → Fin 4 → X → KMat) (x : X)
    (hf : ∀ i j, F i j x = -F j i x) (i j k : Fin 4) :
    cyclic a F i j k x = -cyclic a F j i k x := by
  dsimp only [cyclic, cyclicPoint]
  rw [hf i k, hf k j, hf j i]
  simp only [mul_neg]
  abel

private theorem cyclic_swap12 (a : OneForm) (F : Fin 4 → Fin 4 → X → KMat) (x : X)
    (hf : ∀ i j, F i j x = -F j i x) (i j k : Fin 4) :
    cyclic a F i j k x = -cyclic a F i k j x := by
  dsimp only [cyclic, cyclicPoint]
  rw [hf i k, hf k j, hf j i]
  simp only [mul_neg]
  abel

private theorem relative_swap01 (a M : OneForm) (x : X) (i j k : Fin 4) :
    relative a M i j k x = -relative a M j i k x := by
  unfold relative
  rw [cyclic_swap01 a _ x (fun i j => curvature_skew M i j x) i j k,
    cyclic_swap01 a _ x (fun i j => covariant_skew a M i j x) i j k,
    cyclic_swap01 a _ x (fun i j => comm_skew a i j x) i j k, ← Matrix.trace_neg]
  congr 1
  simp only [smul_neg]
  abel

private theorem relative_swap12 (a M : OneForm) (x : X) (i j k : Fin 4) :
    relative a M i j k x = -relative a M i k j x := by
  unfold relative
  rw [cyclic_swap12 a _ x (fun i j => curvature_skew M i j x) i j k,
    cyclic_swap12 a _ x (fun i j => covariant_skew a M i j x) i j k,
    cyclic_swap12 a _ x (fun i j => comm_skew a i j x) i j k, ← Matrix.trace_neg]
  congr 1
  simp only [smul_neg]
  abel

run_cmd recordBoundary "RELATIVE_CYCLIC_COEFFICIENTS_ALTERNATE"

private abbrev Triple := Fin 4 → Fin 4 → Fin 4 → ℂ

private abbrev tripleSum (P : Triple) (u v w : X) : ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, (u i * v j * w k) • P i j k

private theorem triple_sum_swap01 (P : Triple) (hp : ∀ i j k, P i j k = -P j i k) (u v w : X) :
    tripleSum P u v w = -tripleSum P v u w := by
  unfold tripleSum
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hp j i k, smul_neg, mul_comm (u j) (v i)]

private theorem triple_sum_swap12 (P : Triple) (hp : ∀ i j k, P i j k = -P i k j) (u v w : X) :
    tripleSum P u v w = -tripleSum P u w v := by
  unfold tripleSum
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hp i k j, smul_neg]
  congr 2
  ring

private theorem triple_sum_repeated (P : Triple) (h01 : ∀ i j k, P i j k = -P j i k)
    (h12 : ∀ i j k, P i j k = -P i k j) (v : Fin 3 → X) (i j : Fin 3)
    (he : v i = v j) (hne : i ≠ j) : tripleSum P (v 0) (v 1) (v 2) = 0 := by
  have hSelf : tripleSum P (v 0) (v 1) (v 2) = -tripleSum P (v 0) (v 1) (v 2) := by
    wlog hil : i < j generalizing i j
    · exact this j i he.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hil) hne.symm)
    have hcases : ∀ i j : Fin 3, i < j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by decide
    rcases hcases i j hil with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [he] using triple_sum_swap01 P h01 (v 0) (v 1) (v 2)
    · have h : tripleSum P (v 0) (v 1) (v 2) = -tripleSum P (v 2) (v 1) (v 0) := by
        calc
          _ = -tripleSum P (v 1) (v 0) (v 2) := triple_sum_swap01 P h01 _ _ _
          _ = tripleSum P (v 1) (v 2) (v 0) := by rw [triple_sum_swap12 P h12 (v 1) (v 0) (v 2), neg_neg]
          _ = _ := triple_sum_swap01 P h01 _ _ _
      simpa only [he] using h
    · simpa only [he] using triple_sum_swap12 P h12 (v 0) (v 1) (v 2)
  linear_combination (1 / 2 : ℂ) * hSelf

private def coordinateTerm (i j k : Fin 4) (c : ℂ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => X) ℂ :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin 3) c).compContinuousLinearMap
    (fun t => coord (![i,j,k] t))

private theorem coordinate_term (i j k : Fin 4) (c : ℂ) (v : Fin 3 → X) :
    coordinateTerm i j k c v = (v 0 i * v 1 j * v 2 k) • c := by
  simp only [coordinateTerm, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_univ_three]
  rfl

private def trilinearSum (P : Triple) : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => X) ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, coordinateTerm i j k (P i j k)

private theorem trilinear_sum (P : Triple) (v : Fin 3 → X) :
    trilinearSum P v = tripleSum P (v 0) (v 1) (v 2) := by
  simp only [trilinearSum, sum_apply, coordinate_term, tripleSum]

private def bundle (P : Triple) (h01 : ∀ i j k, P i j k = -P j i k)
    (h12 : ∀ i j k, P i j k = -P i k j) : ThreeForm where
  toContinuousMultilinearMap := trilinearSum P
  map_eq_zero_of_eq' := by
    intro v i j he hne
    change trilinearSum P v = 0
    rw [trilinear_sum]
    exact triple_sum_repeated P h01 h12 v i j he hne

private theorem bundle_value (P : Triple) (h01 : ∀ i j k, P i j k = -P j i k)
    (h12 : ∀ i j k, P i j k = -P i k j) (v : Fin 3 → X) :
    bundle P h01 h12 v = tripleSum P (v 0) (v 1) (v 2) := trilinear_sum P v

private theorem basis_sum (u : Fin 4 → ℂ) (i : Fin 4) : (∑ k : Fin 4, (b i) k • u k) = u i := by
  have h (k : Fin 4) : (b i) k • u k = if k = i then u k else 0 := by
    have hb : (b i) k = if k = i then 1 else 0 := by simp [b, PiLp.single_apply]
    rw [hb]
    by_cases hk : k = i <;> simp [hk]
  simp_rw [h]
  simp

private theorem bundle_basis (P : Triple) (h01 : ∀ i j k, P i j k = -P j i k)
    (h12 : ∀ i j k, P i j k = -P i k j) (i j k : Fin 4) :
    bundle P h01 h12 ![b i,b j,b k] = P i j k := by
  rw [bundle_value]
  change tripleSum P (b i) (b j) (b k) = _
  calc
    _ = ∑ l : Fin 4, (b i) l • (∑ m : Fin 4, (b j) m •
      (∑ n : Fin 4, (b k) n • P l m n)) := by
        simp only [tripleSum, Finset.smul_sum, smul_smul, mul_assoc]
    _ = _ := by simp only [basis_sum]

run_cmd recordBoundary "CONTINUOUS_ALTERNATING_FORM_AND_ORDERED_BASIS"

private abbrev signedForm (t : ThreeForm) : Fin 4 → ℂ :=
  ![t ![b 1,b 2,b 3],-t ![b 0,b 2,b 3],t ![b 0,b 1,b 3],-t ![b 0,b 1,b 2]]

private abbrev signedTrace (T : Coefficients) (i : Fin 4) (y : X) : ℂ :=
  (![T 1 2 3 y, -T 0 2 3 y, T 0 1 3 y, -T 0 1 2 y] : Fin 4 → ℂ) i

private theorem signed_bundle {T : Coefficients}
    {t : X → ThreeForm} (ht : ∀ y i j k, t y ![b i,b j,b k] = T i j k y)
    (i : Fin 4) : (fun y => signedForm (t y) i) = signedTrace T i := by
  funext y
  fin_cases i <;> simp [signedForm, signedTrace, ht]

private theorem signed_smooth {V : Set X} (T : Coefficients)
    (hT : ∀ i j k, ContDiffOn ℝ ∞ (T i j k) V) (i : Fin 4) :
    ContDiffOn ℝ ∞ (signedTrace T i) V := by
  fin_cases i
  · exact hT 1 2 3
  · exact (hT 0 2 3).neg
  · exact hT 0 1 3
  · exact (hT 0 1 2).neg

private theorem signed_divergence (T : Coefficients) (x : X) :
    (∑ i : Fin 4, dir i (signedTrace T i) x) =
      dir 0 (T 1 2 3) x - dir 1 (T 0 2 3) x + dir 2 (T 0 1 3) x - dir 3 (T 0 1 2) x := by
  rw [Fin.sum_univ_four]
  have h0 : signedTrace T 0 = T 1 2 3 := rfl
  have h1 : signedTrace T 1 = fun y => -T 0 2 3 y := rfl
  have h2 : signedTrace T 2 = T 0 1 3 := rfl
  have h3 : signedTrace T 3 = fun y => -T 0 1 2 y := rfl
  rw [h0, h1, h2, h3]
  simp only [dir, fderiv_fun_neg, neg_apply]
  abel

private def form (A B : OneForm) (x : X) : ThreeForm :=
  bundle (fun i j k => relative (difference A B) B i j k x)
    (relative_swap01 (difference A B) B x) (relative_swap12 (difference A B) B x)

private theorem form_value (A B : OneForm) (x : X) (v : Fin 3 → X) :
    form A B x v = tripleSum (fun i j k => relative (difference A B) B i j k x) (v 0) (v 1) (v 2) :=
  bundle_value _ _ _ v

private theorem form_basis (A B : OneForm) (x : X) (i j k : Fin 4) :
    form A B x ![b i,b j,b k] = relative (difference A B) B i j k x :=
  bundle_basis _ _ _ i j k

private theorem form_local {O : Set X} {A B A' B' : OneForm} (hO : IsOpen O)
    (h : ∀ i, EqOn (A i) (A' i) O ∧ EqOn (B i) (B' i) O) : EqOn (form A B) (form A' B') O := by
  intro x hx
  have hA (i : Fin 4) := ((h i).1).eventuallyEq_of_mem (hO.mem_nhds hx)
  have hB (i : Fin 4) := ((h i).2).eventuallyEq_of_mem (hO.mem_nhds hx)
  have hBval (i : Fin 4) : B i x = B' i x := (h i).2 hx
  have hPval (i : Fin 4) : difference A B i x = difference A' B' i x :=
    congrArg₂ Sub.sub ((h i).1 hx) ((h i).2 hx)
  have hBd (i j : Fin 4) : dir i (B j) x = dir i (B' j) x :=
    congrArg (fun L : X →L[ℝ] KMat => L (b i)) (hB j).fderiv_eq
  have hPd (i j : Fin 4) : dir i (difference A B j) x = dir i (difference A' B' j) x :=
    congrArg (fun L : X →L[ℝ] KMat => L (b i)) ((hA j).sub (hB j)).fderiv_eq
  have hF (i j : Fin 4) : curvature B i j x = curvature B' i j x := by
    dsimp only [curvature, skewDerivative]
    rw [hBd i j, hBd j i, hBval i, hBval j]
  have hD (i j : Fin 4) : covariant (difference A B) B i j x = covariant (difference A' B') B' i j x := by
    dsimp only [covariant, skewDerivative]
    rw [hPd i j, hPd j i, hBval i, hBval j, hPval i, hPval j]
  have hP (i j : Fin 4) : commForm (difference A B) i j x = commForm (difference A' B') i j x := by
    simp only [commForm, hPval]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [form_value, tripleSum, relative, cyclic, cyclicPoint, hF, hD, hP, hPval]

run_cmd recordBoundary "OWN_FORM_DEPENDS_ONLY_ON_ACTUAL_OPEN_GERM"

private theorem signed_calculus (O : Set X) (A B : OneForm) (hO : IsOpen O)
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) :
    (∀ i, ContDiffOn ℝ ∞ (fun x => signedForm (form A B x) i) O) ∧
    ∀ x ∈ O, (∑ i : Fin 4, dir i (fun y => signedForm (form A B y) i) x) =
      wedgeDensity A x - wedgeDensity B x := by
  have h :=
    OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression.the_original_relative_transgression_differentiates_to_the_curvature_square_difference
      O A B hO hAB
  let T := relative (difference A B) B
  have he (i : Fin 4) : (fun x => signedForm (form A B x) i) = signedTrace T i :=
    signed_bundle (form_basis A B) i
  constructor
  · intro i
    rw [he]
    exact signed_smooth T h.1 i
  · intro x hx
    simp only [he]
    rw [signed_divergence]
    exact h.2.2.2.1 x hx

run_cmd recordBoundary "SAME_CURVATURE_SQUARE_DIFFERENCE_WITH_ORIGINAL_SIGNS"

private abbrev Columns := Fin 4 → Fin 4 → ℝ

private def pullOne (L : Columns) (P : Fin 4 → KMat) (i : Fin 4) : KMat :=
  ∑ r : Fin 4, L i r • P r

private def pullTwo (L : Columns) (Q : Fin 4 → Fin 4 → KMat) (i j : Fin 4) : KMat :=
  ∑ r : Fin 4, ∑ s : Fin 4, (L i r * L j s) • Q r s

private def pullThree {Y : Type*} [AddCommMonoid Y] [SMul ℝ Y]
    (L : Columns) (T : Fin 4 → Fin 4 → Fin 4 → Y) (i j k : Fin 4) : Y :=
  ∑ r : Fin 4, ∑ s : Fin 4, ∑ t : Fin 4, (L i r * L j s * L k t) • T r s t

private theorem pullOne_sub (L : Columns) (P Q : Fin 4 → KMat) (i : Fin 4) :
    pullOne L (fun r => P r - Q r) i = pullOne L P i - pullOne L Q i := by
  simp only [pullOne, smul_sub, Finset.sum_sub_distrib]

private theorem pullTwo_sub (L : Columns) (P Q : Fin 4 → Fin 4 → KMat) (i j : Fin 4) :
    pullTwo L (fun r s => P r s - Q r s) i j = pullTwo L P i j - pullTwo L Q i j := by
  simp only [pullTwo, smul_sub, Finset.sum_sub_distrib]

private theorem pullOne_mul (L : Columns) (P Q : Fin 4 → KMat) (i j : Fin 4) :
    pullOne L P i * pullOne L Q j = pullTwo L (fun r s => P r * Q s) i j := by
  unfold pullOne pullTwo
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem pull_comm (L : Columns) (P : Fin 4 → KMat) (i j : Fin 4) :
    pullOne L P i * pullOne L P j - pullOne L P j * pullOne L P i =
      pullTwo L (fun r s => P r * P s - P s * P r) i j := by
  rw [pullOne_mul, pullOne_mul, pullTwo_sub]
  congr 1
  unfold pullTwo
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun r _ =>
    Finset.sum_congr rfl (fun s _ => by rw [mul_comm (L j s) (L i r)]))

private theorem pullOne_mul_pullTwo (L : Columns) (P : Fin 4 → KMat) (Q : Fin 4 → Fin 4 → KMat)
    (i j k : Fin 4) :
    pullOne L P i * pullTwo L Q j k = pullThree L (fun r s t => P r * Q s t) i j k := by
  unfold pullOne pullTwo pullThree
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]

private theorem pullThree_add {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (L : Columns) (T S : Fin 4 → Fin 4 → Fin 4 → Y) (i j k : Fin 4) :
    pullThree L (fun r s t => T r s t + S r s t) i j k =
      pullThree L T i j k + pullThree L S i j k := by
  simp only [pullThree, smul_add, Finset.sum_add_distrib]

private theorem pullThree_cycle (L : Columns) (T : Fin 4 → Fin 4 → Fin 4 → KMat) (i j k : Fin 4) :
    pullThree L (fun r s t => T s t r) i j k = pullThree L T j k i := by
  unfold pullThree
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
  congr 1
  ring

private theorem cyclic_pull (L : Columns) (P : Fin 4 → KMat) (Q : Fin 4 → Fin 4 → KMat)
    (i j k : Fin 4) :
    cyclicPoint (pullOne L P) (pullTwo L Q) i j k =
      pullThree L (cyclicPoint P Q) i j k := by
  let R := fun r s t => P r * Q s t
  change pullOne L P i * pullTwo L Q j k + pullOne L P j * pullTwo L Q k i +
    pullOne L P k * pullTwo L Q i j =
      pullThree L (fun r s t => (R r s t + R s t r) + R t r s) i j k
  rw [pullOne_mul_pullTwo, pullOne_mul_pullTwo, pullOne_mul_pullTwo]
  rw [pullThree_add, pullThree_add]
  rw [pullThree_cycle L R i j k]
  rw [pullThree_cycle L (fun r s t => R s t r) i j k, pullThree_cycle L R j k i]

private theorem pullThree_complex (L : Columns) (c : ℂ) (T : Fin 4 → Fin 4 → Fin 4 → KMat)
    (i j k : Fin 4) :
    c • pullThree L T i j k = pullThree L (fun r s t => c • T r s t) i j k := by
  simp only [pullThree, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ =>
    Finset.sum_congr rfl (fun t _ => smul_comm _ _ _)))

private theorem trace_pullThree (L : Columns) (T : Fin 4 → Fin 4 → Fin 4 → KMat)
    (i j k : Fin 4) :
    Matrix.trace (pullThree L T i j k) =
      pullThree L (fun r s t => Matrix.trace (T r s t)) i j k := by
  simp only [pullThree, Matrix.trace_sum, Matrix.trace_smul]

private theorem relative_pull_algebra (L : Columns) (P : Fin 4 → KMat)
    (F D Z : Fin 4 → Fin 4 → KMat) (i j k : Fin 4) :
    Matrix.trace (2 • cyclicPoint (pullOne L P) (pullTwo L F) i j k +
      cyclicPoint (pullOne L P) (pullTwo L D) i j k +
      (2 / 3 : ℂ) • cyclicPoint (pullOne L P) (pullTwo L Z) i j k) =
    pullThree L (fun r s t => Matrix.trace (2 • cyclicPoint P F r s t +
      cyclicPoint P D r s t + (2 / 3 : ℂ) • cyclicPoint P Z r s t)) i j k := by
  rw [cyclic_pull, cyclic_pull, cyclic_pull, two_nsmul, pullThree_complex]
  rw [← pullThree_add, ← pullThree_add, ← pullThree_add, trace_pullThree]
  simp only [two_nsmul]

run_cmd recordBoundary "FINITE_TENSOR_CONTRACTIONS_WITH_EXACT_CYCLIC_ORDER"

private abbrev column (q : X → X) (x : X) : Columns := fun i j => (fderiv ℝ q x (b i)) j
private abbrev pull (q : X → X) (A : OneForm) (i : Fin 4) (x : X) : KMat :=
  pullOne (column q x) (fun k => A k (q x)) i
private abbrev transform (g h : X → KMat) (A : OneForm) (i : Fin 4) (x : X) : KMat :=
  g x * A i x * h x - dir i g x * h x

private theorem pulled_relative_at {O V : Set X} {q : X → X} {A B : OneForm}
    (hO : IsOpen O) (hV : IsOpen V) (hMap : MapsTo q O V) (hq : ContDiffOn ℝ ∞ q O)
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V)
    (x : X) (hx : x ∈ O) :
    (∀ i, ContDiffOn ℝ ∞ (pull q A i) O ∧ ContDiffOn ℝ ∞ (pull q B i) O) ∧
    (∀ i j k, relative (difference (pull q A) (pull q B)) (pull q B) i j k x =
      pullThree (column q x) (fun r s t => relative (difference A B) B r s t (q x)) i j k) := by
  have hOne : ContDiffOn ℝ ∞ (fun _ : X => (1 : KMat)) O := contDiffOn_const
  have hIdentity (y : X) (_ : y ∈ O) :
      (1 : KMat) * 1 = 1 ∧ (1 : KMat) * 1 = 1 := by simp
  have hA :=
    OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant.the_original_curvature_square_pulls_back_by_its_actual_oriented_determinant
      O V q A (fun _ => 1) (fun _ => 1) hO hV hMap hq (fun i => (hAB i).1) hOne hOne hIdentity
  have hB :=
    OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant.the_original_curvature_square_pulls_back_by_its_actual_oriented_determinant
      O V q B (fun _ => 1) (fun _ => 1) hO hV hMap hq (fun i => (hAB i).2) hOne hOne hIdentity
  have hSmooth (i : Fin 4) : ContDiffOn ℝ ∞ (pull q A i) O ∧ ContDiffOn ℝ ∞ (pull q B i) O :=
    ⟨(hA.1 i).1, (hB.1 i).1⟩
  refine ⟨hSmooth, ?_⟩
  let L := column q x
  let P := fun r => difference A B r (q x)
  have hDiff (i : Fin 4) : difference (pull q A) (pull q B) i x = pullOne L P i :=
    (pullOne_sub L (fun r => A r (q x)) (fun r => B r (q x)) i).symm
  have hCurvA (i j : Fin 4) :
      curvature (pull q A) i j x = pullTwo L (fun r s => curvature A r s (q x)) i j :=
    hA.2.1 x hx i j
  have hCurvB (i j : Fin 4) :
      curvature (pull q B) i j x = pullTwo L (fun r s => curvature B r s (q x)) i j :=
    hB.2.1 x hx i j
  have hSquare (i j : Fin 4) :
      commForm (difference (pull q A) (pull q B)) i j x =
      pullTwo L (fun r s => commForm (difference A B) r s (q x)) i j := by
    simp only [commForm, hDiff]
    exact pull_comm L P i j
  have hTarget :=
    OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression.the_original_relative_transgression_differentiates_to_the_curvature_square_difference
      V A B hV hAB
  have hSource :=
    OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression.the_original_relative_transgression_differentiates_to_the_curvature_square_difference
      O (pull q A) (pull q B) hO hSmooth
  have hDa (i j : Fin 4) :
      covariant (difference (pull q A) (pull q B)) (pull q B) i j x =
        pullTwo L (fun r s => covariant (difference A B) B r s (q x)) i j := by
    have he : covariant (difference (pull q A) (pull q B)) (pull q B) i j x =
        curvature (pull q A) i j x - curvature (pull q B) i j x -
          commForm (difference (pull q A) (pull q B)) i j x :=
      eq_sub_of_add_eq (hSource.2.1 x hx i j).symm
    rw [he, hCurvA, hCurvB, hSquare, ← pullTwo_sub, ← pullTwo_sub]
    congr 1
    funext r s
    exact (eq_sub_of_add_eq (hTarget.2.1 (q x) (hMap hx) r s).symm).symm
  intro i j k
  unfold relative cyclic
  rw [show (fun r => difference (pull q A) (pull q B) r x) = pullOne L P from funext hDiff]
  rw [show (fun r s => curvature (pull q B) r s x) =
    pullTwo L (fun r s => curvature B r s (q x)) from funext (fun r => funext (hCurvB r))]
  rw [show (fun r s => covariant (difference (pull q A) (pull q B)) (pull q B) r s x) =
    pullTwo L (fun r s => covariant (difference A B) B r s (q x)) from funext (fun r => funext (hDa r))]
  rw [show (fun r s => commForm (difference (pull q A) (pull q B)) r s x) =
    pullTwo L (fun r s => commForm (difference A B) r s (q x)) from funext (fun r => funext (hSquare r))]
  exact relative_pull_algebra L P _ _ _ i j k

run_cmd recordBoundary "ORIGINAL_CURVATURE_AND_RELATIVE_COEFFICIENT_PULLBACK"

private theorem basis_ext {f g : ThreeForm} (h : ∀ i j k, f ![b i,b j,b k] = g ![b i,b j,b k]) :
    f = g := by
  apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)
  intro v
  have he : (fun i : Fin 3 => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (v i)) =
      ![b (v 0), b (v 1), b (v 2)] := by
    funext i
    fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  change f (fun i => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (v i)) =
    g (fun i => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (v i))
  rw [he]
  exact h (v 0) (v 1) (v 2)

private theorem natural_form (O V : Set X) (q : X → X) (A B : OneForm) (g h : X → KMat)
    (hO : IsOpen O) (hV : IsOpen V) (hMap : MapsTo q O V) (hq : ContDiffOn ℝ ∞ q O)
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V)
    (hg : ContDiffOn ℝ ∞ g O) (hh : ContDiffOn ℝ ∞ h O)
    (hInv : ∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) (x : X) (hx : x ∈ O)
    (v : Fin 3 → X) :
    form (transform g h (pull q A)) (transform g h (pull q B)) x v =
      form A B (q x) (fun i => fderiv ℝ q x (v i)) := by
  have hp := pulled_relative_at hO hV hMap hq hAB x hx
  have hGauge :=
    OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression.the_original_relative_transgression_differentiates_to_the_curvature_square_difference
      O (pull q A) (pull q B) hO hp.1
  have he : form (transform g h (pull q A)) (transform g h (pull q B)) x =
      (form A B (q x)).compContinuousLinearMap (fderiv ℝ q x) := by
    apply basis_ext
    intro i j k
    rw [form_basis, ContinuousAlternatingMap.compContinuousLinearMap_apply, form_value]
    have hHere :
        relative (difference (transform g h (pull q A)) (transform g h (pull q B)))
          (transform g h (pull q B)) i j k x =
          relative (difference (pull q A) (pull q B)) (pull q B) i j k x :=
      hGauge.2.2.2.2 g h hg hh hInv x hx i j k
    rw [hHere, hp.2 i j k]
    rfl
  rw [he]
  rfl

run_cmd recordBoundary "ACTUAL_ARBITRARY_SMOOTH_MAP_AND_SIMULTANEOUS_GAUGE"

theorem the_original_relative_three_form_is_natural_for_actual_chart_changes :
let E4 := EuclideanSpace ℝ (Fin 4);
let K := Matrix (Fin 2) (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
let da := fun (A : OneForm) (i j : Fin 4) (x : E4) => d i (A j) x - d j (A i) x;
let F := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
  da A i j x + A i x * A j x - A j x * A i x;
let cyc := fun (C : OneForm) (Q : Fin 4 → Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
  C i x * Q j k x + C j x * Q k i x + C k x * Q i j x;
let sq := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
  A i x * A j x - A j x * A i x;
let a := fun (A B : OneForm) (i : Fin 4) (x : E4) => A i x - B i x;
let Da := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
  da (a A B) i j x + B i x * a A B j x - a A B j x * B i x
    - B j x * a A B i x + a A B i x * B j x;
let T := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
  Matrix.trace (2 • cyc (a A B) (F B) i j k x +
    cyc (a A B) (Da A B) i j k x + (2 / 3 : ℂ) • cyc (a A B) (sq (a A B)) i j k x);
let wedge := fun (A : OneForm) (x : E4) => (2 : ℂ) * Matrix.trace
  (F A 0 1 x * F A 2 3 x - F A 0 2 x * F A 1 3 x + F A 0 3 x * F A 1 2 x);
let Signed := fun (Tform : E4 [⋀^Fin 3]→L[ℝ] ℂ) =>
  (![Tform ![b 1,b 2,b 3],-Tform ![b 0,b 2,b 3],Tform ![b 0,b 1,b 3],
    -Tform ![b 0,b 1,b 2]] : Fin 4 → ℂ);
∃ form : OneForm → OneForm → E4 → E4 [⋀^Fin 3]→L[ℝ] ℂ,
  (∀ (A B : OneForm) (x : E4) (v : Fin 3 → E4),
    form A B x v =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        ((v 0 i) * (v 1 j) * (v 2 k)) • T A B i j k x) ∧
  (∀ (A B : OneForm) (x : E4) (i j k : Fin 4), form A B x ![b i,b j,b k] = T A B i j k x) ∧
  (∀ (O : Set E4) (A B : OneForm), IsOpen O →
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) →
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (fun x => Signed (form A B x) i) O) ∧
    (∀ x ∈ O, (∑ i : Fin 4, dc i (fun y => Signed (form A B y) i) x) =
      wedge A x - wedge B x)) ∧
  (∀ (O : Set E4) (A B A' B' : OneForm), IsOpen O →
    (∀ i : Fin 4, EqOn (A i) (A' i) O ∧ EqOn (B i) (B' i) O) →
    EqOn (form A B) (form A' B') O) ∧
  ∀ (O V : Set E4) (q : E4 → E4) (A B : OneForm) (g h : E4 → K),
    IsOpen O → IsOpen V → MapsTo q O V → ContDiffOn ℝ ∞ q O →
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
    ContDiffOn ℝ ∞ g O → ContDiffOn ℝ ∞ h O →
    (∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) →
    let pull := fun (C : OneForm) (i : Fin 4) (x : E4) =>
      ∑ j : Fin 4, (fderiv ℝ q x (b i)) j • C j (q x);
    let transform := fun (C : OneForm) (i : Fin 4) (x : E4) =>
      g x * pull C i x * h x - d i g x * h x;
    ∀ x ∈ O, ∀ v : Fin 3 → E4,
      form (transform A) (transform B) x v =
        form A B (q x) (fun i => fderiv ℝ q x (v i)) := by
  intro E4 K OneForm basis d dc da F cyc sq a Da T wedge Signed
  refine ⟨form, form_value, form_basis, signed_calculus, ?_, natural_form⟩
  intro O A B A' B' hO h
  exact form_local hO h

run_cmd recordBoundary "EXACT_PUBLIC_THEOREM_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges
