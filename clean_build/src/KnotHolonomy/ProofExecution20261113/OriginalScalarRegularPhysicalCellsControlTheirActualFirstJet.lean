import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCellHasItsActualCodifferentialDefect
import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualMetricChartAbsorbsItsActualFirstJetDefect
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCompactFormsHaveTheirActualFirstL2Jets

import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFiniteBasisTrace

noncomputable section
open scoped Classical
open Set Function MeasureTheory Manifold Bundle Filter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Bundle InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarRegularPhysicalCellsControlTheirActualFirstJet
universe u

def ExpectedWholeB2303 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let μ := S.measure;
  let g := S.metricData.metric;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let drow := fun (β : F) (q : P) (i j k : Fin 4) =>
    CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q ![e q i,e q j,e q k];
  S.GeometryConditions → OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    ∃ (V : Set P) (c : ℝ),
      IsOpen V ∧ p ∈ V ∧ IsCompact (closure V) ∧
      closure V ⊆ (extChartAt (𝓡 4) p).source ∧ 0 < c ∧
      ∀ (β : F) (Q : Set P),
        CovariantSobolev.SmoothTensor ℝ (tensor β) →
        (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
        IsCompact Q → Q ⊆ V → (∀ q : P, q ∉ Q → β q = 0) →
        let formSquare := fun q : P => ∑ k : Fin 6,
          (β q ![e q (ASDGeometry.pairFirst k),e q (ASDGeometry.pairSecond k)]) ^ 2;
        let jetSquare := fun q : P => ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
          (drow β q i j k) ^ 2;
        let deltaSquare := fun q : P => ∑ i : Fin 4, (-(∑ j : Fin 4, drow β q j j i)) ^ 2;
        Integrable formSquare μ ∧ Integrable jetSquare μ ∧ Integrable deltaSquare μ ∧
          (∫ q, jetSquare q ∂μ) ≤ c * ((∫ q, deltaSquare q ∂μ) + ∫ q, formSquare q ∂μ)


private abbrev E4 := Model 4
private abbrev Idx := Fin 4

private def pairSquare (f : Idx → Idx → ℝ) : ℝ :=
  ∑ k : Fin 6, (f (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)) ^ 2

private def orderedSquare (f : Idx → Idx → Idx → ℝ) : ℝ :=
  ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, (f i j k) ^ 2

private theorem pairSquare_nonneg (f : Idx → Idx → ℝ) : 0 ≤ pairSquare f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem ordered_pair_square (f : Idx → Idx → ℝ) (skew : ∀ i j, f j i = -f i j) :
    (∑ i : Idx, ∑ j : Idx, (f i j) ^ 2) = 2 * pairSquare f := by
  have diag (i : Idx) : f i i = 0 := by linarith only [skew i i]
  simp only [pairSquare, Fin.sum_univ_six, Fin.sum_univ_four]
  change _ = 2 * (f 0 1 ^ 2 + f 0 2 ^ 2 + f 0 3 ^ 2 + f 2 3 ^ 2 + f 3 1 ^ 2 + f 1 2 ^ 2)
  rw [diag 0, diag 1, diag 2, diag 3, skew 0 1, skew 0 2, skew 0 3, skew 2 3,
    skew 3 1, skew 1 2]
  ring

private theorem pair_entry_square_le (f : Idx → Idx → ℝ)
    (skew : ∀ i j, f j i = -f i j) (i j : Idx) : (f i j)^2 ≤ 2 * pairSquare f := by
  rw [← ordered_pair_square f skew]
  exact (Finset.single_le_sum (fun k _ => sq_nonneg (f i k)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun k _ => sq_nonneg (f l k)))
      (Finset.mem_univ i))

private theorem directional_square_le (D : E4 →L[ℝ] ℝ) {v : E4} (hv : ‖v‖ ≤ 2) :
    (D v)^2 ≤ 4 * ∑ i : Idx, (D (EuclideanSpace.basisFun (Fin 4) ℝ i))^2 := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hRep : (∑ i : Idx, v i • b i) = v := by
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr v
  have hExpand : D v = ∑ i : Idx, v i * D (b i) := by
    calc
      D v = D (∑ i : Idx, v i • b i) := congrArg D hRep.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  have hNorm : (∑ i : Idx, (v i)^2) ≤ 4 := by
    rw [← EuclideanSpace.real_norm_sq_eq v]
    nlinarith only [hv, norm_nonneg v]
  rw [hExpand]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => v i) (fun i => D (b i))).trans
    (mul_le_mul_of_nonneg_right hNorm (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem correction_square_le (f : Idx → Idx → ℝ) (skew : ∀ i j, f j i = -f i j)
    (r s : Idx → Idx) (Γ : Idx → ℝ) {L : ℝ} (_hL : 0 ≤ L)
    (hΓ : ∀ k, |Γ k| ≤ L) :
    (∑ k : Idx, Γ k * f (r k) (s k))^2 ≤ 32 * L^2 * pairSquare f := by
  have hBound (k : Idx) : (Γ k)^2 ≤ L^2 := by
    rw [← sq_abs (Γ k)]
    nlinarith only [hΓ k, abs_nonneg (Γ k), _hL]
  calc
    _ ≤ (∑ k : Idx, (Γ k)^2) * ∑ k : Idx, (f (r k) (s k))^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Γ (fun k => f (r k) (s k))
    _ ≤ (4 * L^2) * (4 * (2 * pairSquare f)) := by
      apply mul_le_mul
      · simpa using Finset.sum_le_sum (s := (Finset.univ : Finset Idx))
          (fun k _ => hBound k)
      · simpa using Finset.sum_le_sum (s := (Finset.univ : Finset Idx))
          (fun k _ => pair_entry_square_le f skew (r k) (s k))
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · positivity
    _ = _ := by ring

private theorem normalized_ordered_jet_bound
    (f : Idx → Idx → ℝ) (skew : ∀ i j, f j i = -f i j)
    (partials : Idx → Idx → E4 →L[ℝ] ℝ)
    (dskew : ∀ (v : E4) i j, partials j i v = -partials i j v)
    (v : Idx → E4) (hv : ∀ i, ‖v i‖ ≤ 2)
    (Γ : Idx → Idx → Idx → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hΓ : ∀ i j k, |Γ i j k| ≤ L) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    orderedSquare (fun i j k => partials j k (v i) -
      (∑ l : Idx, Γ i j l * f l k) - (∑ l : Idx, Γ i k l * f j l)) ≤
      1536 * (∑ d : Idx, pairSquare (fun j k => partials j k (b d))) +
        12288 * L^2 * pairSquare f := by
  intro b
  let J : ℝ := ∑ d : Idx, pairSquare (fun j k => partials j k (b d))
  have hDerivative (i j k : Idx) : (partials j k (v i))^2 ≤ 8 * J := by
    have hPoint (d : Idx) : (partials j k (b d))^2 ≤
        2 * pairSquare (fun a c => partials a c (b d)) :=
      pair_entry_square_le _ (dskew (b d)) j k
    have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset Idx)) (fun d _ => hPoint d)
    rw [← Finset.mul_sum] at hSum
    have hDirectional := directional_square_le (partials j k) (hv i)
    change (partials j k (v i))^2 ≤ 4 * (∑ d : Idx, (partials j k (b d))^2) at hDirectional
    dsimp only [J]
    linarith only [hSum, hDirectional]
  have each (i j k : Idx) :
      (partials j k (v i) - (∑ l : Idx, Γ i j l * f l k) -
        (∑ l : Idx, Γ i k l * f j l))^2 ≤ 24 * J + 192 * L^2 * pairSquare f := by
    let a := partials j k (v i)
    let r := ∑ l : Idx, Γ i j l * f l k
    let s := ∑ l : Idx, Γ i k l * f j l
    have ha : a^2 ≤ 8 * J := hDerivative i j k
    have hr : r^2 ≤ 32 * L^2 * pairSquare f :=
      correction_square_le f skew id (fun _ => k) (Γ i j) hL (hΓ i j)
    have hs : s^2 ≤ 32 * L^2 * pairSquare f :=
      correction_square_le f skew (fun _ => j) id (Γ i k) hL (hΓ i k)
    change (a - r - s)^2 ≤ _
    nlinarith only [ha, hr, hs, sq_nonneg (a + r), sq_nonneg (a + s), sq_nonneg (r - s)]
  calc
    _ ≤ ∑ _ : Idx, ∑ _ : Idx, ∑ _ : Idx, (24 * J + 192 * L^2 * pairSquare f) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        Finset.sum_le_sum (fun k _ => each i j k)))
    _ = _ := by simp only [J, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring


open KnotHolonomy.ProofExecution20261113
open PhysicalTangentMetric
open scoped Matrix

private theorem sum_slots_two {T : Type*} [AddCommMonoid T] (f : (Fin 2 → Idx) → T) :
    (∑ a, f a) = ∑ i : Idx, ∑ j : Idx, f ![i,j] := by
  classical
  calc
    _ = ∑ a : Idx × Idx, f ![a.1,a.2] := by
      apply Fintype.sum_equiv (piFinTwoEquiv fun _ : Fin 2 => Idx)
      intro a
      congr 1
      funext j
      fin_cases j <;> rfl
    _ = _ := Fintype.sum_prod_type _

private theorem sum_slots_three {T : Type*} [AddCommMonoid T] (f : (Fin 3 → Idx) → T) :
    (∑ a, f a) = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, f ![i,j,k] := by
  classical
  let pack : (Fin 3 → Idx) ≃ (Idx × Idx × Idx) :=
    { toFun := fun a => (a 0,a 1,a 2)
      invFun := fun a => ![a.1,a.2.1,a.2.2]
      left_inv := by intro a; funext j; fin_cases j <;> rfl
      right_inv := by intro a; rfl }
  calc
    _ = ∑ a : Idx × Idx × Idx, f ![a.1,a.2.1,a.2.2] := by
      exact Fintype.sum_equiv pack f _ (fun a => congrArg f (pack.symm_apply_apply a).symm)
    _ = _ := by simp only [Fintype.sum_prod_type]

private theorem scalar_hs_invariant {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {p : ℕ} (a b : OrthonormalBasis Idx ℝ X)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => X) ℝ) :
    (∑ r : Fin p → Idx, (T fun i => a (r i))^2) =
      ∑ r : Fin p → Idx, (T fun i => b (r i))^2 := by
  let R : OrthonormalBasis (Fin 1) ℝ ℝ :=
    FiniteDimensional.orthonormalBasisSingleton (Fin 1) ℝ (Module.finrank_self ℝ) 1 (by norm_num)
  calc
    _ = ‖TensorHSReadout.coord a R T‖ ^ 2 := by
      rw [TensorHSReadout.coord_norm_sq a R T]
      simp only [Real.norm_eq_abs, sq_abs]
    _ = ‖TensorHSReadout.coord b R T‖ ^ 2 :=
      congrArg (fun x : ℝ => x ^ 2) (TensorHSBasisChange.coord_norm_basis_independent a b R R T)
    _ = _ := by
      rw [TensorHSReadout.coord_norm_sq b R T]
      simp only [Real.norm_eq_abs, sq_abs]

private theorem alternate_pair_swap {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    (T : X [⋀^Fin 2]→L[ℝ] ℝ) (x y : X) : T ![y,x] = -T ![x,y] := by
  have h : (![x,y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y,x] := by
    funext i
    fin_cases i <;> simp
  exact h ▸ T.toAlternatingMap.map_swap ![x,y] (by decide : (0 : Fin 2) ≠ 1)

private theorem scalar_trace_invariant {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (a b : OrthonormalBasis Idx ℝ X)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => X) ℝ) :
    (∑ i : Idx, (-(∑ j : Idx, T ![a j,a j,a i])) ^ 2) =
      ∑ i : Idx, (-(∑ j : Idx, T ![b j,b j,b i])) ^ 2 := by
  classical
  have hCurry (x y z : X) : T.curryRight ![x,y] z = T ![x,y,z] := by
    rw [ContinuousMultilinearMap.curryRight_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hGram : Matrix.gram ℝ b.toBasis = 1 := by
    ext i j
    exact (b.inner_eq_ite i j).trans Matrix.one_apply.symm
  have hTrace (v : X) : (∑ j : Idx, T ![a j,a j,v]) = ∑ j : Idx, T ![b j,b j,v] := by
    let eval : (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    let slice := eval.compContinuousMultilinearMap T.curryRight
    have h := OriginalASDRegularSourcePRO002HigherFiniteBasisTrace.same_inverse_gram_contracts_to_the_orthonormal_trace
      a b.toBasis slice.toMultilinearMap
    have hSlice (x y : X) : slice.toMultilinearMap ![x,y] = T ![x,y,v] :=
      hCurry x y v
    have hInv : (Matrix.gram ℝ b.toBasis)⁻¹ = 1 := by rw [hGram, inv_one]
    calc
      _ = ∑ i : Idx, ∑ j : Idx, (Matrix.gram ℝ b.toBasis)⁻¹ i j •
          slice.toMultilinearMap ![b.toBasis i,b.toBasis j] := by
        simpa only [hSlice] using h
      _ = _ := by
        rw [hInv]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single i]
        · simp [OrthonormalBasis.coe_toBasis, hSlice]
        · intro j _ hji
          simp [Matrix.one_apply_ne (Ne.symm hji)]
        · simp
  let trace : X →L[ℝ] ℝ := -(∑ j : Idx, T.curryRight ![a j,a j])
  have hTraceA (v : X) : trace v = -(∑ j : Idx, T ![a j,a j,v]) := by
    simp only [trace, neg_apply, sum_apply, hCurry]
  have hTraceB (v : X) : trace v = -(∑ j : Idx, T ![b j,b j,v]) := by
    rw [hTraceA, hTrace]
  let vec := (InnerProductSpace.toDual ℝ X).symm trace
  have hInner (v : X) : trace v = ⟪vec,v⟫_ℝ := by
    have h := (InnerProductSpace.toDual ℝ X).apply_symm_apply trace
    exact (DFunLike.congr_fun h v).symm
  have hSum (c : OrthonormalBasis Idx ℝ X) : (∑ i : Idx, (trace (c i))^2) = ‖vec‖^2 := by
    calc
      _ = ∑ i : Idx, ‖⟪vec, c i⟫_ℝ‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hInner, Real.norm_eq_abs, sq_abs]
      _ = _ := c.sum_sq_norm_inner_left vec
  calc
    _ = ∑ i : Idx, (trace (a i))^2 := by simp only [hTraceA]
    _ = ‖vec‖^2 := hSum a
    _ = ∑ i : Idx, (trace (b i))^2 := (hSum b).symm
    _ = _ := by simp only [hTraceB]

set_option linter.style.haveILetI false in
private theorem same_physical_energies_in_local_axes
    {P : Type u} [TopologicalSpace P] [ChartedSpace E4 P] [IsManifold (𝓡 4) ∞ P]
    (g : SmoothMetric (n := 4) P) (x : P)
    (f : Idx → TangentSpace (𝓡 4) x)
    (orthogonal : ∀ i j, g.tensor x (f i) (f j) = if i = j then 1 else 0)
    (β : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ)
    (J : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => TangentSpace (𝓡 4) x) ℝ) :
    let e := CovariantSobolev.metricFrame g x
    pairSquare (fun i j => β ![e i,e j]) = pairSquare (fun i j => β ![f i,f j]) ∧
    orderedSquare (fun i j k => J ![e i,e j,e k]) =
      orderedSquare (fun i j k => J ![f i,f j,f k]) ∧
    (∑ i : Idx, (-(∑ j : Idx, J ![e j,e j,e i]))^2) =
      ∑ i : Idx, (-(∑ j : Idx, J ![f j,f j,f i]))^2 := by
  classical
  intro e
  let S := PhysicalTangent g x
  let toN := PhysicalTangent.toNative g x
  let preferred := CFCMetricReadout.originalMetricONB g x
  let localVectors (i : Idx) : S := toN.symm (f i)
  have hOrthonormal : Orthonormal ℝ localVectors := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthogonal i j
  let localONB := OrthonormalBasis.mk hOrthonormal
    ((hOrthonormal.linearIndependent.span_eq_top_of_card_eq_finrank'
      (PhysicalTensorReadout.physical_finrank g x).symm).ge)
  have hPreferred (i : Idx) : (preferred i).val = e i := by
    have hh := congrFun (CFCMetricReadout.originalMetricONB_full_value g x) i
    change toN (preferred i) = e i
    change toN ((CFCMetricReadout.originalMetricONB g x) i) = e i
    rw [hh, toN.apply_symm_apply]
  have hLocal (i : Idx) : (localONB i).val = f i := by
    have h := congrFun (OrthonormalBasis.coe_mk hOrthonormal
      ((hOrthonormal.linearIndependent.span_eq_top_of_card_eq_finrank'
        (PhysicalTensorReadout.physical_finrank g x).symm).ge)) i
    change toN (localONB i) = f i
    change localONB i = localVectors i at h
    rw [h]
    exact toN.apply_symm_apply _
  let beta := PhysicalTangent.physicalTensor g x β.toContinuousMultilinearMap
  let jet := PhysicalTangent.physicalTensor g x J
  have htensor₂ (w : Fin 2 → S) :
      beta w = β ![(w 0).val,(w 1).val] := by
    rw [show beta w = β (fun i => (w i).val) from rfl]
    apply congrArg β
    funext i
    fin_cases i <;> rfl
  have htensor₃ (w : Fin 3 → S) :
      jet w = J ![(w 0).val,(w 1).val,(w 2).val] := by
    rw [show jet w = J (fun i => (w i).val) from rfl]
    apply congrArg J
    funext i
    fin_cases i <;> rfl
  constructor
  · have h := scalar_hs_invariant preferred localONB beta
    rw [sum_slots_two, sum_slots_two] at h
    have hP (i j : Idx) : beta (fun k => preferred (![i,j] k)) = β ![e i,e j] := by
      rw [htensor₂]
      change β ![(preferred i).val,(preferred j).val] = _
      rw [hPreferred, hPreferred]
    have hL (i j : Idx) : beta (fun k => localONB (![i,j] k)) = β ![f i,f j] := by
      rw [htensor₂]
      change β ![(localONB i).val,(localONB j).val] = _
      rw [hLocal, hLocal]
    have hLeft : (∑ i : Idx, ∑ j : Idx, (beta (fun k => preferred (![i,j] k)))^2) =
        ∑ i : Idx, ∑ j : Idx, (β ![e i,e j])^2 := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        congrArg (fun v : ℝ => v ^ 2) (hP i j)
    have hRight : (∑ i : Idx, ∑ j : Idx, (beta (fun k => localONB (![i,j] k)))^2) =
        ∑ i : Idx, ∑ j : Idx, (β ![f i,f j])^2 := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        congrArg (fun v : ℝ => v ^ 2) (hL i j)
    have hAxes := hLeft.symm.trans (h.trans hRight)
    have hp := ordered_pair_square (fun i j => β ![e i,e j]) (fun i j => alternate_pair_swap β (e i) (e j))
    have hl := ordered_pair_square (fun i j => β ![f i,f j]) (fun i j => alternate_pair_swap β (f i) (f j))
    linarith only [hAxes,hp,hl]
  · constructor
    · have h := scalar_hs_invariant preferred localONB jet
      rw [sum_slots_three, sum_slots_three] at h
      have hp (i j k : Idx) : jet (fun t => preferred (![i,j,k] t)) = J ![e i,e j,e k] := by
        rw [htensor₃]
        change J ![(preferred i).val,(preferred j).val,(preferred k).val] = _
        rw [hPreferred,hPreferred,hPreferred]
      have hl (i j k : Idx) : jet (fun t => localONB (![i,j,k] t)) = J ![f i,f j,f k] := by
        rw [htensor₃]
        change J ![(localONB i).val,(localONB j).val,(localONB k).val] = _
        rw [hLocal,hLocal,hLocal]
      calc
        _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, (jet (fun t => preferred (![i,j,k] t)))^2 := by
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => congrArg (fun v : ℝ => v ^ 2) (hp i j k).symm
        _ = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, (jet (fun t => localONB (![i,j,k] t)))^2 := h
        _ = _ := by
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => congrArg (fun v : ℝ => v ^ 2) (hl i j k)
    · have h := scalar_trace_invariant preferred localONB jet
      have hp (i j : Idx) : jet ![preferred j,preferred j,preferred i] = J ![e j,e j,e i] := by
        rw [htensor₃]
        change J ![(preferred j).val,(preferred j).val,(preferred i).val] = _
        rw [hPreferred,hPreferred]
      have hl (i j : Idx) : jet ![localONB j,localONB j,localONB i] = J ![f j,f j,f i] := by
        rw [htensor₃]
        change J ![(localONB j).val,(localONB j).val,(localONB i).val] = _
        rw [hLocal,hLocal]
      calc
        _ = ∑ i : Idx, (-(∑ j : Idx, jet ![preferred j,preferred j,preferred i]))^2 := by
          exact Finset.sum_congr rfl fun i _ => congrArg (fun v : ℝ => (-v)^2)
            (Finset.sum_congr rfl fun j _ => (hp i j).symm)
        _ = ∑ i : Idx, (-(∑ j : Idx, jet ![localONB j,localONB j,localONB i]))^2 := h
        _ = _ := by
          exact Finset.sum_congr rfl fun i _ => congrArg (fun v : ℝ => (-v)^2)
            (Finset.sum_congr rfl fun j _ => hl i j)


open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open scoped Classical

private theorem chart_image_is_cell {P : Type u} [TopologicalSpace P] [T2Space P]
    [ChartedSpace E4 P] (p : P) (U : Set E4)
    (hU : IsOpen U) (hp : extChartAt (𝓡 4) p p ∈ U)
    (hCompact : IsCompact (closure U)) (hSubset : closure U ⊆ (extChartAt (𝓡 4) p).target) :
    let c := extChartAt (𝓡 4) p
    let V := c.symm '' U
    IsOpen V ∧ p ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ c.source := by
  intro c V
  have hUtarget := subset_closure.trans hSubset
  have hcOpen : IsOpen c.source := isOpen_extChartAt_source p
  have hImage : c.source ∩ c ⁻¹' U = V := by
    ext x
    constructor
    · rintro ⟨hs, hpre⟩
      exact ⟨c x, hpre, c.left_inv hs⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨c.map_target (hUtarget hz), ?_⟩
      change c (c.symm z) ∈ U
      rwa [c.right_inv (hUtarget hz)]
  have hVopen : IsOpen V := hImage ▸
    (continuousOn_extChartAt (I := 𝓡 4) p).isOpen_inter_preimage hcOpen hU
  have hMember : p ∈ V := ⟨c p,hp,c.left_inv (mem_extChartAt_source p)⟩
  have hImageCompact : IsCompact (c.symm '' closure U) :=
    hCompact.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hSubset)
  have hClosure : closure V ⊆ c.symm '' closure U :=
    closure_minimal (Set.image_mono subset_closure) hImageCompact.isClosed
  refine ⟨hVopen,hMember,hImageCompact.of_isClosed_subset isClosed_closure hClosure,?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := hClosure hx
  exact c.map_target (hSubset hz)

private theorem normalized_cell_measure
    {P : Type u} [TopologicalSpace P] [ChartedSpace E4 P]
    [MeasurableSpace P] [BorelSpace P]
    (p : P) (μ : Measure P) (U : Set E4) (A₀ : E4 ≃L[ℝ] E4)
    (ρ : E4 → ℝ) (lo : ℝ) (hU : IsOpen U)
    (hUtarget : U ⊆ (extChartAt (𝓡 4) p).target)
    (hMap : let c := extChartAt (𝓡 4) p
      Measure.map c (μ.restrict c.source) =
        ((volume : Measure E4).restrict c.target).withDensity (fun z => ENNReal.ofReal (ρ z))) :
    let c := extChartAt (𝓡 4) p
    let aff := actualAffineCoordinateEquiv (c p) A₀
    let W := aff ⁻¹' U
    let jac := |LinearMap.det A₀.toLinearEquiv.toLinearMap|
    let ρN := W.piecewise (fun y => jac * ρ (aff y)) (fun _ => jac * lo)
    let τ := (U.piecewise c.symm (fun _ => p)) ∘ aff
    MeasurePreserving τ (((volume : Measure E4).restrict W).withDensity
      (fun y => ENNReal.ofReal (ρN y))) (μ.restrict (c.symm '' U)) := by
  classical
  intro c aff W jac ρN τ
  let V := c.symm '' U
  let Pset := c.source ∩ c ⁻¹' U
  have hpEq : Pset = V := by
    ext x
    constructor
    · rintro ⟨hs,hu⟩
      exact ⟨c x,hu,c.left_inv hs⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨c.map_target (hUtarget hz),?_⟩
      change c (c.symm z) ∈ U
      rwa [c.right_inv (hUtarget hz)]
  have hcOpen : IsOpen c.source := isOpen_extChartAt_source p
  have hPsetOpen : IsOpen Pset :=
    (continuousOn_extChartAt (I := 𝓡 4) p).isOpen_inter_preimage hcOpen hU
  let μU := ((volume : Measure E4).restrict U).withDensity (fun z => ENNReal.ofReal (ρ z))
  have hAEMSource : AEMeasurable c (μ.restrict c.source) :=
    (continuousOn_extChartAt (I := 𝓡 4) p).aemeasurable hcOpen.measurableSet
  have hAEMPset : AEMeasurable c (μ.restrict Pset) :=
    hAEMSource.mono_measure (Measure.restrict_mono_set _ inter_subset_left)
  have hChartMap : Measure.map c (μ.restrict Pset) = μU := by
    apply Measure.ext
    intro t ht
    rw [Measure.map_apply_of_aemeasurable hAEMPset ht,
      Measure.restrict_apply' hPsetOpen.measurableSet]
    have hPreimage : c ⁻¹' t ∩ Pset = c ⁻¹' (t ∩ U) ∩ c.source := by
      ext x
      simp only [mem_inter_iff, mem_preimage, Pset]
      tauto
    rw [hPreimage, ← Measure.restrict_apply' hcOpen.measurableSet,
      ← Measure.map_apply_of_aemeasurable hAEMSource (ht.inter hU.measurableSet), hMap]
    change (((volume : Measure E4).restrict c.target).withDensity
      (fun z => ENNReal.ofReal (ρ z))) (t ∩ U) = μU t
    rw [← Measure.restrict_apply' hU.measurableSet,
      restrict_withDensity hU.measurableSet, Measure.restrict_restrict_of_subset hUtarget]
  let invChart : E4 → P := U.piecewise c.symm (fun _ => p)
  have hInvMeas : Measurable invChart := ContinuousOn.measurable_piecewise
    ((continuousOn_extChartAt_symm p).mono hUtarget) continuousOn_const hU.measurableSet
  have hInvMap : Measure.map invChart μU = μ.restrict Pset := by
    calc
      _ = Measure.map invChart (Measure.map c (μ.restrict Pset)) := by rw [hChartMap]
      _ = Measure.map (invChart ∘ c) (μ.restrict Pset) :=
        hInvMeas.aemeasurable.map_map_of_aemeasurable hAEMPset
      _ = μ.restrict Pset := by
        have hId : invChart ∘ c =ᵐ[μ.restrict Pset] id := ae_restrict_of_forall_mem
          hPsetOpen.measurableSet fun x hx => by
            change U.piecewise c.symm (fun _ => p) (c x) = x
            rw [Set.piecewise_eq_of_mem U c.symm (fun _ => p) hx.2, c.left_inv hx.1]
        exact (Measure.map_congr hId).trans Measure.map_id
  let μW := ((volume : Measure E4).restrict W).withDensity (fun y => ENNReal.ofReal (ρN y))
  have hWopen : IsOpen W := hU.preimage aff.continuous
  have hAffImage : aff '' W = U := Set.image_preimage_eq U aff.surjective
  have hWeight :
      μW = ((volume : Measure E4).restrict W).withDensity
        (fun y => ENNReal.ofReal jac * ENNReal.ofReal (ρ (aff y))) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hWopen.measurableSet] with y hy
    change ENNReal.ofReal (W.piecewise (fun w => jac * ρ (aff w)) (fun _ => jac * lo) y) = _
    rw [Set.piecewise_eq_of_mem W _ _ hy, ENNReal.ofReal_mul (abs_nonneg _)]
  have hAffMap : Measure.map aff μW = μU := by
    rw [hWeight]
    have h := same_affine_coordinate_pushes_its_actual_restricted_density
      (c p) A₀ W (fun z => ENNReal.ofReal (ρ z))
    change Measure.map aff _ = ((volume : Measure E4).restrict (aff '' W)).withDensity _ at h
    rw [hAffImage] at h
    exact h
  change MeasurePreserving τ μW (μ.restrict V)
  rw [← hpEq]
  exact (show MeasurePreserving invChart μU (μ.restrict Pset) from ⟨hInvMeas,hInvMap⟩).comp
    (show MeasurePreserving aff μW μU from ⟨aff.continuous.measurable,hAffMap⟩)

private theorem weighted_integral_on_support (W : Set E4) (hW : MeasurableSet W)
    (ρ f : E4 → ℝ) (hρ : Measurable ρ) (hNonneg : ∀ y, 0 ≤ ρ y)
    (hSupport : ∀ y ∉ W, f y = 0) :
    (∫ y, f y ∂(((volume : Measure E4).restrict W).withDensity (fun y => ENNReal.ofReal (ρ y)))) =
      ∫ y, ρ y * f y := by
  rw [integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f]
  simp_rw [ENNReal.toReal_ofReal (hNonneg _), smul_eq_mul]
  rw [← integral_indicator hW]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  by_cases hy : y ∈ W
  · simp [hy]
  · simp [hy, hSupport y hy]

private theorem weighted_integrability_on_restrict (W : Set E4) (ρ f : E4 → ℝ)
    (hρ : Measurable ρ) (hNonneg : ∀ y, 0 ≤ ρ y)
    (hf : Integrable (fun y => ρ y * f y)) :
    Integrable f (((volume : Measure E4).restrict W).withDensity (fun y => ENNReal.ofReal (ρ y))) := by
  apply (integrable_withDensity_iff_integrable_smul' hρ.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).2
  simp_rw [ENNReal.toReal_ofReal (hNonneg _), smul_eq_mul]
  exact hf.mono_measure Measure.restrict_le_self

private theorem integral_restrict_eq_on_support {P : Type u} [MeasurableSpace P]
    (μ : Measure P) {V : Set P} (hv : MeasurableSet V)
    (f : P → ℝ) (hSupport : ∀ x ∉ V, f x = 0) :
    (∫ x, f x ∂μ.restrict V) = ∫ x, f x ∂μ := by
  rw [← integral_indicator hv]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ V
  · simp [hx]
  · simp [hx, hSupport x hx]


open KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualMetricChartAbsorbsItsActualFirstJetDefect
  (the_original_scalar_self_dual_metric_chart_absorbs_its_actual_first_jet_defect)
open KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCompactFormsHaveTheirActualFirstL2Jets
  (the_original_scalar_regular_compact_forms_have_their_actual_first_l2_jets)
open private finiteCodifferential from
  KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualNativeGraphHasItsActualCodifferential

private theorem physical_integral_via_cell {P : Type u} [MeasurableSpace P]
    {μ : Measure P} {μN : Measure E4} {V : Set P} {τ : E4 → P}
    (hV : MeasurableSet V) (hMP : MeasurePreserving τ μN (μ.restrict V))
    (f : P → ℝ) (hf : Measurable f) (hOutside : ∀ x ∉ V, f x = 0) :
    (∫ x, f x ∂μ) = ∫ y, f (τ y) ∂μN := by
  calc
    _ = ∫ x, f x ∂μ.restrict V := (integral_restrict_eq_on_support μ hV f hOutside).symm
    _ = ∫ x, f x ∂Measure.map τ μN := by rw [hMP.map_eq]
    _ = _ := integral_map hMP.measurable.aemeasurable hf.aestronglyMeasurable

private theorem integrable_physical_cell_comp {P : Type u} [MeasurableSpace P]
    {μ : Measure P} {μN : Measure E4} {V : Set P} {τ : E4 → P}
    (hMP : MeasurePreserving τ μN (μ.restrict V)) {f : P → ℝ} (hf : Integrable f μ) :
    Integrable (f ∘ τ) μN := by
  have h : Integrable f (Measure.map τ μN) := by
    rw [hMP.map_eq]
    exact hf.mono_measure Measure.restrict_le_self
  exact h.comp_measurable hMP.measurable



private theorem integral_le_scaled_sum {μ : Measure E4} {f g h : E4 → ℝ}
    (a b : ℝ) (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hBound : ∀ᵐ x ∂μ, f x ≤ a * g x + b * h x) :
    (∫ x, f x ∂μ) ≤ a * (∫ x, g x ∂μ) + b * (∫ x, h x ∂μ) := by
  have hg' : Integrable (fun x => a * g x) μ := hg.const_mul a
  have hh' : Integrable (fun x => b * h x) μ := hh.const_mul b
  have hAdd : Integrable (fun x => a * g x + b * h x) μ := hg'.add hh'
  calc
    _ ≤ ∫ x, (a * g x + b * h x) ∂μ := integral_mono_ae hf hAdd hBound
    _ = _ := by rw [integral_add hg' hh', integral_const_mul, integral_const_mul]

private theorem combine_cell_energy (K C L A D F : ℝ)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hAbs : A ≤ K * (D + C * F)) :
    1536 * A + (12288 * L^2) * F ≤
      (1536 * K + (1536 * K * C + 12288 * L^2) + 1) * (D + F) := by
  let p : ℝ := 1536 * K
  let q : ℝ := 1536 * K * C + 12288 * L^2
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  change _ ≤ (p + q + 1) * (D + F)
  calc
    _ ≤ 1536 * (K * (D + C * F)) + (12288 * L^2) * F :=
      add_le_add (mul_le_mul_of_nonneg_left hAbs (show (0 : ℝ) ≤ 1536 by norm_num)) le_rfl
    _ = p * D + q * F := by dsimp [p,q]; ring
    _ ≤ (p + q + 1) * D + (p + q + 1) * F := by
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hq]) hD)
        (mul_le_mul_of_nonneg_right (by linarith only [hp]) hF)
    _ = _ := by ring

set_option linter.style.haveILetI false in
theorem the_original_scalar_regular_physical_cells_control_their_actual_first_jet :
    ExpectedWholeB2303.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro μ g F e tensor Dref drow hGeom hFrames p
  let chart := extChartAt (𝓡 4) p
  let x₀ := chart p
  let q := fun z : E4 => chart.symm z
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let eLoc := fun (i : Idx) (x : P) => LocalMetricFrame.frameField g p i x
  let sign := if 0 < ASDGeometry.orientationForm G p (fun i => eLoc i p) then (1 : ℝ) else -1
  let κ := fun i : Idx => if i = 0 then sign else (1 : ℝ)
  let f := fun (i : Idx) (x : P) => κ i • eLoc i x
  let Γ := fun (i j k : Idx) (z : E4) =>
    (κ i * κ j * κ k) * LocalMetricFrame.correctionCoefficient g p i j k (q z)
  let ρ := AdjointCoordinateDensity.density G g p
  obtain ⟨A,A₀,_,_,_,_,hOrtho,hVolume, hSmall⟩ := KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCellHasItsActualCodifferentialDefect.the_original_scalar_regular_cell_has_its_actual_codifferential_defect S hGeom p
  let ε : ℝ := 1 / 64
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨U,lo,hi,L,hU,hCenter,hCompact,hTarget,hlo,hlohi,hL,hρ,hΓ,hNear,_,_,hCore⟩ :=
    hSmall ε hε
  let V := q '' U
  obtain ⟨hV,hpV,hVCompact,hVSource⟩ := chart_image_is_cell p U hU hCenter hCompact hTarget
  have hUtarget : U ⊆ chart.target := subset_closure.trans hTarget
  let z := fun y : E4 => A₀ y + x₀
  let aff := actualAffineCoordinateEquiv x₀ A₀
  have hAff (y : E4) : aff y = z y := add_comm _ _
  let W := aff ⁻¹' U
  have hWOpen : IsOpen W := hU.preimage aff.continuous
  let jac := |LinearMap.det A₀.toLinearEquiv.toLinearMap|
  have hJac : 0 < jac := abs_pos.mpr A₀.toLinearEquiv.isUnit_det'.ne_zero
  let loN := jac * lo
  let hiN := jac * hi
  have hloN : 0 < loN := mul_pos hJac hlo
  have hlohiN : loN ≤ hiN := mul_le_mul_of_nonneg_left hlohi hJac.le
  let ρN := W.piecewise (fun y => jac * ρ (aff y)) (fun _ => loN)
  have hρN (y : E4) : loN ≤ ρN y ∧ ρN y ≤ hiN := by
    by_cases hy : y ∈ W
    · rw [show ρN y = jac * ρ (aff y) from Set.piecewise_eq_of_mem W _ _ hy]
      have hy' := hρ (aff y) (subset_closure hy)
      exact ⟨mul_le_mul_of_nonneg_left hy'.1 hJac.le, mul_le_mul_of_nonneg_left hy'.2 hJac.le⟩
    · rw [show ρN y = loN from Set.piecewise_eq_of_notMem W _ _ hy]
      exact ⟨le_rfl,hlohiN⟩
  have hρNNonnegative (y : E4) : 0 ≤ ρN y := hloN.le.trans (hρN y).1
  have hρNMeas : Measurable ρN := by
    have hOn : ContinuousOn (fun y => ρ (aff y)) W :=
      (AdjointCoordinateDensity.density_contDiffOn g p).continuousOn.comp
        aff.continuous.continuousOn (fun _ hy => hUtarget hy)
    exact (continuousOn_const.mul hOn).measurable_piecewise continuousOn_const hWOpen.measurableSet
  let τ := (U.piecewise chart.symm (fun _ => p)) ∘ aff
  have hτ (y : E4) (hy : y ∈ W) : τ y = q (z y) := by
    change U.piecewise chart.symm (fun _ => p) (aff y) = _
    rw [Set.piecewise_eq_of_mem U _ _ hy, hAff y]
  let μN := ((volume : Measure E4).restrict W).withDensity (fun y => ENNReal.ofReal (ρN y))
  have hMP : MeasurePreserving τ μN (μ.restrict V) :=
    normalized_cell_measure p μ U A₀ ρ lo hU hUtarget hVolume
  have hAeW : ∀ᵐ y ∂μN, y ∈ W :=
    (withDensity_absolutelyContinuous (volume.restrict W) (fun y => ENNReal.ofReal (ρN y))).ae_le
      (ae_restrict_mem hWOpen.measurableSet)
  let η : ℝ := 128 * ε ^ 2
  let C : ℝ := 2048 * L ^ 2
  have hη : 0 ≤ η := by positivity
  have hηSmall : 4 * η < 1 := by norm_num [η, ε]
  have hC : 0 ≤ C := by positivity
  let K₀ := 4 * hiN / (loN * (1 - 4 * η))
  have hK₀ : 0 ≤ K₀ := div_nonneg
    (mul_nonneg (by norm_num) (hloN.le.trans hlohiN))
    (mul_nonneg hloN.le (sub_nonneg.mpr hηSmall.le))
  let c : ℝ := 1536 * K₀ + (1536 * K₀ * C + 12288 * L ^ 2) + 1
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨V,c,hV,hpV,hVCompact,hVSource,hc,?_⟩
  intro β Q hβSmooth hβSelf hQ hQV hβSupport formSquare jetSquare deltaSquare
  obtain ⟨_,_,hRowsZero,hMeasZero,hMeasOne,_,hMemZero,hMemOne⟩ :=
    the_original_scalar_regular_compact_forms_have_their_actual_first_l2_jets
      S hGeom hFrames Q β hQ hβSmooth hβSupport
  let readZero (x : P) := (WithLp.toLp 2 (fun i : Fin 6 =>
    β x ![e x (ASDGeometry.pairFirst i),e x (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6))
  let readOne (x : P) := (WithLp.toLp 2 (fun i : Idx × Idx × Idx =>
    drow β x i.1 i.2.1 i.2.2) : EuclideanSpace ℝ (Idx × Idx × Idx))
  let readDelta : P → E4 := finiteCodifferential ∘ readOne
  have hMemDelta : MemLp readDelta 2 μ := finiteCodifferential.comp_memLp' hMemOne
  have hMeasDelta : Measurable readDelta := finiteCodifferential.continuous.measurable.comp hMeasOne
  have hfNorm (x : P) : formSquare x = ‖readZero x‖^2 :=
    (EuclideanSpace.real_norm_sq_eq (readZero x)).symm
  have hjNorm (x : P) : jetSquare x = ‖readOne x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fintype.sum_prod_type]
    rfl
  have hdNorm (x : P) : deltaSquare x = ‖readDelta x‖^2 :=
    (EuclideanSpace.real_norm_sq_eq (readDelta x)).symm
  have hfMeas : Measurable formSquare := by
    rw [funext hfNorm]
    exact (show Measurable readZero from hMeasZero).norm.pow_const 2
  have hjMeas : Measurable jetSquare := by
    rw [funext hjNorm]
    exact (show Measurable readOne from hMeasOne).norm.pow_const 2
  have hdMeas : Measurable deltaSquare := by
    rw [funext hdNorm]
    exact hMeasDelta.norm.pow_const 2
  have hfInt : Integrable formSquare μ := by
    rw [funext hfNorm]
    exact (show MemLp readZero 2 μ from hMemZero).integrable_norm_pow (p := 2) (by decide)
  have hjInt : Integrable jetSquare μ := by
    rw [funext hjNorm]
    exact (show MemLp readOne 2 μ from hMemOne).integrable_norm_pow (p := 2) (by decide)
  have hdInt : Integrable deltaSquare μ := by
    rw [funext hdNorm]
    exact hMemDelta.integrable_norm_pow (p := 2) (by decide)
  have hVan (x : P) (hx : x ∉ V) : formSquare x = 0 ∧ jetSquare x = 0 ∧ deltaSquare x = 0 := by
    have hRow : readZero x = 0 ∧ readOne x = 0 := hRowsZero x (fun h => hx (hQV h))
    simp [hfNorm, hjNorm, hdNorm, readDelta, hRow.1, hRow.2]
  obtain ⟨hForm,hSkew,hSelf,hDSmooth,hDCompact,_,_,hOrdered,hDefect⟩ :=
    hCore β Q hβSmooth hβSelf hQ hQV hβSupport
  let B := fun y : E4 => A₀.symm.toContinuousLinearMap.comp (A (z y))
  let form (i j : Idx) (y : E4) := if z y ∈ U then β (q (z y)) ![f i (q (z y)), f j (q (z y))] else 0
  let D (y : E4) : E4 := WithLp.toLp 2 (fun i : Idx => if z y ∈ U then
    -(∑ j : Idx, CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 (q (z y))
      ![f j (q (z y)), f j (q (z y)), f i (q (z y))]) else 0)
  let fN := fun y => pairSquare (fun i j => form i j y)
  let jN := fun y => ∑ d : Idx, pairSquare (fun i j => fderiv ℝ (form i j) y (b d))
  let dN := fun y => ‖D y‖^2
  have hDMem : MemLp D 2 volume :=
    (show ContDiff ℝ ∞ D from hDSmooth).continuous.memLp_of_hasCompactSupport hDCompact
  obtain ⟨hjWeighted, hdWeighted, hfWeighted, _,_, hEstimate⟩ :=
    the_original_scalar_self_dual_metric_chart_absorbs_its_actual_first_jet_defect
      form D ρN loN hiN η C (fun i j => (hForm i j).1) (fun i j => (hForm i j).2.1)
      hSkew hSelf hDMem hρNMeas.aemeasurable hloN hlohiN hη hηSmall hC
      (Filter.Eventually.of_forall hρN) (Filter.Eventually.of_forall hDefect)
  have hZin (y : E4) (hy : y ∈ W) : z y ∈ U := by
    rw [← hAff y]
    exact hy
  have hOutsideZ (y : E4) (hy : y ∉ W) : z y ∉ U := by
    rw [← hAff y]
    exact hy
  have hfVoid (y : E4) (hy : y ∉ W) : fN y = 0 := by
    simp [fN, pairSquare, form, hOutsideZ y hy]
  have hdVoid (y : E4) (hy : y ∉ W) : dN y = 0 := by
    have hDy : D y = 0 := by
      apply PiLp.ext
      intro i
      change (if z y ∈ U then _ else (0 : ℝ)) = 0
      exact ite_eq_right (hOutsideZ y hy)
    simp [dN, hDy]
  have hjVoid (y : E4) (hy : y ∉ W) : jN y = 0 := by
    have hDer (i j : Idx) : fderiv ℝ (form i j) y = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hOutsideZ y hy ((hForm i j).2.2 (tsupport_fderiv_subset ℝ h))
    simp [jN, pairSquare, hDer]
  have hjNInt : Integrable jN μN :=
    weighted_integrability_on_restrict W ρN jN hρNMeas hρNNonnegative hjWeighted
  have hdNInt : Integrable dN μN :=
    weighted_integrability_on_restrict W ρN dN hρNMeas hρNNonnegative hdWeighted
  have hfNInt : Integrable fN μN :=
    weighted_integrability_on_restrict W ρN fN hρNMeas hρNNonnegative hfWeighted
  have hCompare (y : E4) (hy : y ∈ W) :
      formSquare (τ y) = fN y ∧ deltaSquare (τ y) = dN y ∧
      jetSquare (τ y) ≤ 1536 * jN y + 12288 * L^2 * fN y := by
    let x := q (z y)
    let jet := CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 x
    have hTensor : ∃ J : ContinuousMultilinearMap ℝ
        (fun _ : Fin 3 => TangentSpace (𝓡 4) x) ℝ, ⇑J = jet :=
      ⟨FirstCovariantTensor.firstTensor ℝ g Dref (tensor β) hβSmooth x,
        FirstCovariantTensor.firstTensor_full_value ℝ g Dref (tensor β) hβSmooth x⟩
    obtain ⟨J,hJ⟩ := hTensor
    have hyz := hZin y hy
    rw [hτ y hy]
    have ⟨hFormAxes,hJetAxes,hDeltaAxes⟩ := same_physical_energies_in_local_axes
      g x (fun i => f i x) (hOrtho (z y) (hUtarget hyz)) (β x) J
    rw [hJ] at hJetAxes hDeltaAxes
    have hFormValue (i j : Idx) : form i j y = β x ![f i x,f j x] := ite_eq_left hyz
    have hDValue (i : Idx) : D y i = -(∑ j : Idx, jet ![f j x,f j x,f i x]) := ite_eq_left hyz
    constructor
    · change pairSquare (fun i j => β x ![e x i,e x j]) = fN y
      simpa only [fN, hFormValue] using hFormAxes
    constructor
    · change (∑ i : Idx, (-(∑ j : Idx, jet ![e x j,e x j,e x i]))^2) = dN y
      rw [show dN y = ∑ i : Idx, (D y i)^2 from EuclideanSpace.real_norm_sq_eq _]
      simpa only [hDValue] using hDeltaAxes
    · have hId : ‖ContinuousLinearMap.id ℝ E4‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hBnorm : ‖B y‖ ≤ 2 := by
        have hClose : ‖B y - ContinuousLinearMap.id ℝ E4‖ < ε := hNear (z y) (subset_closure hyz)
        have hTri := norm_add_le (B y - ContinuousLinearMap.id ℝ E4)
          (ContinuousLinearMap.id ℝ E4)
        rw [sub_add_cancel] at hTri
        dsimp [ε] at hClose
        linarith only [hClose,hTri,hId]
      have hDirections (i : Idx) : ‖B y (b i)‖ ≤ 2 := by
        have hUnit : ‖b i‖ = 1 := b.norm_eq_one i
        have hOp := ContinuousLinearMap.le_opNorm (B y) (b i)
        rw [hUnit, mul_one] at hOp
        exact hOp.trans hBnorm
      have dSkew (v : E4) (i j : Idx) :
          fderiv ℝ (form j i) y v = - fderiv ℝ (form i j) y v := by
        have hh : form j i = -(form i j) := funext (fun t => hSkew t i j)
        simp only [hh, fderiv_neg, neg_apply]
      have hFirst (i j k : Idx) :
          jet ![f i x,f j x,f k x] =
            fderiv ℝ (form j k) y (B y (b i)) -
              (∑ l : Idx, Γ i j l (z y) * form l k y) -
              (∑ l : Idx, Γ i k l (z y) * form j l y) := by
        have hh := hOrdered y hyz i j k
        simpa only [Finset.sum_add_distrib, sub_sub] using hh
      change orderedSquare (fun i j k => jet ![e x i,e x j,e x k]) ≤ _
      rw [hJetAxes]
      simp_rw [hFirst]
      exact normalized_ordered_jet_bound (fun i j => form i j y) (hSkew y)
        (fun i j => fderiv ℝ (form i j) y) dSkew (fun i => B y (b i)) hDirections
        (fun i j k => Γ i j k (z y)) hL (hΓ (z y) (subset_closure hyz))
  have hWeightedForm : (∫ y, fN y ∂μN) = ∫ y, ρN y * fN y :=
    weighted_integral_on_support W hWOpen.measurableSet ρN fN hρNMeas hρNNonnegative hfVoid
  have hWeightedDelta : (∫ y, dN y ∂μN) = ∫ y, ρN y * dN y :=
    weighted_integral_on_support W hWOpen.measurableSet ρN dN hρNMeas hρNNonnegative hdVoid
  have hWeightedJet : (∫ y, jN y ∂μN) = ∫ y, ρN y * jN y :=
    weighted_integral_on_support W hWOpen.measurableSet ρN jN hρNMeas hρNNonnegative hjVoid
  have hFTransfer : (∫ x, formSquare x ∂μ) = ∫ y, ρN y * fN y := calc
    _ = ∫ y, formSquare (τ y) ∂μN :=
      physical_integral_via_cell hV.measurableSet hMP formSquare hfMeas (fun x hx => (hVan x hx).1)
    _ = ∫ y, fN y ∂μN := integral_congr_ae (hAeW.mono fun y hy => (hCompare y hy).1)
    _ = _ := hWeightedForm
  have hDTransfer : (∫ x, deltaSquare x ∂μ) = ∫ y, ρN y * dN y := calc
    _ = ∫ y, deltaSquare (τ y) ∂μN :=
      physical_integral_via_cell hV.measurableSet hMP deltaSquare hdMeas (fun x hx => (hVan x hx).2.2)
    _ = ∫ y, dN y ∂μN := integral_congr_ae (hAeW.mono fun y hy => (hCompare y hy).2.1)
    _ = _ := hWeightedDelta
  have hJPull : (∫ x, jetSquare x ∂μ) = ∫ y, (jetSquare ∘ τ) y ∂μN :=
    physical_integral_via_cell (μ := μ) (μN := μN) (V := V) (τ := τ)
      hV.measurableSet hMP jetSquare hjMeas (fun x hx => (hVan x hx).2.1)
  have hJetComp : Integrable (jetSquare ∘ τ) μN :=
    integrable_physical_cell_comp (μ := μ) (μN := μN) (V := V) (τ := τ)
      (f := jetSquare) hMP hjInt
  have hAeJet : ∀ᵐ y ∂μN, (jetSquare ∘ τ) y ≤ 1536 * jN y + (12288 * L^2) * fN y := by
    filter_upwards [hAeW] with y hy
    exact (hCompare y hy).2.2
  have hJAtMost : (∫ y, (jetSquare ∘ τ) y ∂μN) ≤
      1536 * (∫ y, jN y ∂μN) + (12288 * L^2) * (∫ y, fN y ∂μN) :=
    integral_le_scaled_sum (μ := μN) (f := jetSquare ∘ τ) (g := jN) (h := fN)
      1536 (12288 * L^2) hJetComp hjNInt hfNInt hAeJet
  have hWeightFactors :
      1536 * (∫ y, jN y ∂μN) + (12288 * L^2) * (∫ y, fN y ∂μN) =
      1536 * (∫ y, ρN y * jN y) + (12288 * L^2) * (∫ x, formSquare x ∂μ) :=
    congrArg₂ (fun a b : ℝ => a + b) (congrArg (fun a : ℝ => 1536 * a) hWeightedJet)
      (congrArg (fun b : ℝ => (12288 * L^2) * b) (hWeightedForm.trans hFTransfer.symm))
  have hJTransfer : (∫ x, jetSquare x ∂μ) ≤
      1536 * (∫ y, ρN y * jN y) + (12288 * L^2) * (∫ x, formSquare x ∂μ) :=
    hJPull.le.trans (hJAtMost.trans_eq hWeightFactors)
  have hAbs : (∫ y, ρN y * jN y) ≤ K₀ *
      ((∫ x, deltaSquare x ∂μ) + C * (∫ x, formSquare x ∂μ)) := calc
    _ ≤ K₀ * ((∫ y, ρN y * dN y) + C * (∫ y, ρN y * fN y)) := hEstimate
    _ = _ := congrArg (fun r : ℝ => K₀ * r)
      (congrArg₂ (fun a b : ℝ => a + b) hDTransfer.symm (congrArg (fun r : ℝ => C * r) hFTransfer.symm))
  have hfNonneg : 0 ≤ ∫ x, formSquare x ∂μ := integral_nonneg fun x =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdNonneg : 0 ≤ ∫ x, deltaSquare x ∂μ := integral_nonneg fun x =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hfInt,hjInt,hdInt,?_⟩
  calc
    _ ≤ 1536 * (∫ y, ρN y * jN y) + (12288 * L^2) * (∫ x, formSquare x ∂μ) := hJTransfer
    _ ≤ c * ((∫ x, deltaSquare x ∂μ) + ∫ x, formSquare x ∂μ) :=
      combine_cell_energy K₀ C L _ _ _ hK₀ hC hdNonneg hfNonneg hAbs


end KnotHolonomy.ProofExecution20261113.OriginalScalarRegularPhysicalCellsControlTheirActualFirstJet
