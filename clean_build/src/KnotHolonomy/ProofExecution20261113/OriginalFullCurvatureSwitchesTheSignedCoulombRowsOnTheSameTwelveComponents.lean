import KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombCorrectionIsTheSameSmoothLinearAndBilinearFieldOnTheTwelveColors

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace metricDelta FieldJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd bracket curvatureRow)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume lebesgueWeakJet coordinateDerivative)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C pair3 signedPrincipal same_signed_principal_has_its_literal_trace_and_self_dual_rows)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
set_option maxHeartbeats 94000000
set_option maxRecDepth 33000
set_option synthInstance.maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 116000000
set_option maxHeartbeats 154000000
set_option maxRecDepth 52000
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)

namespace KnotHolonomy.ProofExecution20261113.OriginalFullCurvatureSwitchesTheSignedCoulombRowsOnTheSameTwelveComponents

open private recover_columns signed_insertions from
  KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombCorrectionIsTheSameSmoothLinearAndBilinearFieldOnTheTwelveColors

/-- Scale the three successor coordinates of each color. The formula on
arbitrary elements is needed for sums of principal symbols, while the
encoding formula will also apply to the undifferentiated fields. -/
private theorem diagonal_rows (b : OrthonormalBasis (Fin 3) ℝ V) (ε : ℝ) :
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    ∃ E : C →L[ℝ] C,
      (∀ v : Fin 4 → V, E (enc v) =
        enc (fun i => if i = 0 then v i else ε • v i)) ∧
      (∀ (z : C) (a : Fin 3), (E z).ofLp (a,0) = z.ofLp (a,0)) ∧
      ∀ (z : C) (a r : Fin 3),
        (E z).ofLp (a,r.succ) = ε * z.ofLp (a,r.succ) := by
  intro enc
  let weight : Fin 4 → ℝ := fun i => if i = 0 then 1 else ε
  let row : Fin 3 × Fin 4 → C →L[ℝ] ℝ := fun p =>
    weight p.2 • PiLp.proj 2 (fun _ : Fin 3 × Fin 4 => ℝ) p
  let L : C →ₗ[ℝ] C :=
    { toFun := fun z => WithLp.toLp 2 (fun p => row p z)
      map_add' := by
        intro z w
        apply PiLp.ext
        intro p
        change row p (z + w) = row p z + row p w
        exact map_add _ _ _
      map_smul' := by
        intro t z
        apply PiLp.ext
        intro p
        change row p (t • z) = t • row p z
        exact map_smul _ _ _ }
  let E : C →L[ℝ] C := L.toContinuousLinearMap
  have eval (z : C) (p : Fin 3 × Fin 4) :
      (E z).ofLp p = weight p.2 * z.ofLp p := rfl
  refine ⟨E, ?_, ?_, ?_⟩
  · intro v
    apply PiLp.ext
    intro p
    change (E (enc v)).ofLp p =
      colorRead b p.1 (if p.2 = 0 then v p.2 else ε • v p.2)
    rw [eval]
    change weight p.2 * colorRead b p.1 (v p.2) = _
    by_cases hi : p.2 = 0
    · simp only [weight, ite_eq_left hi, one_mul]
    · simp only [weight, ite_eq_right hi, map_smul, smul_eq_mul]
  · intro z a
    rw [eval]
    exact one_mul _
  · intro z a r
    rw [eval]
    simp only [weight, Fin.succ_ne_zero, ite_false]

/-- The bilinear correction uses both original inputs separately. Its
zero trace slot removes the sign on the trace insertion from B4050. -/
private theorem bracket_correction (b : OrthonormalBasis (Fin 3) ℝ V) (ε : ℝ) :
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let cut := fun F : Fin 4 → Fin 4 → V =>
      enc (fun a => Fin.cases (0 : V) (fun r =>
        F (pairFirst (firstPairs r)) (pairSecond (firstPairs r))) a)
    ∃ K : C →L[ℝ] C →L[ℝ] C, ∀ v w : Fin 4 → V,
      K (enc v) (enc w) =
        (-(1 - ε)) • cut (fun i j => bracket (v i) (w j)) := by
  intro enc cut
  obtain ⟨D, hD⟩ := recover_columns b
  obtain ⟨S, hS⟩ := signed_insertions b
  have decode (v : Fin 4 → V) (i : Fin 4) :
      D i (enc v) = v i := hD v i
  let B : Fin 3 → C →L[ℝ] C →L[ℝ] V := fun r =>
    bracket.bilinearComp
      (D (pairFirst (firstPairs r))) (D (pairSecond (firstPairs r)))
  let T : Fin 4 → C →L[ℝ] C →L[ℝ] C := fun i =>
    Fin.cases 0 (fun r =>
      (ContinuousLinearMap.compL ℝ C V C (S r.succ)).comp (B r)) i
  let F : (Fin 4 → V) → (Fin 4 → V) → Fin 4 → V := fun v w i =>
    Fin.cases (0 : V) (fun r =>
      bracket (v (pairFirst (firstPairs r))) (w (pairSecond (firstPairs r)))) i
  have at_row (v w : Fin 4 → V) (i : Fin 4) :
      T i (enc v) (enc w) = S i (F v w i) := by
    refine Fin.cases ?_ (fun r => ?_) i
    · simp only [T, F, Fin.cases_zero, _root_.zero_apply, map_zero]
    · simp only [T, F, Fin.cases_succ]
      change S r.succ
        (bracket (D (pairFirst (firstPairs r)) (enc v))
          (D (pairSecond (firstPairs r)) (enc w))) = _
      rw [decode, decode]
  have sign (v w : Fin 4 → V) (i : Fin 4) :
      (if i = 0 then (-1 : ℝ) else 1) • F v w i = F v w i := by
    by_cases hi : i = 0
    · subst i
      simp only [F, Fin.cases_zero, smul_zero]
    · rw [ite_eq_right hi, one_smul]
  have sum_rows (v w : Fin 4 → V) :
      (∑ i : Fin 4, S i (F v w i)) =
        cut (fun i j => bracket (v i) (w j)) := by
    rw [hS]
    change enc (fun i => (if i = 0 then (-1 : ℝ) else 1) • F v w i) =
      enc (F v w)
    exact congrArg enc (funext (sign v w))
  refine ⟨(-(1 - ε)) • ∑ i : Fin 4, T i, ?_⟩
  intro v w
  simp only [_root_.smul_apply, _root_.sum_apply, at_row, sum_rows]

/-- Subtracting the bracket leaves exactly the alternating derivative
in each of the three retained pairs, with zero in the trace slot. -/
private theorem alternating_cut (b : OrthonormalBasis (Fin 3) ℝ V)
    (v : Fin 4 → V) (D : Fin 4 → Fin 4 → V) :
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let cut := fun F : Fin 4 → Fin 4 → V =>
      enc (fun a => Fin.cases (0 : V) (fun r =>
        F (pairFirst (firstPairs r)) (pairSecond (firstPairs r))) a)
    let A := cut (curvatureRow v D) - cut (fun i j => bracket (v i) (v j))
    (∀ a : Fin 3, A.ofLp (a,0) = 0) ∧
    ∀ a r : Fin 3, A.ofLp (a,r.succ) =
      (enc (D (pairFirst (pair3 r)))).ofLp (a,pairSecond (pair3 r)) -
      (enc (D (pairSecond (pair3 r)))).ofLp (a,pairFirst (pair3 r)) := by
  intro enc cut A
  let P : Fin 3 × Fin 4 → C →L[ℝ] ℝ := fun p =>
    PiLp.proj 2 (fun _ : Fin 3 × Fin 4 => ℝ) p
  have trace (a : Fin 3) (F : Fin 4 → Fin 4 → V) :
      P (a,0) (cut F) = 0 := by
    change colorRead b a (0 : V) = 0
    exact map_zero _
  have select (a r : Fin 3) (F : Fin 4 → Fin 4 → V) :
      P (a,r.succ) (cut F) =
        colorRead b a (F (pairFirst (pair3 r)) (pairSecond (pair3 r))) := by
    change colorRead b a (Fin.cases (0 : V) (fun t =>
      F (pairFirst (firstPairs t)) (pairSecond (firstPairs t))) r.succ) = _
    rw [Fin.cases_succ] <;> rfl
  constructor
  · intro a
    change P (a,0) A = 0
    unfold A
    rw [map_sub]
    exact (congrArg₂ (fun x y : ℝ => x - y) (trace a (curvatureRow v D))
      (trace a (fun i j => bracket (v i) (v j)))).trans (sub_self 0)
  · intro a r
    let i := pairFirst (pair3 r)
    let j := pairSecond (pair3 r)
    change P (a,r.succ) A = colorRead b a (D i j) - colorRead b a (D j i)
    unfold A
    rw [map_sub]
    refine (congrArg₂ (fun x y : ℝ => x - y) (select a r (curvatureRow v D))
      (select a r (fun s t => bracket (v s) (v t)))).trans ?_
    change colorRead b a (D i j - D j i + bracket (v i) (v j)) -
      colorRead b a (bracket (v i) (v j)) = _
    rw [map_add, add_sub_cancel_right, map_sub]

/-- Compare the two principal symbols before inserting the curvature.
This computation uses the literal Hodge sum for the given Gram matrix
twice, so no positivity or restriction on the scalar is required. -/
private theorem switch_rows (g : Gram) (ε : ℝ) (z : Fin 4 → C)
    (E : C →L[ℝ] C)
    (h0 : ∀ (u : C) (a : Fin 3), (E u).ofLp (a,0) = u.ofLp (a,0))
    (hs : ∀ (u : C) (a r : Fin 3),
      (E u).ofLp (a,r.succ) = ε * u.ofLp (a,r.succ))
    (A : C) (ha : ∀ a : Fin 3, A.ofLp (a,0) = 0)
    (hd : ∀ a r : Fin 3, A.ofLp (a,r.succ) =
      (z (pairFirst (pair3 r))).ofLp (a,pairSecond (pair3 r)) -
      (z (pairSecond (pair3 r))).ofLp (a,pairFirst (pair3 r))) :
    (∑ j : Fin 4, signedPrincipal g ε j (z j)) =
      E (∑ j : Fin 4, signedPrincipal g 1 j (z j)) + (1 - ε) • A := by
  let U : ℝ → C := fun t => ∑ j : Fin 4, signedPrincipal g t j (z j)
  have evaluate (p : Fin 3 × Fin 4) :
      (E (U 1) + (1 - ε) • A).ofLp p =
        (E (U 1)).ofLp p + (1 - ε) * A.ofLp p := rfl
  apply PiLp.ext
  rintro ⟨a,i⟩
  change (U ε).ofLp (a,i) = (E (U 1) + (1 - ε) • A).ofLp (a,i)
  rw [evaluate]
  have left := same_signed_principal_has_its_literal_trace_and_self_dual_rows g ε z a
  have right := same_signed_principal_has_its_literal_trace_and_self_dual_rows g 1 z a
  refine Fin.cases ?_ (fun r => ?_) i
  · rw [h0 (U 1) a, ha a, mul_zero, add_zero]
    exact left.1.trans right.1.symm
  · let alt : Fin 6 → ℝ := fun k =>
      (z (pairFirst k)).ofLp (a,pairSecond k) -
        (z (pairSecond k)).ofLp (a,pairFirst k)
    let H : ℝ := ∑ k : Fin 6,
      FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
        g (pair3 r) k * alt k
    have l : (U ε).ofLp (a,r.succ) = alt (pair3 r) + ε * H := left.2 r
    have h : (U 1).ofLp (a,r.succ) = alt (pair3 r) + 1 * H := right.2 r
    have d : A.ofLp (a,r.succ) = alt (pair3 r) := hd a r
    rw [hs (U 1) a r, l, h, d]
    ring

theorem the_full_curvature_and_the_original_bracket_change_the_principal_sign_without_changing_the_trace :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V) (ε : ℝ),
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let cut := fun F : Fin 4 → Fin 4 → V =>
      enc (fun a => Fin.cases (0 : V) (fun r =>
        F (pairFirst (firstPairs r)) (pairSecond (firstPairs r))) a)
    ∃ (E : C →L[ℝ] C) (K : C →L[ℝ] C →L[ℝ] C),
      (∀ v : Fin 4 → V, E (enc v) =
        enc (fun i => if i = 0 then v i else ε • v i)) ∧
      ∀ (g : Gram) (v : Fin 4 → V) (D : Fin 4 → Fin 4 → V),
        (∑ j : Fin 4, signedPrincipal g ε j (enc (D j))) =
          E (∑ j : Fin 4, signedPrincipal g 1 j (enc (D j))) +
            (1 - ε) • cut (curvatureRow v D) + K (enc v) (enc v) := by
  intro b ε enc cut
  obtain ⟨E, hE, h0, hs⟩ := diagonal_rows b ε
  obtain ⟨K, hK⟩ := bracket_correction b ε
  refine ⟨E, K, hE, ?_⟩
  intro g v D
  let z : Fin 4 → C := fun j => enc (D j)
  let F := cut (curvatureRow v D)
  let Q := cut (fun i j => bracket (v i) (v j))
  have bracket_value : K (enc v) (enc v) = (-(1 - ε)) • Q := hK v v
  obtain ⟨ha, hd⟩ := alternating_cut b v D
  have switch :
      (∑ j : Fin 4, signedPrincipal g ε j (z j)) =
        E (∑ j : Fin 4, signedPrincipal g 1 j (z j)) + (1 - ε) • (F - Q) :=
    switch_rows g ε z E h0 hs (F - Q) ha hd
  change (∑ j : Fin 4, signedPrincipal g ε j (z j)) =
    E (∑ j : Fin 4, signedPrincipal g 1 j (z j)) +
      (1 - ε) • F + K (enc v) (enc v)
  rw [switch, bracket_value, smul_sub, neg_smul, sub_eq_add_neg ((1 - ε) • F), add_assoc]

end KnotHolonomy.ProofExecution20261113.OriginalFullCurvatureSwitchesTheSignedCoulombRowsOnTheSameTwelveComponents
