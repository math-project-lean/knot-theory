import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

noncomputable section
open Set Function
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal

abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev I := Fin 3 × Fin 4
abbrev C := EuclideanSpace ℝ I
abbrev G4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev End := C →L[ℝ] C

def pair3 (i : Fin 3) : Fin 6 := Fin.castLE (by decide : 3 ≤ 6) i

def signedRaw (g : G4) (epsilon : ℝ) (r j i : Fin 4) : ℝ :=
  Fin.cases (g⁻¹ j i) (fun q : Fin 3 =>
    ∑ k : Fin 6, ((if k = pair3 q then 1 else 0) + epsilon *
      FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (pair3 q) k) *
      ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
        (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) r

/-- The actual scalar and self-dual principal rows with the retained local
orientation sign. The sign is constant on the actual ball, not prescribed. -/
def signedPrincipal (g : G4) (epsilon : ℝ) (j : Fin 4) : End :=
  Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
    (fun r s => if r.1 = s.1 then signedRaw g epsilon r.2 j s.2 else 0)

open private matrixRead smooth_inverse smooth_hodge from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
open private matrixReadRow euclidean_sum_apply signedPairSum from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

private theorem signedPrincipal_row (g : G4) (epsilon : ℝ) (j r : Fin 4) (a : Fin 3) (z : C) :
    (signedPrincipal g epsilon j z).ofLp (a,r) =
      ∑ i : Fin 4, signedRaw g epsilon r j i * z.ofLp (a,i) := by
  classical
  change (matrixRead _ z).ofLp (a,r) = _
  rw [matrixReadRow,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

/-- All twelve signed principal rows are literally the original inverse
metric trace and the three original exterior-plus-Hodge columns. -/
theorem same_signed_principal_has_its_literal_trace_and_self_dual_rows
    (g : G4) (epsilon : ℝ) (z : Fin 4 → C) (a : Fin 3) :
    ((∑ j : Fin 4, signedPrincipal g epsilon j (z j)).ofLp (a,0) =
      ∑ j : Fin 4, ∑ i : Fin 4, (g⁻¹ j i) * (z j).ofLp (a,i)) ∧
    ∀ r : Fin 3,
      (∑ j : Fin 4, signedPrincipal g epsilon j (z j)).ofLp (a,r.succ) =
        let ext := fun k : Fin 6 =>
          (z (ASDGeometry.pairFirst k)).ofLp (a,ASDGeometry.pairSecond k) -
            (z (ASDGeometry.pairSecond k)).ofLp (a,ASDGeometry.pairFirst k)
        ext (pair3 r) + epsilon * ∑ k : Fin 6,
          FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (pair3 r) k * ext k := by
  classical
  constructor
  · change (∑ j : Fin 4, signedPrincipal g epsilon j (z j)) (a,0) = _
    simp only [euclidean_sum_apply,signedPrincipal_row,signedRaw,Fin.cases_zero]
  · intro r
    let w := fun k : Fin 6 => (if k = pair3 r then (1 : ℝ) else 0) +
      epsilon * FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (pair3 r) k
    let D := fun (k : Fin 6) (j i : Fin 4) =>
      (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
        (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then (1 : ℝ) else 0)
    let ext := fun k : Fin 6 =>
      (z (ASDGeometry.pairFirst k)).ofLp (a,ASDGeometry.pairSecond k) -
        (z (ASDGeometry.pairSecond k)).ofLp (a,ASDGeometry.pairFirst k)
    change (∑ j : Fin 4, signedPrincipal g epsilon j (z j)) (a,r.succ) =
      ext (pair3 r) + epsilon * ∑ k : Fin 6,
        FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (pair3 r) k * ext k
    simp only [euclidean_sum_apply,signedPrincipal_row,signedRaw,Fin.cases_succ]
    change (∑ j : Fin 4, ∑ i : Fin 4, (∑ k : Fin 6, w k * D k j i) * (z j).ofLp (a,i)) = _
    calc
      _ = ∑ j : Fin 4, ∑ k : Fin 6, ∑ i : Fin 4, w k * (D k j i * (z j).ofLp (a,i)) := by
        simp only [Finset.sum_mul,mul_assoc]
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _ = ∑ k : Fin 6, ∑ j : Fin 4, ∑ i : Fin 4, w k * (D k j i * (z j).ofLp (a,i)) :=
        Finset.sum_comm
      _ = ∑ k : Fin 6, w k * ext k := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [← Finset.mul_sum]
        rw [signedPairSum z a (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)]
      _ = _ := by
        simp [w,add_mul,Finset.sum_add_distrib,ite_mul,Finset.mul_sum,mul_assoc]

/-- Once the actual orientation sign has its constant extension, the exact
signed principal coefficients extend smoothly with the same full-axis metric. -/
theorem same_signed_principal_is_smooth_for_the_actual_smooth_metric
    (U : Set V) (g : V → G4) (epsilon : ℝ)
    (hg : ContDiffOn ℝ ∞ g U) (hPos : ∀ z ∈ U, (g z).PosDef) (j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => signedPrincipal (g z) epsilon j) U := by
  apply matrixRead.contDiff.contDiffOn.comp _ (fun _ _ => Set.mem_univ _)
  apply contDiffOn_pi.mpr
  intro r
  apply contDiffOn_pi.mpr
  intro s
  change ContDiffOn ℝ ∞ (fun z => if r.1 = s.1 then signedRaw (g z) epsilon r.2 j s.2 else 0) U
  by_cases h : r.1 = s.1
  · simp only [if_pos h]
    dsimp only [signedRaw]
    refine Fin.cases ?_ (fun q => ?_) r.2
    · exact contDiffOn_pi.mp (contDiffOn_pi.mp (smooth_inverse hg hPos) _) _
    · simp only [Fin.cases_succ]
      apply ContDiffOn.sum
      intro k _
      exact (contDiffOn_const.add (contDiffOn_const.mul (smooth_hodge hg hPos _ _))).mul contDiffOn_const
  · simpa only [if_neg h] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : V => (0 : ℝ)) U)

/-- For a positive actual orientation the same coefficient is exactly the
already verified ordinary principal matrix. -/
theorem same_positive_signed_principal_is_the_original_ordinary_principal
    (g : G4) (j : Fin 4) :
    signedPrincipal g 1 j =
      OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain.principalMatrix g j := by
  unfold signedPrincipal OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain.principalMatrix
  congr 1
  funext r s
  by_cases h : r.1 = s.1
  · simp only [if_pos h]
    refine Fin.cases ?_ (fun q => ?_) r.2
    · simp [signedRaw]
    · simp [signedRaw,pair3]
  · simp only [if_neg h]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
