import KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombGaugesGiveTheLiteralTwelveSignedPrincipalRowsInTheirChosenBasis

open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)

/-- Cancel the actual principal error before reading any scalar coordinates.
The error is contracted with the very same array as both symbols. -/
private theorem remove_flat_correction
    (g : Gram) (a : Fin 4) (D : Fin 4 → Fin 4 → V)
    (source lower quadratic : V)
    (h : (∑ j : Fin 4, ∑ i : Fin 4, flatPrincipal a j i • D j i) =
      source +
        (∑ j : Fin 4, ∑ i : Fin 4, principalError g a j i • D j i) +
        lower - quadratic) :
    (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal g a j i • D j i) =
      source + lower - quadratic := by
  let err := ∑ j : Fin 4, ∑ i : Fin 4, principalError g a j i • D j i
  have splitEntry (j i : Fin 4) :
      curvedPrincipal g a j i • D j i + principalError g a j i • D j i =
        flatPrincipal a j i • D j i := by
    rw [← add_smul, principalError, add_comm, sub_add_cancel]
  suffices heq :
      (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal g a j i • D j i) + err =
        source + lower - quadratic + err from add_right_cancel heq
  calc
    (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal g a j i • D j i) + err =
        ∑ j : Fin 4, ∑ i : Fin 4,
          (curvedPrincipal g a j i • D j i + principalError g a j i • D j i) := by
      simp only [err, Finset.sum_add_distrib]
    _ = ∑ j : Fin 4, ∑ i : Fin 4, flatPrincipal a j i • D j i := by
      exact Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i _ => splitEntry j i
    _ = source + err + lower - quadratic := h
    _ = source + lower - quadratic + err := by abel

/-- Transfer the physical weak equations to all four curved rows on one
common full-measure set. In particular the coefficient density and its
derivatives stay in the lower-order term. -/
private theorem curved_equations_ae
    (g G : MetricField) (ρ : E4 → ℝ) (N : Sphere → Fin 4 → ℝ)
    (u : FieldJet 2) (ξ : E4 → PairValues)
    (hMetric : physicalCoefficientRows g ρ G N)
    (hDelta : metricDelta ρ G u =ᵐ[μ] (0 : E4 → V))
    (hCurv : ∀ᵐ x ∂μ, ∀ p, positiveProjectedPair (g x)
      (nativePairRead (curvatureRow (fun i => (u i).1 x)
        (fun j i => (u i).2 j x))) p = ξ x p) :
    ∀ᵐ x ∂μ, ∀ a : Fin 4,
      (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal (g x) a j i • (u i).2 j x) =
        forcingRead (ξ x) a +
          (∑ i : Fin 4, lowerCorrection ρ G x a i • (u i).1 x) -
          quadraticRead (g x) (fun i => (u i).1 x) a := by
  have hFlat := the_same_coulomb_gauge_has_its_actual_weak_four_coordinate_rows
    g G ρ N u ξ hMetric hDelta hCurv
  filter_upwards [hFlat] with x hx
  intro a
  let D : Fin 4 → Fin 4 → V := fun j i => (u i).2 j x
  let A : Fin 4 → V := fun i => (u i).1 x
  exact remove_flat_correction (g x) a D
    (forcingRead (ξ x) a)
    (∑ i : Fin 4, lowerCorrection ρ G x a i • A i)
    (quadraticRead (g x) A a)
    (hx a)

/-- The trace of the signed symbol has positive inverse metric. The
zeroth physical row contracts with its negative. -/
private theorem trace_coordinate
    (g : Gram) (D : Fin 4 → Fin 4 → V)
    (b : OrthonormalBasis (Fin 3) ℝ V) (c : Fin 3)
    (z : Fin 4 → C)
    (hz : ∀ j i, (z j).ofLp (c, i) = colorRead b c (D j i))
    (f : V)
    (h : (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal g 0 j i • D j i) = f) :
    (∑ j : Fin 4, signedPrincipal g 1 j (z j)).ofLp (c, 0) =
      colorRead b c ((-1 : ℝ) • f) := by
  let L := colorRead b c
  have opposite (j i : Fin 4) :
      (g⁻¹ j i) * (z j).ofLp (c, i) =
        -L (curvedPrincipal g 0 j i • D j i) := by
    rw [hz]
    change (g⁻¹ j i) * L (D j i) = -L ((-(g⁻¹ j i)) • D j i)
    rw [neg_smul, map_neg, neg_neg, map_smul, smul_eq_mul]
  have trace := (same_signed_principal_has_its_literal_trace_and_self_dual_rows
    g 1 z c).1
  calc
    (∑ j : Fin 4, signedPrincipal g 1 j (z j)).ofLp (c, 0) =
        ∑ j : Fin 4, ∑ i : Fin 4, (g⁻¹ j i) * (z j).ofLp (c, i) := trace
    _ = ∑ j : Fin 4, ∑ i : Fin 4, -L (curvedPrincipal g 0 j i • D j i) := by
      exact Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i _ => opposite j i
    _ = -L (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal g 0 j i • D j i) := by
      simp only [map_sum, Finset.sum_neg_distrib]
    _ = L ((-1 : ℝ) • f) := by
      rw [h, neg_one_smul, map_neg]

/-- Read the actual exterior differences and the Hodge contraction with
one fixed real functional. The first three pair indices agree by value. -/
private theorem self_dual_coordinate
    (g : Gram) (D : Fin 4 → Fin 4 → V)
    (b : OrthonormalBasis (Fin 3) ℝ V) (c r : Fin 3)
    (z : Fin 4 → C)
    (hz : ∀ j i, (z j).ofLp (c, i) = colorRead b c (D j i))
    (f : V)
    (h : (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal g r.succ j i • D j i) = f) :
    (∑ j : Fin 4, signedPrincipal g 1 j (z j)).ofLp (c, r.succ) =
      colorRead b c f := by
  let L := colorRead b c
  let B := nativePairRead (fun i j => D i j - D j i)
  let d := fun k : Fin 6 =>
    (z (pairFirst k)).ofLp (c, pairSecond k) -
      (z (pairSecond k)).ofLp (c, pairFirst k)
  have pair_eq : pair3 r = firstPairs r := by
    apply Fin.ext
    rfl
  have diff (k : Fin 6) : d k = L (B k) := by
    change (z (pairFirst k)).ofLp (c, pairSecond k) -
        (z (pairSecond k)).ofLp (c, pairFirst k) =
      L (D (pairFirst k) (pairSecond k) - D (pairSecond k) (pairFirst k))
    rw [map_sub, hz, hz]
  have weighted (k : Fin 6) :
      _root_.KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (firstPairs r) k * d k =
        L (_root_.KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (firstPairs r) k • B k) := by
    rw [diff, map_smul, smul_eq_mul]
  have hStar :
      (∑ k : Fin 6, _root_.KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (firstPairs r) k * d k) =
        L (∑ k : Fin 6, _root_.KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (firstPairs r) k • B k) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => weighted k
  have hB : sameSDRead g B r = f := by
    exact (the_same_coulomb_hodge_reads_its_actual_projected_pairs.2 g D r).symm.trans h
  calc
    (∑ j : Fin 4, signedPrincipal g 1 j (z j)).ofLp (c, r.succ) =
        d (pair3 r) + 1 * ∑ k : Fin 6,
          _root_.KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (pair3 r) k * d k :=
      (same_signed_principal_has_its_literal_trace_and_self_dual_rows g 1 z c).2 r
    _ = L (B (firstPairs r)) +
        L (∑ k : Fin 6, _root_.KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (firstPairs r) k • B k) := by
      rw [pair_eq, one_mul, hStar, diff]
    _ = L (sameSDRead g B r) := by
      rw [sameSDRead, map_add]
    _ = colorRead b c f := by rw [hB]

/-- Assemble the coordinates in the chosen basis, preserving the order
(color, row) of the Euclidean space used by the principal operator. -/
private theorem encode_all_rows
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (g : Gram) (D : Fin 4 → Fin 4 → V)
    (f : Fin 4 → V)
    (h : ∀ a : Fin 4,
      (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal g a j i • D j i) = f a) :
    let encode := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    (∑ j : Fin 4, signedPrincipal g 1 j (encode (D j))) =
      encode (fun a => (if a = 0 then (-1 : ℝ) else 1) • f a) := by
  intro encode
  let z : Fin 4 → C := fun j => encode (D j)
  let S := ∑ j : Fin 4, signedPrincipal g 1 j (z j)
  let rhs : Fin 4 → V := fun a =>
    (if a = 0 then (-1 : ℝ) else 1) • f a
  change S = encode rhs
  apply WithLp.ofLp_injective 2
  funext p
  obtain ⟨c, a⟩ := p
  have hz (j i : Fin 4) :
      (z j).ofLp (c, i) = colorRead b c (D j i) := rfl
  change S.ofLp (c, a) = colorRead b c (rhs a)
  refine Fin.cases ?_ (fun r => ?_) a
  · have h0 : rhs 0 = (-1 : ℝ) • f 0 := by
      simp only [rhs, ite_true]
    rw [h0]
    exact trace_coordinate g D b c z hz (f 0) (h 0)
  · have hr : rhs r.succ = f r.succ := by
      simp only [rhs, Fin.succ_ne_zero, ite_false, one_smul]
    rw [hr]
    exact self_dual_coordinate g D b c r z hz (f r.succ) (h r.succ)

theorem the_exact_coulomb_and_projected_curvature_rows_give_the_twelve_physical_entries_with_the_actual_scalar_sign :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V)
    (g G : MetricField) (ρ : E4 → ℝ) (N : Sphere → Fin 4 → ℝ)
    (u : FieldJet 2) (ξ : E4 → PairValues),
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let J := fun x j => enc (fun i => (u i).2 j x)
    let val := fun x i => (u i).1 x
    let raw := fun (x : E4) (R : PairValues) (a : Fin 4) =>
      forcingRead R a + (∑ i : Fin 4, lowerCorrection ρ G x a i • val x i) -
        quadraticRead (g x) (val x) a
    let signed := fun (x : E4) (R : PairValues) =>
      enc (fun a => (if a = 0 then (-1 : ℝ) else 1) • raw x R a)
    physicalCoefficientRows g ρ G N →
    metricDelta ρ G u =ᵐ[μ] (0 : E4 → V) →
    (∀ᵐ x ∂μ, ∀ p, positiveProjectedPair (g x)
      (nativePairRead (curvatureRow (val x) (fun j i => (u i).2 j x))) p = ξ x p) →
    ∀ᵐ x ∂μ,
      (∀ a : Fin 4, (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal (g x) a j i • (u i).2 j x) =
        raw x (ξ x) a) ∧
      (∑ j : Fin 4, signedPrincipal (g x) 1 j (J x j)) = signed x (ξ x) := by
  intro b g G ρ N u ξ enc J val raw signed hMetric hDelta hCurv
  have hCurved := curved_equations_ae g G ρ N u ξ hMetric hDelta hCurv
  filter_upwards [hCurved] with x hx
  let D : Fin 4 → Fin 4 → V := fun j i => (u i).2 j x
  let f : Fin 4 → V := raw x (ξ x)
  have hRows (a : Fin 4) :
      (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal (g x) a j i • D j i) =
        f a := hx a
  refine ⟨hRows, ?_⟩
  exact encode_all_rows b (g x) D f hRows

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombGaugesGiveTheLiteralTwelveSignedPrincipalRowsInTheirChosenBasis
