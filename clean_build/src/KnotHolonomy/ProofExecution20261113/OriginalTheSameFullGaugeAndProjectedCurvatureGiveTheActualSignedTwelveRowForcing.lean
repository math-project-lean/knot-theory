import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombGaugesGiveTheLiteralTwelveSignedPrincipalRowsInTheirChosenBasis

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
open OriginalPhysicalCoulombGaugesGiveTheLiteralTwelveSignedPrincipalRowsInTheirChosenBasis
set_option maxHeartbeats 126000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameFullGaugeAndProjectedCurvatureGiveTheActualSignedTwelveRowForcing

open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)

/-- Positivity is only needed on the support of the restricted volume. -/
private theorem density_nonzero_on_ball
    (g G : MetricField) (ρ : E4 → ℝ) (N : Sphere → Fin 4 → ℝ)
    (h : physicalCoefficientRows g ρ G N) :
    ∀ᵐ x ∂μ, ENNReal.ofReal (ρ x) ≠ 0 := by
  have inBall : ∀ᵐ x ∂μ, x ∈ Ball :=
    ae_restrict_mem (μ := (volume : Measure E4)) (s := Ball)
      Metric.isOpen_ball.measurableSet
  filter_upwards [inBall] with x hx
  have hx' : x ∈ ClosedBall := Metric.ball_subset_closedBall hx
  have positive : 0 < ρ x := (h.2.2.1 x hx').1
  exact (ENNReal.ofReal_pos.mpr positive).ne'

/-- Transfer the whole six-pair assertion at once. No measurability of
the chosen representatives of the curvature is needed. -/
private theorem original_projection_on_ball
    (g G : MetricField) (ρ : E4 → ℝ) (N : Sphere → Fin 4 → ℝ)
    (F : Fin 4 → Fin 4 → E4 → V) (ξ : E4 → PairValues)
    (h : physicalCoefficientRows g ρ G N)
    (hF : ∀ᵐ x ∂physicalVolume Ball ρ, ∀ p,
      positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p) :
    ∀ᵐ x ∂μ, ∀ p,
      positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p := by
  let w : E4 → ℝ≥0∞ := fun x => ENNReal.ofReal (ρ x)
  have hw : Measurable w := h.1.continuous.measurable.ennreal_ofReal
  change ∀ᵐ x ∂μ.withDensity w, ∀ p,
    positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p at hF
  have hSupport := (ae_withDensity_iff hw).mp hF
  have hPositive := density_nonzero_on_ball g G ρ N h
  filter_upwards [hSupport, hPositive] with x hx hxpos
  exact hx hxpos

/-- The adjoint at a fixed point is real linear, and the Hodge
coefficients all belong to the base, so they commute with this action. -/
private theorem projection_commutes_with_adjoint
    (g : Gram) (U : SU2) (B : PairValues) (p : Fin 6) :
    positiveProjectedPair g (fun q => actualAd U (B q)) p =
      actualAd U (positiveProjectedPair g B p) := by
  let A := actualAd U
  let t := fun q : Fin 6 => _root_.KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g p q
  have coeff (q : Fin 6) : t q • A (B q) = A (t q • B q) :=
    (map_smul A (t q) (B q)).symm
  have weighted :
      (∑ q : Fin 6, t q • A (B q)) =
        A (∑ q : Fin 6, t q • B q) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => coeff q
  change (1 / 2 : ℝ) • (A (B p) + ∑ q : Fin 6, t q • A (B q)) =
    A ((1 / 2 : ℝ) • (B p + ∑ q : Fin 6, t q • B q))
  rw [weighted, map_smul, map_add]

/-- The same gauge acts on every input pair. The projected output is
the adjoint of the prescribed forcing, evaluated at that same point. -/
private theorem read_transformed_curvature
    (g : Gram) (U : SU2) (A : Fin 4 → V) (D F : Fin 4 → Fin 4 → V)
    (ξ : PairValues)
    (hRow : ∀ i j, curvatureRow A D i j = actualAd U (F i j))
    (hProj : ∀ p, positiveProjectedPair g (nativePairRead F) p = ξ p) :
    ∀ p, positiveProjectedPair g (nativePairRead (curvatureRow A D)) p =
      actualAd U (ξ p) := by
  have hPairs : nativePairRead (curvatureRow A D) =
      fun q => actualAd U (nativePairRead F q) := by
    funext q
    exact hRow (pairFirst q) (pairSecond q)
  intro p
  calc
    positiveProjectedPair g (nativePairRead (curvatureRow A D)) p =
        positiveProjectedPair g (fun q => actualAd U (nativePairRead F q)) p := by
      rw [hPairs]
    _ = actualAd U (positiveProjectedPair g (nativePairRead F) p) :=
      projection_commutes_with_adjoint g U (nativePairRead F) p
    _ = actualAd U (ξ p) := congrArg (actualAd U) (hProj p)

theorem the_actual_unitary_read_of_the_physical_projection_is_the_same_signed_twelve_row_forcing :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V)
    (g G : MetricField) (ρ : E4 → ℝ) (N : Sphere → Fin 4 → ℝ)
    (u : FieldJet 2) (ξ : E4 → PairValues)
    (U : E4 → SU2) (F : Fin 4 → Fin 4 → E4 → V),
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let J := fun x j => enc (fun i => (u i).2 j x)
    let val := fun x i => (u i).1 x
    let raw := fun (x : E4) (R : PairValues) (a : Fin 4) =>
      forcingRead R a + (∑ i : Fin 4, lowerCorrection ρ G x a i • val x i) -
        quadraticRead (g x) (val x) a
    let signed := fun (x : E4) (R : PairValues) =>
      enc (fun a => (if a = 0 then (-1 : ℝ) else 1) • raw x R a)
    let adj := fun x p => actualAd (U x) (ξ x p)
    physicalCoefficientRows g ρ G N →
    metricDelta ρ G u =ᵐ[μ] (0 : E4 → V) →
    (∀ᵐ x ∂μ, ∀ i j, curvatureRow (val x) (fun k l => (u l).2 k x) i j =
        actualAd (U x) (F i j x)) →
    (∀ᵐ x ∂physicalVolume Ball ρ, ∀ p,
        positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p) →
    ∀ᵐ x ∂μ,
      (∀ p, positiveProjectedPair (g x)
        (nativePairRead (curvatureRow (val x) (fun k l => (u l).2 k x))) p = adj x p) ∧
      (∀ a : Fin 4, (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal (g x) a j i • (u i).2 j x) =
        raw x (adj x) a) ∧
      (∑ j : Fin 4, signedPrincipal (g x) 1 j (J x j)) = signed x (adj x) := by
  intro b g G ρ N u ξ U F enc J val raw signed adj hMetric hDelta hRow hProj
  have hOriginal := original_projection_on_ball g G ρ N F ξ hMetric hProj
  have hAdj : ∀ᵐ x ∂μ, ∀ p,
      positiveProjectedPair (g x)
        (nativePairRead (curvatureRow (val x) (fun k l => (u l).2 k x))) p =
        adj x p := by
    filter_upwards [hRow, hOriginal] with x hx hF
    exact read_transformed_curvature (g x) (U x) (val x)
      (fun k l => (u l).2 k x) (fun i j => F i j x)
      (ξ x) hx hF
  have hSigned :=
    the_exact_coulomb_and_projected_curvature_rows_give_the_twelve_physical_entries_with_the_actual_scalar_sign
      b g G ρ N u adj hMetric hDelta hAdj
  filter_upwards [hAdj, hSigned] with x hProjection hRows
  exact ⟨hProjection, hRows⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheSameFullGaugeAndProjectedCurvatureGiveTheActualSignedTwelveRowForcing
