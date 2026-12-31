import KnotHolonomy.ProofExecution20261113.OriginalOneSelectedGaugeAndItsExactPhysicalProjectionSupplyAllScalarSystemsInTheActualAffineCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombGaugesGiveBothSignedSystemsFromTheirSameFullCurvature
import KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)

open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

open KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph6)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 1400000
set_option maxHeartbeats 36000000
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 1200000
set_option maxHeartbeats 30000000

open OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
set_option maxHeartbeats 164000000
set_option maxRecDepth 52000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalGaugedTraceFamiliesSolveOneSignedSystemWithTheirActualProjectedInputs
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C signedPrincipal)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (forcingRead)
open scoped BoundedContinuousFunction
set_option maxHeartbeats 209000000
set_option maxRecDepth 70000
open OriginalTheSameActualPhysicalGaugesProduceUniformScalarWeakSixthPowerSystemsForTheirRepresentatives
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (signedRaw)
set_option maxHeartbeats 245000000
open OriginalOneSelectedGaugeAndItsExactPhysicalProjectionSupplyAllScalarSystemsInTheActualAffineCoordinates
open OriginalChosenCoulombGaugesGiveBothSignedSystemsFromTheirSameFullCurvature
open private signedPrincipal_row from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open private euclidean_sum_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients
set_option maxHeartbeats 348000000
set_option maxRecDepth 96000
set_option synthInstance.maxHeartbeats 2400000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameChosenGaugeSolvesTheActualWeakScalarEquationsWithEitherFixedSignOnEveryTestWindow

/-- Project the vector identity onto one color, leaving the sign in
both the principal map and its row coefficients unchanged. -/
private theorem read_signed_equation
    (g : MetricField) (ε : ℝ) (x : E4) (z : Fin 4 → C) (rhs : C)
    (c : Fin 3) (D : Fin 4 → Fin 4 → ℝ)
    (hz : ∀ j i, (z j).ofLp (c,i) = D j i)
    (heq : (∑ j, signedPrincipal (g x) ε j (z j)) = rhs) :
    ∀ k : Fin 4,
      (∑ j, ∑ i, signedRaw (g x) ε k j i * D j i) = rhs.ofLp (c,k) := by
  intro k
  rw [← heq, euclidean_sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [signedPrincipal_row]
  apply Finset.sum_congr rfl
  intro i _
  rw [hz j i]

/-- Use a single almost-everywhere set for all first slots. The supplied
forcing and the zeroth slot are replaced only in the right-hand side. -/
private theorem representative_equation
    (O : Set E4) (g : MetricField) (ε : ℝ)
    (A : E4 → C →L[ℝ] C) (T : E4 → C →L[ℝ] C →L[ℝ] C)
    (Z : Slots O) (w R P : E4 → C)
    (c : Fin 3) (D : Fin 4 → Fin 4 → E4 → ℝ)
    (hw : (fun x => Z [] x) =ᵐ[(volume : Measure E4).restrict O] w)
    (hR : P =ᵐ[(volume : Measure E4).restrict O] R)
    (hd : ∀ j, ∀ᵐ x ∂(volume : Measure E4).restrict O,
      ∀ i, (Z [j] x).ofLp (c,i) = D j i x)
    (heq : (fun x => ∑ j : Fin 4, signedPrincipal (g x) ε j (Z [j] x))
      =ᵐ[(volume : Measure E4).restrict O]
      fun x => P x + A x (Z [] x) + T x (Z [] x) (Z [] x)) :
    ∀ᵐ x ∂(volume : Measure E4).restrict O, ∀ k : Fin 4,
      (∑ j, ∑ i, signedRaw (g x) ε k j i * D j i x) =
        (R x + A x (w x) + T x (w x) (w x)).ofLp (c,k) := by
  filter_upwards [hw, hR, ae_all_iff.mpr hd, heq] with x hx hr hdx he
  change Z [] x = w x at hx
  change (∑ j : Fin 4, signedPrincipal (g x) ε j (Z [j] x)) =
    P x + A x (Z [] x) + T x (Z [] x) (Z [] x) at he
  rw [hx, hr] at he
  exact read_signed_equation g ε x (fun j => Z [j] x)
    (R x + A x (w x) + T x (w x) (w x)) c (fun j i => D j i x) hdx he

/-- The two representatives may be chosen on a set which is not open.
The signed system is obtained on the test set itself. -/
private theorem restrict_to_test
    (Ω O : Set E4) (hΩ : Ω ⊆ innerBall) (hO : O ⊆ Ω)
    (a R w S : E4 → C)
    (hw : w =ᵐ[(volume : Measure E4).restrict Ω] a)
    (hS : S =ᵐ[(volume : Measure E4).restrict Ω] R) :
    O ⊆ innerBall ∧ O ⊆ Ball ∧
      w =ᵐ[(volume : Measure E4).restrict O] a ∧
      S =ᵐ[(volume : Measure E4).restrict O] R := by
  have hinner : O ⊆ innerBall := hO.trans hΩ
  have hball : O ⊆ Ball :=
    hinner.trans (Metric.ball_subset_ball (by norm_num))
  have hwO : w =ᵐ[(volume : Measure E4).restrict O] a :=
    ae_restrict_of_ae_restrict_of_subset hO hw
  have hSO : S =ᵐ[(volume : Measure E4).restrict O] R :=
    ae_restrict_of_ae_restrict_of_subset hO hS
  exact ⟨hinner, hball, hwO, hSO⟩

/-- Only the two Sobolev assertions survive this step. In particular, the
positive equation need not hold for the signed representative. -/
private theorem retain_weak_bounds
    (h : MetricField)
    (B : E4 → C →L[ℝ] C)
    (T : E4 → C →L[ℝ] C →L[ℝ] C)
    (a R : ℕ → E4 → C)
    (jets : ℕ → Fin 3 → Fin 4 → Fin 4 → E4 → ℝ)
    (Λ : ℝ)
    (rows : ∀ O : Set E4, IsOpen O → O ⊆ innerBall →
      let m := (volume : Measure E4).restrict O
      ∀ (i₀ : ℕ) (v F : E4 → C),
        v =ᵐ[m] a i₀ → F =ᵐ[m] R i₀ →
        let H := fun x => F x + B x (v x) + T x (v x) (v x)
        ∀ c : Fin 3,
          let y := fun (i : Fin 4) (x : E4) => (v x).ofLp (c,i)
          let D := jets i₀ c
          (∀ i, MemLp (y i) 6 m ∧ (eLpNorm (y i) 6 m).toReal ≤ Λ) ∧
          (∀ j i, MemLp (D j i) 6 m ∧ (eLpNorm (D j i) 6 m).toReal ≤ Λ ∧
            lebesgueWeakJet O (y i) (D j i) j) ∧
          (∀ᵐ x ∂m, ∀ k : Fin 4,
            (∑ j, ∑ i, signedRaw (h x) 1 k j i * D j i x) = (H x).ofLp (c,k))) :
    ∀ O : Set E4, IsOpen O → O ⊆ innerBall →
    let m := (volume : Measure E4).restrict O
    ∀ (n : ℕ) (w : E4 → C), w =ᵐ[m] a n →
    ∀ c : Fin 3,
      let y := fun (i : Fin 4) (x : E4) => (w x).ofLp (c,i)
      let D := jets n c
      (∀ i, MemLp (y i) 6 m ∧ (eLpNorm (y i) 6 m).toReal ≤ Λ) ∧
      (∀ j i, MemLp (D j i) 6 m ∧ (eLpNorm (D j i) 6 m).toReal ≤ Λ ∧
        lebesgueWeakJet O (y i) (D j i) j) := by
  intro O hO hinner m n w hw c
  have hR : R n =ᵐ[m] R n := Filter.EventuallyEq.rfl
  obtain ⟨hval, hjet, _⟩ :=
    rows O hO hinner n w (R n) hw hR c
  exact ⟨hval, hjet⟩

/-- The first slots and the weak bounds use a common family of scalar
derivatives. The comparison with the vector derivatives is pointwise,
whereas the slot identities only hold almost everywhere on each test. -/
private theorem combine_on_subwindows
    (h : MetricField) (ε : ℝ)
    (B : E4 → C →L[ℝ] C)
    (T : E4 → C →L[ℝ] C →L[ℝ] C)
    (a R : ℕ → E4 → C)
    (da : ℕ → Fin 4 → E4 → C)
    (jets : ℕ → Fin 3 → Fin 4 → Fin 4 → E4 → ℝ)
    (hread : ∀ n j x c i, (da n j x).ofLp (c,i) = jets n c j i x)
    (system : ∀ O : Set E4, O ⊆ Ball →
      let muO := (volume : Measure E4).restrict O
      ∃ v : ℕ → Slots O, ∀ n, OrderedWeakJets O 1 (v n) ∧
        ((fun z => v n [] z) =ᵐ[muO] a n) ∧
        (∀ j, (fun z => v n [j] z) =ᵐ[muO] da n j) ∧
        ((fun z => ∑ j : Fin 4, signedPrincipal (h z) ε j (v n [j] z)) =ᵐ[muO]
          fun z => R n z + B z (v n [] z) + T z (v n [] z) (v n [] z)))
    (Λ : ℝ)
    (bounds :
      ∀ O : Set E4, IsOpen O → O ⊆ innerBall →
      let m := (volume : Measure E4).restrict O
      ∀ (n : ℕ) (w : E4 → C), w =ᵐ[m] a n →
      ∀ c : Fin 3,
        let y := fun (i : Fin 4) (x : E4) => (w x).ofLp (c,i)
        let D := jets n c
        (∀ i, MemLp (y i) 6 m ∧ (eLpNorm (y i) 6 m).toReal ≤ Λ) ∧
        (∀ j i, MemLp (D j i) 6 m ∧ (eLpNorm (D j i) 6 m).toReal ≤ Λ ∧
          lebesgueWeakJet O (y i) (D j i) j)) :
      ∀ (s : ℕ → ℕ) (Ω : Set E4), Ω ⊆ innerBall →
      ∀ w S : ℕ → E4 → C,
        (∀ n, w n =ᵐ[(volume : Measure E4).restrict Ω] a (s n)) →
        (∀ n, S n =ᵐ[(volume : Measure E4).restrict Ω] R (s n)) →
        let J₁ := fun n => fun c₁ => jets (s n) c₁
        let y := fun (v : E4 → C) (x₁ : Fin 3 × Fin 4) (x : E4) => (v x).ofLp x₁
        let H := fun (n : ℕ) (x : E4) => S n x + B x (w n x) + T x (w n x) (w n x)
        ∀ O : Set E4, IsOpen O → O ⊆ Ω →
          let m := (volume : Measure E4).restrict O
          ∀ n c₁, (∀ i, MemLp (y (w n) (c₁,i)) 6 m ∧
            (eLpNorm (y (w n) (c₁,i)) 6 m).toReal ≤ Λ) ∧
            (∀ j i, MemLp (J₁ n c₁ j i) 6 m ∧ (eLpNorm (J₁ n c₁ j i) 6 m).toReal ≤ Λ ∧
              lebesgueWeakJet O (y (w n) (c₁,i)) (J₁ n c₁ j i) j) ∧
            (∀ᵐ x ∂m, ∀ k, (∑ j, ∑ i, signedRaw (h x) ε k j i * J₁ n c₁ j i x) =
              y (H n) (c₁,k) x) := by
  intro s Ω hΩ w S hw hS J₁ y H O hO hsub m n c
  obtain ⟨hinner, hball, hwO, hSO⟩ :=
    restrict_to_test Ω O hΩ hsub (a (s n)) (R (s n)) (w n) (S n) (hw n) (hS n)
  obtain ⟨hval, hjet⟩ := bounds O hO hinner (s n) (w n) hwO c
  refine ⟨hval, hjet, ?_⟩

  -- The slot indices are the original family indices s n.
  obtain ⟨v, hv⟩ := system O hball
  obtain ⟨_, hz, hd, heq⟩ := hv (s n)
  have hzero : (fun x => v (s n) [] x) =ᵐ[m] w n :=
    hz.trans hwO.symm

  -- Read the vector identity for each first slot before intersecting
  -- the four full-measure sets in representative_equation.
  have hfirst (j : Fin 4) :
      ∀ᵐ x ∂m, ∀ i, (v (s n) [j] x).ofLp (c,i) = J₁ n c j i x := by
    filter_upwards [hd j] with x hx
    intro i
    change v (s n) [j] x = da (s n) j x at hx
    calc
      (v (s n) [j] x).ofLp (c,i)
          = (da (s n) j x).ofLp (c,i) :=
            congrArg (fun z : C => z.ofLp (c,i)) hx
      _ = J₁ n c j i x := hread (s n) j x c i
  have hforcing : R (s n) =ᵐ[m] S n := hSO.symm
  exact representative_equation O h ε B T
    (v (s n)) (w n) (S n) (R (s n))
    c (J₁ n c) hzero hforcing hfirst heq

theorem the_selected_gauges_admit_one_set_of_weak_jets_on_all_subwindows_for_the_same_signed_forcing :
  ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X)
    (b : OrthonormalBasis (Fin 3) ℝ V) (ε : ℝ),
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let h := fun z => Pᵀ * (g (α z) * P)
    let VA := fun n (z : E4) (i : Fin 4) => ∑ k : Fin 4, P k i • A n k (α z)
    let VJ := fun n (z : E4) (i j : Fin 4) =>
      ∑ k : Fin 4, ∑ l : Fin 4, (P k i * P l j) • J n k l (α z)
    let F := fun n z => nativePairRead (curvatureRow (VA n z) (VJ n z))
    let ξ := fun n z p => t ^ 2 •
      (ε • positiveProjectedPair (h z) (F n z) p + ((1 - ε) / 2) • F n z p)
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let R := fun n z => enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
      forcingRead (fun p => actualAd (Us n z) (ξ n z p)) i)
    let a := fun n z => enc (fun i => (as_ n i).val.1 z)
    let da := fun n j z => enc (fun i => (as_ n i).val.2 j z)
    0 ≤ δ → 0 ≤ E → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ → 0 ≤ C_sec →
    actualTraceGraph X tr →
    SameSelectedPhysicalGauge 3 b X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J L t α ρ vs Us as_ →
    ∃ (B : E4 → C →L[ℝ] C) (T : E4 → C →L[ℝ] C →L[ℝ] C),
      ContDiffOn ℝ ∞ B Ball ∧ ContDiffOn ℝ ∞ T Ball ∧
      ∃ Λ : ℝ, 0 < Λ ∧
      ∀ (s : ℕ → ℕ) (Ω : Set E4), Ω ⊆ innerBall →
      ∀ w S : ℕ → E4 → C,
        (∀ n, w n =ᵐ[(volume : Measure E4).restrict Ω] a (s n)) →
        (∀ n, S n =ᵐ[(volume : Measure E4).restrict Ω] R (s n)) →
        let J₁ := fun n => fun c₁ => derivativeColor b (as_ (s n)) c₁
        let y := fun (v : E4 → C) (x₁ : Fin 3 × Fin 4) (x : E4) => (v x).ofLp x₁
        let H := fun (n : ℕ) (x : E4) => S n x + B x (w n x) + T x (w n x) (w n x)
        ∀ O : Set E4, IsOpen O → O ⊆ Ω →
          let m := (volume : Measure E4).restrict O
          ∀ n c₁, (∀ i, MemLp (y (w n) (c₁,i)) 6 m ∧
            (eLpNorm (y (w n) (c₁,i)) 6 m).toReal ≤ Λ) ∧
            (∀ j i, MemLp (J₁ n c₁ j i) 6 m ∧ (eLpNorm (J₁ n c₁ j i) 6 m).toReal ≤ Λ ∧
              lebesgueWeakJet O (y (w n) (c₁,i)) (J₁ n c₁ j i) j) ∧
            (∀ᵐ x ∂m, ∀ k, (∑ j, ∑ i, signedRaw (h x) ε k j i * J₁ n c₁ j i x) =
              y (H n) (c₁,k) x) := by
  intro _ _ X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
    L t α ρ vs Us as_ b ε P h VA VJ F ξ enc R a da
    hδ hE hQ hC₃ hC₆ hsec htr hselected

  -- Obtain the Sobolev estimate with its own literal positive forcing.
  obtain ⟨B₀, T₀, _, _, Λ, hΛ, rows⟩ :=
    the_actual_chosen_color_gauge_furnishes_the_same_sixth_power_weak_equation_in_every_open_affine_window
      X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
      L t α ρ vs Us as_ b hδ hE hQ hC₃ hC₆ hsec htr hselected
  let ξ₀ := fun n z p => t ^ 2 • positiveProjectedPair (h z) (F n z) p
  let R₀ := fun n z => enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
    forcingRead (fun p => actualAd (Us n z) (ξ₀ n z p)) i)
  let jets : ℕ → Fin 3 → Fin 4 → Fin 4 → E4 → ℝ :=
    fun n => derivativeColor b (as_ n)
  have bounds := retain_weak_bounds h B₀ T₀ a R₀ jets Λ rows

  -- The coefficients in the conclusion are those for ε, fixed before
  -- choosing the subsequence, its representatives or any test window.
  obtain ⟨B, T, hB, hT, system⟩ :=
    the_same_chosen_physical_gauges_solve_each_signed_system_with_the_corresponding_rescaled_curvature
      3 b X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
      L t α ρ vs Us as_ b ε htr hselected
  refine ⟨B, T, hB, hT, Λ, hΛ, ?_⟩

  -- Both formulas evaluate the very same derivative in the trace graph.
  have hread : ∀ n j x c₁ i, (da n j x).ofLp (c₁,i) = jets n c₁ j i x := by
    intro n j x c₁ i
    change colorRead b c₁ ((as_ n i).val.2 j x) =
      derivativeColor b (as_ n) c₁ j i x
    rfl
  exact combine_on_subwindows h ε B T a R da jets hread system Λ bounds

end KnotHolonomy.ProofExecution20261113.OriginalTheSameChosenGaugeSolvesTheActualWeakScalarEquationsWithEitherFixedSignOnEveryTestWindow
