import KnotHolonomy.ProofExecution20261113.OriginalUniformlyCloseTransformedCoefficientsGiveTheSameCauchyTransportInTheFullUnitaryFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option maxRecDepth 30000
set_option maxHeartbeats 53000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.ProofExecution20261113.OriginalUniformlyCloseTransformedCoefficientsGiveTheSameCauchyTransportInTheFullUnitaryFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformGaugeStabilityOfTheEquivariantTestOnActualBasedHolonomyTuples

universe u

/-- The entire family of loops is one parameter family for the transport
estimate. The comparison threshold therefore has no free loop index. -/
private theorem simultaneous_endpoints
    (Y : Type u) (k : ℕ)
    (B : ℕ → Y → Fin k → MatrixTimePath) (hB : ∀ n y i t, B n y i t ∈ su2)
    (G : ℕ → Y → Fin k → ℝ → SU2)
    (C : ℕ → Y → Fin k → ℝ → Matrix2)
    (hG : ∀ n y i t, t ∈ Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun s => (G n y i s : Matrix2))
        ((G n y i t : Matrix2) * matrixTimeExtend (B n y i) t -
          C n y i t * (G n y i t : Matrix2)) (Icc (0 : ℝ) 1) t)
    (hC : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y i t,
      t ∈ Icc (0 : ℝ) 1 → ‖C m y i t - C n y i t‖ < ε) :
    let U := fun n y i => G n y i 1 *
      nonflatMatrixHolonomy (B n y i) (hB n y i) * (G n y i 0)⁻¹
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y i,
      ‖(U m y i : Matrix2) - (U n y i : Matrix2)‖ < ε := by
  intro U
  let P := fun (n : ℕ) (p : Y × Fin k) => B n p.1 p.2
  have hP : ∀ n p t, P n p t ∈ su2 :=
    fun n p t => hB n p.1 p.2 t
  let R := fun (n : ℕ) (p : Y × Fin k) => G n p.1 p.2
  let D := fun (n : ℕ) (p : Y × Fin k) => C n p.1 p.2
  have hR : ∀ n p t, t ∈ Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun s => (R n p s : Matrix2))
        ((R n p t : Matrix2) * matrixTimeExtend (P n p) t -
          D n p t * (R n p t : Matrix2)) (Icc (0 : ℝ) 1) t :=
    fun n p t ht => hG n p.1 p.2 t ht
  have hD : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ p t,
      t ∈ Icc (0 : ℝ) 1 → ‖D m p t - D n p t‖ < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    exact ⟨N, fun m hm n hn p t ht => hN m hm n hn p.1 p.2 t ht⟩
  obtain ⟨_, _, _, htransport⟩ :=
    the_actual_gauge_corrected_transports_are_uniformly_cauchy_along_the_whole_interval_with_the_same_endpoints
      (Y × Fin k) P hP R D hR
  intro ε hε
  obtain ⟨N, hN⟩ := (htransport hD).1 ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn y i
  exact hN m hm n hn (y, i)

/-- Equality of the two end gauges is used before equivariance. The
ambient representative only needs to agree on genuine unitary tuples. -/
private theorem test_on_corrected_tuple
    (k : ℕ) (Φ : (Fin k → SU2) → Matrix2) (Φa : (Fin k → Matrix2) → Matrix2)
    (ha : ∀ z, Φa (fun i => (z i : Matrix2)) = Φ z)
    (he : ∀ (u : SU2) z, Φ (fun i => u * z i * u⁻¹) =
      (u : Matrix2) * Φ z * (u⁻¹ : SU2))
    (z : Fin k → SU2) (g : SU2) (G : Fin k → ℝ → SU2)
    (hg : ∀ i, G i 0 = g ∧ G i 1 = g) :
    Φa (fun i => ((G i 1 * z i * (G i 0)⁻¹ : SU2) : Matrix2)) =
      (g : Matrix2) * Φ z * (g⁻¹ : SU2) := by
  let v := fun i => G i 1 * z i * (G i 0)⁻¹
  have hv : v = fun i => g * z i * g⁻¹ := by
    funext i
    dsimp only [v]
    rw [(hg i).1, (hg i).2]
  calc
    _ = Φ v := ha v
    _ = Φ (fun i => g * z i * g⁻¹) := congrArg Φ hv
    _ = _ := he g z

/-- A row of a unitary matrix has sum of squared norms one. This gives
a single closed ball for every tuple, including the empty tuple. -/
private theorem tuple_mem_ball {k : ℕ} (z : Fin k → SU2) :
    (fun i => (z i : Matrix2)) ∈
      Metric.closedBall (0 : Fin k → Matrix2) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro l
  let U : Matrix2 := z l
  have hu : U ∈ SU2 := (z l).property
  change ‖U‖ ≤ 1
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  have hrow : U * Uᴴ = 1 := hu.1.2
  have h := congrArg (fun P : Matrix2 => (P i i).re) hrow
  simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re] at h
  have hs : Complex.normSq (U i 0) + Complex.normSq (U i 1) = 1 := by
    simpa [Complex.normSq_apply] using h
  have hentry : Complex.normSq (U i j) ≤ 1 := by
    fin_cases j
    · exact (le_add_of_nonneg_right (Complex.normSq_nonneg (U i 1))).trans hs.le
    · exact (le_add_of_nonneg_left (Complex.normSq_nonneg (U i 0))).trans hs.le
  rw [Complex.normSq_eq_norm_sq] at hentry
  nlinarith

/-- A half-radius bound on every component controls the product metric.
No component attaining a maximum has to be chosen. -/
private theorem tuple_distance {k : ℕ} (z w : Fin k → SU2)
    {δ : ℝ} (hδ : 0 < δ)
    (hzw : ∀ i, ‖(z i : Matrix2) - (w i : Matrix2)‖ < δ / 2) :
    dist (fun i => (z i : Matrix2)) (fun i => (w i : Matrix2)) < δ := by
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hδ)
  apply (pi_norm_le_iff_of_nonneg (half_pos hδ).le).mpr
  intro i
  exact (hzw i).le

/-- Compactness is used in the finite-dimensional ambient matrix space,
so the modulus for a fixed test does not depend on the base parameter. -/
private theorem uniform_ambient_test
    {Y : Type u} {k : ℕ}
    (Φa : (Fin k → Matrix2) → Matrix2) (hΦa : Continuous Φa)
    (U : ℕ → Y → Fin k → SU2)
    (hU : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y i,
      ‖(U m y i : Matrix2) - (U n y i : Matrix2)‖ < ε) :
    let T := fun n y => Φa (fun i => (U n y i : Matrix2))
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y,
      ‖T m y - T n y‖ < ε := by
  intro T
  let S := Metric.closedBall (0 : Fin k → Matrix2) 1
  have hS : IsCompact S := isCompact_closedBall _ _
  have hcont : UniformContinuousOn Φa S :=
    hS.uniformContinuousOn_of_continuous hΦa.continuousOn
  let V := fun n y i => (U n y i : Matrix2)
  have hV (n : ℕ) (y : Y) : V n y ∈ S := tuple_mem_ball (U n y)
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hcont ε hε
  obtain ⟨N, hN⟩ := hU (δ / 2) (half_pos hδ)
  refine ⟨N, ?_⟩
  intro m hm n hn y
  have hd : dist (V m y) (V n y) < δ :=
    tuple_distance (U m y) (U n y) hδ (hN m hm n hn y)
  have hout : dist (T m y) (T n y) < ε :=
    hmod (V m y) (hV m y) (V n y) (hV n y) hd
  rwa [dist_eq_norm] at hout

theorem the_common_base_gauges_turn_converging_loop_coefficients_into_strongly_cauchy_actual_equivariant_tests :
  ∀ (Y : Type u) (k : ℕ)
    (Φ : (Fin k → SU2) → Matrix2) (Φa : (Fin k → Matrix2) → Matrix2)
    (B : ℕ → Y → Fin k → MatrixTimePath) (hB : ∀ n y i t, B n y i t ∈ su2)
    (g : ℕ → Y → SU2) (G : ℕ → Y → Fin k → ℝ → SU2)
    (C : ℕ → Y → Fin k → ℝ → Matrix2),
    let I₀ := Icc (0 : ℝ) 1
    let H := fun n y i => nonflatMatrixHolonomy (B n y i) (hB n y i)
    let Z := fun n y => (g n y : Matrix2) * Φ (H n y) * ((g n y)⁻¹ : SU2)
    Continuous Φa → (∀ z, Φa (fun i => (z i : Matrix2)) = Φ z) →
    (∀ (u : SU2) z, Φ (fun i => u * z i * u⁻¹) = (u : Matrix2) * Φ z * (u⁻¹ : SU2)) →
    (∀ n y i, G n y i 0 = g n y ∧ G n y i 1 = g n y) →
    (∀ n y i t, t ∈ I₀ →
      HasDerivWithinAt (fun s => (G n y i s : Matrix2))
        ((G n y i t : Matrix2) * matrixTimeExtend (B n y i) t -
          C n y i t * (G n y i t : Matrix2)) I₀ t) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y i t, t ∈ I₀ →
      ‖C m y i t - C n y i t‖ < ε) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y, ‖Z m y - Z n y‖ < ε) ∧
    ∀ y, CauchySeq (fun n => Z n y) := by
  intro Y k Φ Φa B hB g G C I₀ H Z hΦa ha he hg hG hC
  let U := fun n y i => G n y i 1 * H n y i * (G n y i 0)⁻¹
  have hU : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y i,
      ‖(U m y i : Matrix2) - (U n y i : Matrix2)‖ < ε :=
    simultaneous_endpoints Y k B hB G C hG hC
  let T := fun n y => Φa (fun i => (U n y i : Matrix2))
  have hT : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y,
      ‖T m y - T n y‖ < ε :=
    uniform_ambient_test Φa hΦa U hU
  have hTZ (n : ℕ) (y : Y) : T n y = Z n y :=
    test_on_corrected_tuple k Φ Φa ha he (H n y) (g n y) (G n y) (hg n y)
  have hZ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y,
      ‖Z m y - Z n y‖ < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hT ε hε
    refine ⟨N, ?_⟩
    intro m hm n hn y
    rw [← hTZ m y, ← hTZ n y]
    exact hN m hm n hn y
  refine ⟨hZ, ?_⟩
  intro y
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := hZ ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn
  rw [dist_eq_norm]
  exact hN m hm n hn y

end KnotHolonomy.ProofExecution20261113.OriginalUniformGaugeStabilityOfTheEquivariantTestOnActualBasedHolonomyTuples
