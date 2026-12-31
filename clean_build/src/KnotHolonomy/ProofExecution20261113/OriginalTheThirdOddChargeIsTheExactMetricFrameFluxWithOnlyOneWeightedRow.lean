import KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactScalarTestSuppliesBothGenuineCurvaturePairings
import KnotHolonomy.ProofExecution20261113.OriginalTheOddPartOfTheCompactCartanChargeHasZeroIntegral

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric.PhysicalTangent
open Module
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open private originalFiberSmooth from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private coefficient_readout from KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
open private odd_norm_pair from KnotHolonomy.ProofExecution20261113.OriginalTheOddPartOfTheCompactCartanChargeHasZeroIntegral

open private smooth_pair_for_slot from KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactScalarTestSuppliesBothGenuineCurvaturePairings

namespace KnotHolonomy.ProofExecution20261113.OriginalTheThirdOddChargeIsTheExactMetricFrameFluxWithOnlyOneWeightedRow

universe u

-- The norm on the readout counts ordered slots, including the diagonal.
-- Polarization must therefore use the same ordered set on both sides.
private theorem pair_from_squares
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : H) (z d : (Fin 2 → Fin 4) → V)
    (hp : ‖x + y‖ ^ 2 = ∑ a, ‖z a + d a‖ ^ 2)
    (hm : ‖x - y‖ ^ 2 = ∑ a, ‖z a - d a‖ ^ 2) :
    ⟪x, y⟫_ℝ = ∑ a, ⟪z a, d a⟫_ℝ := by
  have h : 4 * ⟪x, y⟫_ℝ = 4 * ∑ a, ⟪z a, d a⟫_ℝ := by
    rw [← odd_norm_pair x y, hp, hm, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => odd_norm_pair (z a) (d a))
  exact mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) h

-- Each scalar projection is controlled by the entire norm. The direction
-- j need not be related to the values of the form being projected.
private theorem projection_bound
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (z : (Fin 2 → Fin 4) → V) (j : V) (hj : ‖j‖ = 1)
    (R : ℝ) (hR : 0 ≤ R) (hs : R ^ 2 = ∑ a, ‖z a‖ ^ 2)
    (a : Fin 2 → Fin 4) :
    |⟪z a, j⟫_ℝ| ≤ R := by
  have hs' : ‖z a‖ ^ 2 ≤ R ^ 2 := by
    rw [hs]
    exact Finset.single_le_sum (f := fun b => ‖z b‖ ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  calc
    |⟪z a, j⟫_ℝ| ≤ ‖z a‖ * ‖j‖ := abs_real_inner_le_norm _ _
    _ = ‖z a‖ := by rw [hj, mul_one]
    _ ≤ R := (sq_le_sq₀ (norm_nonneg _) hR).mp hs'

-- Extract the coefficient of the i-th derivative in a single ordered slot.
private def wedgeCoefficient (t : Fin 4 → ℝ) (a : Fin 2 → Fin 4) (i : Fin 4) : ℝ :=
  (if a 0 = i then t (a 1) else 0) - (if a 1 = i then t (a 0) else 0)

private def fluxRow (z : (Fin 2 → Fin 4) → ℝ) (t : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  ∑ a, z a * wedgeCoefficient t a i

private theorem wedge_bound
    (t : Fin 4 → ℝ) (C : ℝ) (hC : 0 ≤ C) (ht : ∀ i, |t i| ≤ C)
    (a : Fin 2 → Fin 4) (i : Fin 4) :
    |wedgeCoefficient t a i| ≤ 2 * C := by
  have hh (k l : Fin 2) : |if a k = i then t (a l) else 0| ≤ C := by
    split
    · exact ht _
    · simpa only [abs_zero] using hC
  unfold wedgeCoefficient
  exact (abs_sub _ _).trans ((add_le_add (hh 0 1) (hh 1 0)).trans_eq (two_mul C).symm)

private theorem row_bound
    (z : (Fin 2 → Fin 4) → ℝ) (t : Fin 4 → ℝ)
    (B w R : ℝ) (hB : 0 ≤ B) (hw : 0 < w)
    (hz : ∀ a, |z a| ≤ R) (ht : ∀ i, |t i| ≤ B * w)
    (i : Fin 4) :
    |fluxRow z t i| ≤ w * (32 * B * R) := by
  have hC := mul_nonneg hB hw.le
  have hterm (a : Fin 2 → Fin 4) :
      |z a * wedgeCoefficient t a i| ≤ R * (2 * (B * w)) := by
    rw [abs_mul]
    exact mul_le_mul (hz a) (wedge_bound t _ hC ht a i)
      (abs_nonneg _) ((abs_nonneg _).trans (hz a))
  unfold fluxRow
  calc
    _ ≤ ∑ a, |z a * wedgeCoefficient t a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin 2 → Fin 4, R * (2 * (B * w)) :=
      Finset.sum_le_sum (fun a _ => hterm a)
    _ = w * (32 * B * R) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

private theorem wedge_evaluate
    (d t : Fin 4 → ℝ) (a : Fin 2 → Fin 4) :
    (∑ i, d i * wedgeCoefficient t a i) =
      d (a 0) * t (a 1) - d (a 1) * t (a 0) := by
  simp [wedgeCoefficient, mul_sub, Finset.sum_sub_distrib, mul_ite]

-- Interchange finite sums before interpreting d as a scalar derivative.
private theorem row_evaluate
    (z : (Fin 2 → Fin 4) → ℝ) (d t : Fin 4 → ℝ) :
    (∑ i, d i * fluxRow z t i) =
      ∑ a, (d (a 0) * t (a 1) - d (a 1) * t (a 0)) * z a := by
  unfold fluxRow
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← wedge_evaluate d t a, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem slot_pairing
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (z u D j : V) (c s b : ℝ)
    (hu : u = s • j) (hD : D = (c * s + b) • j) :
    ⟪z, D⟫_ℝ = c * ⟪u, z⟫_ℝ + b * ⟪z, j⟫_ℝ := by
  rw [hu, hD, real_inner_smul_right, real_inner_smul_left]
  have h : ⟪j, z⟫_ℝ = ⟪z, j⟫_ℝ := real_inner_comm _ _
  rw [h]
  ring

private theorem sum_pairing
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (z u D : (Fin 2 → Fin 4) → V) (j : V)
    (c : ℝ) (d t : Fin 4 → ℝ)
    (h : ∀ a, ∃ s : ℝ, u a = s • j ∧
      D a = (c * s + (d (a 0) * t (a 1) - d (a 1) * t (a 0))) • j) :
    (∑ a, ⟪z a, D a⟫_ℝ) =
      c * (∑ a, ⟪u a, z a⟫_ℝ) +
        ∑ i, d i * fluxRow (fun a => ⟪z a, j⟫_ℝ) t i := by
  rw [row_evaluate, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  obtain ⟨s, hu, hD⟩ := h a
  exact slot_pairing _ _ _ _ c s _ hu hD


-- Realize a slot once for both forms. The skew term is pointwise, whereas
-- the coefficient c is allowed to depend on the full smooth fields.
private theorem simultaneous_slot
    {K : Representative} {disk : ImmersedDisk K} (W : Completion.Geometry disk)
    (E : FramedSU2Bundle.{u} disk W) :
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ (j : ASDAdjoint.CovariantTensor E 0)
      (U D : ASDClosedGraph.TwoForm E)
      (c : ASDConfiguration.VectorField (G := W) →
        ASDConfiguration.VectorField (G := W) → P → ℝ)
      (χ : P → ℝ) (b : ∀ q : P, Tan q → Tan q → ℝ),
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, U q ![X q,Y q] = c X Y q • j q 0) →
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, D q ![X q,Y q] = (χ q * c X Y q + b q (X q) (Y q)) • j q 0) →
    ∀ (q : P) (v : Fin 2 → Tan q), ∃ s : ℝ,
      U q v = s • j q 0 ∧ D q v = (χ q * s + b q (v 0) (v 1)) • j q 0 := by
  intro P Tan j U D c χ b hU hD q v
  obtain ⟨X, Y, hX, hY, hv⟩ := smooth_pair_for_slot W q v
  refine ⟨c X Y q, ?_, ?_⟩
  · rw [← hv]
    exact hU X Y hX hY q
  · rw [← hv]
    exact hD X Y hX hY q

theorem the_third_odd_charge_is_the_exact_metric_frame_flux_with_only_one_weighted_row :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let _μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Two := ASDClosedGraph.TwoForm E
    let read := readOriginalFullCurvature S
    let dw := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (X Y : ASDConfiguration.VectorField (G := W)) (q : P) =>
      mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
      mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
      w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    ∀ (Z U : Two) (j : ASDAdjoint.CovariantTensor E 0)
      (τ : ∀ p : P, Tan p →L[ℝ] ℝ),
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, U q ![X q,Y q] = dw τ X Y q • j q 0) →
    let φ := S.weight
    let e := CovariantSobolev.metricFrame g
    ∀ B : ℝ, 0 ≤ B → (∀ q : P, 0 < φ q) →
    (∀ (q : P) (i : Fin 4), |τ q (e q i)| ≤ B * φ q) →
    let f := fun q : P => ⟪read U q, read Z q⟫_ℝ
    ∃ y : P → Fin 4 → ℝ,
      (∀ q i, |y q i| ≤ φ q * (32 * B * ‖read Z q‖)) ∧
      ∀ (χ : P → ℝ) (Dχ : Two),
          (∀ X Y : ASDConfiguration.VectorField (G := W),
            ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
            ∀ q : P, Dχ q ![X q,Y q] =
              (χ q * dw τ X Y q +
                (mvfderiv (𝓡 4) χ q (X q) * τ q (Y q) -
                 mvfderiv (𝓡 4) χ q (Y q) * τ q (X q))) • j q 0) →
        ∀ q : P, ⟪read Z q, read Dχ q⟫_ℝ =
          χ q * f q + ∑ i : Fin 4, mvfderiv (𝓡 4) χ q (e q i) * y q i := by
  intro K disk ν omega S W P _μ E g Tan Two read dw Z U j τ hj hU φ e B hB hφ hτ f
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ := originalFiberSmooth E
  let _ : MeasurableSpace P := borel P
  let J := S.adjoint
  let ad := ASDAdjoint.AdjointModel
  let V := ASDAdjoint.Fiber E
  let basis := ASDDomains.coefficientBasis
  let R := fun q : P => CFCMetricReadout.originalTensorReadout (V := V) (p := 2) ad g q basis
  have hread (F : Two) (q : P) :
      read F q = R q (F q).toContinuousMultilinearMap :=
    coefficient_readout E J g (fun p => (F p).toContinuousMultilinearMap) q
  have hadd (q : P) (A C : Two) : read (A+C) q = read A q + read C q := by
    rw [hread,hread,hread]
    exact map_add (R q) (A q).toContinuousMultilinearMap (C q).toContinuousMultilinearMap
  have hsub (q : P) (A C : Two) : read (A-C) q = read A q - read C q := by
    rw [hread,hread,hread]
    exact map_sub (R q) (A q).toContinuousMultilinearMap (C q).toContinuousMultilinearMap
  let slots := fun (A : Two) (q : P) (a : Fin 2 → Fin 4) =>
    A q (fun k => e q (a k))
  have hsquares (A : Two) (q : P) :
      ‖read A q‖ ^ 2 = ∑ a, ‖slots A q a‖ ^ 2 := by
    rw [hread]
    unfold R
    rw [CFCMetricReadout.originalTensorReadout_norm_sq ad g q basis
      (CFCMetricReadout.originalMetricONB g q)]
    apply Finset.sum_congr rfl
    intro a _
    rw [CFCMetricReadout.originalMetricONB_full_value]
    rfl
  have hpairs (A C : Two) (q : P) :
      ⟪read A q, read C q⟫_ℝ = ∑ a, ⟪slots A q a, slots C q a⟫_ℝ := by
    apply pair_from_squares (read A q) (read C q) (slots A q) (slots C q)
    · rw [← hadd]
      exact hsquares (A+C) q
    · rw [← hsub]
      exact hsquares (A-C) q
  -- Fix the row using only Z, j and τ. The compact test and its witness
  -- are still quantified after this choice.
  let z := fun (q : P) (a : Fin 2 → Fin 4) => ⟪slots Z q a, j q 0⟫_ℝ
  let t := fun (q : P) (i : Fin 4) => τ q (e q i)
  refine ⟨fun q => fluxRow (z q) (t q), ?_, ?_⟩
  · intro q i
    have hz : ∀ a, |z q a| ≤ ‖read Z q‖ :=
      projection_bound (slots Z q) (j q 0) (hj q) _ (norm_nonneg _) (hsquares Z q)
    exact row_bound (z q) (t q) B (φ q) _ hB (hφ q) hz (hτ q) i
  · intro χ Dχ hD q
    let d := fun i : Fin 4 => mvfderiv (𝓡 4) χ q (e q i)
    change ⟪read Z q, read Dχ q⟫_ℝ =
      χ q * ⟪read U q, read Z q⟫_ℝ + ∑ i, d i * fluxRow (z q) (t q) i
    rw [hpairs, hpairs]
    apply sum_pairing (slots Z q) (slots U q) (slots Dχ q) (j q 0) (χ q) d (t q)
    intro a
    exact simultaneous_slot W E j U Dχ (dw τ) χ
      (fun p x y => mvfderiv (𝓡 4) χ p x * τ p y - mvfderiv (𝓡 4) χ p y * τ p x)
      hU hD q (fun k => e q (a k))

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let _μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Two := ASDClosedGraph.TwoForm E
    let read := readOriginalFullCurvature S
    let dw := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (X Y : ASDConfiguration.VectorField (G := W)) (q : P) =>
      mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
      mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
      w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    ∀ (Z U : Two) (j : ASDAdjoint.CovariantTensor E 0)
      (τ : ∀ p : P, Tan p →L[ℝ] ℝ),
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, U q ![X q,Y q] = dw τ X Y q • j q 0) →
    let φ := S.weight
    let e := CovariantSobolev.metricFrame g
    ∀ B : ℝ, 0 ≤ B → (∀ q : P, 0 < φ q) →
    (∀ (q : P) (i : Fin 4), |τ q (e q i)| ≤ B * φ q) →
    let f := fun q : P => ⟪read U q, read Z q⟫_ℝ
    ∃ y : P → Fin 4 → ℝ,
      (∀ q i, |y q i| ≤ φ q * (32 * B * ‖read Z q‖)) ∧
      ∀ (χ : P → ℝ) (Dχ : Two),
          (∀ X Y : ASDConfiguration.VectorField (G := W),
            ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
            ∀ q : P, Dχ q ![X q,Y q] =
              (χ q * dw τ X Y q +
                (mvfderiv (𝓡 4) χ q (X q) * τ q (Y q) -
                 mvfderiv (𝓡 4) χ q (Y q) * τ q (X q))) • j q 0) →
        ∀ q : P, ⟪read Z q, read Dχ q⟫_ℝ =
          χ q * f q + ∑ i : Fin 4, mvfderiv (𝓡 4) χ q (e q i) * y q i := the_third_odd_charge_is_the_exact_metric_frame_flux_with_only_one_weighted_row.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheThirdOddChargeIsTheExactMetricFrameFluxWithOnlyOneWeightedRow
