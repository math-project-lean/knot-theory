import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 32000000

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold

open private construct_end_time AmbientOrbifoldScalar ambientOrbifoldScalar_add from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
open private actualRealDerivative from
  KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCommonAmbientClockBuildsEveryTrueWeightAndBoundedReciprocal

universe u

/-- The clock is constructed before any choice of rate. Its lifts are the
literal restrictions of a single ambient function. -/
private theorem commonClock
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hG : S.GeometryConditions) :
    ∃ t : Completion.Ambient disk → ℝ, AmbientOrbifoldScalar S t ∧
      (∀ x, 0 ≤ t x) ∧
      ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
        t (ASDGeometry.openEndMap (d := disk) side p) = p.2.val := by
  obtain ⟨τF, hF, hF₀, hFF, hFT⟩ := construct_end_time S hν hG false
  obtain ⟨τT, hT, hT₀, hTT, hTF⟩ := construct_end_time S hν hG true
  refine ⟨fun x => τF x + τT x, ambientOrbifoldScalar_add S hF hT,
    fun x => add_nonneg (hF₀ x) (hT₀ x), ?_⟩
  intro side p hp
  cases side
  · exact (congrArg₂ (· + ·) (hFF p hp) (hTF p hp)).trans (add_zero _)
  · exact (congrArg₂ (· + ·) (hFT p hp) (hTT p hp)).trans (zero_add _)

/-- The deck condition uses the base map of the actual atlas. -/
private theorem regularAtRate
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (t : Completion.Ambient disk → ℝ) (ht : AmbientOrbifoldScalar S t)
    (ht₀ : ∀ x, 0 ≤ t x)
    (hend : ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      t (ASDGeometry.openEndMap (d := disk) side p) = p.2.val)
    (l : ℝ) (hl : 0 < l) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let Φ := fun x => Real.exp (-(l * t x));
    let φ := fun q : P => Φ q.val;
    let S' := EndpointIndexContracts.withWeight S (fun _ => l) φ;
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
      S' (fun _ => True) ∧
    S'.EndWeightConditions (fun _ => True) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => (φ q)⁻¹) ∧
    AmbientOrbifoldScalar S Φ := by
  classical
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro Φ φ S'
  have hΦ : AmbientOrbifoldScalar S Φ := by
    constructor
    · exact Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul ht.1).neg
    intro s
    let chart := (S.atlas.charts s).chart
    let U := ASDGeometry.uniformizingSource G ν chart
    let π₀ := ASDGeometry.uniformizingMap G ν chart
    have ha : ContDiffOn ℝ ∞ (fun z => -(l * (t ∘ π₀) z)) U :=
      (contDiffOn_const.mul (ht.2 s)).neg
    exact Real.contDiff_exp.comp_contDiffOn ha
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ :=
    hΦ.1.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hb (q : P) : 0 < φ q ∧ φ q ≤ 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hl.le (ht₀ q.val)))⟩
  have hres : ASDDomains.EndRescalingCondition (G := G) (fun _ => True)
      (fun _ => l) φ := by
    refine ⟨hφ, hb, fun _ _ => hl, ?_⟩
    intro side p hp _hz
    change Real.exp (-(l * t (ASDGeometry.openEndMap (d := disk) side p))) = _
    rw [hend side p hp]
    simp only [neg_mul, ↓reduceIte]
  have hpos : KnotHolonomy.ContractRevision20261020.ASDDomains.PositiveOrbifoldScalar
      S.bundle S.atlas φ := by
    intro s
    let C := S.atlas.charts s
    let π₀ := ASDGeometry.uniformizingMap G ν C.chart
    refine ⟨Φ ∘ π₀, hΦ.2 s, fun _ => rfl, ?_, fun _ _ => Real.exp_pos _⟩
    intro k z hz
    exact congrArg Φ (C.deck_base k z hz)
  have hreg : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
      S' (fun _ => True) := ⟨hres, hpos⟩
  exact ⟨hreg,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.regularEndWeightConditions_to_original
      S' hreg, hφ.inv₀ (fun q => (hb q).1.ne'), hΦ⟩

private theorem expDifferential
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (t : P → ℝ) (ht : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ t)
    (l : ℝ) (q : P) (v : TangentSpace (𝓡 4) q) :
    let φ := fun p => Real.exp (-(l * t p));
    mvfderiv (𝓡 4) φ q v = φ q * (-l) * mvfderiv (𝓡 4) t q v := by
  intro φ
  let η := fun s : ℝ => Real.exp (-(l * s))
  have ha : HasDerivAt (fun s : ℝ => l * s) l (t q) := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id (t q)).const_mul l
  have hη : HasDerivAt η (φ q * (-l)) (t q) := ha.neg.exp
  exact actualRealDerivative t φ q η _ ((ht q).mdifferentiableAt (by simp))
    hη (EventuallyEq.refl _ _) v

/-- Only the unit rate is used in the global normalized jet estimate. -/
private theorem clockBound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (t : Completion.Ambient disk → ℝ) (ht : AmbientOrbifoldScalar S t)
    (ht₀ : ∀ x, 0 ≤ t x)
    (hend : ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      t (ASDGeometry.openEndMap (d := disk) side p) = p.2.val) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let T := fun q : P => t q.val;
    ∃ C : ℝ, 0 < C ∧ ∀ (q : P) (i : Fin 4),
      |mvfderiv (𝓡 4) T q (CovariantSobolev.metricFrame S.metricData.metric q i)| ≤ C := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro T
  let φ := fun q : P => Real.exp (-((1 : ℝ) * T q))
  let S₁ := EndpointIndexContracts.withWeight S (fun _ => 1) φ
  have hG₁ : S₁.GeometryConditions :=
    ⟨hG.order_admissible, hG.metric, hG.volume, hG.ambient_smooth, hG.ambient_su2,
      hG.parallelReduction, hG.angular, hG.normalReference, hG.ends, hG.atlasReduction,
      hG.coverConnection⟩
  have hreg := (regularAtRate S t ht ht₀ hend 1 one_pos).1
  obtain ⟨region, _, _, _, _, hopen, hread, _⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hG
  obtain ⟨C, hC, hbound⟩ :=
    OriginalASDRegularSourcePRO002RealizationRegularCoefficientBound.regular_source_bounds_the_same_native_logarithmic_derivative
      S₁ hG₁ (fun _ => True) hreg region hopen hread
  have hT : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ T :=
    ht.1.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  refine ⟨C, hC, ?_⟩
  intro q i
  let e := fun j : Fin 4 => CovariantSobolev.metricFrame S.metricData.metric q j
  let row := fun j : Fin 4 => (φ q)⁻¹ * mvfderiv (𝓡 4) φ q (e j)
  have hrow : ‖row‖ ≤ C := hbound q
  have hi : ‖row i‖ ≤ C := (norm_le_pi_norm row i).trans hrow
  have hne : φ q ≠ 0 := (Real.exp_pos _).ne'
  have hd : mvfderiv (𝓡 4) φ q (e i) =
      φ q * (-1) * mvfderiv (𝓡 4) T q (e i) := expDifferential T hT 1 q (e i)
  have heq : row i = -mvfderiv (𝓡 4) T q (e i) := by
    dsimp only [row]
    rw [hd, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, neg_one_mul]
  rw [heq, norm_neg, Real.norm_eq_abs] at hi
  exact hi

private theorem reciprocalDifferential
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (φ : P → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ)
    (q : P) (v : TangentSpace (𝓡 4) q)
    (N c : ℝ) (hN : 0 < N) (hc : 0 ≤ c) (hp : 0 < φ q)
    (hd : |mvfderiv (𝓡 4) φ q v| ≤ c * φ q) :
    let χ := fun p => (1 + N * φ p)⁻¹;
    |mvfderiv (𝓡 4) χ q v| ≤ c * χ q := by
  intro χ
  let D := 1 + N * φ q
  have hD : 0 < D := add_pos one_pos (mul_pos hN hp)
  have ha : HasDerivAt (fun s : ℝ => N * s) N (φ q) := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id (φ q)).const_mul N
  let η := fun s : ℝ => (1 + N * s)⁻¹
  have hη : HasDerivAt η (-N / D ^ 2) (φ q) :=
    (ha.const_add 1).inv hD.ne'
  have hchain := actualRealDerivative φ χ q η _ ((hφ q).mdifferentiableAt (by simp))
    hη (EventuallyEq.refl _ _) v
  have hsmall : N * φ q * D⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hD).mpr (le_add_of_nonneg_left zero_le_one)
  rw [hchain, abs_mul, abs_div, abs_neg, abs_of_pos hN, abs_of_pos (pow_pos hD 2)]
  calc
    _ ≤ N / D ^ 2 * (c * φ q) :=
      mul_le_mul_of_nonneg_left hd (div_nonneg hN.le (sq_nonneg D))
    _ = c * D⁻¹ * (N * φ q * D⁻¹) := by rw [div_eq_mul_inv, ← inv_pow]; ring
    _ ≤ c * D⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hsmall (mul_nonneg hc (inv_pos.mpr hD).le)
    _ = c * χ q := mul_one _

/-- One ambient time and one frame bound work simultaneously for every
positive exponential rate and every bounded reciprocal multiplier. -/
theorem one_common_ambient_clock_builds_every_true_weight_and_bounded_reciprocal :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  0 < ν → S.GeometryConditions →
  ∃ (t : M → ℝ) (C : ℝ), 0 < C ∧ Continuous t ∧ (∀ x, 0 ≤ t x) ∧
    (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      t (ASDGeometry.openEndMap (d := disk) side p) = p.2.val) ∧
    ∀ l : ℝ, 0 < l →
      let Φ := fun x => Real.exp (-(l * t x));
      let φ := fun q : P => Φ q.val;
      let S' := EndpointIndexContracts.withWeight S (fun _ => l) φ;
      let χ := fun (n : ℕ) (x : M) => (1 + ((n : ℝ) + 1) * Φ x)⁻¹;
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
        S' (fun _ => True) ∧
      S'.EndWeightConditions (fun _ => True) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => (φ q)⁻¹) ∧
      Measurable φ ∧ (∀ q, 0 < φ q) ∧
      (∀ q i, |mvfderiv (𝓡 4) φ q (e q i)| ≤ l * C * φ q) ∧
      ∀ n : ℕ,
        let χP := fun q : P => χ n q.val;
        let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
        (∀ q : P, 0 ≤ χP q ∧ χP q ≤ 1) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χP ∧
        (∀ s : Completion.Surface disk,
          let chart := (S.atlas.charts s).chart;
          ContDiffOn ℝ ∞ (χ n ∘ ASDGeometry.uniformizingMap G ν chart)
            (ASDGeometry.uniformizingSource G ν chart)) ∧
        (∀ (q : P) (j : Fin 4), |dχ q j| ≤ l * C * χP q) := by
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g e hν hG
  obtain ⟨t, ht, ht₀, hend⟩ := commonClock S hν hG
  obtain ⟨C, hC, hdt⟩ := clockBound S hG t ht ht₀ hend
  refine ⟨t, C, hC, ht.1.continuous, ht₀, hend, ?_⟩
  intro l hl Φ φ S' χ
  obtain ⟨hreg, horig, hinv, hΦ⟩ := regularAtRate S t ht ht₀ hend l hl
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ := horig.1.1
  have hp (q : P) : 0 < φ q := Real.exp_pos _
  let T := fun q : P => t q.val
  have hT : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ T :=
    ht.1.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hd (q : P) (i : Fin 4) : |mvfderiv (𝓡 4) φ q (e q i)| ≤ l * C * φ q := by
    have heq : mvfderiv (𝓡 4) φ q (e q i) =
        φ q * (-l) * mvfderiv (𝓡 4) T q (e q i) :=
      expDifferential T hT l q (e q i)
    rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos hl, abs_of_pos (hp q)]
    calc
      _ ≤ φ q * l * C := mul_le_mul_of_nonneg_left (hdt q i) (mul_pos (hp q) hl).le
      _ = l * C * φ q := by ring
  refine ⟨hreg, horig, hinv, hφ.continuous.measurable, hp, hd, ?_⟩
  intro n χP dχ
  let N := (n : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  have hD (x : M) : 0 < 1 + N * Φ x := add_pos one_pos (mul_pos hN (Real.exp_pos _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q
    exact ⟨(inv_pos.mpr (hD q.val)).le,
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_pos hN (hp q)).le)⟩
  · have hden : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => 1 + N * φ q) :=
      contMDiff_const.add (contMDiff_const.mul hφ)
    exact hden.inv₀ (fun q => (hD q.val).ne')
  · intro s chart
    let U := ASDGeometry.uniformizingSource G ν chart
    let π₀ := ASDGeometry.uniformizingMap G ν chart
    have hden : ContDiffOn ℝ ∞ (fun z => 1 + N * (Φ ∘ π₀) z) U :=
      contDiffOn_const.add (contDiffOn_const.mul (hΦ.2 s))
    exact hden.inv (fun z _ => (hD (π₀ z)).ne')
  · intro q j
    exact reciprocalDifferential φ hφ q (e q j) N (l * C) hN
      (mul_pos hl hC).le (hp q) (hd q j)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  0 < ν → S.GeometryConditions →
  ∃ (t : M → ℝ) (C : ℝ), 0 < C ∧ Continuous t ∧ (∀ x, 0 ≤ t x) ∧
    (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      t (ASDGeometry.openEndMap (d := disk) side p) = p.2.val) ∧
    ∀ l : ℝ, 0 < l →
      let Φ := fun x => Real.exp (-(l * t x));
      let φ := fun q : P => Φ q.val;
      let S' := EndpointIndexContracts.withWeight S (fun _ => l) φ;
      let χ := fun (n : ℕ) (x : M) => (1 + ((n : ℝ) + 1) * Φ x)⁻¹;
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
        S' (fun _ => True) ∧
      S'.EndWeightConditions (fun _ => True) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => (φ q)⁻¹) ∧
      Measurable φ ∧ (∀ q, 0 < φ q) ∧
      (∀ q i, |mvfderiv (𝓡 4) φ q (e q i)| ≤ l * C * φ q) ∧
      ∀ n : ℕ,
        let χP := fun q : P => χ n q.val;
        let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
        (∀ q : P, 0 ≤ χP q ∧ χP q ≤ 1) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χP ∧
        (∀ s : Completion.Surface disk,
          let chart := (S.atlas.charts s).chart;
          ContDiffOn ℝ ∞ (χ n ∘ ASDGeometry.uniformizingMap G ν chart)
            (ASDGeometry.uniformizingSource G ν chart)) ∧
        (∀ (q : P) (j : Fin 4), |dχ q j| ≤ l * C * χP q) := one_common_ambient_clock_builds_every_true_weight_and_bounded_reciprocal.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCommonAmbientClockBuildsEveryTrueWeightAndBoundedReciprocal
