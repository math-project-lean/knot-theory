import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalPrimalBodyAndPeriodicGraphAreTheSame
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyHasItsExactClosedWeakAdjoint
import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyGramAndInversePreserveItsFullWeakGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointIsItsActualPeriodicGraph

section BasicHelpers

private theorem inner_periodize {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : ℝ) (T : F →L[ℝ] H) (hNorm : ∀ u : F, ‖T u‖ ^ 2 = c * ‖u‖ ^ 2) (f g : F) :
    inner ℝ (T f) (T g) = c * inner ℝ f g := by
  have h1 := hNorm (f + g)
  have h2 := hNorm f
  have h3 := hNorm g
  rw [map_add, norm_add_sq_real, norm_add_sq_real, h2, h3] at h1
  linarith only [h1]

private theorem ae_at_body_read {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    {μ : Measure X} {ν : Measure T} {mass : ℝ≥0∞} {O box : Set X} {readBox : T → X}
    (hO : MeasurableSet O) (hOBox : O ⊆ box)
    (hRead : MeasurePreserving readBox ν (mass • μ.restrict box))
    {p : X → Prop} (hp : ∀ᵐ x ∂(μ.restrict O), p x) :
    ∀ᵐ z ∂ν, readBox z ∈ O → p (readBox z) := by
  have hOnBody : ∀ᵐ x ∂(mass • μ.restrict box), x ∈ O → p x := by
    apply (ae_restrict_iff' hO).mp
    rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hOBox]
    exact Measure.ae_smul_measure hp mass
  exact hRead.quasiMeasurePreserving.ae hOnBody

private theorem periodized_support {X T C : Type*}
    [MeasurableSpace X] [MeasurableSpace T] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {μ : Measure X} {ν : Measure T} {mass : ℝ≥0∞} {O box K : Set X} {readBox : T → X}
    (hO : MeasurableSet O) (hOBox : O ⊆ box)
    (hRead : MeasurePreserving readBox ν (mass • μ.restrict box))
    {v : Lp C 2 (μ.restrict O)} {g : Lp C 2 ν}
    (hPeriodize : (fun z => g z) =ᵐ[ν] fun z => O.indicator (fun x => v x) (readBox z))
    (hSupport : ∀ᵐ x ∂(μ.restrict O), x ∉ K → v x = 0) :
    ∀ᵐ z ∂ν, readBox z ∉ K → g z = 0 := by
  filter_upwards [hPeriodize, ae_at_body_read hO hOBox hRead hSupport] with z hz hLocal
  intro hK
  by_cases hO' : readBox z ∈ O
  · rw [hz, Set.indicator_of_mem hO']
    exact hLocal hO' hK
  · rw [hz, Set.indicator_of_notMem hO']

private theorem test_op_memLp {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {O : Set X} [IsFiniteMeasureOnCompacts (μ.restrict O)]
    (d : Fin 4 → X) (a : Fin 4 → X → F →L[ℝ] F) (b : X → F →L[ℝ] F)
    (ha : ∀ j, Continuous (a j)) (hb : Continuous b)
    {v : X → F} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    let qv : X → F := fun x => (∑ j : Fin 4, a j x (fderiv ℝ v x (d j))) + b x (v x)
    tsupport qv ⊆ tsupport v ∧ HasCompactSupport qv ∧ MemLp qv 2 (μ.restrict O) := by
  intro qv
  have hSupp : support qv ⊆ tsupport v := by
    intro x hx
    by_contra hnot
    have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hdv0 (j : Fin 4) : fderiv ℝ v x (d j) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ v y (d j))
        (fun h => hnot (tsupport_fderiv_apply_subset ℝ (d j) h))
    have hq0 : qv x = 0 := by
      simp only [qv, hv0, hdv0, map_zero, Finset.sum_const_zero, add_zero]
    exact hx hq0
  have hts : tsupport qv ⊆ tsupport v := closure_minimal hSupp (isClosed_tsupport v)
  have hcomp : HasCompactSupport qv := hvc.of_isClosed_subset (isClosed_tsupport qv) hts
  have hcont : Continuous qv :=
    (continuous_finsetSum Finset.univ fun j _ =>
      (ha j).clm_apply ((hv.continuous_fderiv (by simp)).clm_apply continuous_const)).add
      (hb.clm_apply hv.continuous)
  exact ⟨hts, hcomp, hcont.memLp_of_hasCompactSupport hcomp⟩

private theorem norm_le_of_sq_le_mul_sum_sq {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (x Csq : ℝ) (ha : ∀ i, 0 ≤ a i) (hC : 0 ≤ Csq)
    (hsq : x ^ 2 ≤ Csq * ∑ i : ι, a i ^ 2) :
    x ≤ (Real.sqrt Csq + 1) * ∑ i : ι, a i := by
  let L : ℝ := ∑ i : ι, a i
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => ha i
  have hSumSq : ∑ i : ι, a i ^ 2 ≤ L ^ 2 := by
    calc
      ∑ i : ι, a i ^ 2 ≤ ∑ i : ι, a i * L := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)) (ha i)
      _ = L ^ 2 := by rw [← Finset.sum_mul, sq]
  have hCsqLe : Csq ≤ (Real.sqrt Csq + 1) ^ 2 := by
    have h1 : Real.sqrt Csq ≤ Real.sqrt Csq + 1 := le_add_of_nonneg_right zero_le_one
    calc
      Csq = Real.sqrt Csq ^ 2 := (Real.sq_sqrt hC).symm
      _ ≤ (Real.sqrt Csq + 1) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hRHS : 0 ≤ (Real.sqrt Csq + 1) * L :=
    mul_nonneg (add_nonneg (Real.sqrt_nonneg _) zero_le_one) hL
  have hFinalSq : x ^ 2 ≤ ((Real.sqrt Csq + 1) * L) ^ 2 := by
    rw [mul_pow]
    exact hsq.trans ((mul_le_mul_of_nonneg_left hSumSq hC).trans
      (mul_le_mul_of_nonneg_right hCsqLe (sq_nonneg L)))
  have hSqrt := Real.le_sqrt_of_sq_le hFinalSq
  rwa [Real.sqrt_sq hRHS] at hSqrt

end BasicHelpers

section PeriodicFourierCore

open KnotHolonomy.ProofExecution20261113.FourTorusExactFourierModeProjection
open KnotHolonomy.ProofExecution20261113.FourTorusPhysicalChartScalingAndFourier
open scoped ComplexConjugate

local instance fixedUnitCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Phys := EuclideanSpace ℝ (Fin 4)
private abbrev Mode := Fin 4 → ℤ
private abbrev FiberIdx := Fin 3 × Fin 4
private abbrev FiberVec := EuclideanSpace ℝ FiberIdx
private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev torusVolume : Measure Torus := volume
private abbrev ScalarLp := Lp ℂ 2 torusVolume
private abbrev VectorLp := Lp FiberVec 2 torusVolume
private abbrev FB : HilbertBasis Mode ℂ ScalarLp := UnitAddTorus.mFourierBasis

private abbrev physicalCoeff (r : FiberIdx) : VectorLp →L[ℝ] ScalarLp :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) r)).compLpL 2 torusVolume

private def insertFiber (r : FiberIdx) : ℂ →L[ℝ] FiberVec :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single r (1 : ℝ))).comp Complex.reCLM

private def insertCoeff (r : FiberIdx) : ScalarLp →L[ℝ] VectorLp :=
  (insertFiber r).compLpL 2 torusVolume

private theorem physicalCoeff_value (r : FiberIdx) (f : VectorLp) :
    physicalCoeff r f =ᵐ[torusVolume] fun p => ((WithLp.ofLp (f p) r : ℝ) : ℂ) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) r)).coeFn_compLpL f

private theorem physicalCoeff_real (r : FiberIdx) (f : VectorLp) :
    ∀ᵐ p ∂torusVolume, (physicalCoeff r f p).im = 0 := by
  filter_upwards [physicalCoeff_value r f] with p hp
  rw [hp, Complex.ofReal_im]

private theorem fc_eq_repr (f : VectorLp) (r : FiberIdx) (k : Mode) :
    UnitAddTorus.mFourierCoeff (fun z : Torus => (WithLp.ofLp (f z) r : ℂ)) k =
      FB.repr (physicalCoeff r f) k := by
  change _ = UnitAddTorus.mFourierBasis.repr (physicalCoeff r f) k
  rw [UnitAddTorus.mFourierBasis_repr]
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  filter_upwards [physicalCoeff_value r f] with z hz
  rw [hz]

private theorem insertFiber_coord (r s : FiberIdx) (z : ℂ) :
    WithLp.ofLp (insertFiber r z) s = if s = r then z.re else 0 := by
  change WithLp.ofLp (z.re • EuclideanSpace.single r (1 : ℝ)) s = _
  simp only [PiLp.smul_apply, PiLp.single_apply]
  split <;> simp

private theorem insert_value (r : FiberIdx) (g : ScalarLp) :
    insertCoeff r g =ᵐ[torusVolume] fun z => insertFiber r (g z) :=
  (insertFiber r).coeFn_compLpL g

private theorem coordinate_sum (s : FiberIdx) (a : FiberIdx → FiberVec) :
    WithLp.ofLp (∑ r : FiberIdx, a r) s = ∑ r : FiberIdx, WithLp.ofLp (a r) s :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) s) a Finset.univ

private theorem reconstruct_same_field (g : VectorLp) :
    (∑ s : FiberIdx, insertCoeff s (physicalCoeff s g)) = g := by
  have h (s : FiberIdx) : insertCoeff s (physicalCoeff s g) =ᵐ[torusVolume]
      fun z => insertFiber s ((WithLp.ofLp (g z) s : ℝ) : ℂ) := by
    filter_upwards [insert_value s (physicalCoeff s g), physicalCoeff_value s g] with z hi hc
    rw [hi, hc]
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun s : FiberIdx => insertCoeff s (physicalCoeff s g)),
    ae_all_iff.2 h] with z hSum hs
  apply PiLp.ext
  intro s
  change WithLp.ofLp ((∑ r : FiberIdx, insertCoeff r (physicalCoeff r g)) z) s = _
  rw [hSum]
  change WithLp.ofLp (∑ r : FiberIdx, insertCoeff r (physicalCoeff r g) z) s = _
  rw [coordinate_sum]
  simp only [hs, insertFiber_coord, Complex.ofReal_re, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private abbrev physicalPeriod : ℝ := 2 * Real.pi

private abbrev physicalRead (z : Torus) : Phys :=
  WithLp.toLp 2 (physicalPeriod •
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1)

private abbrev coordinateDir (i : Fin 4) : Phys := EuclideanSpace.single i (1 : ℝ)

private def frequency (i : Fin 4) (k : Mode) : ℂ := Complex.I * (k i : ℂ)

private def phaseForm (k : Mode) : Phys →L[ℝ] ℂ :=
  ∑ i : Fin 4, frequency i k • (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i))

private theorem phaseForm_apply (k : Mode) (x : Phys) :
    phaseForm k x = Complex.I * ∑ i : Fin 4, (k i : ℂ) * (WithLp.ofLp x i : ℂ) := by
  simp only [phaseForm, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (Complex.I * (k i : ℂ)) * (WithLp.ofLp x i : ℂ) =
    Complex.I * ((k i : ℂ) * (WithLp.ofLp x i : ℂ))
  ring

private theorem phaseForm_direction (k : Mode) (i : Fin 4) :
    phaseForm k (coordinateDir i) = frequency i k := by
  simp only [phaseForm, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  have hcoord (j : Fin 4) : EuclideanSpace.proj (𝕜 := ℝ) j (coordinateDir i) =
      if j = i then 1 else 0 := by simp [coordinateDir, PiLp.single_apply]
  simp only [hcoord, apply_ite (Complex.ofReal : ℝ → ℂ), Complex.ofReal_one, Complex.ofReal_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private def physicalCharacter (k : Mode) (x : Phys) : ℂ := Complex.exp (phaseForm k x)

private theorem physicalCharacter_smooth (k : Mode) : ContDiff ℝ ∞ (physicalCharacter k) :=
  ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp (phaseForm k).contDiff

private theorem physicalCharacter_derivative (k : Mode) (x : Phys) :
    HasFDerivAt (physicalCharacter k) (physicalCharacter k x • phaseForm k) x := by
  have h := ((Complex.hasDerivAt_exp (phaseForm k x)).hasFDerivAt.restrictScalars ℝ).comp x
    (phaseForm k).hasFDerivAt
  change HasFDerivAt (Complex.exp ∘ phaseForm k) _ x
  convert h using 1
  ext y
  change physicalCharacter k x * phaseForm k y = phaseForm k y * Complex.exp (phaseForm k x)
  exact mul_comm _ _

private def toUnitTorus (x : Phys) : Torus :=
  fun j => ((WithLp.ofLp x j / physicalPeriod : ℝ) : UnitAddCircle)

private theorem character_on_quotient (k : Mode) (x : Phys) :
    UnitAddTorus.mFourier k (toUnitTorus x) = physicalCharacter k x := by
  change (∏ i : Fin 4, fourier (k i) ((WithLp.ofLp x i / physicalPeriod : ℝ) : UnitAddCircle)) = _
  simp only [fourier_coe_apply, physicalCharacter, phaseForm_apply, ← Complex.exp_sum,
    Finset.mul_sum]
  apply congrArg Complex.exp
  apply Finset.sum_congr rfl
  intro i _
  unfold physicalPeriod
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

private theorem character_at_physical_read (k : Mode) (z : Torus) :
    physicalCharacter k (physicalRead z) = UnitAddTorus.mFourier k z := by
  have h := original_four_torus_physical_box_scaled_fourier_measure
  dsimp only at h
  have hz : toUnitTorus (physicalRead z) = z := (h.2.2.1 z).2
  rw [← character_on_quotient, hz]

private def modeBox (n : ℕ) : Finset Mode :=
  Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(n : ℤ)) (n : ℤ)

private theorem mem_modeBox (n : ℕ) (k : Mode) :
    k ∈ modeBox n ↔ ∀ i : Fin 4, (k i).natAbs ≤ n := by
  simp only [modeBox, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' (fun i => by omega)

private theorem neg_mem_modeBox (n : ℕ) (k : Mode) :
    -k ∈ modeBox n ↔ k ∈ modeBox n := by
  simp only [mem_modeBox, Pi.neg_apply, Int.natAbs_neg]

private def scalarCap (n : ℕ) (g : ScalarLp) : ScalarLp :=
  ∑ k ∈ modeBox n, FB.repr g k • FB k

private theorem scalarCap_coeff (n : ℕ) (g : ScalarLp) (k : Mode) :
    FB.repr (scalarCap n g) k = if k ∈ modeBox n then FB.repr g k else 0 := by
  obtain ⟨P, hP, hCoeff, _, _, _, _⟩ := original_four_torus_exact_fourier_cube_projection n
  have hCap : P g = scalarCap n g := by
    simpa only [scalarCap, modeBox, FB, UnitAddTorus.mFourierBasis_repr] using hP g
  simpa only [hCap, modeBox, FB, UnitAddTorus.mFourierBasis_repr] using hCoeff g k

private theorem scalarCap_tendsto (g : ScalarLp) :
    Tendsto (fun n => scalarCap n g) atTop (nhds g) := by
  have h : Tendsto modeBox atTop atTop := by
    apply tendsto_atTop.2
    intro s
    have hk (k : Mode) : ∀ᶠ n : ℕ in atTop, k ∈ modeBox n := by
      simp only [mem_modeBox]
      exact Filter.eventually_all.2 (fun i => eventually_ge_atTop (k i).natAbs)
    exact (s.eventually_all.2 fun k _ => hk k).mono fun _ hn => hn
  exact (FB.hasSum_repr g).comp h

private theorem scalarCap_value (n : ℕ) (g : ScalarLp) :
    scalarCap n g =ᵐ[torusVolume] fun z =>
      ∑ k ∈ modeBox n, FB.repr g k * UnitAddTorus.mFourier k z := by
  have h (k : Mode) : FB.repr g k • FB k =ᵐ[torusVolume] fun z =>
      FB.repr g k * UnitAddTorus.mFourier k z := by
    have hb : FB k =ᵐ[torusVolume] UnitAddTorus.mFourier k := by
      change UnitAddTorus.mFourierBasis k =ᵐ[torusVolume] UnitAddTorus.mFourier k
      rw [UnitAddTorus.coe_mFourierBasis]
      exact UnitAddTorus.coeFn_mFourierLp 2 k
    filter_upwards [Lp.coeFn_smul (FB.repr g k) (FB k), hb] with z hz hB
    rw [hz, Pi.smul_apply, hB, smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum (modeBox n) (fun k => FB.repr g k • FB k),
    (modeBox n).eventually_all.2 (fun k _ => h k)] with z hSum hz
  exact hSum.trans (Finset.sum_congr rfl hz)

private theorem real_coeff_neg (g : ScalarLp)
    (hg : ∀ᵐ z ∂torusVolume, (g z).im = 0) (k : Mode) :
    FB.repr g (-k) = conj (FB.repr g k) := by
  change UnitAddTorus.mFourierBasis.repr g (-k) = conj (UnitAddTorus.mFourierBasis.repr g k)
  simp only [UnitAddTorus.mFourierBasis_repr]
  unfold UnitAddTorus.mFourierCoeff
  rw [neg_neg, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [hg] with z hz
  change UnitAddTorus.mFourier k z * g z = conj (UnitAddTorus.mFourier (-k) z * g z)
  rw [map_mul, ← UnitAddTorus.mFourier_neg, neg_neg, RCLike.conj_eq_iff_im.2 hz]

private theorem scalarCap_real (n : ℕ) (g : ScalarLp)
    (hg : ∀ᵐ z ∂torusVolume, (g z).im = 0) :
    ∀ᵐ z ∂torusVolume, (scalarCap n g z).im = 0 := by
  filter_upwards [scalarCap_value n g] with z hz
  apply (RCLike.conj_eq_iff_im (K := ℂ)).1
  rw [hz, map_sum]
  simp_rw [map_mul, ← real_coeff_neg g hg, ← UnitAddTorus.mFourier_neg]
  refine Finset.sum_bij (fun k _ => -k) (fun k hk => (neg_mem_modeBox n k).2 hk) ?_ ?_ ?_
  · intro k _ j _ h
    exact neg_injective h
  · intro k hk
    exact ⟨-k, (neg_mem_modeBox n k).2 hk, neg_neg k⟩
  · intro k _
    rfl

private def physicalSeries (n : ℕ) (a : Mode → ℂ) (x : Phys) : ℂ :=
  ∑ k ∈ modeBox n, a k * physicalCharacter k x

private theorem physicalSeries_smooth (n : ℕ) (a : Mode → ℂ) :
    ContDiff ℝ ∞ (physicalSeries n a) :=
  ContDiff.sum fun k _ => contDiff_const.mul (physicalCharacter_smooth k)

private theorem physicalSeries_direction (n : ℕ) (a : Mode → ℂ) (x : Phys) (i : Fin 4) :
    fderiv ℝ (physicalSeries n a) x (coordinateDir i) =
      physicalSeries n (fun k => frequency i k * a k) x := by
  have h (k : Mode) : HasFDerivAt (fun y => a k * physicalCharacter k y)
      (a k • (physicalCharacter k x • phaseForm k)) x := by
    convert (physicalCharacter_derivative k x).const_smul (a k) using 1
  have hSum := (HasFDerivAt.fun_sum (u := modeBox n) (fun k _ => h k)).fderiv
  change fderiv ℝ (physicalSeries n a) x = _ at hSum
  rw [hSum, _root_.sum_apply]
  unfold physicalSeries
  apply Finset.sum_congr rfl
  intro k _
  rw [_root_.smul_apply, _root_.smul_apply, phaseForm_direction]
  change a k * (physicalCharacter k x * frequency i k) =
    (frequency i k * a k) * physicalCharacter k x
  ring

private def vectorCore (g : VectorLp) (n : ℕ) (x : Phys) : FiberVec :=
  WithLp.toLp 2 (fun r => (physicalSeries n (fun k => FB.repr (physicalCoeff r g) k) x).re)

private theorem vectorCore_smooth (g : VectorLp) (n : ℕ) :
    ContDiff ℝ ∞ (vectorCore g n) := by
  apply (contDiff_piLp 2).2
  intro r
  exact Complex.reCLM.contDiff.comp (physicalSeries_smooth n (fun k => FB.repr (physicalCoeff r g) k))

private theorem vectorCore_direction (g g' : VectorLp) (n : ℕ) (i : Fin 4)
    (h : ∀ (r : FiberIdx) (k : Mode), FB.repr (physicalCoeff r g') k =
      frequency i k * FB.repr (physicalCoeff r g) k) (x : Phys) :
    fderiv ℝ (vectorCore g n) x (coordinateDir i) = vectorCore g' n x := by
  apply PiLp.ext
  intro r
  let a : Mode → ℂ := fun k => FB.repr (physicalCoeff r g) k
  have hv := ((EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt.comp x
    ((vectorCore_smooth g n).differentiable (by simp) x).hasFDerivAt).fderiv
  have he := congrArg (fun A : Phys →L[ℝ] ℝ => A (coordinateDir i)) hv
  change fderiv ℝ (fun y => (physicalSeries n a y).re) x (coordinateDir i) =
    WithLp.ofLp (fderiv ℝ (vectorCore g n) x (coordinateDir i)) r at he
  change WithLp.ofLp (fderiv ℝ (vectorCore g n) x (coordinateDir i)) r =
    (physicalSeries n (fun k => FB.repr (physicalCoeff r g') k) x).re
  rw [← he]
  have hr := (Complex.reCLM.hasFDerivAt.comp x
    ((physicalSeries_smooth n a).differentiable (by simp) x).hasFDerivAt).fderiv
  have hf := congrArg (fun A : Phys →L[ℝ] ℝ => A (coordinateDir i)) hr
  change fderiv ℝ (fun y => (physicalSeries n a y).re) x (coordinateDir i) =
    (fderiv ℝ (physicalSeries n a) x (coordinateDir i)).re at hf
  rw [hf, physicalSeries_direction]
  simp_rw [h r]
  rfl

private theorem physicalSeries_at_read (n : ℕ) (g : ScalarLp) :
    scalarCap n g =ᵐ[torusVolume]
      fun z => physicalSeries n (fun k => FB.repr g k) (physicalRead z) := by
  simpa only [physicalSeries, character_at_physical_read] using scalarCap_value n g

private def vectorCap (g : VectorLp) (n : ℕ) : VectorLp :=
  ∑ r : FiberIdx, insertCoeff r (scalarCap n (physicalCoeff r g))

private theorem vectorCap_value (g : VectorLp) (n : ℕ) :
    vectorCap g n =ᵐ[torusVolume] fun z => vectorCore g n (physicalRead z) := by
  have h (r : FiberIdx) : insertCoeff r (scalarCap n (physicalCoeff r g)) =ᵐ[torusVolume]
      fun z => insertFiber r (physicalSeries n (fun k => FB.repr (physicalCoeff r g) k) (physicalRead z)) := by
    filter_upwards [insert_value r (scalarCap n (physicalCoeff r g)),
      physicalSeries_at_read n (physicalCoeff r g)] with z hi hc
    rw [hi, hc]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun r : FiberIdx => insertCoeff r (scalarCap n (physicalCoeff r g))),
    ae_all_iff.2 h] with z hSum hs
  apply PiLp.ext
  intro s
  change WithLp.ofLp ((∑ r : FiberIdx, insertCoeff r (scalarCap n (physicalCoeff r g))) z) s = _
  rw [hSum]
  change WithLp.ofLp (∑ r : FiberIdx, insertCoeff r (scalarCap n (physicalCoeff r g)) z) s =
    (physicalSeries n (fun k => FB.repr (physicalCoeff s g) k) (physicalRead z)).re
  rw [coordinate_sum]
  simp only [hs, insertFiber_coord, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem vectorCap_coefficient (g : VectorLp) (n : ℕ) (r : FiberIdx) :
    physicalCoeff r (vectorCap g n) = scalarCap n (physicalCoeff r g) := by
  apply Lp.ext
  filter_upwards [physicalCoeff_value r (vectorCap g n), vectorCap_value g n,
    physicalSeries_at_read n (physicalCoeff r g),
    scalarCap_real n (physicalCoeff r g) (physicalCoeff_real r g)] with z hRead hv hCap hRe
  rw [hRead, hv]
  change ((physicalSeries n (fun k => FB.repr (physicalCoeff r g) k) (physicalRead z)).re : ℂ) = _
  rw [← hCap]
  simpa only [hRe, Complex.ofReal_zero, zero_mul, add_zero] using
    Complex.re_add_im (scalarCap n (physicalCoeff r g) z)

private theorem vectorCap_tendsto (g : VectorLp) :
    Tendsto (vectorCap g) atTop (nhds g) := by
  have h (r : FiberIdx) : Tendsto (fun n => insertCoeff r (scalarCap n (physicalCoeff r g)))
      atTop (nhds (insertCoeff r (physicalCoeff r g))) :=
    ((insertCoeff r).continuous.tendsto _).comp (scalarCap_tendsto (physicalCoeff r g))
  have hSum := tendsto_finsetSum (s := (Finset.univ : Finset FiberIdx)) (fun r _ => h r)
  rw [reconstruct_same_field g] at hSum
  exact hSum

private theorem fourier_approx_S1
    (S1 : Submodule ℝ (PiLp 2 (fun _ : Option (Fin 4) => VectorLp)))
    (hS1 : ∀ u : PiLp 2 (fun _ : Option (Fin 4) => VectorLp), u ∈ S1 ↔
      ∀ (r : FiberIdx) (j : Fin 4) (k : Mode),
        UnitAddTorus.mFourierCoeff (fun z : Torus => (WithLp.ofLp (WithLp.ofLp u (some j) z) r : ℂ)) k =
          frequency j k *
            UnitAddTorus.mFourierCoeff (fun z : Torus => (WithLp.ofLp (WithLp.ofLp u none z) r : ℂ)) k)
    (J : S1 →L[ℝ] VectorLp)
    (hJ : ∀ u : S1, J u = WithLp.ofLp (u : PiLp 2 (fun _ : Option (Fin 4) => VectorLp)) none)
    (u : S1) :
    ∃ (f : ℕ → Phys → FiberVec) (un : ℕ → S1),
      (∀ n, ContDiff ℝ ∞ (f n)) ∧
      (∀ n, (fun z : Torus => J (un n) z) =ᵐ[torusVolume] fun z => f n (physicalRead z)) ∧
      (∀ n (j : Fin 4),
        (fun z : Torus => WithLp.ofLp (un n : PiLp 2 (fun _ : Option (Fin 4) => VectorLp)) (some j) z) =ᵐ[torusVolume]
          fun z => fderiv ℝ (f n) (physicalRead z) (coordinateDir j)) ∧
      Tendsto un atTop (nhds u) := by
  let u0 : VectorLp := WithLp.ofLp (u : PiLp 2 (fun _ : Option (Fin 4) => VectorLp)) none
  let u1 : Fin 4 → VectorLp := fun j => WithLp.ofLp (u : PiLp 2 (fun _ : Option (Fin 4) => VectorLp)) (some j)
  have hJet : ∀ (r : FiberIdx) (j : Fin 4) (k : Mode),
      FB.repr (physicalCoeff r (u1 j)) k = frequency j k * FB.repr (physicalCoeff r u0) k := by
    intro r j k
    have h0 := (hS1 u.1).mp u.2 r j k
    rwa [fc_eq_repr, fc_eq_repr] at h0
  let wn : ℕ → PiLp 2 (fun _ : Option (Fin 4) => VectorLp) := fun n =>
    WithLp.toLp 2 (fun o : Option (Fin 4) =>
      vectorCap (WithLp.ofLp (u : PiLp 2 (fun _ : Option (Fin 4) => VectorLp)) o) n)
  have hwnMem (n : ℕ) : wn n ∈ S1 := by
    refine (hS1 (wn n)).mpr fun r j k => ?_
    rw [fc_eq_repr, fc_eq_repr]
    change FB.repr (physicalCoeff r (vectorCap (u1 j) n)) k =
      frequency j k * FB.repr (physicalCoeff r (vectorCap u0 n)) k
    rw [vectorCap_coefficient, vectorCap_coefficient, scalarCap_coeff, scalarCap_coeff]
    by_cases hk : k ∈ modeBox n
    · rw [ite_eq_left hk, ite_eq_left hk, hJet r j k]
    · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
  let un : ℕ → S1 := fun n => ⟨wn n, hwnMem n⟩
  refine ⟨vectorCore u0, un, fun n => vectorCore_smooth u0 n, ?_, ?_, ?_⟩
  · intro n
    rw [hJ (un n)]
    exact vectorCap_value u0 n
  · intro n j
    filter_upwards [vectorCap_value (u1 j) n] with z hz
    rw [hz, vectorCore_direction u0 (u1 j) n j (fun r k => hJet r j k)]
  · rw [tendsto_subtype_rng]
    have hPi : Tendsto (fun n (o : Option (Fin 4)) =>
        vectorCap (WithLp.ofLp (u : PiLp 2 (fun _ : Option (Fin 4) => VectorLp)) o) n)
        atTop (nhds (fun o : Option (Fin 4) =>
          WithLp.ofLp (u : PiLp 2 (fun _ : Option (Fin 4) => VectorLp)) o)) :=
      tendsto_pi_nhds.2 fun o => vectorCap_tendsto _
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp hPi

end PeriodicFourierCore

section OrderedGramHelpers

variable {X E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem positive_invertible [FiniteDimensional ℝ E] (A : E →L[ℝ] E)
    (hA : ∀ v : E, v ≠ 0 → 0 < inner ℝ (A v) v) : A.IsInvertible := by
  have hinj : Function.Injective A.toLinearMap := by
    intro v w hv
    by_contra hn
    have hp := hA (v - w) (sub_ne_zero.mpr hn)
    change A v = A w at hv
    rw [map_sub, hv, sub_self, inner_zero_left] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  let e := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj))
  exact ⟨e, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

private def direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : Fin 4 → X) (i : Fin 4) (f : X → F) (x : X) : F :=
  fderiv ℝ f x (d i)

omit [CompleteSpace E] in
private theorem smooth_ordered (d : Fin 4 → X) {U : Set X} (hU : IsOpen U)
    {A : X → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A U) (w : List (Fin 4)) :
    ContDiffOn ℝ ∞ (w.foldr (direction d) A) U := by
  induction w with
  | nil => exact hA
  | cons i w hw =>
    exact (hw.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private def adjointL : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  (ContinuousLinearMap.adjoint :
    (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem adjoint_test (d : Fin 4 → X) (i : Fin 4) {U O : Set X}
    (hU : IsOpen U) (hOU : O ⊆ U) {B : X → E →L[ℝ] E}
    (hB : ContDiffOn ℝ ∞ B U) {v : X → E}
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hvo : tsupport v ⊆ O) :
    let t := fun x => (B x).adjoint (v x);
    ContDiff ℝ ∞ t ∧ HasCompactSupport t ∧ tsupport t ⊆ O ∧
      ∀ x ∈ O, direction d i t x =
        (direction d i B x).adjoint (v x) + (B x).adjoint (direction d i v x) := by
  let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := adjointL
  let t := fun x => L (B x) (v x)
  change ContDiff ℝ ∞ t ∧ HasCompactSupport t ∧ tsupport t ⊆ O ∧ _
  have hsub : tsupport t ⊆ tsupport v := by
    apply closure_mono
    intro x hx
    change t x ≠ 0 at hx
    change v x ≠ 0
    intro h
    exact hx (by simp [t, h])
  refine ⟨?_, hvc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hvo, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact (L.contDiff.contDiffAt.comp x (hB.contDiffAt (hU.mem_nhds hx))).clm_apply
        hv.contDiffAt
    · have hx' : x ∈ (tsupport v)ᶜ := fun h => hx (hOU (hvo h))
      apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hx'] with a ha
      simp [t, image_eq_zero_of_notMem_tsupport ha]
  · intro x hx
    have hb : DifferentiableAt ℝ B x :=
      (hB.contDiffAt (hU.mem_nhds (hOU hx))).differentiableAt (by simp)
    have hv' : DifferentiableAt ℝ v x := hv.differentiable (by simp) x
    have hl := L.hasFDerivAt.comp x hb.hasFDerivAt
    have ht := hl.clm_apply hv'.hasFDerivAt
    change fderiv ℝ t x (d i) = L (fderiv ℝ B x (d i)) (v x) + L (B x) (fderiv ℝ v x (d i))
    rw [show fderiv ℝ t x = _ from ht.fderiv]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    exact add_comm _ _

private def selected (word : List (Fin 4)) (mask : Fin word.length → Bool)
    (flag : Bool) : List (Fin 4) :=
  ((word.zip (List.ofFn mask)).filter (fun ia => ia.2 == flag)).map Prod.fst

private theorem selected_length (w : List (Fin 4)) (m : Fin w.length → Bool) (b : Bool) :
    (selected w m b).length ≤ w.length := by
  rw [selected, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp [List.length_zip])

private theorem selected_cons (i : Fin 4) (w : List (Fin 4))
    (m : Fin w.length → Bool) (b flag : Bool) :
    selected (i :: w) (Fin.cons b m) flag =
      if b = flag then i :: selected w m flag else selected w m flag := by
  cases b <;> cases flag <;> simp [selected, List.ofFn_succ]

private theorem sum_mask_cons {F : Type*} [AddCommMonoid F] (n : ℕ)
    (f : (Fin (n + 1) → Bool) → F) :
    ∑ m, f m = (∑ m : Fin n → Bool, f (Fin.cons true m)) +
      ∑ m : Fin n → Bool, f (Fin.cons false m) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  calc
    ∑ m, f m = ∑ p : Bool × (Fin n → Bool), f (e p) :=
      (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [Fintype.univ_bool, e, Fin.consEquiv]

private abbrev BoundedWords (r : ℕ) := Σ k : Fin (r + 1), Fin k.val → Fin 4

private theorem word_in_range {r : ℕ} (w : List (Fin 4)) (hw : w.length ≤ r) :
    ∃ a : BoundedWords r, List.ofFn a.2 = w :=
  ⟨⟨⟨w.length, by omega⟩, w.get⟩, List.ofFn_get w⟩

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [NormedSpace ℝ X] [CompleteSpace E] in
private theorem bounded_multiplication (μ : Measure X) {O : Set X}
    (hO : MeasurableSet O) (A : X → E →L[ℝ] E) (hA : ContinuousOn A O)
    (b : ℝ) (hbound : ∀ x ∈ O, ‖A x‖ ≤ b) :
    ∃ M : Lp E 2 (μ.restrict O) →L[ℝ] Lp E 2 (μ.restrict O),
      (∀ z : Lp E 2 (μ.restrict O), (fun x : X => M z x) =ᵐ[μ.restrict O]
        fun x => A x (z x)) ∧
      ∀ z, ‖M z‖ ≤ b * ‖z‖ := by
  have hpt (z : Lp E 2 (μ.restrict O)) :
      ∀ᵐ x ∂μ.restrict O, ‖A x (z x)‖ ≤ b * ‖z x‖ := by
    filter_upwards [self_mem_ae_restrict (μ := μ) hO] with x hx
    exact ((A x).le_opNorm (z x)).trans
      (mul_le_mul_of_nonneg_right (hbound x hx) (norm_nonneg _))
  have hm (z : Lp E 2 (μ.restrict O)) :
      MemLp (fun x => A x (z x)) 2 (μ.restrict O) :=
    (Lp.memLp z).of_le_mul
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hA.aestronglyMeasurable hO).prodMk (Lp.aestronglyMeasurable z)))
      (hpt z)
  let m : Lp E 2 (μ.restrict O) →ₗ[ℝ] Lp E 2 (μ.restrict O) :=
    { toFun := fun z => (hm z).toLp _
      map_add' := by
        intro z w
        apply Lp.ext
        filter_upwards [(hm (z + w)).coeFn_toLp, (hm z).coeFn_toLp, (hm w).coeFn_toLp,
          Lp.coeFn_add z w, Lp.coeFn_add ((hm z).toLp _) ((hm w).toLp _)] with x hzw hz hw h1 h2
        simpa only [Pi.add_apply] using
          (show (hm (z + w)).toLp _ x = (((hm z).toLp _) + ((hm w).toLp _)) x by
            rw [hzw, h2, Pi.add_apply, hz, hw, h1, Pi.add_apply, map_add])
      map_smul' := by
        intro c z
        apply Lp.ext
        filter_upwards [(hm (c • z)).coeFn_toLp, (hm z).coeFn_toLp, Lp.coeFn_smul c z,
          Lp.coeFn_smul c ((hm z).toLp _)] with x hcz hz h1 h2
        change (hm (c • z)).toLp _ x = (c • (hm z).toLp _) x
        rw [hcz, h2, Pi.smul_apply, hz, h1, Pi.smul_apply, map_smul] }
  have hnorm (z : Lp E 2 (μ.restrict O)) : ‖m z‖ ≤ b * ‖z‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(hm z).coeFn_toLp, hpt z] with x hx hb
    change ‖(hm z).toLp _ x‖ ≤ b * ‖z x‖
    rwa [hx]
  exact ⟨m.mkContinuous b hnorm, fun z => (hm z).coeFn_toLp, hnorm⟩

omit [NormedSpace ℝ X] [CompleteSpace E] in
private theorem multiplication_on_window (μ : Measure X) {U O : Set X} (hO : IsOpen O)
    (hc : IsCompact (closure O)) (hOU : closure O ⊆ U) {A : X → E →L[ℝ] E}
    (hA : ContinuousOn A U) :
    ∃ (b : ℝ) (M : Lp E 2 (μ.restrict O) →L[ℝ] Lp E 2 (μ.restrict O)),
      0 ≤ b ∧
      (∀ z : Lp E 2 (μ.restrict O), (fun x : X => M z x) =ᵐ[μ.restrict O]
        fun x => A x (z x)) ∧
      ∀ z, ‖M z‖ ≤ b * ‖z‖ := by
  obtain ⟨b, hb⟩ := hc.exists_bound_of_continuousOn (hA.mono hOU)
  obtain ⟨M, hm, hnorm⟩ := bounded_multiplication μ hO.measurableSet A
    (hA.mono (subset_closure.trans hOU)) (max b 0) fun x hx =>
      (hb x (subset_closure hx)).trans (le_max_left _ _)
  exact ⟨max b 0, M, le_max_right _ _, hm, hnorm⟩

omit [NormedSpace ℝ X] [CompleteSpace E] [SecondCountableTopology X] in
private theorem multiplication_composition {μ : Measure X} {O : Set X} (hO : IsOpen O)
    {A B : X → E →L[ℝ] E} (hAB : ∀ x ∈ O, (A x).comp (B x) = ContinuousLinearMap.id ℝ E)
    {M N : Lp E 2 (μ.restrict O) →L[ℝ] Lp E 2 (μ.restrict O)}
    (hM : ∀ z : Lp E 2 (μ.restrict O), (fun x : X => M z x) =ᵐ[μ.restrict O]
      fun x => A x (z x))
    (hN : ∀ z : Lp E 2 (μ.restrict O), (fun x : X => N z x) =ᵐ[μ.restrict O]
      fun x => B x (z x)) :
    M.comp N = ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict O)) := by
  ext z : 1
  apply Lp.ext
  change (fun x : X => M (N z) x) =ᵐ[μ.restrict O] z
  filter_upwards [hM (N z), hN z, self_mem_ae_restrict (μ := μ) hO.measurableSet]
    with x hmx hnx hx
  rw [hmx, hnx]
  exact DFunLike.congr_fun (hAB x hx) (z x)

private def pairing (μ : Measure X) (z : Lp E 2 μ) (v : X → E) : ℝ :=
  ∫ x : X, inner ℝ (z x) (v x) ∂μ

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] in
private theorem pairing_toLp {μ : Measure X} (z : Lp E 2 μ) {v : X → E}
    (hv : MemLp v 2 μ) : pairing μ z v = inner ℝ z (hv.toLp v) := by
  rw [pairing, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] in
private theorem pairing_integrable {μ : Measure X} (z : Lp E 2 μ) {v : X → E}
    (hv : MemLp v 2 μ) : Integrable (fun x => inner ℝ (z x) (v x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) z (hv.toLp v)).congr ?_
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] in
private theorem pairing_sum {μ : Measure X} {ι : Type*} (s : Finset ι)
    (z : ι → Lp E 2 μ) {v : X → E} (hv : MemLp v 2 μ) :
    pairing μ (∑ j ∈ s, z j) v = ∑ j ∈ s, pairing μ (z j) v := by
  simp only [pairing_toLp _ hv, sum_inner]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X] in
private theorem pairing_multiply {μ : Measure X} {A : X → E →L[ℝ] E}
    {y z : Lp E 2 μ} (hy : (fun x : X => y x) =ᵐ[μ] fun x => A x (z x))
    (v : X → E) : pairing μ y v = pairing μ z (fun x => (A x).adjoint (v x)) := by
  unfold pairing
  apply integral_congr_ae
  filter_upwards [hy] with x hx
  rw [hx, (A x).adjoint_inner_right]

private def weakJets (d : Fin 4 → X) (μ : Measure X) (O : Set X)
    (r : ℕ) (z : List (Fin 4) → Lp E 2 μ) : Prop :=
  ∀ (word : List (Fin 4)) (i : Fin 4), word.length < r →
    ∀ v : X → E, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
      pairing μ (z (i :: word)) v = -pairing μ (z word) (direction d i v)

omit [SecondCountableTopology X] in
private theorem weak_leibniz_step (d : Fin 4 → X) (i : Fin 4) (μ : Measure X)
    {U O : Set X} (hU : IsOpen U) (hO : IsOpen O) (hOU : O ⊆ U)
    [IsFiniteMeasureOnCompacts (μ.restrict O)]
    {B : X → E →L[ℝ] E} (hB : ContDiffOn ℝ ∞ B U)
    {z zi p pi pd : Lp E 2 (μ.restrict O)}
    (hp : (fun x : X => p x) =ᵐ[μ.restrict O] fun x => B x (z x))
    (hpi : (fun x : X => pi x) =ᵐ[μ.restrict O] fun x => B x (zi x))
    (hpd : (fun x : X => pd x) =ᵐ[μ.restrict O] fun x => direction d i B x (z x))
    (hw : ∀ v : X → E, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
      pairing (μ.restrict O) zi v = -pairing (μ.restrict O) z (direction d i v))
    {v : X → E} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hvo : tsupport v ⊆ O) :
    pairing (μ.restrict O) pi v + pairing (μ.restrict O) pd v =
      -pairing (μ.restrict O) p (direction d i v) := by
  let t := fun x => (B x).adjoint (v x)
  have ht : ContDiff ℝ ∞ t ∧ HasCompactSupport t ∧ tsupport t ⊆ O ∧
      ∀ x ∈ O, direction d i t x =
        (direction d i B x).adjoint (v x) + (B x).adjoint (direction d i v x) :=
    adjoint_test d i hU hOU hB hv hvc hvo
  have hv2 : MemLp v 2 (μ.restrict O) := hv.continuous.memLp_of_hasCompactSupport hvc
  have hdv2 : MemLp (direction d i v) 2 (μ.restrict O) :=
    ((hv.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (HasCompactSupport.fderiv_apply ℝ hvc (d i))
  have he : pairing (μ.restrict O) z (direction d i t) =
      pairing (μ.restrict O) pd v + pairing (μ.restrict O) p (direction d i v) := by
    unfold pairing
    rw [← integral_add (pairing_integrable pd hv2) (pairing_integrable p hdv2)]
    apply integral_congr_ae
    filter_upwards [hpd, hp, self_mem_ae_restrict (μ := μ) hO.measurableSet] with x hdx hpx hx
    rw [ht.2.2.2 x hx, inner_add_right, hdx, hpx,
      (direction d i B x).adjoint_inner_right, (B x).adjoint_inner_right]
  rw [pairing_multiply hpi v, hw t ht.1 ht.2.1 ht.2.2.1, he]
  ring

private theorem ordered_multiplication (d : Fin 4 → X) (μ : Measure X)
    {U O : Set X} (hU : IsOpen U) (hO : IsOpen O)
    (hc : IsCompact (closure O)) (hOU : closure O ⊆ U)
    [IsFiniteMeasureOnCompacts (μ.restrict O)]
    {A : X → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A U)
    {M : Lp E 2 (μ.restrict O) →L[ℝ] Lp E 2 (μ.restrict O)}
    (hM : ∀ z : Lp E 2 (μ.restrict O), (fun x : X => M z x) =ᵐ[μ.restrict O]
      fun x => A x (z x)) (r : ℕ) :
    ∃ D > (0 : ℝ), ∀ jets : List (Fin 4) → Lp E 2 (μ.restrict O),
      weakJets d (μ.restrict O) O r jets →
      ∃ moved : List (Fin 4) → Lp E 2 (μ.restrict O),
        weakJets d (μ.restrict O) O r moved ∧ moved [] = M (jets []) ∧
        (∀ word, word.length ≤ r → ‖moved word‖ ^ 2 ≤
          D * ∑ a : BoundedWords r, ‖jets (List.ofFn a.2)‖ ^ 2) ∧
        ∀ K : Set X,
          (∀ word, word.length ≤ r → ∀ᵐ x : X ∂μ.restrict O, x ∉ K → jets word x = 0) →
            ∀ word, word.length ≤ r → ∀ᵐ x : X ∂μ.restrict O, x ∉ K → moved word x = 0 := by
  classical
  let B := fun w : List (Fin 4) => w.foldr (direction d) A
  have hs (w : List (Fin 4)) : ContDiffOn ℝ ∞ (B w) U := smooth_ordered d hU hA w
  have hex (w : List (Fin 4)) : ∃ (b : ℝ) (P : Lp E 2 (μ.restrict O) →L[ℝ] Lp E 2 (μ.restrict O)),
      0 ≤ b ∧
      (∀ z : Lp E 2 (μ.restrict O), (fun x : X => P z x) =ᵐ[μ.restrict O] fun x => B w x (z x)) ∧
      ∀ z, ‖P z‖ ≤ b * ‖z‖ :=
    multiplication_on_window μ hO hc hOU (hs w).continuousOn
  choose b P hb0 hP hPn using hex
  let bound : ℝ := 1 + ∑ a : BoundedWords r, b (List.ofFn a.2)
  have hb : 0 < bound :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun a _ => hb0 (List.ofFn a.2))
  have hbP (w : List (Fin 4)) (hw : w.length ≤ r) : b w ≤ bound := by
    obtain ⟨a, ha⟩ := word_in_range w hw
    rw [← ha]
    exact (Finset.single_le_sum (f := fun a : BoundedWords r => b (List.ofFn a.2))
      (fun a _ => hb0 (List.ofFn a.2)) (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨((2 : ℝ) ^ r * bound) ^ 2, sq_pos_of_pos (mul_pos (by positivity) hb), ?_⟩
  intro jets hw
  let term := fun (w : List (Fin 4)) (m : Fin w.length → Bool) =>
    P (selected w m true) (jets (selected w m false))
  let moved : List (Fin 4) → Lp E 2 (μ.restrict O) := fun w => ∑ m : Fin w.length → Bool, term w m
  have hpoint (w : List (Fin 4)) : (fun x : X => moved w x) =ᵐ[μ.restrict O]
      fun x => ∑ m : Fin w.length → Bool, B (selected w m true) x (jets (selected w m false) x) := by
    have hm : ∀ᵐ x ∂μ.restrict O, ∀ m : Fin w.length → Bool,
        term w m x = B (selected w m true) x (jets (selected w m false) x) :=
      ae_all_iff.mpr fun m => hP _ _
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (term w), hm] with x hsum hmx
    change ((∑ m : Fin w.length → Bool, term w m) : Lp E 2 (μ.restrict O)) x = _
    rw [hsum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun m _ => hmx m
  refine ⟨moved, ?_, ?_, ?_, ?_⟩
  · intro w i hwi v hv hvc hvo
    have hv2 : MemLp v 2 (μ.restrict O) := hv.continuous.memLp_of_hasCompactSupport hvc
    have hdv2 : MemLp (direction d i v) 2 (μ.restrict O) :=
      ((hv.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (HasCompactSupport.fderiv_apply ℝ hvc (d i))
    have hsplit : moved (i :: w) =
        (∑ m : Fin w.length → Bool,
          P (i :: selected w m true) (jets (selected w m false))) +
        ∑ m : Fin w.length → Bool,
          P (selected w m true) (jets (i :: selected w m false)) := by
      dsimp only [moved, term, List.length_cons]
      rw [sum_mask_cons]
      simp only [selected_cons, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true]
    rw [hsplit]
    simp only [pairing_toLp _ hv2, inner_add_left, sum_inner]
    simp only [← pairing_toLp _ hv2]
    change _ = -pairing (μ.restrict O) (∑ m : Fin w.length → Bool, term w m) (direction d i v)
    rw [pairing_sum _ _ hdv2, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    have hshort := (selected_length w m false).trans_lt hwi
    have hh := weak_leibniz_step d i μ hU hO (subset_closure.trans hOU)
      (hs (selected w m true))
      (hP (selected w m true) (jets (selected w m false)))
      (hP (selected w m true) (jets (i :: selected w m false)))
      (hP (i :: selected w m true) (jets (selected w m false)))
      (hw (selected w m false) i hshort) hv hvc hvo
    exact (add_comm _ _).trans hh
  · apply Lp.ext
    filter_upwards [hpoint [], hM (jets [])] with x hx hm
    rw [hx, hm]
    simp [selected, B]
  · intro w hwr
    let S : ℝ := ∑ a : BoundedWords r, ‖jets (List.ofFn a.2)‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hjet (l : List (Fin 4)) (hl : l.length ≤ r) : ‖jets l‖ ≤ Real.sqrt S := by
      obtain ⟨a, ha⟩ := word_in_range l hl
      rw [← ha]
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
        (f := fun a : BoundedWords r => ‖jets (List.ofFn a.2)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
    have hterm (m : Fin w.length → Bool) : ‖term w m‖ ≤ bound * Real.sqrt S :=
      (hPn (selected w m true) _).trans
        (mul_le_mul (hbP _ ((selected_length w m true).trans hwr))
          (hjet _ ((selected_length w m false).trans hwr)) (norm_nonneg _) hb.le)
    have hcount : (Fintype.card (Fin w.length → Bool) : ℝ) ≤ (2 : ℝ) ^ r := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hwr
    have hn : ‖moved w‖ ≤ (2 : ℝ) ^ r * bound * Real.sqrt S := by
      calc
        ‖moved w‖ ≤ ∑ m : Fin w.length → Bool, ‖term w m‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _ : Fin w.length → Bool, bound * Real.sqrt S :=
          Finset.sum_le_sum fun m _ => hterm m
        _ = (Fintype.card (Fin w.length → Bool) : ℝ) * (bound * Real.sqrt S) := by simp
        _ ≤ (2 : ℝ) ^ r * (bound * Real.sqrt S) :=
          mul_le_mul_of_nonneg_right hcount (mul_nonneg hb.le (Real.sqrt_nonneg _))
        _ = _ := (mul_assoc _ _ _).symm
    calc
      ‖moved w‖ ^ 2 ≤ ((2 : ℝ) ^ r * bound * Real.sqrt S) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = ((2 : ℝ) ^ r * bound) ^ 2 * S := by rw [mul_pow, Real.sq_sqrt hS]
  · intro K hK w hwr
    have hm : ∀ᵐ x ∂μ.restrict O, ∀ m : Fin w.length → Bool,
        x ∉ K → jets (selected w m false) x = 0 :=
      ae_all_iff.mpr fun m => hK _ ((selected_length w m false).trans hwr)
    filter_upwards [hpoint w, hm] with x hx hk hxK
    rw [hx]
    exact Finset.sum_eq_zero fun m _ => by rw [hk m hxK, map_zero]

private theorem pointwise_inverse_of_left_inverse [FiniteDimensional ℝ E] (μ : Measure X)
    {U O : Set X} (hU : IsOpen U) (hO : IsOpen O)
    (hc : IsCompact (closure O)) (hOU : closure O ⊆ U)
    {A : X → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A U)
    (hpos : ∀ x ∈ U, ∀ v : E, v ≠ 0 → 0 < inner ℝ (A x v) v)
    {M N : Lp E 2 (μ.restrict O) →L[ℝ] Lp E 2 (μ.restrict O)}
    (hM : ∀ z : Lp E 2 (μ.restrict O), (fun x : X => M z x) =ᵐ[μ.restrict O] fun x => A x (z x))
    (hNM : N.comp M = ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict O))) :
    ∃ inv : X → E →L[ℝ] E, ContDiffOn ℝ ∞ inv U ∧
      ∀ z : Lp E 2 (μ.restrict O), (fun x : X => N z x) =ᵐ[μ.restrict O] fun x => inv x (z x) := by
  let inv : X → E →L[ℝ] E := fun x => (A x).inverse
  have hI (x : X) (hx : x ∈ U) : (A x).IsInvertible := positive_invertible (A x) (hpos x hx)
  have hInv : ContDiffOn ℝ ∞ inv U := by
    intro x hx
    exact ((hI x hx).contDiffAt_map_inverse.comp x
      (hA.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt
  have hR (x : X) (hx : x ∈ U) : (A x).comp (inv x) = ContinuousLinearMap.id ℝ E :=
    (hI x hx).self_comp_inverse
  obtain ⟨_, N', _, hN', _⟩ := multiplication_on_window μ hO hc hOU hInv.continuousOn
  have hMN' : M.comp N' = ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict O)) :=
    multiplication_composition hO (fun x hx => hR x ((subset_closure.trans hOU) hx)) hM hN'
  have hEq : N' = N := by
    calc
      N' = (ContinuousLinearMap.id ℝ _).comp N' := (ContinuousLinearMap.id_comp _).symm
      _ = (N.comp M).comp N' := by rw [hNM]
      _ = N.comp (M.comp N') := ContinuousLinearMap.comp_assoc _ _ _
      _ = N.comp (ContinuousLinearMap.id ℝ _) := by rw [hMN']
      _ = N := ContinuousLinearMap.comp_id _
  exact ⟨inv, hInv, hEq ▸ hN'⟩

end OrderedGramHelpers

section AdjointPeriodicHelpers

local instance fixedUnitCircleMeasureAdjoint : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private theorem adjoint_of_periodic
    {U O : Set (EuclideanSpace ℝ (Fin 4))}
    (hO : IsOpen O) (hOU : O ⊆ U)
    (hOHaar : O ⊆ {x : EuclideanSpace ℝ (Fin 4) | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi})
    {θ : EuclideanSpace ℝ (Fin 4) → ℝ} (hθOne : closure O ⊆ interior {x | θ x = 1})
    {Aper : Fin 4 → EuclideanSpace ℝ (Fin 4) → (EuclideanSpace ℝ (Fin 3 × Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 4))}
    {Bper : EuclideanSpace ℝ (Fin 4) → (EuclideanSpace ℝ (Fin 3 × Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 4))}
    (hAper : ∀ j, ContDiff ℝ ∞ (Aper j)) (hBper : ContDiff ℝ ∞ Bper)
    (hRead : MeasurePreserving
      (fun z : UnitAddTorus (Fin 4) =>
        (WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
          (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : EuclideanSpace ℝ (Fin 4)))
      (volume : Measure (UnitAddTorus (Fin 4)))
      (ENNReal.ofReal (((2 * Real.pi) ^ 4)⁻¹) •
        (volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict
          {x : EuclideanSpace ℝ (Fin 4) | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi}))
    {S1 : Submodule ℝ (PiLp 2 (fun _ : Option (Fin 4) => Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4)))))}
    {J P Pstar : S1 →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4)))}
    (hP : ∀ u : S1, (fun z => P u z) =ᵐ[(volume : Measure (UnitAddTorus (Fin 4)))] fun z =>
      (∑ j : Fin 4, Aper j
        ((WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
          (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : EuclideanSpace ℝ (Fin 4)))
        (WithLp.ofLp (u : PiLp 2 (fun _ : Option (Fin 4) => Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4))))) (some j) z)) +
        Bper
          ((WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
            (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : EuclideanSpace ℝ (Fin 4)))
          (J u z))
    (hCore : ∀ f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3 × Fin 4),
      ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ interior {x | θ x = 1} ∩ U →
      ∃ u : S1,
        (fun z => J u z) =ᵐ[(volume : Measure (UnitAddTorus (Fin 4)))]
          (fun z => f (WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
            (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1))) ∧
        (∀ j : Fin 4,
          (fun z => WithLp.ofLp (u : PiLp 2 (fun _ : Option (Fin 4) => Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4))))) (some j) z) =ᵐ[(volume : Measure (UnitAddTorus (Fin 4)))]
            fun z => fderiv ℝ f (WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
              (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1)) (EuclideanSpace.single j (1 : ℝ))))
    (hGraph2 : ∀ u f : Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4))),
      (∀ v : S1, inner ℝ u (P v) = inner ℝ f (J v)) ↔ ∃ x : S1, J x = u ∧ Pstar x = f)
    {periodize : Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4)))}
    (hPeriodize : ∀ u, (fun z => periodize u z) =ᵐ[(volume : Measure (UnitAddTorus (Fin 4)))]
      fun z => O.indicator (fun x => u x)
        (WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
          (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1)))
    (hNorm : ∀ u, ‖periodize u‖ ^ 2 = (((2 * Real.pi) ^ 4)⁻¹) * ‖u‖ ^ 2)
    {Ms Mt : Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O)}
    {Adj : Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O) →
      Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O) → Prop}
    (hAdjIff : ∀ y z, Adj y z ↔
      ∀ v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3 × Fin 4),
        (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
        (∫ x, inner ℝ ((∑ j : Fin 4, Aper j x (fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)))) +
          Bper x (v x)) (Mt y x) ∂((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O)) =
          ∫ x, inner ℝ (v x) (Ms z x) ∂((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O))
    {y z : Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O)}
    (hPer : ∃ v : S1, J v = periodize (Mt y) ∧ Pstar v = periodize (Ms z)) :
    Adj y z := by
  let flat := (volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O
  let d : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun j => EuclideanSpace.single j (1 : ℝ)
  let readBox : UnitAddTorus (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun z =>
    WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
      (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1)
  have hTestPer : ∀ u : S1, inner ℝ (periodize (Mt y)) (P u) = inner ℝ (periodize (Ms z)) (J u) :=
    (hGraph2 (periodize (Mt y)) (periodize (Ms z))).mpr hPer
  refine (hAdjIff y z).mpr fun f ⟨hfSmooth, hfComp, hfSupp⟩ => ?_
  have hfRegion : tsupport f ⊆ interior {x | θ x = 1} ∩ U := fun x hx =>
    ⟨hθOne (subset_closure (hfSupp hx)), hOU (hfSupp hx)⟩
  obtain ⟨u, huJ, huD⟩ := hCore f hfSmooth hfComp hfRegion
  let qf : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3 × Fin 4) := fun x =>
    (∑ j : Fin 4, Aper j x (fderiv ℝ f x (d j))) + Bper x (f x)
  have hfMem : MemLp f 2 flat := hfSmooth.continuous.memLp_of_hasCompactSupport hfComp
  obtain ⟨hqfTs, _, hqfMem⟩ := test_op_memLp (μ := volume) (O := O) d Aper Bper
    (fun j => (hAper j).continuous) hBper.continuous hfSmooth hfComp
  let fLp := hfMem.toLp f
  let qfLp := hqfMem.toLp qf
  have hJuEq : J u = periodize fLp := by
    apply Lp.ext
    filter_upwards [huJ, hPeriodize fLp,
      ae_at_body_read hO.measurableSet hOHaar hRead hfMem.coeFn_toLp] with p hpJ hpPer hpCoe
    by_cases hpO : readBox p ∈ O
    · rw [hpJ, hpPer, Set.indicator_of_mem hpO, hpCoe hpO]
    · rw [hpJ, hpPer, Set.indicator_of_notMem hpO]
      exact image_eq_zero_of_notMem_tsupport (fun h => hpO (hfSupp h))
  have hPuEq : P u = periodize qfLp := by
    apply Lp.ext
    filter_upwards [hP u, huJ, ae_all_iff.mpr huD, hPeriodize qfLp,
      ae_at_body_read hO.measurableSet hOHaar hRead hqfMem.coeFn_toLp] with p hpP hpJ hpD hpPer hpCoe
    have hVal : P u p = qf (readBox p) := by
      rw [hpP, hpJ]
      exact congrArg (· + Bper (readBox p) (f (readBox p)))
        (Finset.sum_congr rfl fun j _ => congrArg (Aper j (readBox p)) (hpD j))
    by_cases hpO : readBox p ∈ O
    · rw [hVal, hpPer, Set.indicator_of_mem hpO, hpCoe hpO]
    · rw [hVal, hpPer, Set.indicator_of_notMem hpO]
      exact image_eq_zero_of_notMem_tsupport (fun h => hpO (hfSupp (hqfTs h)))
  have hInnerPer := hTestPer u
  rw [hPuEq, hJuEq, inner_periodize _ periodize hNorm, inner_periodize _ periodize hNorm] at hInnerPer
  have hFactorNe : (((2 * Real.pi) ^ 4)⁻¹ : ℝ) ≠ 0 := by positivity
  have hInnerF : inner ℝ (Mt y) qfLp = inner ℝ (Ms z) fLp :=
    mul_left_cancel₀ hFactorNe hInnerPer
  have hLHS : (∫ x, inner ℝ (qf x) (Mt y x) ∂flat) = inner ℝ (Mt y) qfLp := by
    rw [real_inner_comm, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hqfMem.coeFn_toLp] with x hx
    rw [hx]
  have hRHS : (∫ x, inner ℝ (f x) (Ms z x) ∂flat) = inner ℝ (Ms z) fLp := by
    rw [real_inner_comm, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hfMem.coeFn_toLp] with x hx
    rw [hx]
  rw [hLHS, hRHS, hInnerF]

private theorem periodic_of_adjoint
    {O K : Set (EuclideanSpace ℝ (Fin 4))}
    (hO : IsOpen O) (hKO : K ⊆ O)
    (hOHaar : O ⊆ {x : EuclideanSpace ℝ (Fin 4) | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi})
    {χ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχCompact : HasCompactSupport χ)
    (hχSupport : tsupport χ ⊆ O) (hχOne : K ⊆ interior {x | χ x = 1})
    {Aper : Fin 4 → EuclideanSpace ℝ (Fin 4) → (EuclideanSpace ℝ (Fin 3 × Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 4))}
    {Bper : EuclideanSpace ℝ (Fin 4) → (EuclideanSpace ℝ (Fin 3 × Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 4))}
    (hAper : ∀ j, ContDiff ℝ ∞ (Aper j)) (hBper : ContDiff ℝ ∞ Bper)
    (hRead : MeasurePreserving
      (fun z : UnitAddTorus (Fin 4) =>
        (WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
          (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : EuclideanSpace ℝ (Fin 4)))
      (volume : Measure (UnitAddTorus (Fin 4)))
      (ENNReal.ofReal (((2 * Real.pi) ^ 4)⁻¹) •
        (volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict
          {x : EuclideanSpace ℝ (Fin 4) | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi}))
    {S1 : Submodule ℝ (PiLp 2 (fun _ : Option (Fin 4) => Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4)))))}
    (hS1 : ∀ u : PiLp 2 (fun _ : Option (Fin 4) => Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4)))), u ∈ S1 ↔
      ∀ (r : Fin 3 × Fin 4) (j : Fin 4) (k : Fin 4 → ℤ),
        UnitAddTorus.mFourierCoeff (fun z : UnitAddTorus (Fin 4) => (WithLp.ofLp (WithLp.ofLp u (some j) z) r : ℂ)) k =
          (Complex.I * (k j : ℂ)) *
            UnitAddTorus.mFourierCoeff (fun z : UnitAddTorus (Fin 4) => (WithLp.ofLp (WithLp.ofLp u none z) r : ℂ)) k)
    {J P Pstar : S1 →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4)))}
    (hJ : ∀ u : S1, J u = WithLp.ofLp (u : PiLp 2 (fun _ : Option (Fin 4) => Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4))))) none)
    (hP : ∀ u : S1, (fun z => P u z) =ᵐ[(volume : Measure (UnitAddTorus (Fin 4)))] fun z =>
      (∑ j : Fin 4, Aper j
        ((WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
          (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : EuclideanSpace ℝ (Fin 4)))
        (WithLp.ofLp (u : PiLp 2 (fun _ : Option (Fin 4) => Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4))))) (some j) z)) +
        Bper
          ((WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
            (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : EuclideanSpace ℝ (Fin 4)))
          (J u z))
    (hGraph2 : ∀ u f : Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4))),
      (∀ v : S1, inner ℝ u (P v) = inner ℝ f (J v)) ↔ ∃ x : S1, J x = u ∧ Pstar x = f)
    {periodize : Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4)))}
    (hPeriodize : ∀ u, (fun z => periodize u z) =ᵐ[(volume : Measure (UnitAddTorus (Fin 4)))]
      fun z => O.indicator (fun x => u x)
        (WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
          (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1)))
    (hNorm : ∀ u, ‖periodize u‖ ^ 2 = (((2 * Real.pi) ^ 4)⁻¹) * ‖u‖ ^ 2)
    {Gs Gt : EuclideanSpace ℝ (Fin 4) → (EuclideanSpace ℝ (Fin 3 × Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 4))}
    {Ms Mt : Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O)}
    (hMs : ∀ f, (fun x => Ms f x) =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O] fun x => Gs x (f x))
    (hMt : ∀ f, (fun x => Mt f x) =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O] fun x => Gt x (f x))
    {Adj : Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O) →
      Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O) → Prop}
    (hAdjIff : ∀ y z, Adj y z ↔
      ∀ v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3 × Fin 4),
        (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
        (∫ x, inner ℝ ((∑ j : Fin 4, Aper j x (fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)))) +
          Bper x (v x)) (Mt y x) ∂((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O)) =
          ∫ x, inner ℝ (v x) (Ms z x) ∂((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O))
    {y z : Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O)}
    (hy : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O), x ∉ K → y x = 0)
    (hz : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O), x ∉ K → z x = 0)
    (hAdj : Adj y z) :
    ∃ v : S1, J v = periodize (Mt y) ∧ Pstar v = periodize (Ms z) := by
  let flat := (volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O
  let d : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun j => EuclideanSpace.single j (1 : ℝ)
  let readBox : UnitAddTorus (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun p =>
    WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
      (fun _ : Fin 4 => -(1 / 2 : ℝ)) p).1)
  have hMtySupp : ∀ᵐ x ∂flat, x ∉ K → Mt y x = 0 := by
    filter_upwards [hMt y, hy] with x hmt hyx hxK
    rw [hmt, hyx hxK, map_zero]
  have hMszSupp : ∀ᵐ x ∂flat, x ∉ K → Ms z x = 0 := by
    filter_upwards [hMs z, hz] with x hms hzx hxK
    rw [hms, hzx hxK, map_zero]
  have hPerMtySupp : ∀ᵐ p : UnitAddTorus (Fin 4) ∂volume, readBox p ∉ K → periodize (Mt y) p = 0 :=
    periodized_support hO.measurableSet hOHaar hRead (hPeriodize (Mt y)) hMtySupp
  have hPerMszSupp : ∀ᵐ p : UnitAddTorus (Fin 4) ∂volume, readBox p ∉ K → periodize (Ms z) p = 0 :=
    periodized_support hO.measurableSet hOHaar hRead (hPeriodize (Ms z)) hMszSupp
  refine (hGraph2 (periodize (Mt y)) (periodize (Ms z))).mp fun u => ?_
  obtain ⟨fn, un, hfnSmooth, hunJ, hunD, hunLim⟩ := fourier_approx_S1 S1 hS1 J hJ u
  have hLimL : Tendsto (fun n => inner ℝ (periodize (Mt y)) (P (un n)))
      atTop (nhds (inner ℝ (periodize (Mt y)) (P u))) :=
    Filter.Tendsto.inner tendsto_const_nhds ((P.continuous.tendsto u).comp hunLim)
  have hLimR : Tendsto (fun n => inner ℝ (periodize (Ms z)) (J (un n)))
      atTop (nhds (inner ℝ (periodize (Ms z)) (J u))) :=
    Filter.Tendsto.inner tendsto_const_nhds ((J.continuous.tendsto u).comp hunLim)
  have hEqN (n : ℕ) :
      inner ℝ (periodize (Mt y)) (P (un n)) = inner ℝ (periodize (Ms z)) (J (un n)) := by
    let g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3 × Fin 4) := fun x => χ x • fn n x
    have hgSmooth : ContDiff ℝ ∞ g := hχ.smul (hfnSmooth n)
    have hgComp : HasCompactSupport g := hχCompact.smul_right
    have hgSupp : tsupport g ⊆ O := (tsupport_smul_subset_left χ (fn n)).trans hχSupport
    have hOnK (x : EuclideanSpace ℝ (Fin 4)) (hx : x ∈ K) :
        g x = fn n x ∧ ∀ j : Fin 4, fderiv ℝ g x (d j) = fderiv ℝ (fn n) x (d j) := by
      have hNhds : {w | χ w = 1} ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp (hχOne hx)
      have hEv : g =ᶠ[𝓝 x] fn n :=
        Filter.eventually_of_mem hNhds fun w (hw : χ w = 1) => by simp only [g, hw, one_smul]
      have hfd : fderiv ℝ g x = fderiv ℝ (fn n) x := hEv.fderiv_eq
      exact ⟨hEv.eq_of_nhds, fun j => congrArg (fun L => L (d j)) hfd⟩
    let qg : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3 × Fin 4) := fun x =>
      (∑ j : Fin 4, Aper j x (fderiv ℝ g x (d j))) + Bper x (g x)
    have hgMem : MemLp g 2 flat := hgSmooth.continuous.memLp_of_hasCompactSupport hgComp
    obtain ⟨_, _, hqgMem⟩ := test_op_memLp (μ := volume) (O := O) d Aper Bper
      (fun j => (hAper j).continuous) hBper.continuous hgSmooth hgComp
    let gLp := hgMem.toLp g
    let qgLp := hqgMem.toLp qg
    have hLMatch : inner ℝ (periodize (Mt y)) (P (un n)) =
        inner ℝ (periodize (Mt y)) (periodize qgLp) := by
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hP (un n), hunJ n, ae_all_iff.mpr (hunD n), hPeriodize qgLp,
        ae_at_body_read hO.measurableSet hOHaar hRead hqgMem.coeFn_toLp, hPerMtySupp]
        with p hpP hpJ hpD hpPer hpCoe hpSupp
      by_cases hpK : readBox p ∈ K
      · have hpO : readBox p ∈ O := hKO hpK
        obtain ⟨hValK, hDerK⟩ := hOnK (readBox p) hpK
        have hEqPt : P (un n) p = periodize qgLp p := by
          rw [hpP, hpJ, hpPer, Set.indicator_of_mem hpO, hpCoe hpO, hValK]
          exact congrArg (· + Bper (readBox p) (fn n (readBox p)))
            (Finset.sum_congr rfl fun j _ => by rw [hpD j, hDerK j])
        rw [hEqPt]
      · rw [hpSupp hpK, inner_zero_left, inner_zero_left]
    have hRMatch : inner ℝ (periodize (Ms z)) (J (un n)) =
        inner ℝ (periodize (Ms z)) (periodize gLp) := by
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hunJ n, hPeriodize gLp,
        ae_at_body_read hO.measurableSet hOHaar hRead hgMem.coeFn_toLp, hPerMszSupp]
        with p hpJ hpPer hpCoe hpSupp
      by_cases hpK : readBox p ∈ K
      · have hpO : readBox p ∈ O := hKO hpK
        obtain ⟨hValK, _⟩ := hOnK (readBox p) hpK
        rw [hpJ, hpPer, Set.indicator_of_mem hpO, hpCoe hpO, hValK]
      · rw [hpSupp hpK, inner_zero_left, inner_zero_left]
    have hIntEq := (hAdjIff y z).mp hAdj g ⟨hgSmooth, hgComp, hgSupp⟩
    have hLHS : inner ℝ (Mt y) qgLp = ∫ x, inner ℝ (qg x) (Mt y x) ∂flat := by
      rw [real_inner_comm, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hqgMem.coeFn_toLp] with x hx
      rw [hx]
    have hRHS : inner ℝ (Ms z) gLp = ∫ x, inner ℝ (g x) (Ms z x) ∂flat := by
      rw [real_inner_comm, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hgMem.coeFn_toLp] with x hx
      rw [hx]
    rw [hLMatch, hRMatch, inner_periodize _ periodize hNorm, inner_periodize _ periodize hNorm,
      hLHS, hRHS, hIntEq]
  have hLimL' : Tendsto (fun n => inner ℝ (periodize (Ms z)) (J (un n)))
      atTop (nhds (inner ℝ (periodize (Mt y)) (P u))) := by
    simpa only [hEqN] using hLimL
  exact tendsto_nhds_unique hLimL' hLimR

end AdjointPeriodicHelpers

section PublicTheorem

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000

/-- The actual closed weak adjoint of the density-conjugated physical body coincides with the same
periodic operator `Pstar` on compactly supported states, and transports all higher-order supported
weak jets through the same `Psh` and physical Gram inverses with bounded norms. -/
theorem the_same_original_physical_body_adjoint_is_the_periodic_weak_and_higher_graph :
let E := EuclideanSpace ℝ (Fin 4)
    let I := Fin 3 × Fin 4
    let C := EuclideanSpace ℝ I
    let M := C →L[ℝ] C
    let G4 := Matrix (Fin 4) (Fin 4) ℝ
    let d := fun (j : Fin 4) => EuclideanSpace.single j (1 : ℝ)
    let w := 2 * Real.pi
    let box := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioo (-Real.pi) Real.pi}
    let closedBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Icc (-Real.pi) Real.pi}
    let haarBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi}
    let Hodge := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
    let b := fun r : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) r : Fin 6)
    let raw := fun (g : G4) (r j i : Fin 4) =>
      Fin.cases (-(g⁻¹ j i)) (fun q : Fin 3 =>
        ∑ k : Fin 6, ((if k = b q then 1 else 0) + Hodge g (b q) k) *
          ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
           (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) r
    let a := fun (g : G4) (j : Fin 4) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
        (fun (r s : I) => if r.1 = s.1 then
          Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * raw g r.2 j s.2 else 0)
    let a0 := a (1 : G4)
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
    let T := UnitAddTorus (Fin 4)
    let ν : Measure T := volume
    let readBox := fun (z : T) =>
      (WithLp.toLp 2 (w • (UnitAddTorus.measurableEquivPiIoc
        (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : E)
    let toT := fun (x : E) (j : Fin 4) => ((WithLp.ofLp x j / w : ℝ) : UnitAddCircle)
    let H := Lp C 2 ν
    let W1 := PiLp 2 (fun _ : Option (Fin 4) => H)
    let W2 := PiLp 2 (fun _ : Option (Fin 4 × Option (Fin 4)) => H)
    let fc := fun (f : H) (r : I) (k : Fin 4 → ℤ) =>
      UnitAddTorus.mFourierCoeff (fun z : T => (WithLp.ofLp (f z) r : ℂ)) k
    let mult := fun (j : Fin 4) (k : Fin 4 → ℤ) => Complex.I * (k j : ℂ)
    let jet1 := fun (u : W1) => ∀ (r : I) (j : Fin 4) (k : Fin 4 → ℤ),
      fc (WithLp.ofLp u (some j)) r k = mult j k * fc (WithLp.ofLp u none) r k
    let jet2 := fun (u : W2) =>
      (∀ (r : I) (i : Fin 4) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp u (some (i, none))) r k = mult i k * fc (WithLp.ofLp u none) r k) ∧
      (∀ (r : I) (i j : Fin 4) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp u (some (i, some j))) r k =
          mult j k * fc (WithLp.ofLp u (some (i, none))) r k)
    ∀ (κ : Fin 3 → Fin 3 → Fin 3 → ℝ),
    ∃ δ > 0, ∀ (U O : Set E) (g : E → G4)
      (Γ : E → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (Aref : E → Fin 3 → Fin 4 → ℝ) (φ ρ : E → ℝ),
    IsOpen U → IsOpen O → IsCompact (closure O) → closure O ⊆ U → U ⊆ box →
    ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ Γ U →
    ContDiffOn ℝ ∞ Aref U → ContDiffOn ℝ ∞ φ U → ContDiffOn ℝ ∞ ρ U →
    (∀ x ∈ U, (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < φ x ∧ 0 < ρ x) →
    let ψ := fun x : E => Real.sqrt (ρ x)
    let weight := fun x : E => φ x / ψ x
    let Aphys := fun (j : Fin 4) (x : E) => a (g x) j
    let cov := fun (j : Fin 4) (x : E) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (fun (r s : I) =>
        (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * Aref x c j else 0) -
        (if r.1 = s.1 then Γ x j r.2 s.2 else 0))
    let lower := fun x => ∑ j : Fin 4, (Aphys j x).comp
      (cov j x + (fderiv ℝ weight x (d j) / weight x) • ContinuousLinearMap.id ℝ C)
    ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ closure O ⊆ interior {x : E | θ x = 1} ∧
    ∃ (Aper : Fin 4 → E → M) (Bper : E → M),
      (∀ j, ContDiff ℝ ∞ (Aper j)) ∧ ContDiff ℝ ∞ Bper ∧
      (∀ (n : Fin 4 → ℤ) x,
        let t : E := WithLp.toLp 2 (fun i => w * (n i : ℝ))
        (∀ j, Aper j (x + t) = Aper j x) ∧ Bper (x + t) = Bper x) ∧
      (∀ x ∈ closedBox, (∀ j, Aper j x = a0 j + θ x • (Aphys j x - a0 j)) ∧
        Bper x = θ x • lower x) ∧
      (∀ j x, ‖Aper j x - a0 j‖ ≤ (1 / 16 : ℝ)) ∧
      MeasurePreserving readBox ν (ENNReal.ofReal ((w ^ 4)⁻¹) • (volume : Measure E).restrict haarBox) ∧
      (∀ x ∈ haarBox, readBox (toT x) = x) ∧
    ∃ (S1 : Submodule ℝ W1) (S2 : Submodule ℝ W2),
      IsClosed (S1 : Set W1) ∧ IsClosed (S2 : Set W2) ∧
      (∀ u : W1, u ∈ S1 ↔ jet1 u) ∧ (∀ u : W2, u ∈ S2 ↔ jet2 u) ∧
    ∃ (J : S1 →L[ℝ] H) (I21 : S2 →L[ℝ] S1) (P Pstar : S1 →L[ℝ] H),
      Function.Injective J ∧
      (∀ u : S1, J u = WithLp.ofLp (u : W1) none) ∧
      (∀ z : S2, J (I21 z) = WithLp.ofLp (z : W2) none ∧ ∀ j : Fin 4,
        WithLp.ofLp (I21 z : W1) (some j) = WithLp.ofLp (z : W2) (some (j, none))) ∧
      (∀ u : S1, (fun z => P u z) =ᵐ[ν] fun z =>
        (∑ j : Fin 4, Aper j (readBox z) (WithLp.ofLp (u : W1) (some j) z)) +
          Bper (readBox z) (J u z)) ∧
      (∀ v : S1, (fun z => Pstar v z) =ᵐ[ν] fun z =>
        -(∑ j : Fin 4, (Aper j (readBox z)).adjoint (WithLp.ofLp (v : W1) (some j) z)) +
          ((Bper (readBox z)).adjoint -
            ∑ j : Fin 4, (fderiv ℝ (Aper j) (readBox z) (d j)).adjoint) (J v z)) ∧
      (∀ u v : S1, inner ℝ (P u) (J v) = inner ℝ (J u) (Pstar v)) ∧
      (∀ f : E → C, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ interior {x : E | θ x = 1} ∩ U →
        ∃ u : S1, (fun z => J u z) =ᵐ[ν] f ∘ readBox ∧
        (∀ j : Fin 4, (fun z => WithLp.ofLp (u : W1) (some j) z) =ᵐ[ν]
          fun z => fderiv ℝ f (readBox z) (d j)) ∧
        (fun z => P u z) =ᵐ[ν] fun z =>
          (∑ j : Fin 4, Aphys j (readBox z) (fderiv ℝ f (readBox z) (d j))) +
            lower (readBox z) (f (readBox z))) ∧
      (∃ c > 0, ∀ u : S1, ‖u‖ ≤ c * (‖P u‖ + ‖J u‖) ∧
        ‖u‖ ≤ c * (‖Pstar u‖ + ‖J u‖)) ∧
      (∀ u f : H,
        ((∀ v : S1, inner ℝ u (Pstar v) = inner ℝ f (J v)) ↔
          ∃ x : S1, J x = u ∧ P x = f) ∧
        ((∀ v : S1, inner ℝ u (P v) = inner ℝ f (J v)) ↔
          ∃ x : S1, J x = u ∧ Pstar x = f)) ∧
      let Words := fun r : ℕ => Σ k : Fin (r + 1), Fin k.val → Fin 4
      let G := fun (r : ℕ) => PiLp 2 (fun _ : Words r => H)
      let zword := fun r : ℕ => (⟨⟨0, Nat.succ_pos r⟩, fun i : Fin 0 => Fin.elim0 i⟩ : Words r)
      let mword := fun (r : ℕ) (a : Words r) (k : Fin 4 → ℤ) =>
        ∏ i : Fin a.1.val, mult (a.2 i) k
      let jeth := fun (r : ℕ) (z : G r) =>
        ∀ (a : Words r) (i : I) (k : Fin 4 → ℤ),
          fc (WithLp.ofLp z a) i k = mword r a k * fc (WithLp.ofLp z (zword r)) i k
      ∃ (S : ∀ r : ℕ, Submodule ℝ (G r)),
        (∀ r, IsClosed (S r : Set (G r))) ∧
        (∀ r z, z ∈ S r ↔ jeth r z) ∧
        ∃ (Jr : ∀ r : ℕ, S r →L[ℝ] H),
          (∀ r, Function.Injective (Jr r)) ∧
          (∀ r (z : S r), Jr r z = WithLp.ofLp (z : G r) (zword r)) ∧
          (∀ r, ∃ Idown : S (r + 1) →L[ℝ] S r,
            Function.Injective Idown ∧ (Jr r).comp Idown = Jr (r + 1) ∧
            ∀ (z : S (r + 1)) (a : Words r),
              WithLp.ofLp (Idown z : G r) a =
                WithLp.ofLp (z : G (r + 1)) ⟨Fin.castLE (Nat.le_succ (r + 1)) a.1, a.2⟩) ∧

          let flat := (volume : Measure E).restrict O
          let F := Lp C 2 flat
          let deltaLocal := fun (j : Fin 4) (v : E → C) x => fderiv ℝ v x (d j)
          let Weak := fun (r : ℕ) (jets : List (Fin 4) → F) =>
            ∀ (word : List (Fin 4)) (i : Fin 4), word.length < r →
              ∀ v : E → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
                (∫ x : E, inner ℝ (jets (i::word) x) (v x) ∂flat) =
                  -(∫ x : E, inner ℝ (jets word x) (deltaLocal i v x) ∂flat);
          let slot := fun (r : ℕ) (j : Fin 4) =>
            (⟨⟨1, by omega⟩, fun _ => j⟩ : Words (r + 1))
          ∃ (periodize : F →L[ℝ] H) (restrictBody : H →L[ℝ] F),
            (∀ u : F, (fun z : T => periodize u z) =ᵐ[ν]
              fun z => O.indicator (fun x : E => u x) (readBox z)) ∧
            (∀ u : H, (fun x : E => restrictBody u x) =ᵐ[flat] fun x => u (toT x)) ∧
            restrictBody.comp periodize = ContinuousLinearMap.id ℝ F ∧
            (∀ u : F, ‖periodize u‖^2 = ((w^4)⁻¹) * ‖u‖^2) ∧
            ∀ (K : Set E), IsCompact K → K ⊆ O →
              ∃ (χ : E → ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
                K ⊆ interior {x : E | χ x = 1} ∧
              ∃ (Cut : ∀ r : ℕ, S r →L[ℝ] S r)
                (Ph Psh : ∀ r : ℕ, S (r + 1) →L[ℝ] S r),
                (∀ r (u : S r), (fun z : T => Jr r (Cut r u) z) =ᵐ[ν]
                  fun z => χ (readBox z) • Jr r u z) ∧
                (∀ r (u : S r) (a : Words r), ∀ᵐ z : T ∂ν, readBox z ∉ tsupport χ →
                  WithLp.ofLp (Cut r u : G r) a z = 0) ∧
                (∀ r (u : S (r + 1)),
                  ∃ u1 : S1, J u1 = Jr (r + 1) u ∧
                    (∀ j : Fin 4, WithLp.ofLp (u1 : W1) (some j) = WithLp.ofLp (u : G (r + 1)) (slot r j)) ∧
                    Jr r (Ph r u) = P u1 ∧ Jr r (Psh r u) = Pstar u1) ∧
                ∀ (A : Fin 4 → F →L[ℝ] F) (B : F →L[ℝ] F),
                  (∀ j (u : F), (fun x : E => A j u x) =ᵐ[flat] fun x => Aphys j x (u x)) →
                  (∀ u : F, (fun x : E => B u x) =ᵐ[flat] fun x => lower x (u x)) →
                  let Q := fun (jets : List (Fin 4) → F) =>
                    (∑ j : Fin 4, A j (jets [j])) + B (jets []);
                  (∀ r : ℕ,
                    (∀ (jets : List (Fin 4) → F), Weak (r+1) jets →
                      (∀ word, word.length ≤ r+1 → ∀ᵐ x : E ∂flat, x ∉ K → jets word x = 0) →
                      ∃ u : S (r+1),
                        (∀ a : Words (r+1),
                          WithLp.ofLp (u : G (r+1)) a = periodize (jets (List.ofFn a.2))) ∧
                        ‖u‖^2 = ((w^4)⁻¹) * ∑ a : Words (r+1), ‖jets (List.ofFn a.2)‖^2 ∧
                        Jr r (Ph r u) = periodize (Q jets) ∧
                        ∃ out : List (Fin 4) → F,
                          Weak r out ∧ out [] = Q jets ∧
                          (∀ a : Words r, periodize (out (List.ofFn a.2)) =
                            WithLp.ofLp (Ph r u : G r) a) ∧
                          (∀ word, word.length ≤ r → ∀ᵐ x : E ∂flat, x ∉ tsupport χ → out word x = 0)) ∧
                    (∀ u : S (r+1),
                      (∀ a : Words (r+1), ∀ᵐ z : T ∂ν, readBox z ∉ K →
                        WithLp.ofLp (u : G (r+1)) a z = 0) →
                      ∃ jets : List (Fin 4) → F,
                        Weak (r+1) jets ∧
                        (∀ a : Words (r+1), jets (List.ofFn a.2) =
                          restrictBody (WithLp.ofLp (u : G (r+1)) a)) ∧
                        (∀ word, word.length ≤ r+1 → ∀ᵐ x : E ∂flat, x ∉ K → jets word x = 0) ∧
                        restrictBody (Jr r (Ph r u)) = Q jets)) ∧
                  ∀ (Gs Gt : E → M),
                    ContDiffOn ℝ ∞ Gs U → ContDiffOn ℝ ∞ Gt U →
                    (∀ x ∈ U, (Gs x).adjoint = Gs x ∧ (Gt x).adjoint = Gt x) →
                    (∀ x ∈ U, ∀ z : C, z ≠ 0 →
                      0 < inner ℝ (Gs x z) z ∧ 0 < inner ℝ (Gt x z) z) →
                    ∀ (Ms Ns Mt Nt : F →L[ℝ] F),
                    (∀ f : F, (fun x : E => Ms f x) =ᵐ[flat] fun x => Gs x (f x)) →
                    (∀ f : F, (fun x : E => Mt f x) =ᵐ[flat] fun x => Gt x (f x)) →
                    Ms.comp Ns = ContinuousLinearMap.id ℝ F →
                    Ns.comp Ms = ContinuousLinearMap.id ℝ F →
                    Mt.comp Nt = ContinuousLinearMap.id ℝ F →
                    Nt.comp Mt = ContinuousLinearMap.id ℝ F →
                    let Test := fun (v : E → C) =>
                      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
                    let Pair := F × (Fin 4 → F);
                    let Core := {u : Pair | ∃ v : E → C, Test v ∧
                      ((fun x : E => u.1 x) =ᵐ[flat] v) ∧
                      ∀ j, (fun x : E => u.2 j x) =ᵐ[flat] deltaLocal j v};
                    let Q1 := fun (u : Pair) => (∑ j : Fin 4, A j (u.2 j)) + B u.1;
                    let Adj := fun (y z : F) =>
                      ∀ u ∈ closure Core, inner ℝ (Q1 u) (Mt y) = inner ℝ u.1 (Ms z);
                    let supported := fun (f : F) => ∀ᵐ x : E ∂flat, x ∉ K → f x = 0;
                    (∀ y z : F, supported y → supported z →
                      (Adj y z ↔ ∃ v : S1, J v = periodize (Mt y) ∧ Pstar v = periodize (Ms z))) ∧
                    ∀ r : ℕ, ∃ Cr > (0 : ℝ), ∀ (jets : List (Fin 4) → F),
                      Weak (r+1) jets → (∀ word, word.length ≤ r+1 → supported (jets word)) →
                      ∃ (v : S (r+1)) (out : List (Fin 4) → F),
                        Jr (r+1) v = periodize (Mt (jets [])) ∧
                        Jr r (Psh r v) = periodize (Ms (out [])) ∧
                        Weak r out ∧ Adj (jets []) (out []) ∧
                        (∀ word, word.length ≤ r → ∀ᵐ x : E ∂flat, x ∉ tsupport χ → out word x = 0) ∧
                        ∀ word, word.length ≤ r →
                          ‖out word‖ ≤ Cr * ∑ a : Words (r+1), ‖jets (List.ofFn a.2)‖
:= by
  intro E I C M G4 d w box closedBox haarBox _Hodge _b _raw a a0 T ν readBox toT H W1 W2
    fc mult jet1 jet2 κ
  obtain ⟨δ, hδ, hBody⟩ :=
    OriginalASDPhysicalPrimalBodyAndPeriodicGraphAreTheSame.the_same_density_conjugated_primal_body_has_its_actual_periodic_high_graph κ
  refine ⟨δ, hδ, ?_⟩
  intro U O g Γ Aref φ ρ hU hO hCompact hClosure hUbox hg hΓ hAref hφ hρ hData
    _ψ _weight Aphys _cov lower
  obtain ⟨θ, hθ, hθCompact, hθSupport, hθBounds, hθOne, Aper, Bper,
      hAper, hBper, hPeriodic, hCoeff, hSmall, hRead, hReadInverse,
      S1, S2, hS1Closed, hS2Closed, hS1, hS2, J, I21, P, Pstar,
      hJInj, hJ, hI21, hP, hPstar, hPair, hCore, hEstimate, hGraph,
      S, hSClosed, hS, Jr, hJrInj, hJr, hDown,
      periodize, restrictBody, hPeriodize, hRestrict, hLeft, hNorm, hCompactBody⟩ :=
    hBody U O g Γ Aref φ ρ hU hO hCompact hClosure hUbox hg hΓ hAref hφ hρ hData
  refine ⟨θ, hθ, hθCompact, hθSupport, hθBounds, hθOne, Aper, Bper,
    hAper, hBper, hPeriodic, hCoeff, hSmall, hRead, hReadInverse, ?_⟩
  refine ⟨S1, S2, hS1Closed, hS2Closed, hS1, hS2, J, I21, P, Pstar,
    hJInj, hJ, hI21, hP, hPstar, hPair, hCore, hEstimate, hGraph, ?_⟩
  intro Words G zword _mword _jeth
  refine ⟨S, hSClosed, hS, Jr, hJrInj, hJr, hDown, ?_⟩
  intro flat F deltaLocal Weak slot
  refine ⟨periodize, restrictBody, hPeriodize, hRestrict, hLeft, hNorm, ?_⟩
  have hOU : O ⊆ U := subset_closure.trans hClosure
  have hOBox : O ⊆ box := hOU.trans hUbox
  have hOHaar : O ⊆ haarBox := fun x hx j => Ioo_subset_Ioc_self (hOBox hx j)
  have hMatch (x : E) (hx : x ∈ O) :
      (∀ j, Aper j x = Aphys j x) ∧ Bper x = lower x := by
    have hθx : θ x = 1 :=
      show x ∈ {y : E | θ y = 1} from interior_subset (hθOne (subset_closure hx))
    have hClosed : x ∈ closedBox := fun j => Ioo_subset_Icc_self (hOBox hx j)
    obtain ⟨hFirst, hZeroth⟩ := hCoeff x hClosed
    constructor
    · intro j
      rw [hFirst j, hθx, one_smul, add_comm (a0 j), sub_add_cancel]
    · rw [hZeroth, hθx, one_smul]
  obtain ⟨periodize', restrictBody', hPeriodize', hRestrict', _, _, _, hTransport'⟩ :=
    OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph.the_same_supported_body_weak_jets_and_periodic_fourier_graph_are_exactly_equivalent
      hRead hReadInverse S hS O hO hOBox
  have hPerEq : periodize' = periodize := by
    ext u : 1
    apply Lp.ext
    filter_upwards [hPeriodize' u, hPeriodize u] with z h1 h2
    exact h1.trans h2.symm
  have hResEq : restrictBody' = restrictBody := by
    ext u : 1
    apply Lp.ext
    filter_upwards [hRestrict' u, hRestrict u] with x h1 h2
    exact h1.trans h2.symm
  rw [hPerEq, hResEq] at hTransport'
  have hEmptyWord (r : ℕ) : List.ofFn (zword r).2 = [] := List.ofFn_zero
  have hFirstWord (r : ℕ) (j : Fin 4) : List.ofFn (slot r j).2 = [j] := by
    change List.ofFn (fun _ : Fin 1 => j) = [j]
    rw [List.ofFn_succ, List.ofFn_zero]
  intro K hK hKO
  obtain ⟨χ, hχ, hχCompact, hχSupport, hχOne, Cut, Ph, Psh,
      hCutValue, hCutSupport, hHighRows, hOps⟩ :=
    hCompactBody K hK hKO
  refine ⟨χ, hχ, hχCompact, hχSupport, hχOne, Cut, Ph, Psh,
    hCutValue, hCutSupport, hHighRows, ?_⟩
  have hχK (x : E) (hx : x ∈ K) : χ x = 1 :=
    show x ∈ {y : E | χ y = 1} from interior_subset (hχOne hx)
  intro A B hA hB _Q
  refine ⟨hOps A B hA hB, ?_⟩
  intro Gs Gt hGsSmooth hGtSmooth hGramSym hGramPos Ms Ns Mt _Nt hMs hMt hMsNs hNsMs _hMtNt _hNtMt
    _Test _Pair _Core _Q1 Adj supported
  have hAperA (j : Fin 4) (u : F) : (fun x : E => A j u x) =ᵐ[flat] fun x => Aper j x (u x) := by
    filter_upwards [hA j u, self_mem_ae_restrict (μ := volume) hO.measurableSet] with x hx hxO
    rw [hx, (hMatch x hxO).1 j]
  have hBperB (u : F) : (fun x : E => B u x) =ᵐ[flat] fun x => Bper x (u x) := by
    filter_upwards [hB u, self_mem_ae_restrict (μ := volume) hO.measurableSet] with x hx hxO
    rw [hx, (hMatch x hxO).2]
  have hClosedAdj :=
    OriginalASDPhysicalBodyHasItsExactClosedWeakAdjoint.the_same_original_body_coefficients_have_their_exact_closed_weak_adjoint_and_cutoff
      U O hU hO hCompact hClosure Aper Bper Gs Gt
      (fun j => (hAper j).contDiffOn) hBper.contDiffOn hGsSmooth hGtSmooth
      hGramSym hGramPos A B Ms Ns Mt hAperA hBperB hMs hMt hMsNs hNsMs
  have hAdjIff := hClosedAdj.2.2.2.1
  have hCoreShort : ∀ f : E → C, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ interior {x : E | θ x = 1} ∩ U →
      ∃ u : S1, (fun z => J u z) =ᵐ[ν] (fun z => f (readBox z)) ∧
        ∀ j : Fin 4, (fun z => WithLp.ofLp (u : W1) (some j) z) =ᵐ[ν]
          fun z => fderiv ℝ f (readBox z) (d j) := by
    intro f hf1 hf2 hf3
    obtain ⟨u, hu1, hu2, _⟩ := hCore f hf1 hf2 hf3
    exact ⟨u, hu1, hu2⟩
  have hRev {y z : F} (hPer : ∃ v : S1, J v = periodize (Mt y) ∧ Pstar v = periodize (Ms z)) :
      Adj y z :=
    adjoint_of_periodic hO hOU hOHaar hθOne hAper hBper hRead hP hCoreShort
      (fun u f => (hGraph u f).2) hPeriodize hNorm hAdjIff hPer
  constructor
  · intro y z hy hz
    exact ⟨fun hAdj =>
      periodic_of_adjoint hO hKO hOHaar hχ hχCompact hχSupport hχOne hAper hBper hRead
        hS1 hJ hP (fun u f => (hGraph u f).2) hPeriodize hNorm hMs hMt hAdjIff hy hz hAdj,
      hRev⟩
  · obtain ⟨GsInv, hGsInvSmooth, hNsPointwise⟩ :=
      pointwise_inverse_of_left_inverse (volume : Measure E) hU hO hCompact hClosure
        hGsSmooth (fun x hx v hv => (hGramPos x hx v hv).1) hMs hNsMs
    intro r
    obtain ⟨Dt, hDtPos, hMulGt⟩ :=
      ordered_multiplication d (volume : Measure E) hU hO hCompact hClosure hGtSmooth hMt (r + 1)
    obtain ⟨Ds, hDsPos, hMulGsInv⟩ :=
      ordered_multiplication d (volume : Measure E) hU hO hCompact hClosure hGsInvSmooth hNsPointwise r
    let Csq : ℝ := Ds * ‖Psh r‖ ^ 2 * (Fintype.card (Words (r + 1)) : ℝ) * Dt
    have hCsqNonneg : 0 ≤ Csq := by
      have h1 : 0 ≤ ‖Psh r‖ ^ 2 := sq_nonneg _
      have h2 : (0 : ℝ) ≤ (Fintype.card (Words (r + 1)) : ℝ) := Nat.cast_nonneg _
      exact mul_nonneg (mul_nonneg (mul_nonneg hDsPos.le h1) h2) hDtPos.le
    let Cr : ℝ := Real.sqrt Csq + 1
    refine ⟨Cr, add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one, ?_⟩
    intro jets hWeakJets hSuppJets
    obtain ⟨gjets, hGWeak, hG0, hGBound, hGSuppGen⟩ := hMulGt jets hWeakJets
    have hGSupp : ∀ word, word.length ≤ r + 1 → ∀ᵐ x : E ∂flat, x ∉ K → gjets word x = 0 :=
      hGSuppGen K hSuppJets
    obtain ⟨v, hvSlots, hvEnergy⟩ := (hTransport' (r + 1) K hK hKO).1 gjets hGWeak hGSupp
    have hvZero : Jr (r + 1) v = periodize (Mt (jets [])) := by
      rw [hJr, ← hG0, ← hEmptyWord (r + 1)]
      exact hvSlots (zword (r + 1))
    obtain ⟨v1, hv1J, hv1D, _, hv1Pstar⟩ := hHighRows r v
    have hv1JSupp : ∀ᵐ z : T ∂ν, readBox z ∉ K → J v1 z = 0 := by
      rw [hv1J, hJr]
      have h0 := hvSlots (zword (r + 1))
      rw [hEmptyWord (r + 1)] at h0
      rw [h0]
      exact periodized_support hO.measurableSet hOHaar hRead (hPeriodize (gjets []))
        (hGSupp [] (by simp))
    have hv1DSupp (j : Fin 4) : ∀ᵐ z : T ∂ν, readBox z ∉ K → WithLp.ofLp (v1 : W1) (some j) z = 0 := by
      rw [hv1D j]
      have hj := hvSlots (slot r j)
      rw [hFirstWord r j] at hj
      rw [hj]
      exact periodized_support hO.measurableSet hOHaar hRead (hPeriodize (gjets [j]))
        (hGSupp [j] (by simp))
    have hPshZeroSupp : ∀ᵐ z : T ∂ν, readBox z ∉ K → Jr r (Psh r v) z = 0 := by
      rw [hv1Pstar]
      filter_upwards [hPstar v1, hv1JSupp, ae_all_iff.mpr hv1DSupp] with z hz hJ0 hD0 hzK
      have hDj (j : Fin 4) : WithLp.ofLp (v1 : W1) (some j) z = 0 := hD0 j hzK
      rw [hz, hJ0 hzK, map_zero, add_zero]
      have hSum0 : (∑ j : Fin 4, (Aper j (readBox z)).adjoint (WithLp.ofLp (v1 : W1) (some j) z)) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hDj j, map_zero]
      rw [hSum0, neg_zero]
    have hFixed : Cut r (Psh r v) = Psh r v := by
      apply hJrInj r
      apply Lp.ext
      filter_upwards [hCutValue r (Psh r v), hPshZeroSupp] with z hz hSupp
      by_cases hx : readBox z ∈ K
      · rw [hz, hχK _ hx, one_smul]
      · rw [hz, hSupp hx, smul_zero]
    have hPshSupport (a : Words r) : ∀ᵐ z : T ∂ν, readBox z ∉ tsupport χ →
        WithLp.ofLp (Psh r v : G r) a z = 0 := by
      simpa only [hFixed] using hCutSupport r (Psh r v) a
    obtain ⟨mjets, hmWeak, _, hmSupp, hmPeriodize⟩ :=
      (hTransport' r (tsupport χ) hχCompact hχSupport).2 (Psh r v) hPshSupport
    obtain ⟨out, houtWeak, hout0, houtBound, houtSuppGen⟩ := hMulGsInv mjets hmWeak
    have houtSupp : ∀ word, word.length ≤ r → ∀ᵐ x : E ∂flat, x ∉ tsupport χ → out word x = 0 :=
      houtSuppGen (tsupport χ) hmSupp
    have hMsOut : Ms (out []) = mjets [] := by
      rw [hout0]
      exact DFunLike.congr_fun hMsNs (mjets [])
    have hPshOut : Jr r (Psh r v) = periodize (Ms (out [])) := by
      rw [hMsOut, hJr]
      simpa only [hEmptyWord r] using (hmPeriodize (zword r)).symm
    have hAdjOut : Adj (jets []) (out []) :=
      hRev ⟨v1, hv1J.trans hvZero, hv1Pstar.symm.trans hPshOut⟩
    refine ⟨v, out, hvZero, hPshOut, houtWeak, hAdjOut, houtSupp, ?_⟩
    have hw4Pos : (0 : ℝ) < w ^ 4 := by positivity
    have hw4Ne : (w ^ 4 : ℝ) ≠ 0 := hw4Pos.ne'
    have hmSumEq : (∑ b : Words r, ‖mjets (List.ofFn b.2)‖ ^ 2) = w ^ 4 * ‖Psh r v‖ ^ 2 := by
      have hTerm (b : Words r) :
          ‖mjets (List.ofFn b.2)‖ ^ 2 = w ^ 4 * ‖WithLp.ofLp (Psh r v : G r) b‖ ^ 2 := by
        have hN := hNorm (mjets (List.ofFn b.2))
        rw [hmPeriodize b] at hN
        have hMul := congrArg (w ^ 4 * ·) hN
        dsimp only at hMul
        rw [← mul_assoc, mul_inv_cancel₀ hw4Ne, one_mul] at hMul
        exact hMul.symm
      calc
        ∑ b : Words r, ‖mjets (List.ofFn b.2)‖ ^ 2
            = ∑ b : Words r, w ^ 4 * ‖WithLp.ofLp (Psh r v : G r) b‖ ^ 2 :=
          Finset.sum_congr rfl fun b _ => hTerm b
        _ = w ^ 4 * ∑ b : Words r, ‖WithLp.ofLp (Psh r v : G r) b‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
        _ = w ^ 4 * ‖(Psh r v : G r)‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
        _ = w ^ 4 * ‖Psh r v‖ ^ 2 := rfl
    have hPshNormSq : ‖Psh r v‖ ^ 2 ≤ ‖Psh r‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((Psh r).le_opNorm v) 2
    have hGSumBound : (∑ a : Words (r + 1), ‖gjets (List.ofFn a.2)‖ ^ 2) ≤
        (Fintype.card (Words (r + 1)) : ℝ) * (Dt * ∑ a : Words (r + 1), ‖jets (List.ofFn a.2)‖ ^ 2) := by
      calc
        ∑ a : Words (r + 1), ‖gjets (List.ofFn a.2)‖ ^ 2
            ≤ ∑ _ : Words (r + 1), Dt * ∑ c : Words (r + 1), ‖jets (List.ofFn c.2)‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          apply hGBound (List.ofFn a.2)
          rw [List.length_ofFn]
          exact Nat.le_of_lt_succ a.1.isLt
        _ = (Fintype.card (Words (r + 1)) : ℝ) *
              (Dt * ∑ c : Words (r + 1), ‖jets (List.ofFn c.2)‖ ^ 2) := by simp
    intro word hword
    have hOutSq : ‖out word‖ ^ 2 ≤ Csq * ∑ a : Words (r + 1), ‖jets (List.ofFn a.2)‖ ^ 2 := by
      have hStep1 : w ^ 4 * ‖Psh r v‖ ^ 2 ≤
          ‖Psh r‖ ^ 2 * ∑ a : Words (r + 1), ‖gjets (List.ofFn a.2)‖ ^ 2 := by
        calc
          w ^ 4 * ‖Psh r v‖ ^ 2 ≤ w ^ 4 * (‖Psh r‖ ^ 2 * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hPshNormSq hw4Pos.le
          _ = w ^ 4 * (‖Psh r‖ ^ 2 * (((w ^ 4)⁻¹) * ∑ a : Words (r + 1), ‖gjets (List.ofFn a.2)‖ ^ 2)) := by
            rw [hvEnergy]
          _ = (w ^ 4 * (w ^ 4)⁻¹) * (‖Psh r‖ ^ 2 * ∑ a : Words (r + 1), ‖gjets (List.ofFn a.2)‖ ^ 2) := by
            ring
          _ = ‖Psh r‖ ^ 2 * ∑ a : Words (r + 1), ‖gjets (List.ofFn a.2)‖ ^ 2 := by
            rw [mul_inv_cancel₀ hw4Ne, one_mul]
      calc
        ‖out word‖ ^ 2 ≤ Ds * ∑ b : Words r, ‖mjets (List.ofFn b.2)‖ ^ 2 :=
          houtBound word hword
        _ = Ds * (w ^ 4 * ‖Psh r v‖ ^ 2) := by rw [hmSumEq]
        _ ≤ Ds * (‖Psh r‖ ^ 2 * ∑ a : Words (r + 1), ‖gjets (List.ofFn a.2)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hStep1 hDsPos.le
        _ ≤ Ds * (‖Psh r‖ ^ 2 * ((Fintype.card (Words (r + 1)) : ℝ) *
              (Dt * ∑ a : Words (r + 1), ‖jets (List.ofFn a.2)‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGSumBound (sq_nonneg _)) hDsPos.le
        _ = Csq * ∑ a : Words (r + 1), ‖jets (List.ofFn a.2)‖ ^ 2 := by
          dsimp only [Csq]
          ring
    exact norm_le_of_sq_le_mul_sum_sq (fun a : Words (r + 1) => ‖jets (List.ofFn a.2)‖)
      ‖out word‖ Csq (fun _ => norm_nonneg _) hCsqNonneg hOutSq

end PublicTheorem

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointIsItsActualPeriodicGraph
