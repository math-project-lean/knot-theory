import KnotHolonomy.ProofExecution20261113.OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests

noncomputable section
open Filter Set MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicFiniteFourierCoresApproximateEveryActualOrderedJet

open KnotHolonomy.ProofExecution20261113.FourTorusExactFourierModeProjection
open KnotHolonomy.ProofExecution20261113.FourTorusPhysicalChartScalingAndFourier
open scoped ComplexConjugate

local instance fixedUnitCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Phys := EuclideanSpace ℝ (Fin 4)
private abbrev Mode := Fin 4 → ℤ
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev torusVolume := (volume : Measure Torus)
private abbrev ScalarLp := Lp ℂ 2 torusVolume
private abbrev VectorLp (r : ℕ) := Lp (Color r) 2 torusVolume
private abbrev FB : HilbertBasis Mode ℂ ScalarLp := UnitAddTorus.mFourierBasis

private abbrev physicalCoeff {r : ℕ} (i : Fin r) : VectorLp r →L[ℝ] ScalarLp :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).compLpL 2 torusVolume

private def insertFiber {r : ℕ} (i : Fin r) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i 1)).comp Complex.reCLM

private def insertCoeff {r : ℕ} (i : Fin r) : ScalarLp →L[ℝ] VectorLp r :=
  (insertFiber i).compLpL 2 torusVolume

private theorem physicalCoeff_value {r : ℕ} (i : Fin r) (f : VectorLp r) :
    physicalCoeff i f =ᵐ[torusVolume] fun p => ((f p i : ℝ) : ℂ) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).coeFn_compLpL f

private theorem physicalCoeff_real {r : ℕ} (i : Fin r) (f : VectorLp r) :
    ∀ᵐ p ∂torusVolume, (physicalCoeff i f p).im = 0 := by
  filter_upwards [physicalCoeff_value i f] with p hp
  rw [hp, Complex.ofReal_im]

private theorem insertFiber_coord {r : ℕ} (i s : Fin r) (z : ℂ) :
    insertFiber i z s = if s = i then z.re else 0 := by
  change (z.re • EuclideanSpace.single i (1 : ℝ)) s = _
  simp only [PiLp.smul_apply, PiLp.single_apply]
  split <;> simp

private theorem insert_value {r : ℕ} (i : Fin r) (g : ScalarLp) :
    insertCoeff i g =ᵐ[torusVolume] fun z => insertFiber i (g z) :=
  (insertFiber i).coeFn_compLpL g

private theorem coordinate_sum {r : ℕ} (s : Fin r) (a : Fin r → Color r) :
    (∑ i : Fin r, a i) s = ∑ i : Fin r, a i s :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) s) a Finset.univ

private theorem reconstruct_same_field {r : ℕ} (g : VectorLp r) :
    (∑ s : Fin r, insertCoeff s (physicalCoeff s g)) = g := by
  have h (s : Fin r) : insertCoeff s (physicalCoeff s g) =ᵐ[torusVolume]
      fun z => insertFiber s ((g z s : ℝ) : ℂ) := by
    filter_upwards [insert_value s (physicalCoeff s g), physicalCoeff_value s g] with z hi hc
    rw [hi, hc]
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun s : Fin r => insertCoeff s (physicalCoeff s g)),
    ae_all_iff.2 h] with z hSum hs
  apply PiLp.ext
  intro s
  change ((∑ s : Fin r, insertCoeff s (physicalCoeff s g)) z) s = _
  rw [hSum]
  change (∑ i : Fin r, insertCoeff i (physicalCoeff i g) z) s = _
  rw [coordinate_sum]
  simp only [hs, insertFiber_coord, Complex.ofReal_re, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private abbrev physicalPeriod : ℝ := 2 * Real.pi

private abbrev physicalRead (z : Torus) : Phys :=
  WithLp.toLp 2 (physicalPeriod •
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).val)

private abbrev latticePoint (m : Mode) : Phys :=
  WithLp.toLp 2 (fun i => physicalPeriod * (m i : ℝ))

private abbrev coordinateDir (i : Fin 4) : Phys := EuclideanSpace.single i 1

private def frequency (i : Fin 4) (k : Mode) : ℂ := Complex.I * (k i : ℂ)

private theorem frequency_neg (i : Fin 4) (k : Mode) :
    frequency i (-k) = -frequency i k := by
  simp only [frequency, Pi.neg_apply, Int.cast_neg, mul_neg]

private def phaseForm (k : Mode) : Phys →L[ℝ] ℂ :=
  ∑ i : Fin 4, frequency i k • (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i))

private theorem phaseForm_apply (k : Mode) (x : Phys) :
    phaseForm k x = Complex.I * ∑ i : Fin 4, (k i : ℂ) * (x i : ℂ) := by
  simp only [phaseForm, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (Complex.I * (k i : ℂ)) * (x i : ℂ) = Complex.I * ((k i : ℂ) * (x i : ℂ))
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

private theorem physicalCharacter_periodic (k m : Mode) (x : Phys) :
    physicalCharacter k (x + latticePoint m) = physicalCharacter k x := by
  unfold physicalCharacter
  rw [map_add, Complex.exp_add]
  suffices h : Complex.exp (phaseForm k (latticePoint m)) = 1 by rw [h, mul_one]
  let m' : ℤ := ∑ i : Fin 4, k i * m i
  have h : phaseForm k (latticePoint m) = (m' : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [phaseForm_apply]
    simp only [m', Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private def toUnitTorus (x : Phys) : Torus :=
  fun j => ((x j / physicalPeriod : ℝ) : UnitAddCircle)

private theorem character_on_quotient (k : Mode) (x : Phys) :
    UnitAddTorus.mFourier k (toUnitTorus x) = physicalCharacter k x := by
  change (∏ i : Fin 4, fourier (k i) ((x i / physicalPeriod : ℝ) : UnitAddCircle)) = _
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

private def vectorCore {r : ℕ} (g : VectorLp r) (n : ℕ) (x : Phys) : Color r :=
  WithLp.toLp 2 (fun s => (physicalSeries n (fun k => FB.repr (physicalCoeff s g) k) x).re)

private theorem vectorCore_smooth {r : ℕ} (g : VectorLp r) (n : ℕ) :
    ContDiff ℝ ∞ (vectorCore g n) := by
  apply (contDiff_piLp 2).2
  intro s
  exact Complex.reCLM.contDiff.comp (physicalSeries_smooth n (fun k => FB.repr (physicalCoeff s g) k))

private theorem vectorCore_periodic {r : ℕ} (g : VectorLp r) (n : ℕ)
    (k : Mode) (x : Phys) : vectorCore g n (x + latticePoint k) = vectorCore g n x := by
  apply PiLp.ext
  intro s
  change (physicalSeries n (fun j => FB.repr (physicalCoeff s g) j) (x + latticePoint k)).re =
    (physicalSeries n (fun j => FB.repr (physicalCoeff s g) j) x).re
  simp only [physicalSeries, physicalCharacter_periodic]

private theorem vectorCore_direction {r : ℕ} (g g' : VectorLp r) (n : ℕ) (i : Fin 4)
    (h : ∀ (s : Fin r) (k : Mode), FB.repr (physicalCoeff s g') k =
      frequency i k * FB.repr (physicalCoeff s g) k) (x : Phys) :
    fderiv ℝ (vectorCore g n) x (coordinateDir i) = vectorCore g' n x := by
  apply PiLp.ext
  intro s
  let a : Mode → ℂ := fun k => FB.repr (physicalCoeff s g) k
  have hv := ((EuclideanSpace.proj (𝕜 := ℝ) s).hasFDerivAt.comp x
    ((vectorCore_smooth g n).differentiable (by simp) x).hasFDerivAt).fderiv
  have he := congrArg (fun A : Phys →L[ℝ] ℝ => A (coordinateDir i)) hv
  change fderiv ℝ (fun y => (physicalSeries n a y).re) x (coordinateDir i) =
    (fderiv ℝ (vectorCore g n) x (coordinateDir i)) s at he
  change (fderiv ℝ (vectorCore g n) x (coordinateDir i)) s =
    (physicalSeries n (fun k => FB.repr (physicalCoeff s g') k) x).re
  rw [← he]
  have hr := (Complex.reCLM.hasFDerivAt.comp x
    ((physicalSeries_smooth n a).differentiable (by simp) x).hasFDerivAt).fderiv
  have hf := congrArg (fun A : Phys →L[ℝ] ℝ => A (coordinateDir i)) hr
  change fderiv ℝ (fun y => (physicalSeries n a y).re) x (coordinateDir i) =
    (fderiv ℝ (physicalSeries n a) x (coordinateDir i)).re at hf
  rw [hf, physicalSeries_direction]
  simp_rw [h s]
  rfl

private theorem physicalSeries_at_read (n : ℕ) (g : ScalarLp) :
    scalarCap n g =ᵐ[torusVolume]
      fun z => physicalSeries n (fun k => FB.repr g k) (physicalRead z) := by
  simpa only [physicalSeries, character_at_physical_read] using scalarCap_value n g

private def vectorCap {r : ℕ} (g : VectorLp r) (n : ℕ) : VectorLp r :=
  ∑ s : Fin r, insertCoeff s (scalarCap n (physicalCoeff s g))

private theorem vectorCap_value {r : ℕ} (g : VectorLp r) (n : ℕ) :
    vectorCap g n =ᵐ[torusVolume] fun z => vectorCore g n (physicalRead z) := by
  have h (s : Fin r) : insertCoeff s (scalarCap n (physicalCoeff s g)) =ᵐ[torusVolume]
      fun z => insertFiber s (physicalSeries n (fun k => FB.repr (physicalCoeff s g) k) (physicalRead z)) := by
    filter_upwards [insert_value s (scalarCap n (physicalCoeff s g)),
      physicalSeries_at_read n (physicalCoeff s g)] with z hi hc
    rw [hi, hc]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun s : Fin r => insertCoeff s (scalarCap n (physicalCoeff s g))),
    ae_all_iff.2 h] with z hSum hs
  apply PiLp.ext
  intro s
  change ((∑ s : Fin r, insertCoeff s (scalarCap n (physicalCoeff s g))) z) s = _
  rw [hSum]
  change (∑ s : Fin r, insertCoeff s (scalarCap n (physicalCoeff s g)) z) s =
    (physicalSeries n (fun k => FB.repr (physicalCoeff s g) k) (physicalRead z)).re
  rw [coordinate_sum]
  simp only [hs, insertFiber_coord, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem vectorCap_coefficient {r : ℕ} (g : VectorLp r) (n : ℕ) (s : Fin r) :
    physicalCoeff s (vectorCap g n) = scalarCap n (physicalCoeff s g) := by
  apply Lp.ext
  filter_upwards [physicalCoeff_value s (vectorCap g n), vectorCap_value g n,
    physicalSeries_at_read n (physicalCoeff s g),
    scalarCap_real n (physicalCoeff s g) (physicalCoeff_real s g)] with z hRead hv hCap hRe
  rw [hRead, hv]
  change ((physicalSeries n (fun k => FB.repr (physicalCoeff s g) k) (physicalRead z)).re : ℂ) = _
  rw [← hCap]
  simpa only [hRe, Complex.ofReal_zero, zero_mul, add_zero] using
    Complex.re_add_im (scalarCap n (physicalCoeff s g) z)

private theorem vectorCap_tendsto {r : ℕ} (g : VectorLp r) :
    Tendsto (vectorCap g) atTop (nhds g) := by
  have h (s : Fin r) : Tendsto (fun n => insertCoeff s (scalarCap n (physicalCoeff s g)))
      atTop (nhds (insertCoeff s (physicalCoeff s g))) :=
    ((insertCoeff s).continuous.tendsto _).comp (scalarCap_tendsto (physicalCoeff s g))
  have hSum := tendsto_finsetSum (s := (Finset.univ : Finset (Fin r))) (fun s _ => h s)
  rw [reconstruct_same_field g] at hSum
  exact hSum

private def modeTest {r : ℕ} (L : ℂ →L[ℝ] ℝ) (s : Fin r) (k : Mode) (x : Phys) : Color r :=
  L (physicalCharacter (-k) x) • EuclideanSpace.single s (1 : ℝ)

private theorem modeTest_smooth {r : ℕ} (L : ℂ →L[ℝ] ℝ) (s : Fin r) (k : Mode) :
    ContDiff ℝ ∞ (modeTest L s k) :=
  (L.contDiff.comp (physicalCharacter_smooth (-k))).smul contDiff_const

private theorem modeTest_periodic {r : ℕ} (L : ℂ →L[ℝ] ℝ) (s : Fin r) (k m : Mode) (x : Phys) :
    modeTest L s k (x + latticePoint m) = modeTest L s k x := by
  simp only [modeTest, physicalCharacter_periodic]

private theorem modeTest_fderiv {r : ℕ} (L : ℂ →L[ℝ] ℝ) (s : Fin r) (k : Mode)
    (i : Fin 4) (x : Phys) :
    fderiv ℝ (modeTest L s k) x (coordinateDir i) =
      -(L (frequency i k * physicalCharacter (-k) x) • EuclideanSpace.single s (1 : ℝ)) := by
  let T : ℂ →L[ℝ] Color r :=
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single s (1 : ℝ))).comp L
  have hcomp : HasFDerivAt (fun y => T (physicalCharacter (-k) y))
      (T.comp (physicalCharacter (-k) x • phaseForm (-k))) x :=
    T.hasFDerivAt.comp x (physicalCharacter_derivative (-k) x)
  have hf : fderiv ℝ (modeTest L s k) x = T.comp (physicalCharacter (-k) x • phaseForm (-k)) :=
    hcomp.fderiv
  rw [hf, ContinuousLinearMap.comp_apply, _root_.smul_apply, phaseForm_direction, frequency_neg]
  change L (physicalCharacter (-k) x * (-frequency i k)) • EuclideanSpace.single s (1 : ℝ) = _
  rw [show physicalCharacter (-k) x * (-frequency i k) = -(frequency i k * physicalCharacter (-k) x)
    by ring, map_neg, neg_smul]

private theorem inner_single_one {r : ℕ} (y : Color r) (s : Fin r) (c : ℝ) :
    inner ℝ y (c • EuclideanSpace.single s (1 : ℝ)) = c * y s := by
  rw [inner_smul_right, PiLp.inner_apply]
  have hterm (j : Fin r) :
      inner ℝ (y j) (EuclideanSpace.single s (1 : ℝ) j) = if j = s then y s else 0 := by
    simp only [PiLp.single_apply]
    split_ifs with h
    · subst h
      simp [RCLike.inner_apply]
    · exact inner_zero_right _
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem repr_integrable {r : ℕ} (s : Fin r) (k : Mode) (f : VectorLp r) :
    Integrable (fun z : Torus => physicalCharacter (-k) (physicalRead z) * ((f z s : ℝ) : ℂ))
      torusVolume := by
  have hb : FB (-k) =ᵐ[torusVolume] UnitAddTorus.mFourier (-k) := by
    change UnitAddTorus.mFourierBasis (-k) =ᵐ[torusVolume] UnitAddTorus.mFourier (-k)
    rw [UnitAddTorus.coe_mFourierBasis]
    exact UnitAddTorus.coeFn_mFourierLp 2 (-k)
  have hmul : Integrable (fun z : Torus => FB (-k) z * physicalCoeff s f z) torusVolume :=
    (Lp.memLp (FB (-k))).integrable_mul (Lp.memLp (physicalCoeff s f))
  refine hmul.congr ?_
  filter_upwards [hb, physicalCoeff_value s f] with z hz hf
  rw [hz, hf, character_at_physical_read]

private theorem repr_eq_integral {r : ℕ} (s : Fin r) (k : Mode) (f : VectorLp r) :
    FB.repr (physicalCoeff s f) k =
      ∫ z : Torus, physicalCharacter (-k) (physicalRead z) * ((f z s : ℝ) : ℂ) ∂torusVolume := by
  change UnitAddTorus.mFourierBasis.repr (physicalCoeff s f) k = _
  rw [UnitAddTorus.mFourierBasis_repr]
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  filter_upwards [physicalCoeff_value s f] with z hz
  rw [hz, character_at_physical_read, smul_eq_mul]

private theorem linear_mul_repr_eq_integral {r : ℕ} (L : ℂ →L[ℝ] ℝ) (c : ℂ)
    (s : Fin r) (k : Mode) (f : VectorLp r) :
    L (c * FB.repr (physicalCoeff s f) k) =
      ∫ z : Torus, inner ℝ (f z)
        (L (c * physicalCharacter (-k) (physicalRead z)) • EuclideanSpace.single s (1 : ℝ))
        ∂torusVolume := by
  rw [repr_eq_integral, ← integral_const_mul, ← L.integral_comp_comm ((repr_integrable s k f).const_mul c)]
  apply integral_congr_ae
  filter_upwards with z
  rw [inner_single_one]
  have hmul : c * (physicalCharacter (-k) (physicalRead z) * ((f z s : ℝ) : ℂ)) =
      (f z s) • (c * physicalCharacter (-k) (physicalRead z)) := by
    rw [Complex.real_smul]
    ring
  rw [hmul, map_smul, smul_eq_mul, mul_comm]

private theorem weak_deriv_fourier_coeff {r : ℕ} (u u' : VectorLp r) (i : Fin 4)
    (hWeak : ∀ v : Phys → Color r, ContDiff ℝ ∞ v →
      (∀ k : Mode, ∀ x : Phys, v (x + latticePoint k) = v x) →
      (∫ z : Torus, inner ℝ (u' z) (v (physicalRead z)) ∂torusVolume) =
        -(∫ z : Torus, inner ℝ (u z) (fderiv ℝ v (physicalRead z) (coordinateDir i)) ∂torusVolume))
    (s : Fin r) (k : Mode) :
    FB.repr (physicalCoeff s u') k = frequency i k * FB.repr (physicalCoeff s u) k := by
  have hL (L : ℂ →L[ℝ] ℝ) :
      L (FB.repr (physicalCoeff s u') k) = L (frequency i k * FB.repr (physicalCoeff s u) k) := by
    have h1 := linear_mul_repr_eq_integral L 1 s k u'
    simp only [one_mul] at h1
    rw [h1]
    change (∫ z : Torus, inner ℝ (u' z) (modeTest L s k (physicalRead z)) ∂torusVolume) = _
    rw [hWeak (modeTest L s k) (modeTest_smooth L s k) (modeTest_periodic L s k)]
    simp_rw [modeTest_fderiv, inner_neg_right, integral_neg, neg_neg]
    exact (linear_mul_repr_eq_integral L (frequency i k) s k u).symm
  exact Complex.ext (hL Complex.reCLM) (hL Complex.imCLM)

private theorem vectorCore_foldr {r : ℕ} (m : ℕ) (jets : List (Fin 4) → VectorLp r)
    (hStep : ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m →
      ∀ (s : Fin r) (k : Mode),
        FB.repr (physicalCoeff s (jets (i :: word))) k =
          frequency i k * FB.repr (physicalCoeff s (jets word)) k)
    (n : ℕ) :
    ∀ (word : List (Fin 4)), word.length ≤ m →
      word.foldr (fun (i : Fin 4) (v : Phys → Color r) x => fderiv ℝ v x (coordinateDir i))
        (vectorCore (jets []) n) = vectorCore (jets word) n
  | [], _ => rfl
  | i :: word, hlen => by
    have hlt : word.length < m := by simpa [List.length_cons] using hlen
    have ih := vectorCore_foldr m jets hStep n word hlt.le
    change (fun x => fderiv ℝ
      (word.foldr (fun (j : Fin 4) (v : Phys → Color r) y => fderiv ℝ v y (coordinateDir j))
        (vectorCore (jets []) n)) x (coordinateDir i)) = vectorCore (jets (i :: word)) n
    rw [ih]
    exact funext (vectorCore_direction (jets word) (jets (i :: word)) n i (hStep word i hlt))

theorem the_same_periodic_scalar_and_all_finite_ordered_weak_jets_have_one_smooth_fourier_core_sequence :
∀ r : ℕ,
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let E := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℝ (Fin r);
  let A := UnitAddTorus (Fin 4);
  let μ := (volume : Measure A);
  let H := Lp C 2 μ;
  let LC := Lp ℂ 2 μ;
  let F : HilbertBasis (Fin 4 → ℤ) ℂ LC := UnitAddTorus.mFourierBasis;
  let coeff := fun s : Fin r =>
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) s)).compLpL 2 μ;
  let period := 2 * Real.pi;
  let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => period * (n i : ℝ)) : E);
  let physRead := fun z : A => (WithLp.toLp 2
    (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let cap := fun (n : ℕ) (k : Fin 4 → ℤ) => ∀ i : Fin 4, (k i).natAbs ≤ n;
  let δ := fun (i : Fin 4) (v : E → C) x => fderiv ℝ v x (dir i);
  let δword := fun (word : List (Fin 4)) (v : E → C) => word.foldr δ v;
  let Periodic := fun (v : E → C) => ∀ k : Fin 4 → ℤ, ∀ x, v (x + lattice k) = v x;
  ∀ (m : ℕ) (jets : List (Fin 4) → H),
    (∀ (word : List (Fin 4)) (i : Fin 4), word.length < m →
      ∀ v : E → C, ContDiff ℝ ∞ v → Periodic v →
        (∫ z : A, inner ℝ (jets (i :: word) z) (v (physRead z)) ∂μ) =
          -(∫ z : A, inner ℝ (jets word z) (δ i v (physRead z)) ∂μ)) →
    ∃ (v : ℕ → E → C) (approx : List (Fin 4) → ℕ → H),
      (∀ n, ContDiff ℝ ∞ (v n) ∧ Periodic (v n)) ∧
      (∀ word, word.length ≤ m → ∀ n,
        (fun z : A => approx word n z) =ᵐ[μ] fun z => δword word (v n) (physRead z)) ∧
      (∀ word, word.length ≤ m → ∀ n s k,
        F.repr (coeff s (approx word n)) k =
          if cap n k then F.repr (coeff s (jets word)) k else 0) ∧
      ∀ word, word.length ≤ m → Tendsto (approx word) atTop (nhds (jets word))
:= by
  intro r
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  intro m jets hWeak
  have hStep (word : List (Fin 4)) (i : Fin 4) (hlt : word.length < m) :
      ∀ (s : Fin r) (k : Mode),
        FB.repr (physicalCoeff s (jets (i :: word))) k =
          frequency i k * FB.repr (physicalCoeff s (jets word)) k :=
    weak_deriv_fourier_coeff (jets word) (jets (i :: word)) i (hWeak word i hlt)
  refine ⟨vectorCore (jets []), fun word => vectorCap (jets word), ?_, ?_, ?_, ?_⟩
  · exact fun n => ⟨vectorCore_smooth (jets []) n, vectorCore_periodic (jets []) n⟩
  · intro word hlen n
    filter_upwards [vectorCap_value (jets word) n] with z hz
    have hFold := congrFun (vectorCore_foldr m jets hStep n word hlen) (physicalRead z)
    exact hz.trans hFold.symm
  · intro word _ n s k
    change FB.repr (physicalCoeff s (vectorCap (jets word) n)) k = _
    rw [vectorCap_coefficient, scalarCap_coeff]
    by_cases hk : k ∈ modeBox n
    · rw [ite_eq_left hk, ite_eq_left ((mem_modeBox n k).1 hk)]
    · rw [ite_eq_right hk, ite_eq_right (mt (mem_modeBox n k).2 hk)]
  · intro word _
    exact vectorCap_tendsto (jets word)

end KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicFiniteFourierCoresApproximateEveryActualOrderedJet
