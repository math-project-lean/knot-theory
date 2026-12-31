import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts
import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian
import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch

noncomputable section
open Set Filter Function Complex KnotHolonomy.ProofExecution20261113
open scoped BigOperators Matrix Matrix.Norms.Elementwise _root_.Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalKillingTransitionsAreSmoothOnTheirActualRegularOverlaps

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B847:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B837_B838_B836_AND_MATHLIB"

open scoped ComplexConjugate

private abbrev ComplexMatrix := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

private def normalUnit (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

private theorem normalUnit_norm {z : ℂ} (hz : z ≠ 0) : ‖normalUnit z‖ = 1 := by
  rw [normalUnit, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz)]

private theorem normalUnit_continuousAt {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt normalUnit z := by
  exact continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

private def phaseEntries (ell : ℕ) (a : ℂ) : Fin 2 → ℂ :=
  ![a ^ (-(ell : ℤ)), a ^ ell]

private def phase (ell : ℕ) (a : ℂ) : ComplexMatrix :=
  Matrix.diagonal (phaseEntries ell a)

private def kill (ell : ℕ) (z : ℂ) : ComplexMatrix :=
  if z = 0 then 1 else phase ell (normalUnit z)

private theorem phase_norm (ell : ℕ) {a : ℂ} (ha : ‖a‖ = 1) (i : Fin 2) :
    ‖phaseEntries ell a i‖ = 1 := by
  fin_cases i <;> simp [phaseEntries,norm_pow,ha]

private theorem phase_entry (ell : ℕ) (a : ℂ) (U : ComplexMatrix) (i j : Fin 2) :
    ((phase ell a).conjTranspose * U * phase ell a) i j =
      (conj (phaseEntries ell a i) * U i j) * phaseEntries ell a j := by
  rw [phase,Matrix.mul_diagonal,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul]
  rfl

private theorem original_phase_distinct {n ell : ℕ} {a : ℂ} (hPos : 0 < 2 * ell)
    (hLt : 2 * ell < n) (ha : IsPrimitiveRoot a n) :
    phaseEntries ell a 0 ≠ phaseEntries ell a 1 := by
  intro he
  have ha₀ : a ≠ 0 := norm_ne_zero_iff.mp ((ha.norm'_eq_one (by omega)).trans_ne one_ne_zero)
  have he' : (a ^ ell)⁻¹ = a ^ ell := by
    simpa [phaseEntries,zpow_neg,zpow_natCast] using he
  have hp : a ^ (2 * ell) = 1 := calc
    _ = a ^ ell * a ^ ell := by rw [two_mul,pow_add]
    _ = (a ^ ell)⁻¹ * a ^ ell := congrArg (fun x : ℂ => x * a ^ ell) he'.symm
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero ell ha₀)
  exact (not_le_of_gt hLt) (Nat.le_of_dvd hPos ((ha.pow_eq_one_iff_dvd _).mp hp))

private theorem matrix_axis_off_diagonal (ell : ℕ) {a : ℂ} (hUnit : (phase ell a).conjTranspose * phase ell a = 1)
    (hDifferent : phaseEntries ell a 0 ≠ phaseEntries ell a 1) (U : ComplexMatrix)
    (hEq : U = phase ell a * U * (phase ell a).conjTranspose) : U 0 1 = 0 ∧ U 1 0 = 0 := by
  have hComm : U * phase ell a = phase ell a * U := calc
    _ = (phase ell a * U * (phase ell a).conjTranspose) * phase ell a :=
      congrArg (fun W : ComplexMatrix => W * phase ell a) hEq
    _ = _ := by rw [mul_assoc,hUnit,mul_one]
  have hCoeff (i j : Fin 2) (hij : phaseEntries ell a i ≠ phaseEntries ell a j) : U i j = 0 := by
    have he : (U * phase ell a) i j = (phase ell a * U) i j :=
      congrArg (fun W : ComplexMatrix => W i j) hComm
    rw [phase,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (U i j)] at he
    have hZero : (phaseEntries ell a i - phaseEntries ell a j) * U i j = 0 := by
      rw [sub_mul,he,sub_self]
    exact (mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr hij)
  exact ⟨hCoeff 0 1 hDifferent,hCoeff 1 0 hDifferent.symm⟩

run_cmd recordBoundary "SAME_PHASE_AND_AXIS_NORM"

private def gauged {D : Type} (ell : ℕ) (N : D → ℂ) (U : D → ComplexMatrix)
    (p : D) : ComplexMatrix :=
  (kill ell (N p)).conjTranspose * U p * kill ell (N p)

private theorem gauged_axis {D : Type} (ell : ℕ) (N : D → ℂ) (U : D → ComplexMatrix)
    (p : D) (hp : N p = 0) : gauged ell N U p = U p := by
  simp [gauged,kill,hp]

private theorem gauged_diagonal {D : Type} (ell : ℕ) (N : D → ℂ) (U : D → ComplexMatrix)
    (p : D) (i : Fin 2) : gauged ell N U p i i = U p i i := by
  by_cases hz : N p = 0
  · rw [gauged_axis ell N U p hz]
  · rw [gauged,kill,ite_eq_right hz,phase_entry]
    have hn := phase_norm ell (normalUnit_norm hz) i
    rw [← Complex.inv_eq_conj hn,mul_comm _ (U p i i),mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)),mul_one]

private theorem gauged_entry_norm {D : Type} (ell : ℕ) (N : D → ℂ) (U : D → ComplexMatrix)
    (p : D) (i j : Fin 2) : ‖gauged ell N U p i j‖ = ‖U p i j‖ := by
  by_cases hz : N p = 0
  · rw [gauged_axis ell N U p hz]
  · rw [gauged,kill,ite_eq_right hz,phase_entry,norm_mul,norm_mul,Complex.norm_conj,
      phase_norm ell (normalUnit_norm hz) i,phase_norm ell (normalUnit_norm hz) j,one_mul,mul_one]

private theorem gauged_continuous {D : Type} [TopologicalSpace D] (ell : ℕ)
    (N : D → ℂ) (hN : Continuous N) (U : D → ComplexMatrix) (hU : Continuous U)
    (ho : ∀ p, N p = 0 → U p 0 1 = 0 ∧ U p 1 0 = 0) :
    Continuous (gauged ell N U) := by
  apply continuous_matrix
  intro i j
  by_cases hij : i = j
  · subst j
    have hEntry : Continuous (fun p => U p i i) :=
      (continuous_apply i).comp ((continuous_apply i).comp hU)
    simpa only [gauged_diagonal] using hEntry
  apply continuous_iff_continuousAt.mpr
  intro p
  have hEntry : Continuous (fun p => U p i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hU)
  by_cases hp : N p = 0
  · have h0 : U p i j = 0 := by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact (ho p hp).1
      · exact (ho p hp).2
      · exact (hij rfl).elim
    change Tendsto (fun q => gauged ell N U q i j) (𝓝 p) (𝓝 (gauged ell N U p i j))
    rw [gauged_axis ell N U p hp,h0]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [gauged_entry_norm]
    have hAt : ContinuousAt (fun q => U q i j) p := hEntry.continuousAt
    simpa only [ContinuousAt,h0,norm_zero] using hAt.norm
  · let a : D → ℂ := fun q => normalUnit (N q)
    have hAt : ContinuousAt N p := hN.continuousAt
    have hA : ContinuousAt a p := (normalUnit_continuousAt hp).comp' hAt
    have ha₀ : a p ≠ 0 := norm_ne_zero_iff.mp ((normalUnit_norm hp).trans_ne one_ne_zero)
    have hD (k : Fin 2) : ContinuousAt (fun q => phaseEntries ell (a q) k) p := by
      fin_cases k
      · simpa [phaseEntries] using hA.zpow₀ (-(ell : ℤ)) (Or.inl ha₀)
      · simpa [phaseEntries] using hA.zpow₀ (ell : ℤ) (Or.inl ha₀)
    have hCont : ContinuousAt
        (fun q => conj (phaseEntries ell (a q) i) * U q i j * phaseEntries ell (a q) j) p :=
      ((Complex.continuous_conj.continuousAt.comp (hD i)).mul hEntry.continuousAt).mul (hD j)
    apply hCont.congr
    filter_upwards [hAt.eventually_ne hp] with q hq
    simp only [gauged,kill,ite_eq_right hq,phase_entry,a]

private theorem gauged_step {D : Type} (ell : ℕ) (N : D → ℂ) (U : D → ComplexMatrix)
    (tau : ComplexMatrix) (hAdj : tau.conjTranspose * tau = 1)
    (x y : D) (hKill : kill ell (N y) = tau * kill ell (N x))
    (hU : U y = tau * U x * tau.conjTranspose) : gauged ell N U y = gauged ell N U x := by
  rw [gauged,gauged,hKill,hU,Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  conv_lhs => rw [← mul_assoc tau.conjTranspose,hAdj,one_mul]
  conv_lhs => rw [← mul_assoc tau.conjTranspose,hAdj,one_mul]

private abbrev E4 := S4StereographicMetric.E4
private abbrev Coord4 := (ℝ × ℝ) × ℂ

private def normal4 (x : E4) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I

private def coords (x : E4) : Coord4 := ((x 0,x 1),normal4 x)

private theorem normal4_contDiff : ContDiff ℝ ∞ normal4 := by
  have h (i : Fin 4) : ContDiff ℝ ∞ (fun x : E4 => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (Complex.ofRealCLM.contDiff.comp (h 2)).add
    ((Complex.ofRealCLM.contDiff.comp (h 3)).mul contDiff_const)

private theorem eq_of_coordinates {x y : E4} (h0 : x 0 = y 0)
    (h1 : x 1 = y 1) (hZ : normal4 x = normal4 y) : x = y := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · simpa [normal4] using congrArg Complex.re hZ
  · simpa [normal4] using congrArg Complex.im hZ

private theorem coords_injective : Injective coords := by
  intro x y h
  exact eq_of_coordinates (congrArg (fun p : Coord4 => p.1.1) h)
    (congrArg (fun p : Coord4 => p.1.2) h) (congrArg Prod.snd h)

private def withNormal (x : E4) (z : ℂ) : E4 := !₂[x 0,x 1,z.re,z.im]

private theorem withNormal_z (x : E4) (z : ℂ) : normal4 (withNormal x z) = z :=
  Complex.re_add_im z

private def angular (n : ℕ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * normalUnit z ^ n

private def literalQuotient (n : ℕ) (x : E4) : E4 := withNormal x (angular n (normal4 x))

private abbrev regular : Set E4 := {x | normal4 x ≠ 0}

private theorem regular_open : IsOpen regular :=
  isOpen_compl_singleton.preimage normal4_contDiff.continuous

private theorem inverse_germ (q : E4 → E4) (hSmooth : ContDiffOn ℝ ∞ q regular)
    (hDet : ∀ x ∈ regular, 0 < LinearMap.det (fderiv ℝ q x).toLinearMap) (x : E4)
    (hx : x ∈ regular) :
    ∃ r : E4 → E4, r (q x) = x ∧ ContDiffAt ℝ ∞ r (q x) ∧
      (∀ᶠ y in 𝓝 (q x), q (r y) = y) ∧ (∀ᶠ y in 𝓝 x, r (q y) = y) := by
  have hAt := hSmooth.contDiffAt (regular_open.mem_nhds hx)
  have hf : HasFDerivAt q (fderiv ℝ q x) x := (hAt.differentiableAt (by simp)).hasFDerivAt
  have hUnit : (fderiv ℝ q x).det ≠ 0 := (hDet x hx).ne'
  let e := (fderiv ℝ q x).toContinuousLinearEquivOfDetNeZero hUnit
  have he : HasFDerivAt q (e : E4 →L[ℝ] E4) x := by
    unfold e
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hf
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let r := hAt.localInverse he hinf
  have hStrict := hAt.hasStrictFDerivAt' he hinf
  exact ⟨r,hAt.localInverse_apply_image he hinf,hAt.to_localInverse he hinf,
    hStrict.eventually_right_inverse,hStrict.eventually_left_inverse⟩

private theorem open_saturated_restriction (q : E4 → E4) (ho : IsOpenMap q) (U : Set E4)
    (hs : ∀ x y : E4, q x = q y → x ∈ U → y ∈ U) :
    IsOpenMap (fun x : U => (⟨q x,⟨x.val,x.property,rfl⟩⟩ : (q '' U : Set E4))) := by
  let V := q '' U
  have hUV : U = q ⁻¹' V := by
    ext x
    constructor
    · intro hx
      exact ⟨x,hx,rfl⟩
    · rintro ⟨a,ha,he⟩
      exact hs a x he ha
  let e : U ≃ₜ (q ⁻¹' V) := Homeomorph.setCongr hUV
  exact (ho.restrictPreimage V).comp e.isOpenMap

private theorem kill_one (ell : ℕ) : kill ell 1 = 1 := by
  rw [kill,ite_eq_right one_ne_zero,phase,← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [phaseEntries,normalUnit]

private theorem smooth_normalUnit {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ normalUnit z := by
  have hRadius : ContDiffAt ℝ ∞ (fun t : ℂ => (‖t‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℂ hz)
  unfold normalUnit
  simp only [div_eq_mul_inv]
  exact (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := z)).mul
    (hRadius.fun_inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))

private theorem smooth_gauged_at (ell : ℕ) (U : E4 → ComplexMatrix) {x : E4}
    (hU : ContDiffAt ℝ ∞ U x) (hx : normal4 x ≠ 0) :
    ContDiffAt ℝ ∞ (gauged ell normal4 U) x := by
  let a : E4 → ℂ := fun y => normalUnit (normal4 y)
  have hA : ContDiffAt ℝ ∞ a x := (smooth_normalUnit hx).comp x normal4_contDiff.contDiffAt
  have ha₀ : a x ≠ 0 := norm_ne_zero_iff.mp ((normalUnit_norm hx).trans_ne one_ne_zero)
  have hEntry (i : Fin 2) : ContDiffAt ℝ ∞ (fun y => phaseEntries ell (a y) i) x := by
    fin_cases i
    · simpa [phaseEntries,zpow_neg,zpow_natCast] using (hA.pow ell).fun_inv (pow_ne_zero ell ha₀)
    · simpa [phaseEntries] using hA.pow ell
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  have hUij := contDiffAt_pi.mp ((contDiffAt_pi.mp hU) i) j
  have hi : ContDiffAt ℝ ∞ (fun y => conj (phaseEntries ell (a y) i)) x :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x (hEntry i)
  have h : ContDiffAt ℝ ∞
      (fun y => (conj (phaseEntries ell (a y) i) * U y i j) * phaseEntries ell (a y) j) x :=
    (hi.mul hUij).mul (hEntry j)
  apply h.congr_of_eventuallyEq
  have hv : ∀ᶠ y in 𝓝 x, normal4 y ≠ 0 := regular_open.eventually_mem hx
  filter_upwards [hv] with y hy
  simp only [gauged,kill,ite_eq_right hy,phase_entry,a]

run_cmd recordBoundary "LOCAL_TWO_SIDED_INVERSE_AND_SMOOTH_GAUGE"

theorem the_original_Killing_transitions_are_smooth_on_their_actual_regular_overlaps :
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let O := {x : E4 | z4 x ≠ 0};
let unit := fun z : ℂ => z / (‖z‖ : ℂ);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ));
  let tau : K := Matrix.diagonal ![ζ ^ (-(ell : ℤ)), ζ ^ ell];
  let Kill := fun z : ℂ =>
    if z = 0 then (1 : K) else Matrix.diagonal ![unit z ^ (-(ell : ℤ)), unit z ^ ell];
  ∃ q : ContinuousMap E4 E4,
    IsOpenMap q ∧ Surjective q ∧
    (∀ x : E4, q x 0 = x 0 ∧ q x 1 = x 1 ∧
      z4 (q x) = (‖z4 x‖ : ℂ) * unit (z4 x) ^ ν) ∧
    (∀ x ∈ O, ∃ r : E4 → E4,
      r (q x) = x ∧ ContDiffAt ℝ ∞ r (q x) ∧
        (∀ᶠ y in 𝓝 (q x), q (r y) = y) ∧ (∀ᶠ y in 𝓝 x, r (q y) = y)) ∧
    ∀ (U : Set E4) (up : ContinuousMap U G),
      IsOpen U →
      (∀ x y : E4, q x = q y → x ∈ U → y ∈ U) →
      (∀ x y : U, (x : E4) 0 = (y : E4) 0 → (x : E4) 1 = (y : E4) 1 →
        z4 y = ζ * z4 x → (up y : K) = tau * (up x : K) * tau.conjTranspose) →
      (ContDiffOn ℝ ∞ (fun x : E4 => @dite K (x ∈ U) (Classical.propDecidable _) (fun hx => (up ⟨x,hx⟩ : K)) (fun _ => 0)) (U ∩ O)) →
      let Q := fun x : U => (⟨q x, ⟨x.val,x.property,rfl⟩⟩ : (q '' U : Set E4));
      ∃! down : ContinuousMap (q '' U : Set E4) G,
        (∀ x : U, (down (Q x) : K) =
          (Kill (z4 x)).conjTranspose * (up x : K) * Kill (z4 x)) ∧
        (∀ x : U, z4 x = 0 → down (Q x) = up x) ∧
        ContDiffOn ℝ ∞
          (fun y : E4 => @dite K (y ∈ q '' U) (Classical.propDecidable _) (fun hy => (down ⟨y,hy⟩ : K)) (fun _ => 0))
          (q '' U ∩ O) := by
  classical
  intro E4' K G z4 O unit ν ell hPos hLt ζ tau Kill
  have hν : 0 < ν := hPos.trans hLt
  obtain ⟨q,_,_,_,ho,hs,_,_,hqCoord,_⟩ :=
    OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts.the_original_sphere_angular_quotient_commutes_with_its_two_native_charts
      ν ell hPos hLt
  obtain ⟨qPair,_,_,hPair,hPairNorm,hPairFib,hKill,_⟩ :=
    OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch.the_original_radius_preserving_killing_gauge_descends_its_actual_clutch
      ν ell hPos hLt (ℝ × ℝ)
  have hCoordinates (x : E4) : coords (q x) = qPair (coords x) := by
    calc
      coords (q x) = ((x 0,x 1),angular ν (normal4 x)) := by
        apply Prod.ext
        · exact Prod.ext (hqCoord x).1 (hqCoord x).2.1
        · exact (hqCoord x).2.2.1
      _ = qPair (coords x) := (hPair (coords x)).symm
  have hNorm (x : E4) : ‖z4 (q x)‖ = ‖z4 x‖ :=
    (congrArg (fun p : Coord4 => ‖p.2‖) (hCoordinates x)).trans (hPairNorm (coords x))
  have hFibre (x y : E4) : q x = q y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧
      ∃ r : ℕ, r < ν ∧ z4 y = ζ ^ r * z4 x := by
    rw [← coords_injective.eq_iff,hCoordinates,hCoordinates,hPairFib]
    change ((x 0,x 1) = (y 0,y 1) ∧ _) ↔ _
    rw [Prod.mk.injEq,and_assoc]
    exact Iff.rfl
  have hFormula : (q : E4 → E4) = literalQuotient ν := by
    funext x
    exact eq_of_coordinates (hqCoord x).1 (hqCoord x).2.1
      ((hqCoord x).2.2.1.trans (withNormal_z x (angular ν (normal4 x))).symm)
  have h838 :=
    OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian.the_original_angular_map_has_its_positive_cover_jacobian
  have hQsm : ContDiffOn ℝ ∞ q regular := by
    rw [hFormula]
    exact (h838.1 ν).1
  have hQdet (x : E4) (hx : x ∈ regular) : 0 < LinearMap.det (fderiv ℝ q x).toLinearMap := by
    rw [hFormula]
    exact ((h838.2 ν hν).2 x hx).2.2.1
  have hInv := inverse_germ q hQsm hQdet
  refine ⟨q,ho,hs,fun x => ⟨(hqCoord x).1,(hqCoord x).2.1,(hqCoord x).2.2.1⟩,hInv,?_⟩
  intro U up hUopen hSat hUpEq hUpSmooth Q
  have hTauMem : tau ∈ G := by
    have h : Kill (ζ * 1) = tau * Kill 1 := (hKill 1).2 one_ne_zero
    have hk : Kill 1 = 1 := kill_one ell
    rw [mul_one,hk,mul_one] at h
    rw [← h]
    exact (hKill ζ).1
  have hAdj : tau.conjTranspose * tau = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hTauMem).1
  have hζ : IsPrimitiveRoot ζ ν := Complex.isPrimitiveRoot_exp ν hν.ne'
  have hζnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one hν.ne'
  let N : U → ℂ := fun x => z4 x
  let V : U → ComplexMatrix := fun x => (up x : K)
  have hN : Continuous N := normal4_contDiff.continuous.comp continuous_subtype_val
  have hV : Continuous V := continuous_subtype_val.comp up.continuous
  have hAxisEntry (x : U) (hx : N x = 0) : V x 0 1 = 0 ∧ V x 1 0 = 0 := by
    apply matrix_axis_off_diagonal ell (a := ζ) hAdj (original_phase_distinct hPos hLt hζ)
    apply hUpEq x x rfl rfl
    change z4 (x : E4) = 0 at hx
    rw [hx,mul_zero]
  have hMem (x : U) : gauged ell N V x ∈ SU2 := by
    have hk : kill ell (N x) ∈ SU2 := (hKill (N x)).1
    have hstar : (kill ell (N x)).conjTranspose ∈ SU2 :=
      ((⟨kill ell (N x),hk⟩ : SU2)⁻¹).property
    exact SU2.mul_mem (SU2.mul_mem hstar (up x).property) hk
  let upstairs : C(U,SU2) :=
    ⟨fun x => ⟨gauged ell N V x,hMem x⟩,
      (gauged_continuous ell N hN V hV hAxisEntry).subtype_mk hMem⟩
  have hStep (x y : U) (h0 : (x : E4) 0 = (y : E4) 0)
      (h1 : (x : E4) 1 = (y : E4) 1) (hZ : N y = ζ * N x) :
      gauged ell N V y = gauged ell N V x := by
    by_cases hx : N x = 0
    · have he : N x = N y := by rw [hZ,hx,mul_zero]
      have hxy : x = y := Subtype.ext (eq_of_coordinates h0 h1 he)
      rw [hxy]
    · apply gauged_step ell N V tau hAdj x y
      · rw [hZ]
        exact (hKill (N x)).2 hx
      · exact hUpEq x y h0 h1 hZ
  have hOrbit (x : U) (r : ℕ) : ∀ (y : U), r < ν →
      (x : E4) 0 = (y : E4) 0 → (x : E4) 1 = (y : E4) 1 →
      N y = ζ^r * N x → gauged ell N V y = gauged ell N V x := by
    induction r with
    | zero =>
        intro y _ h0 h1 hZ
        have he : N x = N y := by simpa only [pow_zero,one_mul] using hZ.symm
        have hxy : x = y := Subtype.ext (eq_of_coordinates h0 h1 he)
        rw [hxy]
    | succ r ih =>
        intro y hr h0 h1 hZ
        have hr' : r < ν := (Nat.lt_succ_self r).trans hr
        let w0 := withNormal (x : E4) (ζ ^ r * N x)
        have hWz0 : z4 w0 = ζ ^ r * N x := withNormal_z _ _
        have hQw : q x = q w0 := (hFibre (x : E4) w0).mpr ⟨rfl,rfl,r,hr',hWz0⟩
        let w : U := ⟨w0,hSat (x : E4) w0 hQw x.property⟩
        have hw0 : (x : E4) 0 = (w : E4) 0 := rfl
        have hw1 : (x : E4) 1 = (w : E4) 1 := rfl
        have hwZ : N w = ζ^r * N x := hWz0
        have hyZ : N y = ζ * N w := by rw [hZ,hwZ,pow_succ',mul_assoc]
        exact (hStep w y (hw0.symm.trans h0) (hw1.symm.trans h1) hyZ).trans (ih w hr' hw0 hw1 hwZ)
  have hFactors : Function.FactorsThrough upstairs Q := by
    intro x y h
    have he : q (x : E4) = q (y : E4) := congrArg Subtype.val h
    obtain ⟨h0,h1,r,hr,hZ⟩ := (hFibre (x : E4) (y : E4)).mp he
    exact Subtype.ext (hOrbit x r y hr h0 h1 hZ).symm
  have hQopen : IsOpenMap Q := open_saturated_restriction q ho U hSat
  have hQsurj : Surjective Q := by
    rintro ⟨y,x,hx,he⟩
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  have hQcont : Continuous Q := (q.continuous.comp continuous_subtype_val).subtype_mk _
  let Qmap : C(U,(q '' U : Set E4)) := ⟨Q,hQcont⟩
  let hQuot : Topology.IsQuotientMap (Qmap : U → (q '' U : Set E4)) :=
    hQopen.isQuotientMap hQcont hQsurj
  have hFactorsMap : Function.FactorsThrough upstairs Qmap := hFactors
  let down : C((q '' U : Set E4),SU2) := hQuot.lift (f := Qmap) upstairs hFactorsMap
  have hLift (x : U) : down (Q x) = upstairs x :=
    DFunLike.congr_fun (hQuot.lift_comp (f := Qmap) upstairs hFactorsMap) x
  have hRead (x : U) : (down (Q x) : K) = gauged ell N V x :=
    congrArg Subtype.val (hLift x)
  let upTotal : E4 → ComplexMatrix := fun x =>
    @dite K (x ∈ U) (Classical.propDecidable _) (fun hx => (up ⟨x,hx⟩ : K)) (fun _ => 0)
  let downTotal : E4 → ComplexMatrix := fun y =>
    @dite K (y ∈ q '' U) (Classical.propDecidable _) (fun hy => (down ⟨y,hy⟩ : K)) (fun _ => 0)
  have hSmooth : ContDiffOn ℝ ∞ downTotal (q '' U ∩ regular) := by
    rintro y ⟨⟨x,hx,rfl⟩,hReg⟩
    have hxReg : x ∈ regular := by
      change z4 x ≠ 0
      intro hz
      exact hReg (norm_eq_zero.mp ((hNorm x).trans (norm_eq_zero.mpr hz)))
    obtain ⟨r,hrx,hrd,hrq,_⟩ := hInv x hxReg
    have hSmoothUp : ContDiffOn ℝ ∞ upTotal (U ∩ regular) := hUpSmooth
    have hUpAt := hSmoothUp.contDiffAt ((hUopen.inter regular_open).mem_nhds ⟨hx,hxReg⟩)
    have hRegGauge : ContDiffAt ℝ ∞ (gauged ell normal4 upTotal) (r (q x)) := by
      rw [hrx]
      exact smooth_gauged_at ell upTotal hUpAt hxReg
    refine ((hRegGauge.comp (q x) hrd).congr_of_eventuallyEq ?_).contDiffWithinAt
    have hAtU : r (q x) ∈ U := by rw [hrx]; exact hx
    have hRmem : ∀ᶠ y in 𝓝 (q x), r y ∈ U :=
      hrd.continuousAt.eventually (hUopen.eventually_mem hAtU)
    filter_upwards [hrq,hRmem] with y hqy hy
    have hyImage : y ∈ q '' U := ⟨r y,hy,hqy⟩
    let yU : U := ⟨r y,hy⟩
    have hyQ : Q yU = ⟨y,hyImage⟩ := Subtype.ext hqy
    have h := hRead yU
    rw [hyQ] at h
    calc
      downTotal y = (down ⟨y,hyImage⟩ : K) := by
        unfold downTotal
        exact dite_eq_left hyImage
      _ = gauged ell N V yU := h
      _ = (gauged ell normal4 upTotal ∘ r) y := by
        have hu : upTotal (r y) = (up yU : K) := by
          unfold upTotal
          exact dite_eq_left hy
        exact congrArg (fun M : ComplexMatrix =>
          (kill ell (normal4 (r y))).conjTranspose * M * kill ell (normal4 (r y))) hu.symm
  refine ⟨down,⟨hRead,?_,hSmooth⟩,?_⟩
  · intro x hx
    exact Subtype.ext ((hRead x).trans (gauged_axis ell N V x hx))
  · intro other h
    apply ContinuousMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hQsurj y
    exact Subtype.ext ((h.1 x).trans (hRead x).symm)

run_cmd recordBoundary "UNIQUE_ACTUAL_DESCENT_WITH_REGULAR_SMOOTHNESS"

end KnotHolonomy.ProofExecution20261113.OriginalKillingTransitionsAreSmoothOnTheirActualRegularOverlaps
