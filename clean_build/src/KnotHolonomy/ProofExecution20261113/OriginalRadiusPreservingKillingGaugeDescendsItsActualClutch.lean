import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates

noncomputable section
open Set Function Complex
open scoped Matrix Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B836:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B791_AND_TWO_MATHLIB_PARENTS"

open Filter

private abbrev ComplexMatrix := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

private def normalUnit (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

private theorem normalUnit_norm {z : ℂ} (hz : z ≠ 0) : ‖normalUnit z‖ = 1 := by
  rw [normalUnit, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz)]

private theorem mul_normalUnit {a z : ℂ} (ha : ‖a‖ = 1) :
    normalUnit (a * z) = a * normalUnit z := by
  simp only [normalUnit, norm_mul, ha, one_mul, mul_div_assoc]

private def angularPower (n : ℕ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * normalUnit z ^ n

private theorem angular_zero (n : ℕ) : angularPower n 0 = 0 := by
  simp [angularPower]

private theorem angular_norm (n : ℕ) (z : ℂ) : ‖angularPower n z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · subst z
    simp [angular_zero]
  · rw [angularPower, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      norm_pow, normalUnit_norm hz, one_pow, mul_one]

private theorem normalUnit_continuousAt {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt normalUnit z := by
  exact continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

private theorem angular_continuous (n : ℕ) : Continuous (angularPower n) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    change Tendsto (angularPower n) (𝓝 0) (𝓝 (angularPower n 0))
    rw [angular_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [angular_norm, ContinuousAt, norm_zero] using (continuous_norm.continuousAt : ContinuousAt (norm : ℂ → ℝ) 0)
  · exact (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt).mul
      ((normalUnit_continuousAt hz).pow n)

private def puncturedPolar : ({0}ᶜ : Set ℂ) ≃ₜ (Circle × Ioi (0 : ℝ)) where
  toFun z :=
    have hz : (z : ℂ) ≠ 0 := z.property
    (⟨normalUnit z, mem_sphere_zero_iff_norm.mpr (normalUnit_norm hz)⟩,
      ⟨‖(z : ℂ)‖, norm_pos_iff.mpr hz⟩)
  invFun p :=
    ⟨(p.2.1 : ℂ) * p.1, by
      have hr : (p.2.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.2.2.ne'
      exact mul_ne_zero hr p.1.coe_ne_zero⟩
  left_inv z := by
    have hz : (z : ℂ) ≠ 0 := z.property
    apply Subtype.ext
    change (‖(z : ℂ)‖ : ℂ) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = (z : ℂ)
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]
  right_inv p := by
    have hr : (0 : ℝ) < p.2.1 := p.2.2
    have hn : ‖(p.2.1 : ℂ) * (p.1 : ℂ)‖ = p.2.1 := by
      simp [Complex.norm_real, Real.norm_of_nonneg hr.le, p.1.norm_coe]
    apply Prod.ext
    · apply Subtype.ext
      change ((p.2.1 : ℂ) * (p.1 : ℂ)) / (‖(p.2.1 : ℂ) * (p.1 : ℂ)‖ : ℂ) = (p.1 : ℂ)
      rw [hn]
      field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    · exact Subtype.ext hn
  continuous_toFun := by
    have hn : Continuous (fun z : ({0}ᶜ : Set ℂ) => normalUnit z) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      have hz : (z : ℂ) ≠ 0 := z.property
      exact (normalUnit_continuousAt hz).comp continuous_subtype_val.continuousAt
    exact (hn.subtype_mk _).prodMk ((continuous_norm.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)

private theorem angular_punctured_val (n : ℕ) (z : ({0}ᶜ : Set ℂ)) :
    (↑((puncturedPolar.symm ∘ Prod.map (fun w : Circle => w ^ n) id ∘ puncturedPolar) z) : ℂ) =
      angularPower n z := by
  let w : Circle := (puncturedPolar z).1
  exact congrArg (fun b : ℂ => (‖(z : ℂ)‖ : ℂ) * b) (Circle.coe_pow w n)

private theorem angular_open_surjective (n : ℕ) [NeZero n] :
    IsOpenMap (angularPower n) ∧ Function.Surjective (angularPower n) := by
  let f : ({0}ᶜ : Set ℂ) → ({0}ᶜ : Set ℂ) :=
    puncturedPolar.symm ∘ Prod.map (fun w : Circle => w ^ n) id ∘ puncturedPolar
  have hfval (z : ({0}ᶜ : Set ℂ)) : (f z : ℂ) = angularPower n z :=
    angular_punctured_val n z
  have hCover := (Circle.isQuotientCoveringMap_npow n).isOpenQuotientMap
  have hOpen : IsOpenMap f := puncturedPolar.symm.isOpenMap.comp
    ((hCover.isOpenMap.prodMap IsOpenMap.id).comp puncturedPolar.isOpenMap)
  have hSurj : Function.Surjective f := puncturedPolar.symm.surjective.comp
    ((hCover.surjective.prodMap Function.surjective_id).comp puncturedPolar.surjective)
  have hTotal : Function.Surjective (angularPower n) := by
    intro z
    by_cases hz : z = 0
    · exact ⟨0,(angular_zero n).trans hz.symm⟩
    · obtain ⟨w,hw⟩ := hSurj ⟨z,hz⟩
      exact ⟨w,(hfval w).symm.trans (congrArg Subtype.val hw)⟩
  refine ⟨?_,hTotal⟩
  intro s hs
  have hpunc : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have himg : IsOpen (Subtype.val '' (f '' (Subtype.val ⁻¹' s))) :=
    hpunc.isOpenMap_subtype_val _ (hOpen _ (hs.preimage continuous_subtype_val))
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨z,hz,rfl⟩
  by_cases hz₀ : z = 0
  · subst z
    rw [angular_zero]
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hs 0 hz
    apply Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr)
    intro y hy
    obtain ⟨w,hw⟩ := hTotal y
    refine ⟨w,hball ?_,hw⟩
    simpa only [Metric.mem_ball, dist_zero_right, ← hw, angular_norm] using hy
  · apply Filter.mem_of_superset (himg.mem_nhds ?_)
    · rintro y ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨w,hw,(hfval w).symm⟩
    · exact ⟨f ⟨z,hz₀⟩,⟨⟨z,hz₀⟩,hz,rfl⟩,hfval ⟨z,hz₀⟩⟩

private theorem angular_fibres {n : ℕ} {ζ : ℂ} (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ n) (z w : ℂ) :
    angularPower n z = angularPower n w ↔ ∃ r : ℕ, r < n ∧ w = ζ ^ r * z := by
  let : NeZero n := ⟨hn.ne'⟩
  have hζnorm := hζ.norm'_eq_one hn.ne'
  constructor
  · intro h
    have hnorm : ‖z‖ = ‖w‖ := by simpa only [angular_norm] using congrArg norm h
    by_cases hz : z = 0
    · have hw : w = 0 := norm_eq_zero.mp (by simpa [hz] using hnorm.symm)
      exact ⟨0,hn,by simp [hz,hw]⟩
    · have hr : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hwz : w ^ n = z ^ n := by
        simp only [angularPower, normalUnit, ← hnorm, div_pow] at h
        exact (div_left_inj' (pow_ne_zero n hr)).mp ((mul_left_cancel₀ hr h).symm)
      have hratio : (w / z) ^ n = 1 := by rw [div_pow,hwz,div_self (pow_ne_zero n hz)]
      obtain ⟨r,hrn,hpow⟩ := hζ.eq_pow_of_pow_eq_one hratio
      exact ⟨r,hrn,(div_eq_iff hz).mp hpow.symm⟩
  · rintro ⟨r,_,rfl⟩
    have hζr : ‖ζ ^ r‖ = 1 := by rw [norm_pow,hζnorm,one_pow]
    have hroot : (ζ ^ r) ^ n = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul,hζ.pow_eq_one,one_pow]
    simp [angularPower,hζr,mul_normalUnit hζr,mul_pow,hroot]

run_cmd recordBoundary "RADIAL_QUOTIENT_OPEN_SURJECTIVE_AND_EXACT_FIBRES"

open scoped ComplexConjugate

private def phaseEntries (ell : ℕ) (a : ℂ) : Fin 2 → ℂ :=
  ![a ^ (-(ell : ℤ)), a ^ ell]

private def phase (ell : ℕ) (a : ℂ) : ComplexMatrix :=
  Matrix.diagonal (phaseEntries ell a)

private def kill (ell : ℕ) (z : ℂ) : ComplexMatrix :=
  if z = 0 then 1 else phase ell (normalUnit z)

private theorem diagonal_unit_mem_su2 {a : ℂ} (ha : ‖a‖ = 1) :
    Matrix.diagonal ![conj a,a] ∈ SU2 := by
  let v : EuclideanSpace ℝ (Fin 4) := !₂[a.re,-a.im,0,0]
  have hv2 : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    change a.re ^ 2 + (-a.im) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1
    have h := calc a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
                    rw [Complex.sq_norm, Complex.normSq_apply]
                    ring
                  _ = 1 := by rw [ha,one_pow]
    nlinarith
  have hv : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  have hQ :=
    OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates.the_original_SU2_maurer_cartan_cubic_is_negative_twelve_times_positive_volume.2.1
      v hv
  convert hQ using 1
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [v,Matrix.diagonal_apply,sub_eq_add_neg,neg_mul] using (Complex.re_add_im (conj a)).symm
  · simp [v]
  · simp [v]
  · simp [v,sub_eq_add_neg,neg_mul]

private theorem phase_mem (ell : ℕ) {a : ℂ} (ha : ‖a‖ = 1) : phase ell a ∈ SU2 := by
  have hn : ‖a ^ ell‖ = 1 := by rw [norm_pow,ha,one_pow]
  simpa only [phase,phaseEntries,zpow_neg,zpow_natCast,Complex.inv_eq_conj hn] using
    (diagonal_unit_mem_su2 hn)

private theorem kill_mem (ell : ℕ) (z : ℂ) : kill ell z ∈ SU2 := by
  by_cases hz : z = 0
  · rw [kill,ite_eq_left hz]
    exact SU2.one_mem
  · rw [kill,ite_eq_right hz]
    exact phase_mem ell (normalUnit_norm hz)

private theorem phase_mul (ell : ℕ) (a b : ℂ) : phase ell (a * b) = phase ell a * phase ell b := by
  rw [phase,phase,phase,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i
  · simp [phaseEntries,mul_pow]
    exact mul_comm _ _
  · simp [phaseEntries,mul_pow]

private theorem kill_mul (ell : ℕ) {a z : ℂ} (ha : ‖a‖ = 1) (hz : z ≠ 0) :
    kill ell (a * z) = phase ell a * kill ell z := by
  have ha₀ : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  rw [kill,ite_eq_right (mul_ne_zero ha₀ hz),mul_normalUnit ha,phase_mul,kill,ite_eq_right hz]

private theorem phase_norm (ell : ℕ) {a : ℂ} (ha : ‖a‖ = 1) (i : Fin 2) :
    ‖phaseEntries ell a i‖ = 1 := by
  fin_cases i <;> simp [phaseEntries,norm_pow,ha]

private theorem phase_adjoint_mul (ell : ℕ) {a : ℂ} (ha : ‖a‖ = 1) :
    (phase ell a).conjTranspose * phase ell a = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp (phase_mem ell ha)).1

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

private theorem matrix_axis_off_diagonal (ell : ℕ) {a : ℂ} (ha : ‖a‖ = 1)
    (hDifferent : phaseEntries ell a 0 ≠ phaseEntries ell a 1) (U : ComplexMatrix)
    (hEq : U = phase ell a * U * (phase ell a).conjTranspose) : U 0 1 = 0 ∧ U 1 0 = 0 := by
  have hComm : U * phase ell a = phase ell a * U := calc
    _ = (phase ell a * U * (phase ell a).conjTranspose) * phase ell a :=
      congrArg (fun W : ComplexMatrix => W * phase ell a) hEq
    _ = _ := by rw [mul_assoc,phase_adjoint_mul ell ha,mul_one]
  have hCoeff (i j : Fin 2) (hij : phaseEntries ell a i ≠ phaseEntries ell a j) : U i j = 0 := by
    have he : (U * phase ell a) i j = (phase ell a * U) i j :=
      congrArg (fun W : ComplexMatrix => W i j) hComm
    rw [phase,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (U i j)] at he
    have hZero : (phaseEntries ell a i - phaseEntries ell a j) * U i j = 0 := by
      rw [sub_mul,he,sub_self]
    exact (mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr hij)
  exact ⟨hCoeff 0 1 hDifferent,hCoeff 1 0 hDifferent.symm⟩

private def gauged {X : Type u} (ell : ℕ) (U : X × ℂ → ComplexMatrix) (p : X × ℂ) :
    ComplexMatrix := (kill ell p.2).conjTranspose * U p * kill ell p.2

private theorem gauged_at_zero {X : Type u} (ell : ℕ) (U : X × ℂ → ComplexMatrix) (x : X) :
    gauged ell U (x,0) = U (x,0) := by
  simp [gauged,kill]

private theorem gauged_diagonal {X : Type u} (ell : ℕ) (U : X × ℂ → ComplexMatrix)
    (p : X × ℂ) (i : Fin 2) : gauged ell U p i i = U p i i := by
  by_cases hz : p.2 = 0
  · simp [gauged,kill,hz]
  · rw [gauged,kill,ite_eq_right hz,phase_entry]
    have hn := phase_norm ell (normalUnit_norm hz) i
    rw [← Complex.inv_eq_conj hn, mul_comm _ (U p i i),mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)),mul_one]

private theorem gauged_entry_norm {X : Type u} (ell : ℕ) (U : X × ℂ → ComplexMatrix)
    (p : X × ℂ) (i j : Fin 2) : ‖gauged ell U p i j‖ = ‖U p i j‖ := by
  by_cases hz : p.2 = 0
  · simp [gauged,kill,hz]
  · rw [gauged,kill,ite_eq_right hz,phase_entry,norm_mul,norm_mul,Complex.norm_conj,
      phase_norm ell (normalUnit_norm hz) i,phase_norm ell (normalUnit_norm hz) j,
      one_mul,mul_one]

private theorem gauged_continuous {X : Type u} [TopologicalSpace X] (ell : ℕ)
    (U : X × ℂ → ComplexMatrix) (hU : Continuous U)
    (ho : ∀ x : X, U (x,0) 0 1 = 0 ∧ U (x,0) 1 0 = 0) :
    Continuous (gauged ell U) := by
  apply continuous_matrix
  intro i j
  by_cases hij : i = j
  · subst j
    have hEntryDiag : Continuous (fun p => U p i i) :=
      (continuous_apply i).comp ((continuous_apply i).comp hU)
    simpa only [gauged_diagonal] using hEntryDiag
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,z⟩
  have hEntry : Continuous (fun p => U p i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hU)
  by_cases hz : z = 0
  · subst z
    have h0 : U (x,0) i j = 0 := by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact (ho x).1
      · exact (ho x).2
      · exact (hij rfl).elim
    change Tendsto (fun p => gauged ell U p i j) (𝓝 (x,0)) (𝓝 (gauged ell U (x,0) i j))
    rw [gauged_at_zero,h0]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [gauged_entry_norm]
    have hAt : ContinuousAt (fun p => U p i j) (x,0) := hEntry.continuousAt
    simpa only [ContinuousAt,h0,norm_zero] using hAt.norm
  · let a : X × ℂ → ℂ := fun p => normalUnit p.2
    have hSnd : ContinuousAt (Prod.snd : X × ℂ → ℂ) (x,z) := continuous_snd.continuousAt
    have hA : ContinuousAt a (x,z) := (normalUnit_continuousAt hz).comp' hSnd
    have ha₀ : a (x,z) ≠ 0 :=
      norm_ne_zero_iff.mp ((normalUnit_norm hz).trans_ne one_ne_zero)
    have hD (k : Fin 2) : ContinuousAt (fun p => phaseEntries ell (a p) k) (x,z) := by
      fin_cases k
      · simpa [phaseEntries] using hA.zpow₀ (-(ell : ℤ)) (Or.inl ha₀)
      · simpa [phaseEntries] using hA.zpow₀ (ell : ℤ) (Or.inl ha₀)
    have hCont : ContinuousAt
        (fun p => conj (phaseEntries ell (a p) i) * U p i j * phaseEntries ell (a p) j)
        (x,z) :=
      ((Complex.continuous_conj.continuousAt.comp (hD i)).mul hEntry.continuousAt).mul (hD j)
    apply hCont.congr
    have he : ∀ᶠ p : X × ℂ in 𝓝 (x,z), p.2 ≠ 0 :=
      hSnd.eventually_ne hz
    filter_upwards [he] with p hp
    simp only [gauged,kill,ite_eq_right hp,phase_entry,a]

private theorem gauged_rotation {X : Type u} (ell : ℕ) {a : ℂ} (ha : ‖a‖ = 1)
    (U : X × ℂ → ComplexMatrix)
    (hU : ∀ (x : X) (z : ℂ), U (x,a*z) = phase ell a * U (x,z) * (phase ell a).conjTranspose)
    (x : X) (z : ℂ) : gauged ell U (x,a*z) = gauged ell U (x,z) := by
  by_cases hz : z = 0
  · simp [hz]
  · have h := phase_adjoint_mul ell ha
    change (kill ell (a*z)).conjTranspose * U (x,a*z) * kill ell (a*z) =
      (kill ell z).conjTranspose * U (x,z) * kill ell z
    rw [kill_mul ell ha hz,hU,Matrix.conjTranspose_mul]
    simp only [mul_assoc]
    conv_lhs => rw [← mul_assoc (phase ell a).conjTranspose, h, one_mul]
    conv_lhs => rw [← mul_assoc (phase ell a).conjTranspose, h, one_mul]

run_cmd recordBoundary "SAME_SU2_CONJUGATION_AND_AXIS_CONTINUITY"

theorem the_original_radius_preserving_killing_gauge_descends_its_actual_clutch :
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
let unit := fun z : ℂ => z / (‖z‖ : ℂ);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ));
  let τ : K := Matrix.diagonal ![ζ ^ (-(ell : ℤ)), ζ ^ ell];
  let Kill := fun z : ℂ =>
    if z = 0 then (1 : K) else Matrix.diagonal ![unit z ^ (-(ell : ℤ)), unit z ^ ell];
  ∀ (X : Type u) [TopologicalSpace X],
    ∃ q : ContinuousMap (X × ℂ) (X × ℂ),
      IsOpenMap q ∧ Function.Surjective q ∧
      (∀ p : X × ℂ, q p = (p.1, (‖p.2‖ : ℂ) * unit p.2 ^ ν)) ∧
      (∀ p : X × ℂ, ‖(q p).2‖ = ‖p.2‖) ∧
      (∀ p p' : X × ℂ, q p = q p' ↔ p.1 = p'.1 ∧
        ∃ r : ℕ, r < ν ∧ p'.2 = ζ ^ r * p.2) ∧
      (∀ z : ℂ, Kill z ∈ G ∧
        (z ≠ 0 → Kill (ζ * z) = τ * Kill z)) ∧
      ∀ u : ContinuousMap (X × ℂ) G,
        (∀ (x : X) (z : ℂ),
          (u (x,ζ * z) : K) = τ * (u (x,z) : K) * τ.conjTranspose) →
        (∀ x : X, (u (x,0) : K) 0 1 = 0 ∧ (u (x,0) : K) 1 0 = 0) ∧
        ∃! v : ContinuousMap (X × ℂ) G,
          (∀ p : X × ℂ,
            (v (q p) : K) = (Kill p.2).conjTranspose * (u p : K) * Kill p.2) ∧
          ∀ x : X, v (x,0) = u (x,0) := by
  intro K G unit ν ell hPos hLt ζ τ Kill X iX
  have hν : 0 < ν := hPos.trans hLt
  let : NeZero ν := ⟨hν.ne'⟩
  have hζ : IsPrimitiveRoot ζ ν := Complex.isPrimitiveRoot_exp ν hν.ne'
  have hζnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one hν.ne'
  let q : C(X × ℂ, X × ℂ) :=
    ⟨Prod.map id (angularPower ν), continuous_id.prodMap (angular_continuous ν)⟩
  obtain ⟨hqOpen, hqSurj⟩ := angular_open_surjective ν
  have hOpen : IsOpenMap q := IsOpenMap.id.prodMap hqOpen
  have hSurj : Function.Surjective q := Function.surjective_id.prodMap hqSurj
  have hFibre (p p' : X × ℂ) : q p = q p' ↔ p.1 = p'.1 ∧
      ∃ r : ℕ, r < ν ∧ p'.2 = ζ ^ r * p.2 := by
    change (p.1,angularPower ν p.2) = (p'.1,angularPower ν p'.2) ↔ _
    rw [Prod.mk.injEq,angular_fibres hν hζ]
  refine ⟨q,hOpen,hSurj,fun _ => rfl,fun p => angular_norm ν p.2,hFibre,?_,?_⟩
  · intro z
    exact ⟨kill_mem ell z, kill_mul ell hζnorm⟩
  intro u hEq
  let U : X × ℂ → ComplexMatrix := fun p => (u p : K)
  have hU : Continuous U := continuous_subtype_val.comp u.continuous
  have hOff (x : X) : U (x,0) 0 1 = 0 ∧ U (x,0) 1 0 = 0 := by
    apply matrix_axis_off_diagonal ell hζnorm (original_phase_distinct hPos hLt hζ)
    have hEq0 := hEq x 0
    rw [mul_zero] at hEq0
    exact hEq0
  refine ⟨hOff,?_⟩
  have hGaugeMem (p : X × ℂ) : gauged ell U p ∈ SU2 := by
    have hAdj : (kill ell p.2).conjTranspose ∈ SU2 :=
      ((⟨kill ell p.2,kill_mem ell p.2⟩ : SU2)⁻¹).property
    exact SU2.mul_mem (SU2.mul_mem hAdj (u p).property) (kill_mem ell p.2)
  let upstairs : C(X × ℂ, SU2) :=
    ⟨fun p => ⟨gauged ell U p,hGaugeMem p⟩,
      (gauged_continuous ell U hU hOff).subtype_mk hGaugeMem⟩
  have hRotate (x : X) (z : ℂ) : gauged ell U (x,ζ*z) = gauged ell U (x,z) :=
    gauged_rotation ell hζnorm U hEq x z
  have hOrbit (x : X) (z : ℂ) (r : ℕ) :
      gauged ell U (x,ζ^r*z) = gauged ell U (x,z) := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ',mul_assoc,hRotate,ih]
  have hFactors : Function.FactorsThrough upstairs q := by
    intro p p' hp
    rcases p with ⟨x,z⟩
    rcases p' with ⟨x',z'⟩
    obtain ⟨hx, r, _, hz⟩ := (hFibre (x,z) (x',z')).mp hp
    change x = x' at hx
    change z' = ζ^r*z at hz
    subst x'
    subst z'
    exact Subtype.ext (hOrbit x z r).symm
  let hQuot := hOpen.isQuotientMap q.continuous hSurj
  let v : C(X × ℂ, SU2) := hQuot.lift upstairs hFactors
  have hLift (p : X × ℂ) : v (q p) = upstairs p :=
    DFunLike.congr_fun (hQuot.lift_comp upstairs hFactors) p
  have hRead (p : X × ℂ) : (v (q p) : K) = gauged ell U p :=
    congrArg Subtype.val (hLift p)
  have hZero (x : X) : q (x,0) = (x,0) := by
    change (x,angularPower ν 0) = (x,0)
    rw [angular_zero]
  refine ⟨v,⟨hRead,?_⟩,?_⟩
  · intro x
    apply Subtype.ext
    calc
      (v (x,0) : K) = (v (q (x,0)) : K) :=
        congrArg (fun p => (v p : K)) (hZero x).symm
      _ = gauged ell U (x,0) := hRead _
      _ = (u (x,0) : K) := gauged_at_zero ell U x
  · intro w hw
    apply ContinuousMap.ext
    intro p
    obtain ⟨y,rfl⟩ := hSurj p
    exact Subtype.ext ((hw.1 y).trans (hRead y).symm)

run_cmd recordBoundary "UNIQUE_LITERAL_CONTINUOUS_DESCENT"

end KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch
