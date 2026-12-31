import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch

noncomputable section
open Set MeasureTheory Function KnotHolonomy.ProofExecution20261113
open scoped BigOperators _root_.Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAngularCoverHasItsActualDisjointFullMeasureSheets

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B839:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_48da8f82b9aa_B839_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B839" then
    IO.FS.withFile "B839_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := S4StereographicMetric.E4
private abbrev Plane := ℝ × ℝ

private def tangential (x : E4) : Plane := (x 0,x 1)

private def normalCoordinates : E4 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj 2) + (EuclideanSpace.proj 3).smulRight Complex.I

private theorem normalCoordinates_apply (x : E4) :
    normalCoordinates x = (x 2 : ℂ) + (x 3 : ℂ) * Complex.I := rfl

private def pack (p : Plane) (z : ℂ) : E4 := !₂[p.1,p.2,z.re,z.im]

private theorem pack_tangent (p : Plane) (z : ℂ) : tangential (pack p z) = p := rfl

private theorem pack_normal (p : Plane) (z : ℂ) : normalCoordinates (pack p z) = z := by
  rw [normalCoordinates_apply]
  exact Complex.re_add_im z

private theorem pack_components (x : E4) : pack (tangential x) (normalCoordinates x) = x := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · rfl
  · rfl
  · change (normalCoordinates x).re = x 2
    simp [normalCoordinates_apply,Complex.add_re,Complex.mul_re]
  · change (normalCoordinates x).im = x 3
    simp [normalCoordinates_apply,Complex.add_im,Complex.mul_im]

private theorem eq_of_components {x y : E4}
    (hT : tangential x = tangential y) (hN : normalCoordinates x = normalCoordinates y) : x = y := by
  rw [← pack_components x, ← pack_components y,hT,hN]

private def angular (n : ℕ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ n

private def quotient (n : ℕ) (x : E4) : E4 := pack (tangential x) (angular n (normalCoordinates x))

private def slit : Set E4 := normalCoordinates ⁻¹' Complex.slitPlane

private def sheets {n : ℕ} (ζ : ℂ) (j : Fin n) : Set E4 :=
  {x | normalCoordinates x ≠ 0 ∧ Complex.arg ((ζ ^ (j : ℕ))⁻¹ * normalCoordinates x) ∈
    Ioo (-(Real.pi / (n : ℝ))) (Real.pi / (n : ℝ))}

private def unitAngle (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private def radial (r t : ℝ) : ℂ := (r : ℂ) * unitAngle t

private theorem radial_norm {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖radial r t‖ = r := by
  rw [radial, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    unitAngle, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem radial_arg {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg (radial r t) = t := by
  rw [radial, unitAngle, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ht

private theorem radial_arg_self (z : ℂ) : radial ‖z‖ z.arg = z := Complex.norm_mul_exp_arg_mul_I z

private theorem angle_pow (t : ℝ) (n : ℕ) : unitAngle t ^ n = unitAngle ((n : ℝ) * t) := by
  unfold unitAngle
  rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

private theorem angular_radial (n : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    angular n (radial r t) = radial r ((n : ℝ) * t) := by
  rw [angular, radial_norm hr.le, radial, radial, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'), angle_pow]

private theorem small_sector_bound {n : ℕ} (hn : 0 < n) : Real.pi / (n : ℝ) ≤ Real.pi := by
  have hreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hone : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (div_le_iff₀ hreal).mpr (le_mul_of_one_le_right Real.pi_pos.le hone)

private theorem sector_is_slit {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ≠ 0)
    (harg : z.arg ∈ Ioo (-(Real.pi / (n : ℝ))) (Real.pi / (n : ℝ))) :
    z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr
  ⟨(harg.2.trans_le (small_sector_bound hn)).ne, hz⟩

private def firstRoot (n : ℕ) (z : ℂ) : ℂ := radial ‖z‖ (z.arg / (n : ℝ))

private theorem first_root {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    firstRoot n z ≠ 0 ∧
    (firstRoot n z).arg ∈ Ioo (-(Real.pi / (n : ℝ))) (Real.pi / (n : ℝ)) ∧
    angular n (firstRoot n z) = z := by
  have hreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hz0 := Complex.slitPlane_ne_zero hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have harg : z.arg / (n : ℝ) ∈ Ioo (-(Real.pi / (n : ℝ))) (Real.pi / (n : ℝ)) := by
    constructor
    · rw [← neg_div]
      exact (div_lt_div_iff_of_pos_right hreal).2 (Complex.neg_pi_lt_arg z)
    · exact (div_lt_div_iff_of_pos_right hreal).2
        ((Complex.arg_le_pi z).lt_of_ne (Complex.slitPlane_arg_ne_pi hz))
  have ha : z.arg / (n : ℝ) ∈ Ioc (-Real.pi) Real.pi :=
    ⟨(neg_le_neg (small_sector_bound hn)).trans_lt harg.1, harg.2.le.trans (small_sector_bound hn)⟩
  have hAb : (n : ℝ) * (z.arg / (n : ℝ)) = z.arg := by
    rw [mul_comm,div_mul_cancel₀ _ hreal.ne']
  have hNorm : ‖firstRoot n z‖ = ‖z‖ := radial_norm (norm_nonneg z) _
  refine ⟨norm_ne_zero_iff.mp (hNorm.trans_ne hpos.ne'), ?_, ?_⟩
  · change (radial ‖z‖ (z.arg / (n : ℝ))).arg ∈ _
    rw [radial_arg hpos ha]
    exact harg
  · change angular n (radial ‖z‖ (z.arg / (n : ℝ))) = z
    rw [angular_radial n hpos, hAb, radial_arg_self]

private theorem angular_of_sector {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ≠ 0)
    (harg : z.arg ∈ Ioo (-(Real.pi / (n : ℝ))) (Real.pi / (n : ℝ))) :
    angular n z ∈ Complex.slitPlane ∧ firstRoot n (angular n z) = z := by
  have hreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hA : angular n z = radial ‖z‖ ((n : ℝ) * z.arg) :=
    (congrArg (angular n) (radial_arg_self z).symm).trans (angular_radial n hr z.arg)
  have hNorm : ‖angular n z‖ = ‖z‖ := by rw [hA, radial_norm hr.le]
  have hθ : (n : ℝ) * z.arg ∈ Ioo (-Real.pi) Real.pi := by
    constructor
    · have h := (div_lt_iff₀ hreal).mp (show (-Real.pi) / (n : ℝ) < z.arg by rw [neg_div]; exact harg.1)
      simpa only [mul_comm] using h
    · have h := (lt_div_iff₀ hreal).mp harg.2
      simpa only [mul_comm] using h
  have hArg : (angular n z).arg = (n : ℝ) * z.arg := by
    rw [hA]
    exact radial_arg hr ⟨hθ.1,hθ.2.le⟩
  refine ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨hArg.trans_ne hθ.2.ne,
    norm_ne_zero_iff.mp (hNorm.trans_ne hr.ne')⟩, ?_⟩
  rw [firstRoot,hNorm,hArg,mul_div_cancel_left₀ _ hreal.ne',radial_arg_self]

run_cmd recordBoundary "RADIUS_PRESERVING_CANONICAL_SECTOR_ROOT"
private abbrev OrbitLaw (n : ℕ) (ζ : ℂ) :=
  ∀ z w : ℂ, angular n z = angular n w ↔
    ∃ r : ℕ, r < n ∧ w = ζ ^ r * z

private theorem sheet_open {n : ℕ} {ζ : ℂ} (hn : 0 < n) (hζ : ζ ≠ 0) (j : Fin n) :
    IsOpen (sheets ζ j) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hxne : normalCoordinates x ≠ 0 := hx.1
  let z := fun y : E4 => (ζ ^ (j : ℕ))⁻¹ * normalCoordinates y
  have hz : Continuous z := continuous_const.mul normalCoordinates.continuous
  have hzne : z x ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero _ hζ)) hxne
  have harg : (z x).arg ∈ Ioo (-(Real.pi / (n : ℝ))) (Real.pi / (n : ℝ)) := hx.2
  have hArg := (Complex.continuousAt_arg (sector_is_slit hn hzne harg)).comp hz.continuousAt
  have hFirst : {y : E4 | normalCoordinates y ≠ 0} ∈ 𝓝 x :=
    (isOpen_compl_singleton.preimage normalCoordinates.continuous).mem_nhds hxne
  have hSecond : {y : E4 | (z y).arg ∈ Ioo (-(Real.pi / (n : ℝ))) (Real.pi / (n : ℝ))} ∈ 𝓝 x :=
    hArg.preimage_mem_nhds (isOpen_Ioo.mem_nhds harg)
  exact Filter.inter_mem hFirst hSecond

private theorem sheet_characterization {n : ℕ} {ζ : ℂ} (hn : 0 < n) (hζ : ζ ≠ 0)
    (hOrbit : OrbitLaw n ζ) (x : E4) (j : Fin n) :
    x ∈ sheets ζ j ↔
      angular n (normalCoordinates x) ∈ Complex.slitPlane ∧
      normalCoordinates x = ζ ^ (j : ℕ) * firstRoot n (angular n (normalCoordinates x)) := by
  have hj : ζ ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hζ
  constructor
  · intro hx
    let w := (ζ ^ (j : ℕ))⁻¹ * normalCoordinates x
    have hwne : w ≠ 0 := mul_ne_zero (inv_ne_zero hj) hx.1
    have hxw : normalCoordinates x = ζ ^ (j : ℕ) * w := by
      dsimp only [w]
      rw [← mul_assoc, mul_inv_cancel₀ hj, one_mul]
    have hVal : angular n w = angular n (normalCoordinates x) :=
      (hOrbit w (normalCoordinates x)).2 ⟨j, j.isLt, hxw⟩
    obtain ⟨hSlit,hRoot⟩ := angular_of_sector hn hwne hx.2
    rw [hVal] at hSlit hRoot
    exact ⟨hSlit,hxw.trans (congrArg (fun z => ζ ^ (j : ℕ) * z) hRoot.symm)⟩
  · rintro ⟨hTarget,hVal⟩
    obtain ⟨hRootNe,hArg,_⟩ := first_root hn hTarget
    refine ⟨hVal.trans_ne (mul_ne_zero hj hRootNe), ?_⟩
    rw [hVal, ← mul_assoc, inv_mul_cancel₀ hj, one_mul]
    exact hArg

private theorem sheet_image {n : ℕ} {ζ : ℂ} (hn : 0 < n) (hζ : ζ ≠ 0)
    (hOrbit : OrbitLaw n ζ) (j : Fin n) : quotient n '' sheets ζ j = slit := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change normalCoordinates (pack (tangential x) (angular n (normalCoordinates x))) ∈ Complex.slitPlane
    rw [pack_normal]
    exact ((sheet_characterization hn hζ hOrbit x j).mp hx).1
  · intro hy
    have hy' : normalCoordinates y ∈ Complex.slitPlane := hy
    let w := firstRoot n (normalCoordinates y)
    let x := pack (tangential y) (ζ ^ (j : ℕ) * w)
    have hNormal : normalCoordinates x = ζ ^ (j : ℕ) * w := pack_normal _ _
    have hQuotN : angular n (normalCoordinates x) = normalCoordinates y :=
      ((hOrbit w (normalCoordinates x)).2 ⟨j,j.isLt,hNormal⟩).symm.trans (first_root hn hy').2.2
    have hx : x ∈ sheets ζ j := (sheet_characterization hn hζ hOrbit x j).mpr
      ⟨hQuotN.symm ▸ hy', by rw [hQuotN]; exact hNormal⟩
    refine ⟨x,hx,eq_of_components ?_ ?_⟩
    · change tangential (pack (tangential x) (angular n (normalCoordinates x))) = tangential y
      rw [pack_tangent]
      exact pack_tangent _ _
    · change normalCoordinates (pack (tangential x) (angular n (normalCoordinates x))) = normalCoordinates y
      exact (pack_normal _ _).trans hQuotN

private theorem sheet_injective {n : ℕ} {ζ : ℂ} (hn : 0 < n) (hζ : ζ ≠ 0)
    (hOrbit : OrbitLaw n ζ) (j : Fin n) : InjOn (quotient n) (sheets ζ j) := by
  intro x hx y hy he
  have ht : tangential x = tangential y := by
    simpa only [quotient,pack_tangent] using congrArg tangential he
  have hN : angular n (normalCoordinates x) = angular n (normalCoordinates y) := by
    simpa only [quotient,pack_normal] using congrArg (fun v => normalCoordinates v) he
  have h₁ := ((sheet_characterization hn hζ hOrbit x j).mp hx).2
  have h₂ := ((sheet_characterization hn hζ hOrbit y j).mp hy).2
  rw [hN] at h₁
  exact eq_of_components ht (h₁.trans h₂.symm)

private theorem sheets_disjoint {n : ℕ} {ζ : ℂ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (hζ0 : ζ ≠ 0) (hOrbit : OrbitLaw n ζ) :
    Pairwise (fun j k : Fin n => Disjoint (sheets ζ j) (sheets ζ k)) := by
  intro j k hjk
  apply Set.disjoint_left.mpr
  intro x hj hx
  obtain ⟨hSlit,hjVal⟩ := (sheet_characterization hn hζ0 hOrbit x j).mp hj
  have hkVal := ((sheet_characterization hn hζ0 hOrbit x k).mp hx).2
  have hw := (first_root hn hSlit).1
  have hPow := mul_right_cancel₀ hw (hjVal.symm.trans hkVal)
  exact hjk (Fin.ext (hζ.pow_inj j.isLt k.isLt hPow))

private theorem sheets_union {n : ℕ} {ζ : ℂ} (hn : 0 < n) (hζ : ζ ≠ 0)
    (hOrbit : OrbitLaw n ζ) : (⋃ j : Fin n, sheets ζ j) = (quotient n) ⁻¹' slit := by
  ext x
  change x ∈ (⋃ j : Fin n, sheets ζ j) ↔
    normalCoordinates (pack (tangential x) (angular n (normalCoordinates x))) ∈ Complex.slitPlane
  rw [pack_normal, mem_iUnion]
  constructor
  · rintro ⟨j,hj⟩
    exact ((sheet_characterization hn hζ hOrbit x j).mp hj).1
  · intro hx
    have hRoot := (first_root hn hx).2.2
    obtain ⟨r,hr,hVal⟩ := (hOrbit (firstRoot n (angular n (normalCoordinates x))) (normalCoordinates x)).mp hRoot
    exact ⟨⟨r,hr⟩, (sheet_characterization hn hζ hOrbit x ⟨r,hr⟩).mpr ⟨hx,hVal⟩⟩

run_cmd recordBoundary "ACTUAL_FIBRES_GIVE_OPEN_DISJOINT_SHEETS"
private def cutFunctional (a : ℂ) : E4 →ₗ[ℝ] ℝ :=
  (Complex.imCLM.comp (a⁻¹ • normalCoordinates)).toLinearMap

private def cutKernel (a : ℂ) : Set E4 := (LinearMap.ker (cutFunctional a) : Set E4)

private theorem cut_membership {a : ℂ} {x : E4} :
    x ∈ cutKernel a ↔ (a⁻¹ * normalCoordinates x).im = 0 := LinearMap.mem_ker

private theorem cut_null {a : ℂ} (ha : a ≠ 0) : (volume : Measure E4) (cutKernel a) = 0 := by
  apply Measure.addHaar_submodule
  intro hTop
  have hMem : pack (0,0) (a * Complex.I) ∈ LinearMap.ker (cutFunctional a) := by
    rw [hTop]
    exact Submodule.mem_top
  have hZero := cut_membership.mp hMem
  rw [pack_normal,← mul_assoc,inv_mul_cancel₀ ha,one_mul,Complex.I_im] at hZero
  exact one_ne_zero hZero

private theorem target_cut_null : (volume : Measure E4) slitᶜ = 0 := by
  apply measure_mono_null _ (cut_null (a := (1 : ℂ)) one_ne_zero)
  intro x hx
  apply cut_membership.mpr
  rw [inv_one,one_mul]
  by_contra hIm
  exact hx (Complex.mem_slitPlane_iff.mpr (Or.inr hIm))

private theorem source_cuts_null {n : ℕ} {ζ : ℂ} (hn : 0 < n) (hζ : ζ ≠ 0)
    (hOrbit : OrbitLaw n ζ) (hNorm : ∀ z : ℂ, ‖angular n z‖ = ‖z‖) :
    (volume : Measure E4) ((quotient n) ⁻¹' slit)ᶜ = 0 := by
  let ray (j : Fin n) := ζ ^ (j : ℕ) * unitAngle (Real.pi / (n : ℝ))
  have hRay (j : Fin n) : ray j ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hζ) (Complex.exp_ne_zero _)
  have hNull : (volume : Measure E4) (⋃ j : Fin n, cutKernel (ray j)) = 0 :=
    measure_iUnion_null (fun j => cut_null (hRay j))
  apply measure_mono_null _ hNull
  intro x hx
  have hNot : angular n (normalCoordinates x) ∉ Complex.slitPlane := by
    intro hu
    apply hx
    change normalCoordinates (pack (tangential x) (angular n (normalCoordinates x))) ∈ Complex.slitPlane
    rw [pack_normal]
    exact hu
  rw [mem_iUnion]
  by_cases hz : normalCoordinates x = 0
  · refine ⟨⟨0,hn⟩,cut_membership.mpr ?_⟩
    rw [hz,mul_zero,Complex.zero_im]
  · let r := ‖normalCoordinates x‖
    let u := angular n (normalCoordinates x)
    have hr : 0 < r := norm_pos_iff.mpr hz
    have hU : ‖u‖ = r := hNorm (normalCoordinates x)
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hU.trans_ne hr.ne')
    have hArg : u.arg = Real.pi := by
      by_contra hNe
      exact hNot (Complex.mem_slitPlane_iff_arg.mpr ⟨hNe,hu0⟩)
    have hu : radial r Real.pi = u := by
      rw [← hU,← hArg,radial_arg_self]
    have hreal : (0 : ℝ) < n := by exact_mod_cast hn
    have hθ : (n : ℝ) * (Real.pi / (n : ℝ)) = Real.pi := by
      rw [mul_comm,div_mul_cancel₀ _ hreal.ne']
    have hSeed : angular n (radial r (Real.pi / (n : ℝ))) = u := by
      rw [angular_radial n hr,hθ,hu]
    obtain ⟨j,hj,hVal⟩ := (hOrbit (radial r (Real.pi / (n : ℝ))) (normalCoordinates x)).mp hSeed
    let j' : Fin n := ⟨j,hj⟩
    have hCoord : normalCoordinates x = ray j' * (r : ℂ) := by
      rw [hVal]
      change ζ ^ j * ((r : ℂ) * unitAngle (Real.pi / (n : ℝ))) =
        (ζ ^ j * unitAngle (Real.pi / (n : ℝ))) * (r : ℂ)
      ring
    refine ⟨j',cut_membership.mpr ?_⟩
    rw [hCoord,← mul_assoc,inv_mul_cancel₀ (hRay j'),one_mul,Complex.ofReal_im]

run_cmd recordBoundary "ACTUAL_CUTS_ZERO_HAAR_VOLUME"
theorem the_original_angular_cover_has_its_disjoint_full_measure_sheets :
let E4 := S4StereographicMetric.E4;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let normal := fun (n : ℕ) (z : ℂ) => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ n;
let Q := fun (n : ℕ) (x : E4) =>
  (!₂[x 0, x 1, (normal n (z4 x)).re, (normal n (z4 x)).im] : E4);
let W := {x : E4 | z4 x ∈ Complex.slitPlane};
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ));
  let S := fun (j : Fin ν) => {x : E4 |
    z4 x ≠ 0 ∧ Complex.arg ((ζ ^ (j : ℕ))⁻¹ * z4 x) ∈
      Set.Ioo (-(Real.pi / (ν : ℝ))) (Real.pi / (ν : ℝ))};
  IsOpen W ∧ (volume : Measure E4) Wᶜ = 0 ∧
  (∀ j : Fin ν, IsOpen (S j) ∧ Q ν '' S j = W ∧ InjOn (Q ν) (S j)) ∧
  Pairwise (fun j k : Fin ν => Disjoint (S j) (S k)) ∧
  (⋃ j : Fin ν, S j) = (Q ν) ⁻¹' W ∧
  (volume : Measure E4) ((Q ν) ⁻¹' W)ᶜ = 0 := by
  intro E4 z4 normal Q W ν ell hPos hLt ζ S
  have hn : 0 < ν := hPos.trans hLt
  have hPrimitive : IsPrimitiveRoot ζ ν := Complex.isPrimitiveRoot_exp ν hn.ne'
  have hζ : ζ ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨q,_,_,hVal,hNorm,hFibre,_,_⟩ :=
    OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch.the_original_radius_preserving_killing_gauge_descends_its_actual_clutch
      ν ell hPos hLt Plane
  have hOrbit : OrbitLaw ν ζ := by
    intro z w
    have ht := hFibre (((0,0) : Plane),z) (((0,0) : Plane),w)
    rw [hVal,hVal] at ht
    simpa only [Prod.mk.injEq,true_and,angular,ζ] using ht
  have hN (z : ℂ) : ‖angular ν z‖ = ‖z‖ := by
    have h := hNorm (((0,0) : Plane),z)
    rw [hVal] at h
    exact h
  have hW : W = slit := by
    ext x
    change (z4 x ∈ Complex.slitPlane) ↔ normalCoordinates x ∈ Complex.slitPlane
    rw [normalCoordinates_apply]
  have hQ : Q ν = quotient ν := by
    funext x
    change (!₂[x 0,x 1,(normal ν (z4 x)).re,(normal ν (z4 x)).im] : E4) =
      pack (tangential x) (angular ν (normalCoordinates x))
    unfold pack tangential angular
    rw [normalCoordinates_apply]
  have hS : S = sheets ζ := by
    funext j
    ext x
    change (z4 x ≠ 0 ∧ Complex.arg ((ζ ^ (j : ℕ))⁻¹ * z4 x) ∈ _) ↔
      (normalCoordinates x ≠ 0 ∧ Complex.arg ((ζ ^ (j : ℕ))⁻¹ * normalCoordinates x) ∈ _)
    rw [normalCoordinates_apply]
  rw [hW,hQ,hS]
  exact ⟨Complex.isOpen_slitPlane.preimage normalCoordinates.continuous, target_cut_null,
    fun j => ⟨sheet_open hn hζ j, sheet_image hn hζ hOrbit j, sheet_injective hn hζ hOrbit j⟩,
    sheets_disjoint hn hPrimitive hζ hOrbit, sheets_union hn hζ hOrbit, source_cuts_null hn hζ hOrbit hN⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalAngularCoverHasItsActualDisjointFullMeasureSheets
