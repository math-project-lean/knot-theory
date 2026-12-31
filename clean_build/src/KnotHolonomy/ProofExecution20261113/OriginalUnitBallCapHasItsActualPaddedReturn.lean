import KnotHolonomy.ProofExecution20261113.OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualInteriorAndCapPartition

noncomputable section

open Set Filter Function
open scoped _root_.Topology ContDiff Pointwise

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallCapHasItsActualPaddedReturn

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E3 E reflect)
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (E4 flatCollar extendedStrip)
open OriginalUnitBallHasItsActualInteriorAndCapPartition (Cap collar signed radial)

def uncollar (axis : Fin 4) (x : E4) : E :=
  (1 - ‖x‖,
    WithLp.toLp 2 (fun j : Fin 3 => (radial x) (axis.succAbove j)))

def physicalCap (j : Cap) : Set E4 :=
  {x | |1 - ‖x‖| < (1 / 2 : ℝ) ∧ (1 / 4 : ℝ) < signed j (radial x)}

def actualFlatCut (j : Cap) (x : E) : ℝ := collar j (flatCollar j.1 j.2 x)

def reflectedFootprint : Set E :=
  {x | |x.1| ≤ (1 / 4 : ℝ) ∧ ‖x.2‖ ^ 2 ≤ (8 / 9 : ℝ)}

def ExpectedActualInverseCollar : Prop :=
  ∀ j : Cap,
    let F := flatCollar j.1 j.2
    let R := uncollar j.1
    IsOpen (physicalCap j) ∧ IsOpen extendedStrip ∧
    ContDiffOn ℝ ∞ F extendedStrip ∧ ContDiffOn ℝ ∞ R (physicalCap j) ∧
    MapsTo F extendedStrip (physicalCap j) ∧ MapsTo R (physicalCap j) extendedStrip ∧
    LeftInvOn R F extendedStrip ∧ LeftInvOn F R (physicalCap j) ∧
    (∀ x ∈ physicalCap j, fderiv ℝ R x x = (-‖x‖, (0 : E3))) ∧
    (∀ y ∈ extendedStrip,
      (fderiv ℝ R (F y)).comp (fderiv ℝ F y) = ContinuousLinearMap.id ℝ E) ∧
    (∀ x ∈ physicalCap j,
      (fderiv ℝ F (R x)).comp (fderiv ℝ R x) = ContinuousLinearMap.id ℝ E4)

def ExpectedActualSupportedFlatCut : Prop :=
  IsCompact reflectedFootprint ∧ reflectedFootprint ⊆ extendedStrip ∧
  MapsTo reflect reflectedFootprint reflectedFootprint ∧
  (∀ j : Cap,
    ContDiff ℝ ∞ (actualFlatCut j) ∧ HasCompactSupport (actualFlatCut j) ∧
    tsupport (actualFlatCut j) ⊆ reflectedFootprint ∧
    EqOn (actualFlatCut j ∘ uncollar j.1) (collar j) (physicalCap j)) ∧
  ∃ (r : ℝ) (χ : E → ℝ), 0 < r ∧
    reflectedFootprint + Metric.closedBall (0 : E) r ⊆ extendedStrip ∧
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ extendedStrip ∧
    EqOn χ 1 (reflectedFootprint + Metric.closedBall (0 : E) r)

open Metric WithLp
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (boundaryCap)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

private abbrev sphere4 := ↥(sphere (0 : E4) 1)
private abbrev flatDisk : Set E3 := {z | ‖z‖ ^ 2 < 15 / 16}
private abbrev capCoordinates :=
  OriginalUnitBallP3SphereHasItsActualFiniteCoordinateCaps.the_same_unit_ball_p3_sphere_has_its_actual_finite_coordinate_caps

private def flatProject (i : Fin 4) (x : E4) : E3 :=
  toLp 2 (fun k : Fin 3 => x (i.succAbove k))

private theorem flat_project_smooth (i : Fin 4) : ContDiff ℝ ∞ (flatProject i) := by
  apply contDiff_piLp'
  intro k
  exact contDiff_piLp_apply 2

private theorem signed_continuous (j : Cap) : Continuous (signed j) :=
  continuous_const.mul (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) j.1).continuous

private theorem radial_smooth_at {x : E4} (hx : x ≠ 0) : ContDiffAt ℝ ∞ radial x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

private theorem radial_unit {x : E4} (hx : x ≠ 0) : ‖radial x‖ = 1 := by
  rw [radial, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem radial_scale_pos {x : E4} {a : ℝ} (ha : 0 < a) : radial (a • x) = radial x := by
  unfold radial
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ ha.ne', mul_one]

private theorem extended_strip_open : IsOpen extendedStrip :=
  (isOpen_lt (continuous_fst.abs) continuous_const).inter
    (isOpen_lt ((continuous_norm.comp continuous_snd).pow 2) continuous_const)

private theorem physical_nonzero {j : Cap} {x : E4} (hx : x ∈ physicalCap j) : x ≠ 0 := by
  intro h
  have hr := hx.1
  rw [h, norm_zero] at hr
  norm_num at hr

private theorem physical_cap_open (j : Cap) : IsOpen (physicalCap j) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hrad : {y : E4 | |1 - ‖y‖| < (1 / 2 : ℝ)} ∈ 𝓝 x :=
    (isOpen_lt ((continuous_const.sub continuous_norm).abs) continuous_const).mem_nhds hx.1
  have hsign : ContinuousAt (signed j ∘ radial) x :=
    (signed_continuous j).continuousAt.comp (radial_smooth_at (physical_nonzero hx)).continuousAt
  have hz : {y : E4 | (1 / 4 : ℝ) < signed j (radial y)} ∈ 𝓝 x :=
    continuousAt_const.eventually_lt hsign hx.2
  exact inter_mem hrad hz

private theorem collar_smooth_on (j : Cap) : ContDiffOn ℝ ∞ (flatCollar j.1 j.2) extendedStrip := by
  have hb : ContDiffOn ℝ ∞ (boundaryCap j.1 j.2) flatDisk :=
    (capCoordinates.1 j.1 j.2).2
  exact (contDiff_const.sub contDiff_fst).contDiffOn.smul
    (hb.comp contDiff_snd.contDiffOn (fun _ hy => hy.2))

private theorem inverse_smooth_at (i : Fin 4) {x : E4} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (uncollar i) x := by
  exact (contDiffAt_const.sub (contDiffAt_norm ℝ hx)).prodMk
    ((flat_project_smooth i).contDiffAt.comp x (radial_smooth_at hx))

private theorem inverse_smooth_on (j : Cap) : ContDiffOn ℝ ∞ (uncollar j.1) (physicalCap j) :=
  fun _ hx => (inverse_smooth_at j.1 (physical_nonzero hx)).contDiffWithinAt

private theorem flat_collar_left_inverse (j : Cap) (y : E) (hy : y ∈ extendedStrip) :
    flatCollar j.1 j.2 y ∈ physicalCap j ∧ uncollar j.1 (flatCollar j.1 j.2 y) = y := by
  obtain ⟨hN, hP, hS⟩ := capCoordinates.2.2.2.1 j.1 j.2 y.2 hy.2
  have hN' : ‖boundaryCap j.1 j.2 y.2‖ = 1 := hN
  have hP' : flatProject j.1 (boundaryCap j.1 j.2 y.2) = y.2 := hP
  have hS' : (1 / 4 : ℝ) < signed j (boundaryCap j.1 j.2 y.2) := hS
  have ht : 0 < 1 - y.1 := by linarith only [(abs_lt.mp hy.1).2]
  have hn : ‖flatCollar j.1 j.2 y‖ = 1 - y.1 := by
    rw [flatCollar, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hN', mul_one]
  have hr : radial (flatCollar j.1 j.2 y) = boundaryCap j.1 j.2 y.2 := by
    rw [flatCollar, radial_scale_pos ht, radial, hN', inv_one, one_smul]
  have hFirst : 1 - (1 - y.1) = y.1 := by ring
  constructor
  · change |1 - ‖flatCollar j.1 j.2 y‖| < (1 / 2 : ℝ) ∧
      (1 / 4 : ℝ) < signed j (radial (flatCollar j.1 j.2 y))
    rw [hn, hFirst, hr]
    exact ⟨hy.1, hS'⟩
  · apply Prod.ext
    · change 1 - ‖flatCollar j.1 j.2 y‖ = y.1
      rwa [hn]
    · change flatProject j.1 (radial (flatCollar j.1 j.2 y)) = y.2
      rwa [hr]

private theorem flat_collar_right_inverse (j : Cap) (x : E4) (hx : x ∈ physicalCap j) :
    uncollar j.1 x ∈ extendedStrip ∧ flatCollar j.1 j.2 (uncollar j.1 x) = x := by
  have hx₀ := physical_nonzero hx
  let q : sphere4 := ⟨radial x, mem_sphere_zero_iff_norm.mpr (radial_unit hx₀)⟩
  obtain ⟨hD, hF⟩ := capCoordinates.2.2.1 j.1 j.2 q hx.2
  have hDomain : flatProject j.1 (radial x) ∈ flatDisk := hD
  have hLift : boundaryCap j.1 j.2 (flatProject j.1 (radial x)) = radial x := hF
  refine ⟨⟨hx.1, hDomain⟩, ?_⟩
  change (1 - (1 - ‖x‖)) • boundaryCap j.1 j.2 (flatProject j.1 (radial x)) = x
  have hFirst : 1 - (1 - ‖x‖) = ‖x‖ := by ring
  rw [hFirst, hLift, radial, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx₀), one_smul]

private theorem inverse_radial_derivative (i : Fin 4) {x : E4} (hx : x ≠ 0) :
    fderiv ℝ (uncollar i) x x = (-‖x‖, (0 : E3)) := by
  let ray : ℝ → E4 := fun t => t • x
  have rayD : HasDerivAt ray x 1 := by
    simpa only [ray, one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have hF := (inverse_smooth_at i hx).differentiableAt (by simp)
  have hRay := hF.hasFDerivAt.comp_hasDerivAt_of_eq 1 rayD (one_smul ℝ x).symm
  have hLine : HasDerivAt (fun t : ℝ => (1 - t * ‖x‖, flatProject i (radial x)))
      (-‖x‖, (0 : E3)) 1 := by
    have ht := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub
      ((hasDerivAt_id' (1 : ℝ)).mul_const ‖x‖)
    simp only [one_mul, zero_sub] at ht
    exact ht.prodMk (hasDerivAt_const (1 : ℝ) (flatProject i (radial x)))
  have hGerm : (uncollar i ∘ ray) =ᶠ[𝓝 (1 : ℝ)]
      (fun t : ℝ => (1 - t * ‖x‖, flatProject i (radial x))) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    change (1 - ‖t • x‖, flatProject i (radial (t • x))) =
      (1 - t * ‖x‖, flatProject i (radial x))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, radial_scale_pos ht]
  exact hRay.unique (hLine.congr_of_eventuallyEq hGerm)

private theorem derivative_of_inverse_pair {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Set X} {B : Set Y}
    {f : X → Y} {g : Y → X} (hA : IsOpen A) (hB : IsOpen B) (hf : ContDiffOn ℝ ∞ f A)
    (hg : ContDiffOn ℝ ∞ g B) (hm : MapsTo f A B) (hinv : LeftInvOn g f A) (x : X) (hx : x ∈ A) :
    (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ X := by
  have hF := (hf.contDiffAt (hA.mem_nhds hx)).differentiableAt (by simp)
  have hG := (hg.contDiffAt (hB.mem_nhds (hm hx))).differentiableAt (by simp)
  have hGerm : (id : X → X) =ᶠ[𝓝 x] (g ∘ f) :=
    (show ∀ᶠ y in 𝓝 x, y ∈ A from hA.mem_nhds hx).mono fun y hy => (hinv hy).symm
  exact ((hG.hasFDerivAt.comp x hF.hasFDerivAt).congr_of_eventuallyEq hGerm).unique
    (hasFDerivAt_id x)

theorem the_same_ball_cap_has_its_actual_smooth_inverse_and_normal_direction :
    ExpectedActualInverseCollar := by
  intro j
  dsimp only
  have hF := collar_smooth_on j
  have hR := inverse_smooth_on j
  have hA := extended_strip_open
  have hB := physical_cap_open j
  have hmF : MapsTo (flatCollar j.1 j.2) extendedStrip (physicalCap j) :=
    fun y hy => (flat_collar_left_inverse j y hy).1
  have hmR : MapsTo (uncollar j.1) (physicalCap j) extendedStrip :=
    fun x hx => (flat_collar_right_inverse j x hx).1
  have hinvL : LeftInvOn (uncollar j.1) (flatCollar j.1 j.2) extendedStrip :=
    fun y hy => (flat_collar_left_inverse j y hy).2
  have hinvR : LeftInvOn (flatCollar j.1 j.2) (uncollar j.1) (physicalCap j) :=
    fun x hx => (flat_collar_right_inverse j x hx).2
  exact ⟨hB, hA, hF, hR, hmF, hmR, hinvL, hinvR,
    fun _ hx => inverse_radial_derivative _ (physical_nonzero hx),
    derivative_of_inverse_pair hA hB hF hR hmF hinvL,
    derivative_of_inverse_pair hB hA hR hF hmR hinvR⟩

private theorem boundary_cap_continuous (j : Cap) : Continuous (boundaryCap j.1 j.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  refine Fin.succAboveCases (α := fun k : Fin 4 => Continuous (fun z : E3 =>
    Fin.insertNth (α := fun _ : Fin 4 => ℝ) j.1 ((if j.2 then 1 else -1) * Real.sqrt (1 - ‖z‖ ^ 2))
      (fun l : Fin 3 => z l) k)) j.1 ?_ (fun k => ?_) i
  · simp only [Fin.insertNth_apply_same]
    exact continuous_const.mul ((continuous_const.sub (continuous_norm.pow 2)).sqrt)
  · simp only [Fin.insertNth_apply_succAbove]
    exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k

private theorem flat_collar_continuous (j : Cap) : Continuous (flatCollar j.1 j.2) :=
  (continuous_const.sub continuous_fst).smul ((boundary_cap_continuous j).comp continuous_snd)

private theorem split_project_norm (i : Fin 4) (x : E4) :
    ‖x‖ ^ 2 = (x i) ^ 2 + ‖flatProject i x‖ ^ 2 := by
  calc
    _ = ∑ k : Fin 4, (x k) ^ 2 := EuclideanSpace.real_norm_sq_eq _
    _ = (x i) ^ 2 + ∑ k : Fin 3, (x (i.succAbove k)) ^ 2 :=
      Fin.sum_univ_succAbove (fun k => (x k) ^ 2) i
    _ = _ := congrArg (fun q : ℝ => (x i) ^ 2 + q) (EuclideanSpace.real_norm_sq_eq (flatProject i x)).symm

private theorem boundary_cap_signed (j : Cap) (z : E3) :
    signed j (boundaryCap j.1 j.2 z) = Real.sqrt (1 - ‖z‖ ^ 2) := by
  rcases j with ⟨i, s⟩
  cases s <;> simp [signed, boundaryCap, PiLp.toLp_apply, Fin.insertNth_apply_same]

private theorem signed_smul (j : Cap) (a : ℝ) (x : E4) :
    signed j (a • x) = a * signed j x := by
  simp only [signed, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem boundary_cap_norm_one (j : Cap) (z : E3) (hz : ‖z‖ ^ 2 ≤ 1) :
    ‖boundaryCap j.1 j.2 z‖ = 1 := by
  have hTail : flatProject j.1 (boundaryCap j.1 j.2 z) = z := by
    apply ofLp_injective 2
    funext k
    simp only [flatProject, boundaryCap, PiLp.toLp_apply, Fin.insertNth_apply_succAbove]
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [split_project_norm j.1, hTail]
  rcases j with ⟨i, s⟩
  have hs := Real.sq_sqrt (sub_nonneg.mpr hz)
  cases s <;> simp only [boundaryCap, PiLp.toLp_apply, Fin.insertNth_apply_same, Bool.false_eq_true,
    ite_false, ite_true, one_mul, neg_one_mul, neg_sq, hs, one_pow] <;> ring

private theorem actual_flat_cut_support (j : Cap)
    (hs : tsupport (collar j) ⊆ {x : E4 |
      ‖x‖ ∈ Icc (3 / 4 : ℝ) (9 / 8) ∧ (1 / 3 : ℝ) ≤ signed j (radial x)}) :
    tsupport (actualFlatCut j) ⊆ reflectedFootprint := by
  have hPreimage : tsupport (actualFlatCut j) ⊆ (flatCollar j.1 j.2) ⁻¹' tsupport (collar j) := by
    apply closure_minimal _ ((isClosed_tsupport (collar j)).preimage (flat_collar_continuous j))
    intro y hy
    exact subset_tsupport (collar j) hy
  intro y hy
  have hMem := hs (hPreimage hy)
  let F := flatCollar j.1 j.2
  have hRadius : ‖F y‖ ∈ Icc (3 / 4 : ℝ) (9 / 8) := hMem.1
  have hSigned : (1 / 3 : ℝ) ≤ signed j (radial (F y)) := hMem.2
  have hRadius₀ : 0 < ‖F y‖ := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hRadius.1
  have hFormula : signed j (radial (F y)) =
      (‖F y‖⁻¹ * (1 - y.1)) * Real.sqrt (1 - ‖y.2‖ ^ 2) := by
    have hHead : signed j (F y) = (1 - y.1) * Real.sqrt (1 - ‖y.2‖ ^ 2) := by
      unfold F flatCollar
      rw [signed_smul, boundary_cap_signed]
    rw [radial, signed_smul, hHead, mul_assoc]
  have hPos : 0 < (‖F y‖⁻¹ * (1 - y.1)) * Real.sqrt (1 - ‖y.2‖ ^ 2) := by
    rw [← hFormula]
    exact (by norm_num : (0 : ℝ) < 1 / 3).trans_le hSigned
  have hCoeff : 0 < ‖F y‖⁻¹ * (1 - y.1) :=
    pos_of_mul_pos_left hPos (Real.sqrt_nonneg _)
  have ht : 0 < 1 - y.1 := pos_of_mul_pos_right hCoeff (inv_nonneg.mpr hRadius₀.le)
  have hRoot : 0 < Real.sqrt (1 - ‖y.2‖ ^ 2) := pos_of_mul_pos_right hPos hCoeff.le
  have hBase : 0 ≤ 1 - ‖y.2‖ ^ 2 := (Real.sqrt_pos.mp hRoot).le
  have hNorm : ‖F y‖ = 1 - y.1 := by
    unfold F flatCollar
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      boundary_cap_norm_one j y.2 (by linarith only [hBase]), mul_one]
  have hRootBound : (1 / 3 : ℝ) ≤ Real.sqrt (1 - ‖y.2‖ ^ 2) := by
    simpa only [hFormula, hNorm, inv_mul_cancel₀ ht.ne', one_mul] using hSigned
  have hRootSq := (sq_le_sq₀ (by norm_num) hRoot.le).2 hRootBound
  rw [Real.sq_sqrt hBase] at hRootSq
  change |y.1| ≤ (1 / 4 : ℝ) ∧ ‖y.2‖ ^ 2 ≤ (8 / 9 : ℝ)
  have hLower := hRadius.1
  have hUpper := hRadius.2
  rw [hNorm] at hLower hUpper
  constructor
  · apply abs_le.mpr
    constructor <;> linarith only [hLower, hUpper]
  · nlinarith only [hRootSq]

private theorem unit_ball_of_prod_bounds {x : E} (h₁ : |x.1| ≤ 1) (h₂ : ‖x.2‖ ≤ 1) :
    x ∈ closedBall (0 : E) 1 := by
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  exact max_le h₁ h₂

private theorem footprint_compact : IsCompact reflectedFootprint := by
  have hClosed : IsClosed reflectedFootprint :=
    (isClosed_le continuous_fst.abs continuous_const).inter
      (isClosed_le ((continuous_norm.comp continuous_snd).pow 2) continuous_const)
  apply (isCompact_closedBall (0 : E) 1).of_isClosed_subset hClosed
  intro x hx
  apply unit_ball_of_prod_bounds (hx.1.trans (by norm_num))
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (hx.2.trans (by norm_num))

private theorem footprint_in_strip : reflectedFootprint ⊆ extendedStrip := by
  intro x hx
  exact ⟨hx.1.trans_lt (by norm_num), hx.2.trans_lt (by norm_num)⟩

private theorem reflect_footprint : MapsTo reflect reflectedFootprint reflectedFootprint := by
  intro x hx
  exact ⟨by simpa only [reflect, abs_neg] using hx.1, hx.2⟩

private theorem flat_cut_smooth (j : Cap) (hχ : ContDiff ℝ ∞ (collar j))
    (hs : tsupport (actualFlatCut j) ⊆ reflectedFootprint) : ContDiff ℝ ∞ (actualFlatCut j) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ extendedStrip
  · exact hχ.contDiffAt.comp x ((collar_smooth_on j).contDiffAt (extended_strip_open.mem_nhds hx))
  · have hn : (tsupport (actualFlatCut j))ᶜ ∈ 𝓝 x :=
      (isClosed_tsupport _).isOpen_compl.mem_nhds (fun h => hx (footprint_in_strip (hs h)))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    exact notMem_support.mp (fun h => hy (subset_tsupport _ h))

private theorem padded_footprint_bounds {x : E}
    (hx : x ∈ reflectedFootprint + closedBall (0 : E) (1 / 200)) :
    |x.1| ≤ (1 / 3 : ℝ) ∧ ‖x.2‖ ≤ (19 / 20 : ℝ) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  have hbn : ‖b‖ ≤ (1 / 200 : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hb
  have hb₁ : |b.1| ≤ (1 / 200 : ℝ) := by
    rw [Prod.norm_def, Real.norm_eq_abs] at hbn
    exact (le_max_left _ _).trans hbn
  have hb₂ : ‖b.2‖ ≤ (1 / 200 : ℝ) := by
    rw [Prod.norm_def] at hbn
    exact (le_max_right _ _).trans hbn
  have ha₂ : ‖a.2‖ ≤ (17 / 18 : ℝ) :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (ha.2.trans (by norm_num))
  constructor
  · change |a.1 + b.1| ≤ (1 / 3 : ℝ)
    exact (abs_add_le _ _).trans (by linarith only [ha.1, hb₁])
  · change ‖a.2 + b.2‖ ≤ (19 / 20 : ℝ)
    exact (norm_add_le _ _).trans (by linarith only [ha₂, hb₂])

private theorem exists_padded_cutoff :
    ∃ (r : ℝ) (χ : E → ℝ), 0 < r ∧
      reflectedFootprint + closedBall (0 : E) r ⊆ extendedStrip ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ extendedStrip ∧
      EqOn χ 1 (reflectedFootprint + closedBall (0 : E) r) := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 3, 5 / 12, by norm_num, by norm_num⟩
  let g : ContDiffBump (0 : E3) := ⟨19 / 20, 24 / 25, by norm_num, by norm_num⟩
  let χ : E → ℝ := fun x => f x.1 * g x.2
  let K : Set E := {x | |x.1| ≤ (5 / 12 : ℝ) ∧ ‖x.2‖ ≤ (24 / 25 : ℝ)}
  have hKClosed : IsClosed K :=
    (isClosed_le continuous_fst.abs continuous_const).inter
      (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)
  have hSupports : tsupport χ ⊆ K := by
    apply closure_minimal _ hKClosed
    intro x hx
    have hf : f x.1 ≠ 0 := fun h => hx (by simp only [χ, h, zero_mul])
    have hg : g x.2 ≠ 0 := fun h => hx (by simp only [χ, h, mul_zero])
    have hfBall : x.1 ∈ ball (0 : ℝ) (5 / 12) := f.support_eq ▸ (show x.1 ∈ support f from hf)
    have hgBall : x.2 ∈ ball (0 : E3) (24 / 25) := g.support_eq ▸ (show x.2 ∈ support g from hg)
    exact ⟨by simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ball_subset_closedBall hfBall,
      by simpa only [mem_closedBall, dist_zero_right] using ball_subset_closedBall hgBall⟩
  have hKStrip : K ⊆ extendedStrip := by
    intro x hx
    refine ⟨hx.1.trans_lt (by norm_num), ?_⟩
    exact ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 hx.2).trans_lt (by norm_num)
  have hKBall : K ⊆ closedBall (0 : E) 1 := by
    intro x hx
    exact unit_ball_of_prod_bounds (hx.1.trans (by norm_num)) (hx.2.trans (by norm_num))
  refine ⟨1 / 200, χ, by norm_num, ?_, ?_, ?_, hSupports.trans hKStrip, ?_⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := padded_footprint_bounds hx
    exact hKStrip ⟨h₁.trans (by norm_num), h₂.trans (by norm_num)⟩
  · exact (f.contDiff.comp contDiff_fst).mul (g.contDiff.comp contDiff_snd)
  · exact (isCompact_closedBall (0 : E) 1).of_isClosed_subset (isClosed_tsupport _)
      (hSupports.trans hKBall)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := padded_footprint_bounds hx
    have hf : f x.1 = 1 := f.one_of_mem_closedBall (by
      simpa only [f, mem_closedBall, dist_zero_right, Real.norm_eq_abs] using h₁)
    have hg : g x.2 = 1 := g.one_of_mem_closedBall (by
      simpa only [g, mem_closedBall, dist_zero_right] using h₂)
    change f x.1 * g x.2 = 1
    rw [hf, hg, mul_one]

theorem the_same_partition_cap_has_its_flat_cut_and_padded_support :
    ExpectedActualSupportedFlatCut := by
  have hPartition :=
    OriginalUnitBallHasItsActualInteriorAndCapPartition.the_original_unit_ball_has_its_actual_interior_and_cap_partition
  refine ⟨footprint_compact, footprint_in_strip, reflect_footprint, ?_, exists_padded_cutoff⟩
  intro j
  have hCutSmooth : ContDiff ℝ ∞ (collar j) := (hPartition.1 (some j)).1
  have hs := actual_flat_cut_support j (hPartition.2.2.2.2.1 j)
  refine ⟨flat_cut_smooth j hCutSmooth hs,
    footprint_compact.of_isClosed_subset (isClosed_tsupport _) hs, hs, ?_⟩
  intro x hx
  change collar j (flatCollar j.1 j.2 (uncollar j.1 x)) = collar j x
  rw [(flat_collar_right_inverse j x hx).2]

#print axioms the_same_ball_cap_has_its_actual_smooth_inverse_and_normal_direction
#print axioms the_same_partition_cap_has_its_flat_cut_and_padded_support

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallCapHasItsActualPaddedReturn
