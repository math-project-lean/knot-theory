import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthGeneratorSymmetry
import KnotHolonomy.Family.SU2SmoothCharacterFamily

/-! The actual common signed interval, with all positive-side Riley and
physical-strip hypotheses derived from the previously constructed bounds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

def birthParameterRadius (m : ℕ) (hm : 2 ≤ m) : ℝ :=
  (exists_birthPhase_neighborhood m hm).choose
def birthParameterInterval (m : ℕ) (hm : 2 ≤ m) : Set ℝ :=
  Ioo (-birthParameterRadius m hm) (birthParameterRadius m hm)

theorem birthParameterRadius_pos (m : ℕ) (hm : 2 ≤ m) : 0 < birthParameterRadius m hm :=
  (exists_birthPhase_neighborhood m hm).choose_spec.1

theorem zero_mem_birthParameterInterval (m : ℕ) (hm : 2 ≤ m) :
    (0 : ℝ) ∈ birthParameterInterval m hm := by
  have h := birthParameterRadius_pos m hm
  exact ⟨by linarith, h⟩

theorem neg_mem_birthParameterInterval (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ birthParameterInterval m hm) : -u ∈ birthParameterInterval m hm := by
  exact ⟨by linarith [hu.2], by linarith [hu.1]⟩

theorem birthMeridian_contDiffOn (m : ℕ) (hm : 2 ≤ m) :
    ContDiffOn ℝ ∞ (fun u => (birthMeridian m u : Matrix2)) (birthParameterInterval m hm) :=
  (exists_birthPhase_neighborhood m hm).choose_spec.2.1

theorem birthPartner_contDiffOn (m : ℕ) (hm : 2 ≤ m) :
    ContDiffOn ℝ ∞ (fun u => (birthPartner m u : Matrix2)) (birthParameterInterval m hm) :=
  (exists_birthPhase_neighborhood m hm).choose_spec.2.2.1

theorem birthParameter_bounds (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ birthParameterInterval m hm) :
    |u| < 1 ∧ diagonalQ m u ∈ Ioo (0 : ℝ) 1 ∧
      birthPhaseAngle m u ∈ Ioo (0 : ℝ) (1 / (m : ℝ)) ∧
      1 / (4 * (m : ℝ)) < Real.sin (birthPhaseAngle m u) ∧
      |birthPhaseS m u| < 1 / 2 :=
  (exists_birthPhase_neighborhood m hm).choose_spec.2.2.2 u hu

theorem birthPositive_bounds (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ birthParameterInterval m hm) (hu0 : 0 < u) :
    0 < birthPhaseAngle m u ∧ birthPhaseAngle m u ≤ Real.pi / 2 ∧
      0 < birthPhaseS m u ∧ birthPhaseS m u < 1 ∧
      u ∈ Icc (0 : ℝ) 1 ∧ diagonalQ m u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hu1, hq, hθ, hsin, hS⟩ := birthParameter_bounds m hm hu
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hrecip : 1 / (m : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hmpos).mpr
    linarith
  have hs : 0 < Real.sin (birthPhaseAngle m u) := by
    have : 0 < 1 / (4 * (m : ℝ)) := by positivity
    linarith
  have hu1' : u < 1 := (abs_lt.mp hu1).2
  exact ⟨hθ.1, by linarith [hθ.2, Real.one_le_pi_div_two],
    birthPhaseS_pos m hm hu0 hu1' hs, by linarith [(abs_lt.mp hS).2],
    ⟨hu0.le, hu1'.le⟩, ⟨hq.1.le, hq.2.le⟩⟩

theorem birthPositive_coordinate_abs (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ birthParameterInterval m hm) (hu0 : 0 < u) :
    |SU2Characters.coordinate (birthPhaseAngle m u) (2 * Real.cos (u / (m : ℝ)))| < 1 := by
  obtain ⟨hθ, hθhi, hS, hS1, _, _⟩ := birthPositive_bounds m hm hu hu0
  have hp := birthPhase_physical m u hθ hθhi hS hS1
  exact SU2Characters.coordinate_abs_lt_one hθ hθhi hp.1 hp.2

theorem birthPositive_generators_eq (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ birthParameterInterval m hm) (hu0 : 0 < u) :
    birthGenerators m u = SU2Representation.generators (birthPhaseAngle m u)
      (2 * Real.cos (u / (m : ℝ))) (birthPositive_coordinate_abs m hm hu hu0) := by
  obtain ⟨hθ, hθhi, hS, hS1, _, _⟩ := birthPositive_bounds m hm hu hu0
  funext gen
  cases gen with
  | a => rfl
  | b =>
    apply Subtype.ext
    exact birthPartner_eq_canonical_matrix m u (SU2Characters.sin_pos hθ hθhi).ne'
      hS.le hS1.le

theorem birthPositive_chamber (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ birthParameterInterval m hm) (hu0 : 0 < u) :
    birthPhaseAngle m u ∈ SU2SmoothCharacterFamily.chamber m := by
  have hb := birthParameter_bounds m hm hu
  have hpos := birthPositive_bounds m hm hu hu0
  have hq := diagonalQ_strictMonoOn m hm (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    hpos.2.2.2.2.1 hu0
  have hs : Real.sqrt (diagonalQ m 0) < Real.sqrt (diagonalQ m u) :=
    Real.sqrt_lt_sqrt (diagonalQ_zero_mem_Ioo m hm).1.le hq
  have he := Real.arcsin_lt_arcsin
    (le_trans (by norm_num) (Real.sqrt_nonneg (diagonalQ m 0))) hs
    (Real.sqrt_le_one.mpr hb.2.1.2.le)
  rw [sqrt_diagonalQ_zero m hm] at he
  exact ⟨he, hb.2.2.1.2⟩

end KnotHolonomy.Dots.Development.FlatCorrespondence
