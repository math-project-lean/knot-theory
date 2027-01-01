import KnotHolonomy.FullContracts20261013.ASDNormalConventions

/-! Pointwise algebra for the original positive normal transition.
The hypotheses are exactly the original inner-product and determinant
conditions. No curvature, Euler integral or global existence is an input. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

namespace KnotHolonomy.ContractRevision20261025.NativePositiveNormalTransition

local notation "J" => ASDNormalConventions.normalQuarterTurn
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem coordinate_ext {v w : Model 2} (h0 : v 0 = w 0) (h1 : v 1 = w 1) :
    v = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem quarterTurn_zero_coordinate (v : Model 2) : (J v) 0 = -(v 1) := by
  change (-(v 1) • e 0 + v 0 • e 1) 0 = -(v 1)
  simp

theorem quarterTurn_one_coordinate (v : Model 2) : (J v) 1 = v 0 := by
  change (-(v 1) • e 0 + v 0 • e 1) 1 = v 0
  simp

theorem inner_coordinates (v w : Model 2) :
    inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem basis_decomposition (v : Model 2) : v = v 0 • e 0 + v 1 • e 1 := by
  apply coordinate_ext
  · simp
  · simp

theorem quarterTurn_twice (v : Model 2) : J (J v) = -v := by
  apply coordinate_ext
  · change (J (J v)) 0 = -(v 0)
    rw [quarterTurn_zero_coordinate, quarterTurn_one_coordinate]
  · change (J (J v)) 1 = -(v 1)
    rw [quarterTurn_one_coordinate, quarterTurn_zero_coordinate]

theorem quarterTurn_inner (v w : Model 2) : inner ℝ (J v) (J w) = inner ℝ v w := by
  rw [inner_coordinates, inner_coordinates]
  rw [quarterTurn_zero_coordinate, quarterTurn_one_coordinate,
    quarterTurn_zero_coordinate, quarterTurn_one_coordinate]
  ring

theorem quarterTurn_norm (v : Model 2) : ‖J v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, quarterTurn_inner]

theorem quarterTurn_zero : J (0 : Model 2) = 0 := by
  apply coordinate_ext
  · change (J (0 : Model 2)) 0 = 0
    rw [quarterTurn_zero_coordinate]
    simp
  · change (J (0 : Model 2)) 1 = 0
    rw [quarterTurn_one_coordinate]
    rfl

theorem quarterTurn_eq_zero_iff (v : Model 2) : J v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hn := congrArg norm h
    rw [quarterTurn_norm, norm_zero] at hn
    exact norm_eq_zero.mp hn
  · rintro rfl
    exact quarterTurn_zero

theorem quarterTurn_ne_zero {v : Model 2} (hv : v ≠ 0) : J v ≠ 0 := by
  exact mt (quarterTurn_eq_zero_iff v).mp hv

theorem linear_apply_coordinates (g : Model 2 →L[ℝ] Model 2) (v : Model 2) :
    g v = v 0 • g (e 0) + v 1 • g (e 1) := by
  calc
    g v = g (v 0 • e 0 + v 1 • e 1) := congrArg g (basis_decomposition v)
    _ = _ := by rw [map_add, map_smul, map_smul]

theorem linear_apply_zero (g : Model 2 →L[ℝ] Model 2) (v : Model 2) :
    (g v) 0 = v 0 * (g (e 0)) 0 + v 1 * (g (e 1)) 0 := by
  rw [linear_apply_coordinates g v]
  rfl

theorem linear_apply_one (g : Model 2 →L[ℝ] Model 2) (v : Model 2) :
    (g v) 1 = v 0 * (g (e 0)) 1 + v 1 * (g (e 1)) 1 := by
  rw [linear_apply_coordinates g v]
  rfl

theorem positive_columns (g : Model 2 →L[ℝ] Model 2)
    (hg : ASDNormalConventions.PositiveOrthogonal g) :
    (g (e 1)) 0 = -(g (e 0)) 1 ∧ (g (e 1)) 1 = (g (e 0)) 0 := by
  have hnorm : (g (e 0)) 0 ^ 2 + (g (e 0)) 1 ^ 2 = 1 := by
    have h := hg.1 (e 0) (e 0)
    rw [inner_coordinates, inner_coordinates] at h
    simpa [pow_two] using h
  have horth : (g (e 0)) 0 * (g (e 1)) 0 + (g (e 0)) 1 * (g (e 1)) 1 = 0 := by
    simpa [inner_coordinates] using hg.1 (e 0) (e 1)
  have hdet : (g (e 0)) 0 * (g (e 1)) 1 - (g (e 0)) 1 * (g (e 1)) 0 = 1 := hg.2
  constructor
  · linear_combination (g (e 0)) 0 * horth - (g (e 0)) 1 * hdet - (g (e 1)) 0 * hnorm
  · linear_combination (g (e 0)) 1 * horth + (g (e 0)) 0 * hdet - (g (e 1)) 1 * hnorm

theorem positive_commutes_quarterTurn (g : Model 2 →L[ℝ] Model 2)
    (hg : ASDNormalConventions.PositiveOrthogonal g) (v : Model 2) :
    g (J v) = J (g v) := by
  obtain ⟨hc, hd⟩ := positive_columns g hg
  apply coordinate_ext
  · calc
      (g (J v)) 0 = (J v) 0 * (g (e 0)) 0 + (J v) 1 * (g (e 1)) 0 :=
        linear_apply_zero g (J v)
      _ = -(v 0 * (g (e 0)) 1 + v 1 * (g (e 1)) 1) := by
        rw [quarterTurn_zero_coordinate, quarterTurn_one_coordinate, hc, hd]
        ring
      _ = (J (g v)) 0 := by rw [quarterTurn_zero_coordinate, linear_apply_one g v]
  · calc
      (g (J v)) 1 = (J v) 0 * (g (e 0)) 1 + (J v) 1 * (g (e 1)) 1 :=
        linear_apply_one g (J v)
      _ = v 0 * (g (e 0)) 0 + v 1 * (g (e 1)) 0 := by
        rw [quarterTurn_zero_coordinate, quarterTurn_one_coordinate, hc, hd]
        ring
      _ = (J (g v)) 1 := by rw [quarterTurn_one_coordinate, linear_apply_zero g v]

theorem positive_norm (g : Model 2 →L[ℝ] Model 2)
    (hg : ASDNormalConventions.PositiveOrthogonal g) (v : Model 2) : ‖g v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hg.1]

theorem positive_ne_zero (g : Model 2 →L[ℝ] Model 2)
    (hg : ASDNormalConventions.PositiveOrthogonal g) {v : Model 2} (hv : v ≠ 0) :
    g v ≠ 0 := by
  intro h
  have hn := congrArg norm h
  rw [positive_norm g hg, norm_zero] at hn
  exact hv (norm_eq_zero.mp hn)

def normalArea (v w : Model 2) : ℝ := v 0 * w 1 - v 1 * w 0

theorem normalArea_quarterTurn (v : Model 2) : normalArea v (J v) = ‖v‖ ^ 2 := by
  change v 0 * (J v) 1 - v 1 * (J v) 0 = ‖v‖ ^ 2
  rw [quarterTurn_one_coordinate, quarterTurn_zero_coordinate,
    ← real_inner_self_eq_norm_sq, inner_coordinates]
  ring

theorem normalArea_quarterTurn_pos {v : Model 2} (hv : v ≠ 0) :
    0 < normalArea v (J v) := by
  rw [normalArea_quarterTurn]
  exact sq_pos_of_pos (norm_pos_iff.mpr hv)

theorem normalArea_eq_quarterTurn_inner (v w : Model 2) :
    normalArea v w = inner ℝ (J v) w := by
  change v 0 * w 1 - v 1 * w 0 = _
  rw [inner_coordinates, quarterTurn_zero_coordinate, quarterTurn_one_coordinate]
  ring

theorem quarterTurn_orthogonal (v : Model 2) : inner ℝ v (J v) = 0 := by
  rw [inner_coordinates, quarterTurn_zero_coordinate, quarterTurn_one_coordinate]
  ring

theorem normalArea_linear (g : Model 2 →L[ℝ] Model 2) (v w : Model 2) :
    normalArea (g v) (g w) =
      ((g (e 0)) 0 * (g (e 1)) 1 - (g (e 0)) 1 * (g (e 1)) 0) * normalArea v w := by
  change (g v) 0 * (g w) 1 - (g v) 1 * (g w) 0 = _ * (v 0 * w 1 - v 1 * w 0)
  rw [linear_apply_zero g v, linear_apply_one g v, linear_apply_zero g w, linear_apply_one g w]
  ring

theorem positive_normalArea (g : Model 2 →L[ℝ] Model 2)
    (hg : ASDNormalConventions.PositiveOrthogonal g) (v w : Model 2) :
    normalArea (g v) (g w) = normalArea v w := by
  rw [normalArea_linear]
  have hdet : (g (e 0)) 0 * (g (e 1)) 1 - (g (e 0)) 1 * (g (e 1)) 0 = 1 := hg.2
  rw [hdet, one_mul]

theorem positive_oriented_pair_iff (g : Model 2 →L[ℝ] Model 2)
    (hg : ASDNormalConventions.PositiveOrthogonal g) (v w : Model 2) :
    0 < normalArea (g v) (g w) ↔ 0 < normalArea v w := by
  rw [positive_normalArea g hg]

variable {K : Representative} {d : ImmersedDisk K}

theorem compatible_transition_commutes (G : Completion.Geometry d)
    (D : ASDGeometry.MetricData G)
    (hD : ASDNormalConventions.NormalConnectionCompatibility G D)
    (s t : Completion.Surface d) (x : Model 2)
    (hx : ASDNormalConventions.axisCoordinates x ∈ (D.normalCharts s).chart.source)
    (hy : (D.normalCharts s).chart (ASDNormalConventions.axisCoordinates x) ∈
      (D.normalCharts t).chart.target) (w : Model 2) :
    ASDNormalConventions.normalTransition G (D.normalCharts s) (D.normalCharts t) x (J w) =
      J (ASDNormalConventions.normalTransition G (D.normalCharts s) (D.normalCharts t) x w) := by
  exact positive_commutes_quarterTurn _ (hD s t x hx hy).1 w

theorem compatible_transition_normalArea (G : Completion.Geometry d)
    (D : ASDGeometry.MetricData G)
    (hD : ASDNormalConventions.NormalConnectionCompatibility G D)
    (s t : Completion.Surface d) (x : Model 2)
    (hx : ASDNormalConventions.axisCoordinates x ∈ (D.normalCharts s).chart.source)
    (hy : (D.normalCharts s).chart (ASDNormalConventions.axisCoordinates x) ∈
      (D.normalCharts t).chart.target) (v w : Model 2) :
    normalArea
      (ASDNormalConventions.normalTransition G (D.normalCharts s) (D.normalCharts t) x v)
      (ASDNormalConventions.normalTransition G (D.normalCharts s) (D.normalCharts t) x w) =
        normalArea v w := by
  exact positive_normalArea _ (hD s t x hx hy).1 v w

theorem compatible_transition_derivative (G : Completion.Geometry d)
    (D : ASDGeometry.MetricData G)
    (hD : ASDNormalConventions.NormalConnectionCompatibility G D)
    (s t : Completion.Surface d) (x : Model 2)
    (hx : ASDNormalConventions.axisCoordinates x ∈ (D.normalCharts s).chart.source)
    (hy : (D.normalCharts s).chart (ASDNormalConventions.axisCoordinates x) ∈
      (D.normalCharts t).chart.target) (v w : Model 2) :
    let g := ASDNormalConventions.normalTransition G (D.normalCharts s) (D.normalCharts t)
    let b := ASDNormalConventions.baseTransition G (D.normalCharts s) (D.normalCharts t)
    (fderiv ℝ g x v) w =
      (D.normalConnections s x v -
        D.normalConnections t (b x) (fderiv ℝ b x v)) • g x (J w) := by
  dsimp only
  have law := (hD s t x hx hy).2 v w
  have comm := positive_commutes_quarterTurn _ (hD s t x hx hy).1 w
  rw [← comm] at law
  rw [sub_smul]
  exact (eq_sub_iff_add_eq).mpr law

end KnotHolonomy.ContractRevision20261025.NativePositiveNormalTransition
