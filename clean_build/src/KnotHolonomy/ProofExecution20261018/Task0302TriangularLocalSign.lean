import KnotHolonomy.ProofExecution20261018.Task0302ActualTenNumericValue
import KnotHolonomy.ProofExecution20261018.Task0302LocalLinearization

/-!
# A triangular sign test on the original north coefficient plane

Source and target are the SAME original NorthEquatorPlaneZ, with coordinates
e0 then e1. The existing literal planeSwap has determinant -1 and acts by
minus identity on the original integral local H2 and its fixed positive
class. The two pointwise triangular signs below give a whole punctured
straight homotopy to that swap without assuming a full derivative of F.

The final theorem concerns the actual relative map from a positive-radius
ball to the original plane. Its sign is minus the original neighborhood
inclusion. Actual Gauss-chart signs and their common ball are supplied by
the separate geometric consumer; no desired degree is an input here.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology ContinuousMap

namespace KnotHolonomy.ProofExecution20261018.Task0302.TriangularLocalSign

open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open ActualSwapSignFragment

local notation "P" => NorthEquatorPlaneZ
local notation "E3" => TargetLinkingGaussMap.E3

/-- The swap exchanges the original ambient coordinates on the same plane. -/
theorem planeSwap_coordinates (v : P) :
    ((planeSwap v : P) : E3) 0 = (v : E3) 1 ∧
      ((planeSwap v : P) : E3) 1 = (v : E3) 0 := by
  rw [planeSwap_apply]
  simp [northEquatorVectorZ, EuclideanSpace.basisFun_apply]

/-- The determinant-sign theorem for the existing literal original swap,
with no sign or generator supplied as an extra hypothesis. -/
theorem swap_relative_h2_eq_neg_id :
    integralRelativeHomologyMap 2 (toContinuousMap planeSwap) planeSwap_mapsTo =
      -(LinearMap.id : integralRelativeHomology 2 ({0}ᶜ : Set P) →ₗ[ℤ]
        integralRelativeHomology 2 ({0}ᶜ : Set P)) :=
  planeSwap_relativeMap_eq_neg_id

/-- Its value on the independently fixed original positive local class. -/
theorem swap_positive_local :
    integralRelativeHomologyMap 2 (toContinuousMap planeSwap) planeSwap_mapsTo
      northPlanePositiveLocalZ = -northPlanePositiveLocalZ :=
  planeSwap_positive

private theorem same_sign_straight_ne_zero (x y : ℝ) (hx : x ≠ 0)
    (hxy : 0 < x * y) (τ : unitInterval) :
    (1 - (τ : ℝ)) * y + (τ : ℝ) * x ≠ 0 := by
  by_cases ht : (τ : ℝ) = 1
  · simpa only [ht, sub_self, zero_mul, one_mul, zero_add] using hx
  · have htlt : (τ : ℝ) < 1 := lt_of_le_of_ne τ.property.2 ht
    have hp : 0 < (1 - (τ : ℝ)) * (x * y) + (τ : ℝ) * x ^ 2 :=
      add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr htlt) hxy)
        (mul_nonneg τ.property.1 (sq_nonneg x))
    have hm : 0 < x * ((1 - (τ : ℝ)) * y + (τ : ℝ) * x) := by
      convert hp using 1
      ring
    intro hz
    rw [hz, mul_zero] at hm
    exact (lt_irrefl 0 hm)

/-- A pointwise triangular sign test preserves the entire punctured
straight segment, including both homotopy endpoints. No differentiability
of either coordinate of the original vector w is required. -/
theorem straight_nonzero_of_triangular_signs (v z : P) (hv : v ≠ 0)
    (hfirst : (v : E3) 0 ≠ 0 → 0 < (v : E3) 0 * (z : E3) 1)
    (hsecond : (v : E3) 0 = 0 → (v : E3) 1 ≠ 0 →
      0 < (v : E3) 1 * (z : E3) 0)
    (τ : unitInterval) :
    (1 - (τ : ℝ)) • z + (τ : ℝ) • planeSwap v ≠ 0 := by
  intro hz
  by_cases hx : (v : E3) 0 = 0
  · have hy : (v : E3) 1 ≠ 0 := by
      intro hy
      apply hv
      simpa only [hx, hy, zero_smul, add_zero] using northEquatorVectorZ_decomposition v
    have hcoord := congrArg (fun p : P => (p : E3) 0) hz
    change (1 - (τ : ℝ)) * (z : E3) 0 +
      (τ : ℝ) * ((planeSwap v : P) : E3) 0 = 0 at hcoord
    rw [(planeSwap_coordinates v).1] at hcoord
    exact same_sign_straight_ne_zero _ _ hy (hsecond hx hy) τ hcoord
  · have hcoord := congrArg (fun p : P => (p : E3) 1) hz
    change (1 - (τ : ℝ)) * (z : E3) 1 +
      (τ : ℝ) * ((planeSwap v : P) : E3) 1 = 0 at hcoord
    rw [(planeSwap_coordinates v).2] at hcoord
    exact same_sign_straight_ne_zero _ _ hx (hfirst hx) τ hcoord

/-- The two signs over an arbitrary actual source pair internally supply
the puncture-preserving map, by the time-zero straight segment. -/
theorem triangular_pullback_mapsTo {X : Type} [TopologicalSpace X]
    (A : Set X) (c F : C(X, P)) (hc : MapsTo c A ({0}ᶜ : Set P))
    (hfirst : ∀ x ∈ A, (c x : E3) 0 ≠ 0 → 0 < (c x : E3) 0 * (F x : E3) 1)
    (hsecond : ∀ x ∈ A, (c x : E3) 0 = 0 → (c x : E3) 1 ≠ 0 →
      0 < (c x : E3) 1 * (F x : E3) 0) :
    MapsTo F A ({0}ᶜ : Set P) := by
  intro x hx hz
  change F x = 0 at hz
  have hn := straight_nonzero_of_triangular_signs (c x) (F x) (hc hx)
    (hfirst x hx) (hsecond x hx) (0 : unitInterval)
  exact hn (by simpa only [Set.Icc.coe_zero, sub_zero, one_smul,
    zero_smul, add_zero] using hz)

/-- Naturality on an arbitrary source pair: the actual relative map of F
is minus the actual relative map of its original ordered coordinate map c.
Only the triangular signs on A and the supplied puncture condition for c
are used; c need not be a homeomorphism or a separately calibrated model. -/
theorem relative_h2_eq_neg_pullback {X : Type} [TopologicalSpace X]
    (A : Set X) (c F : C(X, P)) (hc : MapsTo c A ({0}ᶜ : Set P))
    (hfirst : ∀ x ∈ A, (c x : E3) 0 ≠ 0 → 0 < (c x : E3) 0 * (F x : E3) 1)
    (hsecond : ∀ x ∈ A, (c x : E3) 0 = 0 → (c x : E3) 1 ≠ 0 →
      0 < (c x : E3) 1 * (F x : E3) 0) :
    integralRelativeHomologyMap 2 F (triangular_pullback_mapsTo A c F hc hfirst hsecond) =
      -(integralRelativeHomologyMap 2 c hc) := by
  let G : C(X, P) := (toContinuousMap planeSwap).comp c
  have hG : MapsTo G A ({0}ᶜ : Set P) := by
    intro x hx
    exact planeSwap_mapsTo (hc hx)
  have hhom : integralRelativeHomologyMap 2 F
      (triangular_pullback_mapsTo A c F hc hfirst hsecond) =
        integralRelativeHomologyMap 2 G hG := by
    apply LocalLinearization.relative_h2_eq_of_punctured_straight F G A
      (triangular_pullback_mapsTo A c F hc hfirst hsecond) hG
    intro τ x hx
    exact straight_nonzero_of_triangular_signs (c x) (F x) (hc hx)
      (hfirst x hx) (hsecond x hx) τ
  have hswap : integralRelativeHomologyMap 2 G hG =
      -(integralRelativeHomologyMap 2 c hc) := by
    change integralRelativeHomologyMap 2 ((toContinuousMap planeSwap).comp c) hG = _
    rw [integralRelativeHomologyMap_comp 2 c (toContinuousMap planeSwap)
      hc planeSwap_mapsTo, swap_relative_h2_eq_neg_id]
    ext z
    rfl
  exact hhom.trans hswap

variable (r : ℝ) (hr : 0 < r)
local notation "U" => Metric.ball (0 : P) r
local notation "o" => (Subtype.mk 0 (Metric.mem_ball_self hr) : U)

variable (F : C(Metric.ball (0 : P) r, P))
variable (hF0 : F ⟨0, Metric.mem_ball_self hr⟩ = 0)
variable (hfirst : ∀ v : Metric.ball (0 : P) r, ((v : P) : E3) 0 ≠ 0 →
  0 < ((v : P) : E3) 0 * (F v : E3) 1)
variable (hsecond : ∀ v : Metric.ball (0 : P) r, ((v : P) : E3) 0 = 0 → ((v : P) : E3) 1 ≠ 0 →
  0 < ((v : P) : E3) 1 * (F v : E3) 0)

include hF0 hfirst hsecond in
/-- Center zero and the two actual signs identify the whole zero fibre on
this very ball; no isolated-zero premise is needed. -/
theorem triangular_ball_zero_iff (v : U) : F v = 0 ↔ v = o := by
  constructor
  · intro hz
    by_contra hv
    have hv' : (v : P) ≠ 0 := by
      intro he
      exact hv (Subtype.ext he)
    have hn := straight_nonzero_of_triangular_signs (v : P) (F v) hv'
      (hfirst v) (hsecond v) (0 : unitInterval)
    exact hn (by simpa only [Set.Icc.coe_zero, sub_zero, one_smul,
      zero_smul, add_zero] using hz)
  · rintro rfl
    exact hF0

include hF0 hfirst hsecond in
/-- The actual map of the punctured-ball pair is supplied by the signs. -/
theorem triangular_ball_mapsTo :
    MapsTo F ({o}ᶜ : Set U) ({0}ᶜ : Set P) := by
  intro v hv hz
  exact hv ((triangular_ball_zero_iff r hr F hF0 hfirst hsecond v).mp hz)

include hfirst hsecond in
/-- The whole straight homotopy on the actual source puncture is nonzero. -/
theorem triangular_ball_straight_nonzero (τ : unitInterval) (v : U)
    (hv : v ∈ ({o}ᶜ : Set U)) :
    (1 - (τ : ℝ)) • F v + (τ : ℝ) • planeSwap (v : P) ≠ 0 := by
  apply straight_nonzero_of_triangular_signs (v : P) (F v)
  · intro he
    exact hv (Subtype.ext he)
  · exact hfirst v
  · exact hsecond v

/-- The actual nonlinear relative H2 map is minus the original ball
inclusion. The proof uses the whole punctured straight homotopy and the
actual determinant -1 of the original swap, not a desired degree input. -/
theorem relative_h2_eq_neg_ball_inclusion :
    integralRelativeHomologyMap 2 F
      (triangular_ball_mapsTo r hr F hF0 hfirst hsecond) =
        -(integralLocalHomologyNeighborhoodIso 2 (0 : P) U
          Metric.isOpen_ball (Metric.mem_ball_self hr)).hom.hom := by
  let A : Set U := {o}ᶜ
  let j : C(U, P) := singularSubspaceInclusion U
  have hj : MapsTo j A ({0}ᶜ : Set P) :=
    neighborhoodPointComplement_mapsTo (0 : P) U (Metric.mem_ball_self hr)
  exact relative_h2_eq_neg_pullback A j F hj
    (fun v _ => hfirst v) (fun v _ => hsecond v)

end KnotHolonomy.ProofExecution20261018.Task0302.TriangularLocalSign
