import P040DG11PositiveBall
import P040DG11RationalLocalDegree
import P040DG11ClosedZeroBalls
import P040DG11DiagonalChartHomotopy

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric CategoryTheory DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry DG11R1005 Coefficient
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Only actual local geometric maps and homotopies. It contains no local
homology action, Kronecker value, excision equality, or signed-count result.
`compact_regular_closed_balls` and `diagonalChartHomotopy` construct the
corresponding geometric parts on genuine chart balls. -/
structure ZeroBallDiagram (Z : Set X) (B : Set Y) (f : C(X,Y))
    (hZ : MapsTo f Zᶜ Bᶜ) (p : Z) where
  radius : ℝ
  radius_positive : 0 < radius
  param : C(ball (0:E4) radius,X)
  center : param ⟨0,mem_ball_self radius_positive⟩ = p.val
  hits : ∀ w, param w ∈ Z ↔ w = (⟨0,mem_ball_self radius_positive⟩ : ball (0:E4) radius)
  normal : C(ball (0:E4) radius,E4)
  normal_puncture : MapsTo normal
    ({(⟨0,mem_ball_self radius_positive⟩ : ball (0:E4) radius)}ᶜ) ({(0:E4)}ᶜ)
  normal_germ : E4 → E4
  normal_readback : ∀ w, normal w = normal_germ w
  normal_zero : normal_germ 0 = 0
  derivative : E4 ≃L[ℝ] E4
  has_derivative : HasFDerivAt normal_germ (derivative:E4 →L[ℝ] E4) 0
  straight_avoids : ∀ w : ball (0:E4) radius,
    w ≠ ⟨0,mem_ball_self radius_positive⟩ → ∀ s : I,
      derivative w + (s:ℝ) • (normal w - derivative w) ≠ 0
  fibre : PD05.supportPair ({(0:E4)} : Set E4) ⟶ PD05.supportPair B
  homotopy : TopPair.Homotopy
    (pointParamPair Z (⟨0,mem_ball_self radius_positive⟩ : ball (0:E4) radius) param hits ≫ supportMapPair Z B f hZ)
    (supportMapPair {(⟨0,mem_ball_self radius_positive⟩ : ball (0:E4) radius)} {(0:E4)} normal normal_puncture ≫ fibre)

namespace ZeroBallDiagram
variable {Z : Set X} {B : Set Y} {f : C(X,Y)} {hZ : MapsTo f Zᶜ Bᶜ} {p : Z}

def sign (D : ZeroBallDiagram Z B f hZ p) : ℤ :=
  SignType.sign (LinearMap.det D.derivative.toLinearMap)

def sourcePointClass (D : ZeroBallDiagram Z B f hZ p) :
    supportH integralSingularCoefficients 4 ({p.val} : Set X) :=
  supportMap integralSingularCoefficients 4
    {(⟨0,mem_ball_self D.radius_positive⟩ : ball (0:E4) D.radius)} {p.val}
    D.param (pointParamPuncture Z _ D.param D.hits p)
    (positiveBallClass D.radius D.radius_positive)

/-- The local positive fundamental value is transported from the retained
literal cube. Every sign is proved by the local-degree homotopy. -/
theorem integral_local_value (D : ZeroBallDiagram Z B f hZ p)
    (evaluate : supportH integralSingularCoefficients 4 B →ₗ[ℤ] ℤ)
    (normalized : evaluate ((TopPair.singularHomologyMap D.fibre integralSingularCoefficients 4).hom
      nativePositiveFour) = 1) :
    evaluate (supportMap integralSingularCoefficients 4 Z B f hZ
      (pointParamPush integralSingularCoefficients 4 Z _ D.param D.hits
        (positiveBallClass D.radius D.radius_positive))) = D.sign := by
  rw [normal_ball_homotopy_evaluation Z B f hZ D.radius D.radius_positive D.param D.hits
    D.normal D.normal_puncture D.derivative D.straight_avoids D.fibre D.homotopy evaluate,
    positiveBallClass_inclusion,normalized]
  simp [sign]

theorem rational_local_value (D : ZeroBallDiagram Z B f hZ p)
    (evaluate : supportH DG01.coeff 4 B →ₗ[ℚ] ℚ)
    (normalized : evaluate ((TopPair.singularHomologyMap D.fibre DG01.coeff 4).hom
      (rationalizeSupport 4 _ nativePositiveFour)) = 1) :
    evaluate (supportMap DG01.coeff 4 Z B f hZ
      (pointParamPush DG01.coeff 4 Z _ D.param D.hits
        (rationalizeSupport 4 _ (positiveBallClass D.radius D.radius_positive)))) = (D.sign:ℚ) := by
  rw [normal_ball_rational_evaluation Z B f hZ D.radius D.radius_positive D.param D.hits
    D.normal D.normal_puncture D.derivative D.straight_avoids D.fibre D.homotopy evaluate]
  rw [← rationalizeSupport_natural,positiveBallClass_inclusion,normalized]
  simp [sign]

end ZeroBallDiagram

variable [T1Space X]

/-- Genuine relative finite signed sum over the original integral source
class, after its defining positive local readback and the fixed Thom
normalization are connected to these exact geometric maps. -/
theorem relative_integral_signed_sum
    (T Z : Set X) (fin : Z.Finite) [Fintype Z] [DecidableEq Z]
    (B : Set Y) (f : C(X,Y)) (hT : T ⊆ Zᶜ) (hZ : MapsTo f Zᶜ Bᶜ)
    (D : ∀ p : Z, ZeroBallDiagram Z B f hZ p)
    (c : (TopPair.ofSubset (X:=TopCat.of X) T).singularHomology (C:=ModuleCat ℤ) integralSingularCoefficients 4)
    (fundamental : ∀ p : Z,
      supportRestriction integralSingularCoefficients 4 (Set.singleton_subset_iff.mpr p.property)
        (relativeLocalization integralSingularCoefficients 4 T Z hT c) = (D p).sourcePointClass)
    (evaluate : supportH integralSingularCoefficients 4 B →ₗ[ℤ] ℤ)
    (normalized : ∀ p, evaluate ((TopPair.singularHomologyMap (D p).fibre integralSingularCoefficients 4).hom
      nativePositiveFour) = 1) :
    evaluate (relativeSupportMap integralSingularCoefficients 4 T B f (fun _ hx => hZ (hT hx)) c) =
      ∑ p : Z, (D p).sign := by
  rw [relative_evaluation_ball_sum integralSingularCoefficients 4 T Z fin B f hT hZ
    (fun p => ball (0:E4) (D p).radius) (fun p => ⟨0,mem_ball_self (D p).radius_positive⟩)
    (fun p => (D p).param) (fun p => (D p).hits) (fun p => (D p).center)
    (fun p => positiveBallClass (D p).radius (D p).radius_positive) c fundamental evaluate]
  exact Finset.sum_congr rfl (fun p _ => (D p).integral_local_value evaluate (normalized p))

/-- The same literal relative signed count at the rational receiving cut;
the source local classes use the original integer-to-rational map. -/
theorem relative_rational_signed_sum
    (T Z : Set X) (fin : Z.Finite) [Fintype Z] [DecidableEq Z]
    (B : Set Y) (f : C(X,Y)) (hT : T ⊆ Zᶜ) (hZ : MapsTo f Zᶜ Bᶜ)
    (D : ∀ p : Z, ZeroBallDiagram Z B f hZ p)
    (c : (TopPair.ofSubset (X:=TopCat.of X) T).singularHomology (C:=ModuleCat ℚ) DG01.coeff 4)
    (fundamental : ∀ p : Z,
      supportRestriction DG01.coeff 4 (Set.singleton_subset_iff.mpr p.property)
        (relativeLocalization DG01.coeff 4 T Z hT c) =
      rationalizeSupport 4 {p.val} (D p).sourcePointClass)
    (evaluate : supportH DG01.coeff 4 B →ₗ[ℚ] ℚ)
    (normalized : ∀ p, evaluate ((TopPair.singularHomologyMap (D p).fibre DG01.coeff 4).hom
      (rationalizeSupport 4 _ nativePositiveFour)) = 1) :
    evaluate (relativeSupportMap DG01.coeff 4 T B f (fun _ hx => hZ (hT hx)) c) =
      ((∑ p : Z, (D p).sign : ℤ):ℚ) := by
  have hfund : ∀ p : Z,
      supportRestriction DG01.coeff 4 (Set.singleton_subset_iff.mpr p.property)
        (relativeLocalization DG01.coeff 4 T Z hT c) =
      supportMap DG01.coeff 4 _ _ (D p).param (pointParamPuncture Z _ (D p).param (D p).hits p)
        (rationalizeSupport 4 _ (positiveBallClass (D p).radius (D p).radius_positive)) := by
    intro p
    exact (fundamental p).trans (rationalizeSupport_natural 4 _ _ (D p).param _ _)
  rw [relative_evaluation_ball_sum DG01.coeff 4 T Z fin B f hT hZ
    (fun p => ball (0:E4) (D p).radius) (fun p => ⟨0,mem_ball_self (D p).radius_positive⟩)
    (fun p => (D p).param) (fun p => (D p).hits) (fun p => (D p).center)
    (fun p => rationalizeSupport 4 _ (positiveBallClass (D p).radius (D p).radius_positive)) c hfund evaluate]
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl (fun p _ => (D p).rational_local_value evaluate (normalized p))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
