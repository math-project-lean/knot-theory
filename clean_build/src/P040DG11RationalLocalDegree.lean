import P040DG11RationalSupportBridge
import P040DG11GeometricSum

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric CategoryTheory DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry DG11R1005 Coefficient DG01

/-- Rational degree on the actual rationalization of an integral local
class. This is the retained coefficient map on the same pair, with no
identification of integral and rational homology groups. -/
theorem rational_integral_ball_degree
    (r : ℝ) (hr : 0 < r) (L : E4 ≃L[ℝ] E4)
    (F : C(ball (0:E4) r,E4))
    (hF : MapsTo F ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ) ({(0:E4)}ᶜ))
    (avoid : ∀ w : ball (0:E4) r, w ≠ ⟨0,mem_ball_self hr⟩ →
      ∀ s : I, L w + (s:ℝ) • (F w - L w) ≠ 0)
    (a : supportH integralSingularCoefficients 4 ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)} : Set _)) :
    supportMap coeff 4 {(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)} {(0:E4)} F hF
      (rationalizeSupport 4 _ a) =
    (SignType.sign (LinearMap.det L.toLinearMap):ℤ) •
      supportMap coeff 4 {(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)} {(0:E4)}
        (singularSubspaceInclusion (ball (0:E4) r)) (ball_inclusion_avoids r hr)
        (rationalizeSupport 4 _ a) := by
  have f := rationalizeSupport_natural 4 _ _ F hF a
  have j := rationalizeSupport_natural 4 _ _
    (singularSubspaceInclusion (ball (0:E4) r)) (ball_inclusion_avoids r hr) a
  have action := congrArg (rationalizeSupport 4 ({(0:E4)} : Set E4))
    (LinearMap.congr_fun (native_integral_ball_degree r hr L F hF avoid) a)
  cases hs : SignType.sign (LinearMap.det L.toLinearMap) <;>
    simp only [hs] at action ⊢ <;>
    simp at action ⊢ <;>
    first
    | exact f.symm.trans action
    | exact f.symm.trans (action.trans (congrArg (fun x => -x) j))
    | exact f.symm.trans (action.trans j)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The actual target pair homotopy and the original integer-to-rational
coefficient map preserve each local determinant contribution. -/
theorem normal_ball_rational_evaluation
    (Z : Set X) (B : Set Y) (f : C(X,Y)) (hZ : MapsTo f Zᶜ Bᶜ)
    (r : ℝ) (hr : 0 < r) (i : C(ball (0:E4) r,X))
    (hit : ∀ w, i w ∈ Z ↔ w = (⟨0,mem_ball_self hr⟩ : ball (0:E4) r))
    (N : C(ball (0:E4) r,E4))
    (hN : MapsTo N ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ) ({(0:E4)}ᶜ))
    (L : E4 ≃L[ℝ] E4)
    (avoid : ∀ w : ball (0:E4) r, w ≠ ⟨0,mem_ball_self hr⟩ →
      ∀ s : I, L w + (s:ℝ) • (N w - L w) ≠ 0)
    (v : PD05.supportPair ({(0:E4)} : Set E4) ⟶ PD05.supportPair B)
    (H : TopPair.Homotopy
      (pointParamPair Z (⟨0,mem_ball_self hr⟩ : ball (0:E4) r) i hit ≫ supportMapPair Z B f hZ)
      (supportMapPair {(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)} {(0:E4)} N hN ≫ v))
    {V : Type} [AddCommGroup V] [Module ℚ V]
    (evaluate : supportH coeff 4 B →ₗ[ℚ] V)
    (a : supportH integralSingularCoefficients 4 ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)} : Set (ball (0:E4) r))) :
    evaluate (supportMap coeff 4 Z B f hZ
      (pointParamPush coeff 4 Z (⟨0,mem_ball_self hr⟩ : ball (0:E4) r) i hit (rationalizeSupport 4 _ a))) =
    (SignType.sign (LinearMap.det L.toLinearMap):ℤ) •
      evaluate ((TopPair.singularHomologyMap v coeff 4).hom
        (supportMap coeff 4 {(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)} {(0:E4)}
          (singularSubspaceInclusion (ball (0:E4) r)) (ball_inclusion_avoids r hr)
          (rationalizeSupport 4 _ a))) := by
  let G := TopPair.singularHomologyFunctor coeff 4
  have h := H.congr_singularHomologyMap coeff 4
  rw [show TopPair.singularHomologyMap _ coeff 4 = G.map _ from rfl,
    show TopPair.singularHomologyMap _ coeff 4 = G.map _ from rfl,
    G.map_comp, G.map_comp] at h
  have ha := ConcreteCategory.congr_hom h (rationalizeSupport 4 _ a)
  change supportMap coeff 4 Z B f hZ (pointParamPush coeff 4 Z _ i hit (rationalizeSupport 4 _ a)) =
    (TopPair.singularHomologyMap v coeff 4).hom (supportMap coeff 4 _ _ N hN (rationalizeSupport 4 _ a)) at ha
  rw [ha, rational_integral_ball_degree r hr L N hN avoid a]
  cases hs : SignType.sign (LinearMap.det L.toLinearMap) <;> simp [hs]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
