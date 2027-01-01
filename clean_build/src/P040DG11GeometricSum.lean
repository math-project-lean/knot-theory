import P040DG11RelativeLocalization
import P040DG11PointParametrization
import P040DG11NativeIntegralDegree
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric CategoryTheory DifferentialGeometry.Topology
open scoped unitInterval

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry DG11R1005
open Coefficient

section General
variable {R : Type} [Ring R] (M : ModuleCat R)
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X]

/-- The original relative class is split into its actual chart-ball maps.
The only class readback is its defining positive local fundamental class;
the finite excision equality itself is proved, never supplied. -/
theorem relative_evaluation_ball_sum
    (k : ℕ) (T Z : Set X) (fin : Z.Finite) [Fintype Z] [DecidableEq Z]
    (B : Set Y) (f : C(X,Y)) (hT : T ⊆ Zᶜ) (hZ : MapsTo f Zᶜ Bᶜ)
    (W : Z → Type) [∀ p, TopologicalSpace (W p)]
    (z : ∀ p, W p) (i : ∀ p, C(W p,X))
    (hit : ∀ p w, i p w ∈ Z ↔ w = z p) (center : ∀ p, i p (z p) = p.val)
    (a : ∀ p, supportH M k ({z p} : Set (W p)))
    (c : (TopPair.ofSubset (X:=TopCat.of X) T).singularHomology (C:=ModuleCat R) M k)
    (fundamental : ∀ p : Z,
      supportRestriction M k (Set.singleton_subset_iff.mpr p.property)
        (relativeLocalization M k T Z hT c) =
      supportMap M k {z p} {p.val} (i p) (pointParamPuncture Z (z p) (i p) (hit p) p) (a p))
    {V : Type} [AddCommGroup V] [Module R V]
    (evaluate : supportH M k B →ₗ[R] V) :
    evaluate (relativeSupportMap M k T B f (fun _ hx => hZ (hT hx)) c) =
      ∑ p : Z, evaluate (supportMap M k Z B f hZ
        (pointParamPush M k Z (z p) (i p) (hit p) (a p))) := by
  rw [relative_evaluation_local_sum M k T Z fin B f hT hZ evaluate c]
  apply Finset.sum_congr rfl
  intro p _
  rw [fundamental p, pointParamPush_eq_contribution M k Z fin (z p) (i p) (hit p) p (center p)]

end General

section Integral
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
local notation "CZ" => integralSingularCoefficients

/-- A geometric homotopy in the actual target diagonal pair reduces each
actual zero ball to its positive normal fibre. The resulting integer sign
comes from the proved derivative action on the literal integral group. -/
theorem normal_ball_homotopy_evaluation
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
    {V : Type} [AddCommGroup V] [Module ℤ V]
    (evaluate : supportH CZ 4 B →ₗ[ℤ] V)
    (a : supportH CZ 4 ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)} : Set (ball (0:E4) r))) :
    evaluate (supportMap CZ 4 Z B f hZ
      (pointParamPush CZ 4 Z (⟨0,mem_ball_self hr⟩ : ball (0:E4) r) i hit a)) =
    (SignType.sign (LinearMap.det L.toLinearMap):ℤ) •
      evaluate ((TopPair.singularHomologyMap v CZ 4).hom
        (supportMap CZ 4 {(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)} {(0:E4)}
          (singularSubspaceInclusion (ball (0:E4) r)) (ball_inclusion_avoids r hr) a)) := by
  let G := TopPair.singularHomologyFunctor CZ 4
  have h := H.congr_singularHomologyMap CZ 4
  rw [show TopPair.singularHomologyMap _ CZ 4 = G.map _ from rfl,
    show TopPair.singularHomologyMap _ CZ 4 = G.map _ from rfl,
    G.map_comp, G.map_comp] at h
  have ha := ConcreteCategory.congr_hom h a
  change supportMap CZ 4 Z B f hZ (pointParamPush CZ 4 Z _ i hit a) =
    (TopPair.singularHomologyMap v CZ 4).hom (supportMap CZ 4 _ _ N hN a) at ha
  rw [ha, native_integral_ball_degree r hr L N hN avoid]
  cases hs : SignType.sign (LinearMap.det L.toLinearMap) <;> simp [hs]

end Integral
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
