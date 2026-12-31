import KnotHolonomy.ProofExecution20261021.Task0304BallHalfSpaceCoordinates
import KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle

/-! Actual normalized SECOND-minus-FIRST Gauss homotopy along a unit annulus.
The source annulus and the starting Gauss map determine the endpoint map.
The integer homology class is the unchanged literal B-minus-A torus class. -/

noncomputable section
open CategoryTheory
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261021.Task0304BallAnnulusIntegralGaussZero

open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle (torus2ClassZ)
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
  (LoopCircle Torus Sphere2 E3 normalizeToSphere2)
open KnotHolonomy.ProofExecution20261021.Task0304BallHalfSpaceCoordinates
  (BallDomain spatial height coordinates ballHalfSpaceMap
    height_eq_zero_of_norm_eq_one coordinates_injOn)

/-- A unit annulus disjoint from the entire base loop transports the actual
integer Gauss vanishing from its first boundary to its second boundary. -/
theorem ball_annulus_integral_gauss_zero :
    ∀ (A : C(unitInterval × LoopCircle, BallDomain))
      (B : C(LoopCircle, BallDomain)),
      (∀ q, ‖(A q).val‖ = 1) →
      (∀ θ, ‖(B θ).val‖ = 1) →
      (∀ q θ, (A q).val ≠ (B θ).val) →
      ∀ G0 : C(Torus, Sphere2),
        (∀ s r, (G0 (s,r) : E3) =
          ‖spatial (B r).val - spatial (A (0,s)).val‖⁻¹ •
            (spatial (B r).val - spatial (A (0,s)).val)) →
        ((HnFunctorZ 2).map (TopCat.ofHom G0)).hom torus2ClassZ = 0 →
        ∃ G1 : C(Torus, Sphere2),
          (∀ s r, (G1 (s,r) : E3) =
            ‖spatial (B r).val - spatial (A (1,s)).val‖⁻¹ •
              (spatial (B r).val - spatial (A (1,s)).val)) ∧
          ((HnFunctorZ 2).map (TopCat.ofHom G1)).hom torus2ClassZ = 0 := by
  intro A B hAunit hBunit hDisjoint G0 hG0 hG0zero
  have hSpatial : Continuous (fun x : BallDomain => spatial x.val) := by
    exact continuous_fst.comp
      (continuous_subtype_val.comp ballHalfSpaceMap.continuous)
  let D : C(unitInterval × Torus, E3) :=
    ⟨fun q => spatial (B q.2.2).val - spatial (A (q.1,q.2.1)).val,
      (hSpatial.comp (B.continuous.comp (continuous_snd.comp continuous_snd))).sub
        (hSpatial.comp (A.continuous.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))⟩
  have hDne : ∀ q, D q ≠ 0 := by
    intro q hzero
    change spatial (B q.2.2).val - spatial (A (q.1,q.2.1)).val = 0 at hzero
    have hs : spatial (B q.2.2).val = spatial (A (q.1,q.2.1)).val :=
      sub_eq_zero.mp hzero
    have hh : height (B q.2.2).val = height (A (q.1,q.2.1)).val :=
      (height_eq_zero_of_norm_eq_one (hBunit q.2.2)).trans
        (height_eq_zero_of_norm_eq_one (hAunit (q.1,q.2.1))).symm
    have hc : coordinates (B q.2.2).val = coordinates (A (q.1,q.2.1)).val :=
      Prod.ext hs hh
    have hp : (B q.2.2).val = (A (q.1,q.2.1)).val :=
      coordinates_injOn (B q.2.2).property.2 (A (q.1,q.2.1)).property.2 hc
    exact hDisjoint (q.1,q.2.1) q.2.2 hp.symm
  let K : C(unitInterval × Torus, Sphere2) :=
    normalizeToSphere2 D D.continuous hDne
  let G1 : C(Torus, Sphere2) :=
    ⟨fun q => K (1,q), K.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have H : G0.Homotopy G1 :=
    { toContinuousMap := K
      map_zero_left := by
        intro q
        apply Subtype.ext
        exact (hG0 q.1 q.2).symm
      map_one_left := by
        intro q
        rfl }
  have hMaps : (HnFunctorZ 2).map (TopCat.ofHom G0) =
      (HnFunctorZ 2).map (TopCat.ofHom G1) :=
    Hn_map_eq_of_homotopy 2 H
  have hG1zero :
      ((HnFunctorZ 2).map (TopCat.ofHom G1)).hom torus2ClassZ = 0 := by
    rw [← hMaps]
    exact hG0zero
  refine ⟨G1, ?_, hG1zero⟩
  intro s r
  rfl

end KnotHolonomy.ProofExecution20261021.Task0304BallAnnulusIntegralGaussZero
