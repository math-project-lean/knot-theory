import P040PositiveBaseProductParam
import P040DG11ModelProductReadback
import P040DG11PointShuffle

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
open DG01 DG01.RationalCap PD04 P040DG05 P040DG11 TE03.PureAW P040DG06 P040ProductCube

variable (Y : TopCat.{0}) [T2Space Y]
variable (e : Y → OpenPartialHomeomorph Y (V 4)) (ec : ∀ p, p ∈ (e p).source)
variable {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)

def baseCubeChain4 (p : Y) : (awQChains Y).X 4 :=
  ((originalChainPush (TopCat.ofHom (normalBoxBaseMap Y e G p))).f 4).hom (cubeQ 4)

theorem baseCubeChain4_closed (p : Y) :
    (((qSubsetPair ({p}ᶜ : Set Y)).chainComplex coeff).d 4 3).hom
      (((qSubsetπ ({p}ᶜ : Set Y)).f 4).hom (baseCubeChain4 Y e G p)) = 0 :=
  relative_push_closed _ _ (TopCat.ofHom (normalBoxBaseMap Y e G p))
    (normalBoxBaseMap_off_zero Y e G p) 3 (cubeQ 4) modelFourCube_closed

theorem baseCubeChain4_positive (p : Y) :
    quotientCycleClass Y ({p}ᶜ) 3 (baseCubeChain4 Y e G p) (baseCubeChain4_closed Y e G p) =
      PD05.primitivePointOrientation 4 literalFourClass e ec p := by
  have h := quotientCycleClass_push _ _ (TopCat.ofHom (normalBoxBaseMap Y e G p))
    (normalBoxBaseMap_off_zero Y e G p) 3 (cubeQ 4) modelFourCube_closed
  change Coefficient.supportMap coeff 4 {(0:V 4)} {p}
    (normalBoxBaseMap Y e G p) (normalBoxBaseMap_off_zero Y e G p)
      modelFourCubeClass = _ at h
  exact h.symm.trans (normalBoxBase_original_positive4 Y e ec G p)

theorem baseProductMap_join44 (p q : Y) :
    TopCat.ofHom join44 ≫ TopCat.ofHom (baseProductMap Y e G p q) =
      actualProductMap (TopCat.ofHom (normalBoxBaseMap Y e G p))
        (TopCat.ofHom (normalBoxBaseMap Y e G q)) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro z
  apply Prod.ext
  · exact congrArg (normalBoxBaseMap Y e G p) (ConcreteCategory.congr_hom join44_fst z)
  · exact congrArg (normalBoxBaseMap Y e G q) (ConcreteCategory.congr_hom join44_snd z)

theorem baseProduct_shuffle_chain44 (p q : Y) :
    actualShuffleBidegree Y Y 4 4 (baseCubeChain4 Y e G p ⊗ₜ[ℚ] baseCubeChain4 Y e G q) =
      ((originalChainPush (TopCat.ofHom (baseProductMap Y e G p q))).f 8).hom joinedShuffleCube44 := by
  have hn := shuffle_map_pure (TopCat.ofHom (normalBoxBaseMap Y e G p))
    (TopCat.ofHom (normalBoxBaseMap Y e G q)) 4 4 (cubeQ 4) (cubeQ 4)
  have hc := ConcreteCategory.congr_hom
    (P040ProductCube.qPush_comp_degree (TopCat.ofHom join44)
      (TopCat.ofHom (baseProductMap Y e G p q)) 8)
    (actualShuffleBidegree (TopCat.of (V 4)) (TopCat.of (V 4)) 4 4 (cubeQ 4 ⊗ₜ[ℚ] cubeQ 4))
  rw [baseProductMap_join44 Y e G p q] at hc
  exact hn.symm.trans hc.symm

/-- The actual shuffle of the two positive base cubes is the genuine
positive product point class, with the original coordinate ordering. -/
theorem baseProduct_pointShuffle44 (p q : Y) :
    pointShuffleClass44 Y Y p q (baseCubeChain4 Y e G p) (baseCubeChain4 Y e G q)
      (baseCubeChain4_closed Y e G p) (baseCubeChain4_closed Y e G q) =
      PD05.primitivePointOrientation 8 literalEightClass
        (boxProductChart Y e) (boxProductChart_mem Y e ec) (p,q) := by
  have h := quotientCycleClass_push _ _ (TopCat.ofHom (baseProductMap Y e G p q))
    (baseProduct_avoids Y e G p q) 7 joinedShuffleCube44 joinedShuffleCube44_puncture_closed
  have hc : pointShuffleClass44 Y Y p q (baseCubeChain4 Y e G p) (baseCubeChain4 Y e G q)
      (baseCubeChain4_closed Y e G p) (baseCubeChain4_closed Y e G q) =
    quotientCycleClass (actualProduct Y Y) ({(p,q)}ᶜ) 7
      (((originalChainPush (TopCat.ofHom (baseProductMap Y e G p q))).f 8).hom joinedShuffleCube44)
      (relative_push_closed _ _ (TopCat.ofHom (baseProductMap Y e G p q))
        (baseProduct_avoids Y e G p q) 7 joinedShuffleCube44 joinedShuffleCube44_puncture_closed) := by
    unfold pointShuffleClass44
    congr 1
    exact baseProduct_shuffle_chain44 Y e G p q
  rw [joinedShuffleCube44_quotient_class] at h
  exact hc.trans (h.symm.trans (baseProduct_original_positive8 Y e ec G p q))

include G in
/-- Every pair of original positive local fundamental representatives has
this same product normalization; the proof uses actual relative quotient
relations, never an extra product fundamental-class premise. -/
theorem pointShuffle_positive44 (p q : Y)
    (c d : (awQChains Y).X 4)
    (hc : (((qSubsetPair ({p}ᶜ : Set Y)).chainComplex coeff).d 4 3).hom (((qSubsetπ ({p}ᶜ : Set Y)).f 4).hom c) = 0)
    (hd : (((qSubsetPair ({q}ᶜ : Set Y)).chainComplex coeff).d 4 3).hom (((qSubsetπ ({q}ᶜ : Set Y)).f 4).hom d) = 0)
    (positiveL : quotientCycleClass Y ({p}ᶜ) 3 c hc = PD05.primitivePointOrientation 4 literalFourClass e ec p)
    (positiveR : quotientCycleClass Y ({q}ᶜ) 3 d hd = PD05.primitivePointOrientation 4 literalFourClass e ec q) :
    pointShuffleClass44 Y Y p q c d hc hd =
      PD05.primitivePointOrientation 8 literalEightClass
        (boxProductChart Y e) (boxProductChart_mem Y e ec) (p,q) := by
  have h := pointShuffleClass44_congr Y Y p q c (baseCubeChain4 Y e G p)
    d (baseCubeChain4 Y e G q) hc (baseCubeChain4_closed Y e G p)
    hd (baseCubeChain4_closed Y e G q)
    (positiveL.trans (baseCubeChain4_positive Y e ec G p).symm)
    (positiveR.trans (baseCubeChain4_positive Y e ec G q).symm)
  exact h.trans (baseProduct_pointShuffle44 Y e ec G p q)

#print axioms pointShuffle_positive44
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
