import P040PositiveSurfaceBaseProductParam
import P040DG11ModelSquareReadback
import P040DG11PointShuffle

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
open DG01 DG01.RationalCap PD04 P040DG05 P040DG11 TE03.PureAW P040SigmaModel P040ProductSquare

variable (Y : TopCat.{0}) [T2Space Y]
variable (e : Y → OpenPartialHomeomorph Y (V 2)) (ec : ∀ p, p ∈ (e p).source)
variable {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)

def baseCubeChain2 (p : Y) : (awQChains Y).X 2 :=
  ((originalChainPush (TopCat.ofHom (normalBoxBaseMap Y e G p))).f 2).hom (cubeQ 2)

theorem baseCubeChain2_closed (p : Y) :
    (((qSubsetPair ({p}ᶜ : Set Y)).chainComplex coeff).d 2 1).hom
      (((qSubsetπ ({p}ᶜ : Set Y)).f 2).hom (baseCubeChain2 Y e G p)) = 0 :=
  relative_push_closed _ _ (TopCat.ofHom (normalBoxBaseMap Y e G p))
    (normalBoxBaseMap_off_zero Y e G p) 1 (cubeQ 2) modelTwoCube_closed

theorem baseCubeChain2_positive (p : Y) :
    quotientCycleClass Y ({p}ᶜ) 1 (baseCubeChain2 Y e G p) (baseCubeChain2_closed Y e G p) =
      PD05.primitivePointOrientation 2 literalPlaneTwo e ec p := by
  have h := quotientCycleClass_push _ _ (TopCat.ofHom (normalBoxBaseMap Y e G p))
    (normalBoxBaseMap_off_zero Y e G p) 1 (cubeQ 2) modelTwoCube_closed
  change Coefficient.supportMap coeff 2 {(0:V 2)} {p}
    (normalBoxBaseMap Y e G p) (normalBoxBaseMap_off_zero Y e G p)
      modelTwoCubeClass = _ at h
  exact h.symm.trans (normalBoxBase_original_positive2 Y e ec G p)

theorem baseProductMap_join22 (p q : Y) :
    TopCat.ofHom join22 ≫ TopCat.ofHom (baseProductMap Y e G p q) =
      actualProductMap (TopCat.ofHom (normalBoxBaseMap Y e G p))
        (TopCat.ofHom (normalBoxBaseMap Y e G q)) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro z
  apply Prod.ext
  · exact congrArg (normalBoxBaseMap Y e G p) (ConcreteCategory.congr_hom join22_fst z)
  · exact congrArg (normalBoxBaseMap Y e G q) (ConcreteCategory.congr_hom join22_snd z)

theorem baseProduct_shuffle_chain22 (p q : Y) :
    actualShuffleBidegree Y Y 2 2 (baseCubeChain2 Y e G p ⊗ₜ[ℚ] baseCubeChain2 Y e G q) =
      ((originalChainPush (TopCat.ofHom (baseProductMap Y e G p q))).f 4).hom joinedShuffleCube22 := by
  have hn := shuffle_map_pure (TopCat.ofHom (normalBoxBaseMap Y e G p))
    (TopCat.ofHom (normalBoxBaseMap Y e G q)) 2 2 (cubeQ 2) (cubeQ 2)
  have hc := ConcreteCategory.congr_hom
    (P040ProductCube.qPush_comp_degree (TopCat.ofHom join22)
      (TopCat.ofHom (baseProductMap Y e G p q)) 4)
    (actualShuffleBidegree (TopCat.of (V 2)) (TopCat.of (V 2)) 2 2 (cubeQ 2 ⊗ₜ[ℚ] cubeQ 2))
  rw [baseProductMap_join22 Y e G p q] at hc
  exact hn.symm.trans hc.symm

/-- The actual shuffle of the two positive base cubes is the genuine
positive product point class, with the original coordinate ordering. -/
theorem baseProduct_pointShuffle22 (p q : Y) :
    pointShuffleClass22 Y Y p q (baseCubeChain2 Y e G p) (baseCubeChain2 Y e G q)
      (baseCubeChain2_closed Y e G p) (baseCubeChain2_closed Y e G q) =
      PD05.primitivePointOrientation 4 literalFourClass
        (boxProductChart Y e) (boxProductChart_mem Y e ec) (p,q) := by
  have h := quotientCycleClass_push _ _ (TopCat.ofHom (baseProductMap Y e G p q))
    (baseProduct_avoids Y e G p q) 3 joinedShuffleCube22 joinedShuffleCube22_puncture_closed
  have hc : pointShuffleClass22 Y Y p q (baseCubeChain2 Y e G p) (baseCubeChain2 Y e G q)
      (baseCubeChain2_closed Y e G p) (baseCubeChain2_closed Y e G q) =
    quotientCycleClass (actualProduct Y Y) ({(p,q)}ᶜ) 3
      (((originalChainPush (TopCat.ofHom (baseProductMap Y e G p q))).f 4).hom joinedShuffleCube22)
      (relative_push_closed _ _ (TopCat.ofHom (baseProductMap Y e G p q))
        (baseProduct_avoids Y e G p q) 3 joinedShuffleCube22 joinedShuffleCube22_puncture_closed) := by
    unfold pointShuffleClass22
    congr 1
    exact baseProduct_shuffle_chain22 Y e G p q
  rw [joinedShuffleCube22_quotient_class] at h
  exact hc.trans (h.symm.trans (baseProduct_original_positive4 Y e ec G p q))

include G in
/-- Every pair of original positive local fundamental representatives has
this same product normalization; the proof uses actual relative quotient
relations, never an extra product fundamental-class premise. -/
theorem pointShuffle_positive22 (p q : Y)
    (c d : (awQChains Y).X 2)
    (hc : (((qSubsetPair ({p}ᶜ : Set Y)).chainComplex coeff).d 2 1).hom (((qSubsetπ ({p}ᶜ : Set Y)).f 2).hom c) = 0)
    (hd : (((qSubsetPair ({q}ᶜ : Set Y)).chainComplex coeff).d 2 1).hom (((qSubsetπ ({q}ᶜ : Set Y)).f 2).hom d) = 0)
    (positiveL : quotientCycleClass Y ({p}ᶜ) 1 c hc = PD05.primitivePointOrientation 2 literalPlaneTwo e ec p)
    (positiveR : quotientCycleClass Y ({q}ᶜ) 1 d hd = PD05.primitivePointOrientation 2 literalPlaneTwo e ec q) :
    pointShuffleClass22 Y Y p q c d hc hd =
      PD05.primitivePointOrientation 4 literalFourClass
        (boxProductChart Y e) (boxProductChart_mem Y e ec) (p,q) := by
  have h := pointShuffleClass22_congr Y Y p q c (baseCubeChain2 Y e G p)
    d (baseCubeChain2 Y e G q) hc (baseCubeChain2_closed Y e G p)
    hd (baseCubeChain2_closed Y e G q)
    (positiveL.trans (baseCubeChain2_positive Y e ec G p).symm)
    (positiveR.trans (baseCubeChain2_positive Y e ec G q).symm)
  exact h.trans (baseProduct_pointShuffle22 Y e ec G p q)

#print axioms pointShuffle_positive22
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
