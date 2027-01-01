import P040DG11PositiveRescale
import P040DG11TubeExcision
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
open Set Function CategoryTheory
open scoped Topology unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry DG01 DG07 P040DG03 P040DG06 PD04 Coefficient
variable (Y : TopCat.{0}) (e : Y → OpenPartialHomeomorph Y E4)
variable (ec : ∀ p, p ∈ (e p).source) {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)

/-- Exactly the fixed positive normal fibre of the original normal box,
followed by actual inclusion into the ambient diagonal pair. -/
def actualBoxNormalFiber (p : Y) :
    PD05.supportPair ({(0:E4)} : Set E4) ⟶ PD05.supportPair (actualDiagonal (X:=Y)) :=
  normalFiberPair Y e (G.normalFiberGeometry Y e ec) p ≫ tubeInclude Y T

variable {W : Type} [TopologicalSpace W]

lemma scaledNormal_pair_avoids (A : Set W) (p : Y) (a b : C(W,Y)) (N : C(W,E4))
    (normal : ∀ w, G.radius p • N w = e p (b w) - e p (a w))
    (nonzero : MapsTo N A ({(0:E4)}ᶜ)) :
    MapsTo (orderedPairMap a b) A (actualDiagonal (X:=Y))ᶜ := by
  intro w hw he
  have heq : a w = b w := he
  have h : G.radius p • N w = 0 := by rw [normal,heq,sub_self]
  exact (nonzero hw) ((smul_eq_zero.mp h).resolve_left (G.radius_pos p).ne')

/-- Actual contraction of the base coordinate in the same DG03 normal
box. The fibre is fixed by the existing normalized Thom construction. -/
def actualBoxPairHomotopy (A : Set W) (p : Y) (a b : C(W,Y))
    (asrc : ∀ w, a w ∈ (e p).source) (bsrc : ∀ w, b w ∈ (e p).source)
    (N B : C(W,E4))
    (normal : ∀ w, G.radius p • N w = e p (b w) - e p (a w))
    (base : ∀ w, G.radius p • B w = e p (a w) - e p p)
    (clampN : ∀ w, PD06.clamped4 (N w) = N w)
    (clampB : ∀ w, PD06.clamped4 (B w) = B w)
    (nonzero : MapsTo N A ({(0:E4)}ᶜ)) :
    TopPair.Homotopy
      (TopPair.ofSubsetMap (X:=TopCat.of W) (Y:=TopCat.of (Y × Y))
        (TopCat.ofHom (orderedPairMap a b))
        (scaledNormal_pair_avoids Y e G A p a b N normal nonzero))
      (TopPair.ofSubsetMap (X:=TopCat.of W) (Y:=TopCat.of E4)
        (TopCat.ofHom N) nonzero ≫ actualBoxNormalFiber Y e ec G p) := by
  let F : C(W,V 8) := ⟨fun w => originalPositiveProductCoordinates (N w,B w),
    originalPositiveProductCoordinates.continuous.comp (N.continuous.prodMk B.continuous)⟩
  have hF0 : ∀ w, blockProj44 false (F w) = N w := by
    intro w
    change (originalPositiveProductCoordinates.symm
      (originalPositiveProductCoordinates (N w,B w))).1 = N w
    rw [originalPositiveProductCoordinates.symm_apply_apply]
  have hF1 : ∀ w, blockProj44 true (F w) = B w := by
    intro w
    change (originalPositiveProductCoordinates.symm
      (originalPositiveProductCoordinates (N w,B w))).2 = B w
    rw [originalPositiveProductCoordinates.symm_apply_apply]
  let g : TopPair.ofSubset (X:=TopCat.of W) A ⟶ normalFirstModelPair :=
    TopPair.ofSubsetMap (TopCat.ofHom F) (by
      intro w hw
      change blockProj44 false (F w) ≠ 0
      rw [hF0]
      exact nonzero hw)
  have hproj : g ≫ normalFirstModelProjection =
      TopPair.ofSubsetMap (X:=TopCat.of W) (Y:=TopCat.of E4) (TopCat.ofHom N) nonzero := by
    apply TopPair.hom_ext_of_fst
    ext w
    exact hF0 w
  have h1 : (g ≫ normalBoxPair Y e G p 1) ≫ tubeInclude Y T =
      TopPair.ofSubsetMap (X:=TopCat.of W) (Y:=TopCat.of (Y × Y))
        (TopCat.ofHom (orderedPairMap a b))
        (scaledNormal_pair_avoids Y e G A p a b N normal nonzero) := by
    apply TopPair.hom_ext_of_fst
    ext w
    have hbase : boxBaseCoordinate Y e p (G.radius p) 1 (B w) = e p (a w) := by
      change e p p + (1 * G.radius p) • PD06.clamped4 (B w) = _
      rw [one_mul,clampB,base]
      abel
    have hsecond : boxSecondCoordinate Y e p (G.radius p) 1 (N w) (B w) = e p (b w) := by
      rw [boxSecondCoordinate,hbase,clampN,normal]
      abel
    change ((e p).symm (boxBaseCoordinate Y e p (G.radius p) 1 (blockProj44 true (F w))),
      (e p).symm (boxSecondCoordinate Y e p (G.radius p) 1 (blockProj44 false (F w))
        (blockProj44 true (F w)))) = (a w,b w)
    rw [hF0,hF1,hbase,hsecond,(e p).left_inv (asrc w),(e p).left_inv (bsrc w)]
  have h0 : (g ≫ normalBoxPair Y e G p 0) ≫ tubeInclude Y T =
      TopPair.ofSubsetMap (X:=TopCat.of W) (Y:=TopCat.of E4) (TopCat.ofHom N) nonzero ≫
        actualBoxNormalFiber Y e ec G p := by
    rw [normalBoxPair_zero Y e G ec p,←Category.assoc,hproj,Category.assoc]
    rfl
  have H := (TopPair.Homotopy.refl (tubeInclude Y T)).comp
    ((normalBoxPairH Y e G p).symm.comp (TopPair.Homotopy.refl g))
  rw [h1,h0] at H
  exact H

#print axioms actualBoxPairHomotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
