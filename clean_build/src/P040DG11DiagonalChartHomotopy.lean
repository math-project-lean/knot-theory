import P040DG11GeometricSum

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry Coefficient
variable {W X : Type} [TopologicalSpace W] [TopologicalSpace X]

def orderedPairMap (a b : C(W,X)) : C(W,X×X) :=
  ⟨fun w => (a w,b w),a.continuous.prodMk b.continuous⟩

def actualDiagonal : Set (X×X) := {q | q.1 = q.2}

theorem orderedPair_avoids_of_normal (A : Set W) (e : OpenPartialHomeomorph X E4)
    (a b : C(W,X)) (N : C(W,E4))
    (normal : ∀ w, N w = e (b w) - e (a w))
    (nonzero : MapsTo N A ({(0:E4)}ᶜ)) :
    MapsTo (orderedPairMap a b) A (actualDiagonal (X:=X))ᶜ := by
  intro w hw same
  have eq : a w = b w := same
  have nz := nonzero hw
  apply nz
  change N w = 0
  rw [normal,eq,sub_self]

/-- The literal diagonal-chart base contraction. It keeps the normal
coordinate b-a unchanged, so every intermediate map avoids the diagonal
on the punctured source. The target normal fibre is supplied as its actual
continuous map with coordinate readback, not a homological equality. -/
def diagonalChartHomotopy
    (A : Set W) (e : OpenPartialHomeomorph X E4) (p : X)
    (ps : p ∈ e.source) (ep : e p = 0)
    (a b : C(W,X)) (asrc : ∀ w, a w ∈ e.source) (bsrc : ∀ w, b w ∈ e.source)
    (N : C(W,E4)) (normal : ∀ w, N w = e (b w) - e (a w))
    (nonzero : MapsTo N A ({(0:E4)}ᶜ))
    (window : ∀ t : I, ∀ w,
      (1-(t:ℝ)) • e (a w) ∈ e.target ∧
      (1-(t:ℝ)) • e (a w) + N w ∈ e.target)
    (v : C(E4,X×X)) (vavoid : MapsTo v ({(0:E4)}ᶜ) (actualDiagonal (X:=X))ᶜ)
    (readback : ∀ w, v (N w) = (p,e.symm (N w))) :
    TopPair.Homotopy
      (TopPair.ofSubsetMap (X:=TopCat.of W) (Y:=TopCat.of (X×X))
        (TopCat.ofHom (orderedPairMap a b)) (orderedPair_avoids_of_normal A e a b N normal nonzero))
      (TopPair.ofSubsetMap (TopCat.ofHom N) nonzero ≫
        supportMapPair {(0:E4)} (actualDiagonal (X:=X)) v vavoid) := by
  have ca : Continuous (fun w => e (a w)) :=
    e.continuousOn.comp_continuous a.continuous asrc
  have cb : Continuous (fun w => e (b w)) :=
    e.continuousOn.comp_continuous b.continuous bsrc
  have cbase : Continuous (fun tw : I×W => (1-(tw.1:ℝ)) • e (a tw.2)) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (ca.comp continuous_snd)
  have cfirst : Continuous (fun tw : I×W => e.symm ((1-(tw.1:ℝ)) • e (a tw.2))) :=
    e.symm.continuousOn.comp_continuous cbase (fun tw => (window tw.1 tw.2).1)
  have csecond : Continuous (fun tw : I×W => e.symm ((1-(tw.1:ℝ)) • e (a tw.2) + N tw.2)) :=
    e.symm.continuousOn.comp_continuous (cbase.add (N.continuous.comp continuous_snd))
      (fun tw => (window tw.1 tw.2).2)
  let H : (orderedPairMap a b).Homotopy (v.comp N) := {
    toFun := fun tw => (e.symm ((1-(tw.1:ℝ)) • e (a tw.2)),
      e.symm ((1-(tw.1:ℝ)) • e (a tw.2) + N tw.2))
    continuous_toFun := cfirst.prodMk csecond
    map_zero_left := by
      intro w
      change (e.symm ((1-(0:ℝ)) • e (a w)),e.symm ((1-(0:ℝ)) • e (a w) + N w)) = _
      simp only [sub_zero,one_smul,normal]
      have he : e (a w) + (e (b w) - e (a w)) = e (b w) := by abel
      rw [he,e.left_inv (asrc w),e.left_inv (bsrc w)]
      rfl
    map_one_left := by
      intro w
      change (e.symm ((1-(1:ℝ)) • e (a w)),e.symm ((1-(1:ℝ)) • e (a w) + N w)) = v (N w)
      simp only [sub_self,zero_smul,zero_add]
      rw [←ep,e.left_inv ps,readback] }
  have hH : ∀ t : I, ∀ w : W, w ∈ A → H (t,w) ∈ (actualDiagonal (X:=X))ᶜ := by
    intro t w hw heq
    have same : e.symm ((1-(t:ℝ)) • e (a w)) =
        e.symm ((1-(t:ℝ)) • e (a w) + N w) := heq
    have mapped := congrArg e same
    rw [e.right_inv (window t w).1,e.right_inv (window t w).2] at mapped
    have zero : N w = 0 := by
      have h := add_left_cancel (mapped.symm.trans (add_zero _).symm)
      exact h
    exact (nonzero hw) zero
  exact TopPair.ofSubsetHomotopy (X:=TopCat.of W) (Y:=TopCat.of (X×X))
    (B:=A) (B':=(actualDiagonal (X:=X))ᶜ)
    (g₀:=TopCat.ofHom (orderedPairMap a b)) (g₁:=TopCat.ofHom (v.comp N)) H hH

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
