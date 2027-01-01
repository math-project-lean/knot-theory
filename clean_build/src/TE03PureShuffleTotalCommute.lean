import TE03PureShuffleFactorBoundaryGrade
import TE03PureShuffleRawBoundaryXY
import TE03PureShuffleTensorBoundaryInclusion
import TE03PureShuffleTensorUnitExt

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators TensorProduct DirectSum

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

/-- On an actual original source summand, the product boundary is
exactly the surviving raw X and Y sums, in the real output grade. -/
theorem shuffleTotalProductBoundary_on_units (X Y : TopCat.{0}) (n : ℕ)
    (b : Bidegree (n+1))
    (a : originalSimplex X b.1.1) (c : originalSimplex Y b.1.2) :
    (chainComplexQ (actualProduct X Y)).d (n+1) n
      (shuffleTotalMap X Y (n+1) (awTotalInclusion X Y (n+1) b
        (originalUnit X a ⊗ₜ[ℚ] originalUnit Y c))) =
      (∑ x : ShuffleXBoundaryLabel b.property, shuffleRawBoundaryTerm X Y b.property a c x.val) +
      (∑ y : ShuffleYBoundaryLabel b.property, shuffleRawBoundaryTerm X Y b.property a c y.val) := by
  have hl := shuffleTotalMap_lof X Y (n+1) b (originalUnit X a ⊗ₜ[ℚ] originalUnit Y c)
  refine (congrArg
    (fun t : (chainComplexQ (actualProduct X Y)).X (n+1) =>
      (chainComplexQ (actualProduct X Y)).d (n+1) n t) hl).trans ?_
  exact actualShuffleBidegree_boundary_original_units_XY X Y b.property a c

theorem shuffleTotal_commutes_units_both (X Y : TopCat.{0}) (p q : ℕ)
    (a : originalSimplex X (p+1)) (b : originalSimplex Y (q+1)) :
    let n := p+q+1
    let s : Bidegree (n+1) := ⟨(p+1,q+1), by dsimp [n]; omega⟩
    let z := awTotalInclusion X Y (n+1) s (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)
    (chainComplexQ (actualProduct X Y)).d (n+1) n (shuffleTotalMap X Y (n+1) z) =
      shuffleTotalMap X Y n (awTotalBoundary X Y n z) := by
  let n := p+q+1
  let s : Bidegree (n+1) := ⟨(p+1,q+1), by dsimp [n]; omega⟩
  let l : Bidegree n := ⟨(p,q+1), rfl⟩
  let r : Bidegree n := ⟨(p+1,q), by dsimp [n]; omega⟩
  let v : awSummand X Y s := originalUnit X a ⊗ₜ[ℚ] originalUnit Y b
  let z := awTotalInclusion X Y (n+1) s v
  let L := leftTensorBoundary X Y p (q+1) v
  let R := rightTensorBoundary X Y (p+1) q v
  let c : ℤ := (-1:ℤ)^(p+1)
  change (chainComplexQ (actualProduct X Y)).d (n+1) n (shuffleTotalMap X Y (n+1) z) =
    shuffleTotalMap X Y n (awTotalBoundary X Y n z)
  have hout := shuffleTotalProductBoundary_on_units X Y n s a b
  have hd : awTotalBoundary X Y n z =
      awTotalInclusion X Y n l L + c • awTotalInclusion X Y n r R :=
    awTotalBoundary_inclusion_both X Y p q v
  have hmap : shuffleTotalMap X Y n (awTotalBoundary X Y n z) =
      shuffleBidegreeAtGrade X Y n l L + c • shuffleBidegreeAtGrade X Y n r R := by
    refine (congrArg (fun u : awTotal X Y n => shuffleTotalMap X Y n u) hd).trans ?_
    change (shuffleTotalMap X Y n).hom
        (awTotalInclusion X Y n l L + c • awTotalInclusion X Y n r R) = _
    rw [map_add, map_zsmul]
    exact congrArg₂ (fun u w : (chainComplexQ (actualProduct X Y)).X n => u + c • w)
      (shuffleTotalMap_lof X Y n l L) (shuffleTotalMap_lof X Y n r R)
  have hL := shuffleLeftBoundaryAtGrade_units X Y (p := p) (q := q+1) l.property a b
  have hR := shuffleRightBoundaryAtGrade_units X Y (p := p+1) (q := q) r.property a b
  exact hout.trans (hmap.trans (congrArg₂
    (fun u w : (chainComplexQ (actualProduct X Y)).X n => u+w) hL hR)).symm

theorem shuffleTotal_commutes_units_left (X Y : TopCat.{0}) (p : ℕ)
    (a : originalSimplex X (p+1)) (b : originalSimplex Y 0) :
    let s : Bidegree (p+1) := ⟨(p+1,0),rfl⟩
    let z := awTotalInclusion X Y (p+1) s (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)
    (chainComplexQ (actualProduct X Y)).d (p+1) p (shuffleTotalMap X Y (p+1) z) =
      shuffleTotalMap X Y p (awTotalBoundary X Y p z) := by
  let s : Bidegree (p+1) := ⟨(p+1,0),rfl⟩
  let l : Bidegree p := ⟨(p,0),rfl⟩
  let v : awSummand X Y s := originalUnit X a ⊗ₜ[ℚ] originalUnit Y b
  let z := awTotalInclusion X Y (p+1) s v
  let L := leftTensorBoundary X Y p 0 v
  change (chainComplexQ (actualProduct X Y)).d (p+1) p (shuffleTotalMap X Y (p+1) z) =
    shuffleTotalMap X Y p (awTotalBoundary X Y p z)
  have hout := shuffleTotalProductBoundary_on_units X Y p s a b
  have hd : awTotalBoundary X Y p z = awTotalInclusion X Y p l L :=
    awTotalBoundary_inclusion_leftOnly X Y p v
  have hmap :=
    (congrArg (fun u : awTotal X Y p => shuffleTotalMap X Y p u) hd).trans
      (shuffleTotalMap_lof X Y p l L)
  have hL := shuffleLeftBoundaryAtGrade_units X Y (p := p) (q := 0) l.property a b
  have hzero := shuffleRawYBoundarySum_zero_right X Y s.property a b
  rw [hout, hmap, hL, hzero, add_zero]

theorem shuffleTotal_commutes_units_right (X Y : TopCat.{0}) (q : ℕ)
    (a : originalSimplex X 0) (b : originalSimplex Y (q+1)) :
    let s : Bidegree (q+1) := ⟨(0,q+1),by omega⟩
    let z := awTotalInclusion X Y (q+1) s (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)
    (chainComplexQ (actualProduct X Y)).d (q+1) q (shuffleTotalMap X Y (q+1) z) =
      shuffleTotalMap X Y q (awTotalBoundary X Y q z) := by
  let s : Bidegree (q+1) := ⟨(0,q+1),by omega⟩
  let r : Bidegree q := ⟨(0,q),by omega⟩
  let v : awSummand X Y s := originalUnit X a ⊗ₜ[ℚ] originalUnit Y b
  let z := awTotalInclusion X Y (q+1) s v
  let R := rightTensorBoundary X Y 0 q v
  change (chainComplexQ (actualProduct X Y)).d (q+1) q (shuffleTotalMap X Y (q+1) z) =
    shuffleTotalMap X Y q (awTotalBoundary X Y q z)
  have hout := shuffleTotalProductBoundary_on_units X Y q s a b
  have hd : awTotalBoundary X Y q z = awTotalInclusion X Y q r R :=
    awTotalBoundary_inclusion_rightOnly X Y q v
  have hmap :=
    (congrArg (fun u : awTotal X Y q => shuffleTotalMap X Y q u) hd).trans
      (shuffleTotalMap_lof X Y q r R)
  have ha := shuffleRightBoundaryAtGrade_units X Y (p := 0) (q := q) r.property a b
  have hR : shuffleBidegreeAtGrade X Y q r R =
      ∑ y : ShuffleYBoundaryLabel s.property, shuffleRawBoundaryTerm X Y s.property a b y.val := by
    simpa only [pow_zero, one_smul] using ha
  have hzero := shuffleRawXBoundarySum_zero_left X Y s.property a b
  rw [hout, hmap, hR, hzero, zero_add]

/-- Chain identity on the actual original tensor generator in an
arbitrary literal total summand. -/
theorem shuffleTotalMap_commutes_on_units (X Y : TopCat.{0}) (n : ℕ)
    (s : Bidegree (n+1))
    (a : originalSimplex X s.1.1) (b : originalSimplex Y s.1.2) :
    let z := awTotalInclusion X Y (n+1) s (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)
    (chainComplexQ (actualProduct X Y)).d (n+1) n (shuffleTotalMap X Y (n+1) z) =
      shuffleTotalMap X Y n (awTotalBoundary X Y n z) := by
  rcases s with ⟨⟨P,Q⟩,h⟩
  change P+Q = n+1 at h
  cases P with
  | zero =>
    cases Q with
    | zero => omega
    | succ q =>
      have hh : n=q := by omega
      subst n
      exact shuffleTotal_commutes_units_right X Y q a b
  | succ p =>
    cases Q with
    | zero =>
      have hh : n=p := by omega
      subst n
      exact shuffleTotal_commutes_units_left X Y p a b
    | succ q =>
      have hh : n=p+q+1 := by omega
      subst n
      exact shuffleTotal_commutes_units_both X Y p q a b

/-- The signed shuffle itself intertwines the genuine original total
tensor differential and original unnormalized product differential. -/
theorem shuffleTotalMap_commutes (X Y : TopCat.{0}) (n : ℕ) :
    shuffleTotalMap X Y (n+1) ≫ (chainComplexQ (actualProduct X Y)).d (n+1) n =
      awTotalBoundary X Y n ≫ shuffleTotalMap X Y n := by
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext ℚ
  intro s
  let f : awTarget X Y s.1.1 s.1.2 ⟶ (chainComplexQ (actualProduct X Y)).X n :=
    ModuleCat.ofHom ((shuffleTotalMap X Y (n+1) ≫
      (chainComplexQ (actualProduct X Y)).d (n+1) n).hom.comp (awTotalInclusion X Y (n+1) s))
  let g : awTarget X Y s.1.1 s.1.2 ⟶ (chainComplexQ (actualProduct X Y)).X n :=
    ModuleCat.ofHom ((awTotalBoundary X Y n ≫ shuffleTotalMap X Y n).hom.comp
      (awTotalInclusion X Y (n+1) s))
  have h : f = g :=
    shuffleOriginalTensorHom_ext_units X Y s.1.1 s.1.2
      (fun a b => shuffleTotalMap_commutes_on_units X Y n s a b)
  exact congrArg (fun k : awTarget X Y s.1.1 s.1.2 ⟶
    (chainComplexQ (actualProduct X Y)).X n => k.hom) h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
