import TE03PureShuffleFactorSimplexReadback
import TE03PureShuffleUnlikeBoundarySubsum
import TE03PureShuffleEraseInversionsY
import TE03PureShuffleFaceSignArithmetic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- Equality of one actual first/interior Y-boundary summand with
its original factor face term, including the right-factor Koszul sign. -/
theorem shuffleYFace_signed_nonterminal (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y (q+1)) (w : ShuffleWord p (q+1))
    (d : Fin (p+q+1)) (hd : d ∉ w.val)
    (hprev : d.val=0 ∨ ∃ i : Fin (p+q+1), i.val+1=d.val ∧ i ∉ w.val) :
    shuffleRawBoundaryTerm X Y (rfl : p+(q+1)=p+q+1) a b (w,d.castSucc) =
      (-1:ℤ)^p • ((-1:ℤ)^(shuffleYFaceRank w d hd).val •
        (shuffleSign (eraseShuffleY w d hd) • originalUnit (actualProduct X Y)
          (shuffleSimplex X Y a (selectedSimplex Y b (SimplexCategory.δ (shuffleYFaceRank w d hd)))
            (eraseShuffleY w d hd)))) := by
  let px := shufflePrefixCount w.val d.val
  let py := shufflePrefixCount (shuffleYPositions (p := p) (q := q+1) w) d.val
  let short := eraseShuffleY w d hd
  have ha : px ≤ p := by
    calc
      px ≤ w.val.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = p := w.property
  have hidx : d.val = px+py :=
    (shufflePrefixCount_add_compl w.val d.val (Nat.le_of_lt d.isLt)).symm
  have hInv : shuffleInversions w = shuffleInversions short + (p-px) := by
    calc
      shuffleInversions w = shuffleInversions short +
          (w.val.filter (fun i => d.val < i.val)).card := eraseShuffleY_inversions w d hd
      _ = shuffleInversions short + (p-px) := by
        rw [shuffleFollowingX_card w.val d hd, w.property]
  have hrank : (shuffleYFaceRank w d hd).val = py := rfl
  have hc : shuffleSign w * (-1:ℤ)^d.val =
      (-1:ℤ)^p * ((-1:ℤ)^(shuffleYFaceRank w d hd).val * shuffleSign short) := by
    unfold shuffleSign
    rw [hInv, hidx, hrank]
    calc
      _ = (-1:ℤ)^p * (-1:ℤ)^(shuffleInversions short) * (-1:ℤ)^py :=
        shuffleEraseY_face_sign (shuffleInversions short) p px py ha
      _ = _ := by ac_rfl
  change shuffleSign w • ((-1:ℤ)^d.val • originalUnit (actualProduct X Y)
    (selectedSimplex (actualProduct X Y) (shuffleSimplex X Y a b w)
      (SimplexCategory.δ d.castSucc))) = _
  rw [shuffleYFace_simplex_nonterminal X Y a b w d hd hprev]
  let u : (chainComplexQ (actualProduct X Y)).X (p+q) :=
    originalUnit (actualProduct X Y)
      (shuffleSimplex X Y a (selectedSimplex Y b (SimplexCategory.δ (shuffleYFaceRank w d hd))) short)
  change shuffleSign w • ((-1:ℤ)^d.val • u) =
    (-1:ℤ)^p • ((-1:ℤ)^(shuffleYFaceRank w d hd).val • (shuffleSign short • u))
  calc
    _ = (shuffleSign w * (-1:ℤ)^d.val) • u := smul_smul _ _ _
    _ = ((-1:ℤ)^p * ((-1:ℤ)^(shuffleYFaceRank w d hd).val * shuffleSign short)) • u :=
      congrArg (fun c : ℤ => c • u) hc
    _ = _ := by simp only [mul_smul]

/-- Equality of the actual terminal Y-boundary summand. Deleting the
last Y removes no Y-before-X inversion, and the last vertex sign
splits into the right-factor Koszul sign and terminal factor sign. -/
theorem shuffleYFace_signed_terminal (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y (q+1)) (w : ShuffleWord p (q+1))
    (hd : Fin.last (p+q) ∉ w.val) :
    shuffleRawBoundaryTerm X Y (rfl : p+(q+1)=p+q+1) a b (w,Fin.last (p+q+1)) =
      (-1:ℤ)^p • ((-1:ℤ)^(Fin.last (q+1)).val •
        (shuffleSign (eraseShuffleY w (Fin.last (p+q)) hd) • originalUnit (actualProduct X Y)
          (shuffleSimplex X Y a (selectedSimplex Y b (SimplexCategory.δ (Fin.last (q+1))))
            (eraseShuffleY w (Fin.last (p+q)) hd)))) := by
  let short := eraseShuffleY w (Fin.last (p+q)) hd
  have hempty : (w.val.filter (fun i => (Fin.last (p+q)).val < i.val)) = ∅ := by
    apply Finset.ext
    intro i
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨_, hi⟩
    have hi' := i.isLt
    change p+q < i.val at hi
    omega
  have hInv : shuffleInversions w = shuffleInversions short := by
    have hc0 : (w.val.filter (fun i => (Fin.last (p+q)).val < i.val)).card = 0 :=
      (congrArg Finset.card hempty).trans Finset.card_empty
    exact (eraseShuffleY_inversions w (Fin.last (p+q)) hd).trans
      ((congrArg (fun c : ℕ => shuffleInversions short + c) hc0).trans (Nat.add_zero _))
  have hExp : (-1:ℤ)^(Fin.last (p+q+1)).val =
      (-1:ℤ)^p * (-1:ℤ)^(Fin.last (q+1)).val :=
    pow_add (-1:ℤ) p (q+1)
  have hc : shuffleSign w * (-1:ℤ)^(Fin.last (p+q+1)).val =
      (-1:ℤ)^p * ((-1:ℤ)^(Fin.last (q+1)).val * shuffleSign short) := by
    unfold shuffleSign
    rw [hInv, hExp]
    ac_rfl
  change shuffleSign w • ((-1:ℤ)^(Fin.last (p+q+1)).val • originalUnit (actualProduct X Y)
    (selectedSimplex (actualProduct X Y) (shuffleSimplex X Y a b w)
      (SimplexCategory.δ (Fin.last (p+q+1))))) = _
  rw [shuffleYFace_simplex_terminal X Y a b w hd]
  let u : (chainComplexQ (actualProduct X Y)).X (p+q) :=
    originalUnit (actualProduct X Y)
      (shuffleSimplex X Y a (selectedSimplex Y b (SimplexCategory.δ (Fin.last (q+1)))) short)
  change shuffleSign w • ((-1:ℤ)^(Fin.last (p+q+1)).val • u) =
    (-1:ℤ)^p • ((-1:ℤ)^(Fin.last (q+1)).val • (shuffleSign short • u))
  calc
    _ = (shuffleSign w * (-1:ℤ)^(Fin.last (p+q+1)).val) • u := smul_smul _ _ _
    _ = ((-1:ℤ)^p * ((-1:ℤ)^(Fin.last (q+1)).val * shuffleSign short)) • u :=
      congrArg (fun c : ℤ => c • u) hc
    _ = _ := by simp only [mul_smul]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
