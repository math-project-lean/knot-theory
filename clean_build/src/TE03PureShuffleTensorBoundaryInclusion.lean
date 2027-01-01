import TE03PureAWTotalBoundaryMap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped DirectSum

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

theorem awTotalComponent_inclusion_same (X Y : TopCat.{0}) (n : ℕ)
    (b : Bidegree n) (z : awSummand X Y b) :
    awTotalComponent X Y n b (awTotalInclusion X Y n b z) = z := by
  change (DFinsupp.single b z : awTotal X Y n) b = z
  simp

theorem awTotalComponent_inclusion_other (X Y : TopCat.{0}) (n : ℕ)
    (b c : Bidegree n) (h : b ≠ c) (z : awSummand X Y b) :
    awTotalComponent X Y n c (awTotalInclusion X Y n b z) = 0 := by
  change (DFinsupp.single b z : awTotal X Y n) c = 0
  simp [h]

private theorem leftSource_injective {n : ℕ} :
    Function.Injective (leftSourceIndex : Bidegree n → Bidegree (n+1)) := by
  intro a b h
  have hp := congrArg (fun c : Bidegree (n+1) => c.1.1) h
  have hq := congrArg (fun c : Bidegree (n+1) => c.1.2) h
  change a.1.1+1 = b.1.1+1 at hp
  apply Subtype.ext
  exact Prod.ext (by omega) hq

private theorem rightSource_injective {n : ℕ} :
    Function.Injective (rightSourceIndex : Bidegree n → Bidegree (n+1)) := by
  intro a b h
  have hp := congrArg (fun c : Bidegree (n+1) => c.1.1) h
  have hq := congrArg (fun c : Bidegree (n+1) => c.1.2) h
  change a.1.2+1 = b.1.2+1 at hq
  apply Subtype.ext
  exact Prod.ext hp (by omega)

theorem boundary_coordinate (X Y : TopCat.{0}) (n : ℕ)
    (c : Bidegree n) (v : awTotal X Y (n+1)) :
    awTotalComponent X Y n c (awTotalBoundary X Y n v) =
      (leftTensorBoundary X Y c.1.1 c.1.2).hom
          (awTotalComponent X Y (n+1) (leftSourceIndex c) v) +
        ((-1:ℤ)^c.1.1) • (rightTensorBoundary X Y c.1.1 c.1.2).hom
          (awTotalComponent X Y (n+1) (rightSourceIndex c) v) :=
  awTotalBoundary_component X Y n c v

private theorem boundary_coordinate_zero (X Y : TopCat.{0}) (p q : ℕ) :
    (leftTensorBoundary X Y p q).hom 0 +
      ((-1:ℤ)^p) • (rightTensorBoundary X Y p q).hom 0 = 0 := by
  simp only [map_zero, smul_zero, add_zero]

/-- From a positive-positive original summand the total differential
has exactly the actual left arrow and the signed actual right arrow. -/
theorem awTotalBoundary_inclusion_both (X Y : TopCat.{0}) (p q : ℕ)
    (z : awTarget X Y (p+1) (q+1)) :
    awTotalBoundary X Y (p+q+1)
        (awTotalInclusion X Y (p+q+2) ⟨(p+1,q+1), by omega⟩ z) =
      awTotalInclusion X Y (p+q+1) ⟨(p,q+1), rfl⟩ (leftTensorBoundary X Y p (q+1) z) +
        ((-1:ℤ)^(p+1)) • awTotalInclusion X Y (p+q+1) ⟨(p+1,q), by omega⟩
          (rightTensorBoundary X Y (p+1) q z) := by
  let m := p+q+1
  let b : Bidegree (m+1) := ⟨(p+1,q+1), by dsimp [m]; omega⟩
  let l : Bidegree m := ⟨(p,q+1), rfl⟩
  let r : Bidegree m := ⟨(p+1,q), by dsimp [m]; omega⟩
  have hbl : b = leftSourceIndex l := rfl
  have hbr : b = rightSourceIndex r := rfl
  have hlr : l ≠ r := by
    intro h
    have hh := congrArg (fun c : Bidegree m => c.1.1) h
    change p = p+1 at hh
    omega
  have hleft (c : Bidegree m) (h : c ≠ l) : b ≠ leftSourceIndex c :=
    fun he => h (leftSource_injective (he.symm.trans hbl))
  have hright (c : Bidegree m) (h : c ≠ r) : b ≠ rightSourceIndex c :=
    fun he => h (rightSource_injective (he.symm.trans hbr))
  have hls : awTotalComponent X Y (m+1) (leftSourceIndex l)
      (awTotalInclusion X Y (m+1) b z) = z :=
    awTotalComponent_inclusion_same X Y (m+1) b z
  have hrs : awTotalComponent X Y (m+1) (rightSourceIndex r)
      (awTotalInclusion X Y (m+1) b z) = z :=
    awTotalComponent_inclusion_same X Y (m+1) b z
  apply DFinsupp.ext
  intro c
  change awTotalComponent X Y m c (awTotalBoundary X Y m
      (awTotalInclusion X Y (m+1) b z)) =
    awTotalComponent X Y m c (awTotalInclusion X Y m l (leftTensorBoundary X Y p (q+1) z) +
      ((-1:ℤ)^(p+1)) • awTotalInclusion X Y m r (rightTensorBoundary X Y (p+1) q z))
  rw [boundary_coordinate, map_add, map_zsmul]
  by_cases hcl : c = l
  · subst c
    rw [hls, awTotalComponent_inclusion_other X Y (m+1) b (rightSourceIndex l) (hright l hlr),
      awTotalComponent_inclusion_same, awTotalComponent_inclusion_other X Y m r l hlr.symm]
    change (leftTensorBoundary X Y p (q+1)).hom z +
        ((-1:ℤ)^p) • (rightTensorBoundary X Y p (q+1)).hom 0 =
      (leftTensorBoundary X Y p (q+1)).hom z + ((-1:ℤ)^(p+1)) • 0
    simp only [map_zero, smul_zero, add_zero]
  · by_cases hcr : c = r
    · subst c
      rw [hrs, awTotalComponent_inclusion_other X Y (m+1) b (leftSourceIndex r) (hleft r hlr.symm),
        awTotalComponent_inclusion_other X Y m l r hlr, awTotalComponent_inclusion_same]
      change (leftTensorBoundary X Y (p+1) q).hom 0 +
          ((-1:ℤ)^(p+1)) • (rightTensorBoundary X Y (p+1) q).hom z =
        0 + ((-1:ℤ)^(p+1)) • (rightTensorBoundary X Y (p+1) q).hom z
      simp only [map_zero, zero_add]
    · rw [awTotalComponent_inclusion_other X Y (m+1) b (leftSourceIndex c) (hleft c hcl),
        awTotalComponent_inclusion_other X Y (m+1) b (rightSourceIndex c) (hright c hcr),
        awTotalComponent_inclusion_other X Y m l c (fun he => hcl he.symm),
        awTotalComponent_inclusion_other X Y m r c (fun he => hcr he.symm)]
      exact boundary_coordinate_zero X Y c.1.1 c.1.2

/-- At right degree zero there is no right boundary contribution. -/
theorem awTotalBoundary_inclusion_leftOnly (X Y : TopCat.{0}) (p : ℕ)
    (z : awTarget X Y (p+1) 0) :
    awTotalBoundary X Y p (awTotalInclusion X Y (p+1) ⟨(p+1,0), rfl⟩ z) =
      awTotalInclusion X Y p ⟨(p,0), rfl⟩ (leftTensorBoundary X Y p 0 z) := by
  let b : Bidegree (p+1) := ⟨(p+1,0), rfl⟩
  let l : Bidegree p := ⟨(p,0), rfl⟩
  have hbl : b = leftSourceIndex l := rfl
  have hleft (c : Bidegree p) (h : c ≠ l) : b ≠ leftSourceIndex c :=
    fun he => h (leftSource_injective (he.symm.trans hbl))
  have hright (c : Bidegree p) : b ≠ rightSourceIndex c := by
    intro he
    have h := congrArg (fun a : Bidegree (p+1) => a.1.2) he
    change 0 = c.1.2+1 at h
    omega
  have hls : awTotalComponent X Y (p+1) (leftSourceIndex l)
      (awTotalInclusion X Y (p+1) b z) = z :=
    awTotalComponent_inclusion_same X Y (p+1) b z
  apply DFinsupp.ext
  intro c
  change awTotalComponent X Y p c (awTotalBoundary X Y p
      (awTotalInclusion X Y (p+1) b z)) =
    awTotalComponent X Y p c (awTotalInclusion X Y p l (leftTensorBoundary X Y p 0 z))
  rw [boundary_coordinate, awTotalComponent_inclusion_other X Y (p+1) b (rightSourceIndex c) (hright c)]
  by_cases hcl : c = l
  · subst c
    rw [hls, awTotalComponent_inclusion_same]
    change (leftTensorBoundary X Y p 0).hom z +
        ((-1:ℤ)^p) • (rightTensorBoundary X Y p 0).hom 0 =
      (leftTensorBoundary X Y p 0).hom z
    simp only [map_zero, smul_zero, add_zero]
  · rw [awTotalComponent_inclusion_other X Y (p+1) b (leftSourceIndex c) (hleft c hcl),
      awTotalComponent_inclusion_other X Y p l c (fun he => hcl he.symm)]
    exact boundary_coordinate_zero X Y c.1.1 c.1.2

/-- At left degree zero there is no left contribution; the actual
right arrow has Koszul factor one. -/
theorem awTotalBoundary_inclusion_rightOnly (X Y : TopCat.{0}) (q : ℕ)
    (z : awTarget X Y 0 (q+1)) :
    awTotalBoundary X Y q (awTotalInclusion X Y (q+1) ⟨(0,q+1), by omega⟩ z) =
      awTotalInclusion X Y q ⟨(0,q), by omega⟩ (rightTensorBoundary X Y 0 q z) := by
  let b : Bidegree (q+1) := ⟨(0,q+1), by omega⟩
  let r : Bidegree q := ⟨(0,q), by omega⟩
  have hbr : b = rightSourceIndex r := rfl
  have hleft (c : Bidegree q) : b ≠ leftSourceIndex c := by
    intro he
    have h := congrArg (fun a : Bidegree (q+1) => a.1.1) he
    change 0 = c.1.1+1 at h
    omega
  have hright (c : Bidegree q) (h : c ≠ r) : b ≠ rightSourceIndex c :=
    fun he => h (rightSource_injective (he.symm.trans hbr))
  have hrs : awTotalComponent X Y (q+1) (rightSourceIndex r)
      (awTotalInclusion X Y (q+1) b z) = z :=
    awTotalComponent_inclusion_same X Y (q+1) b z
  apply DFinsupp.ext
  intro c
  change awTotalComponent X Y q c (awTotalBoundary X Y q
      (awTotalInclusion X Y (q+1) b z)) =
    awTotalComponent X Y q c (awTotalInclusion X Y q r (rightTensorBoundary X Y 0 q z))
  rw [boundary_coordinate, awTotalComponent_inclusion_other X Y (q+1) b (leftSourceIndex c) (hleft c)]
  by_cases hcr : c = r
  · subst c
    rw [hrs, awTotalComponent_inclusion_same]
    change (leftTensorBoundary X Y 0 q).hom 0 +
      ((-1:ℤ)^0) • (rightTensorBoundary X Y 0 q).hom z = (rightTensorBoundary X Y 0 q).hom z
    simp
  · rw [awTotalComponent_inclusion_other X Y (q+1) b (rightSourceIndex c) (hright c hcr),
      awTotalComponent_inclusion_other X Y q r c (fun he => hcr he.symm)]
    exact boundary_coordinate_zero X Y c.1.1 c.1.2

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
