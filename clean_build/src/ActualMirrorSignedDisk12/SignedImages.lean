import ActualMirrorSignedDisk12.Reflection

/-! Signed image sets use the actual derivative determinant. The negative set
is auxiliary to the fixed disk model; no classical negative clasp invariant is declared. -/
noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace ActualMirrorSignedDisk12
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open OrthogonalDiskTransport

/-- Actual negative double image points, counted once per image. -/
def negativeDoubleImages (f : E2 → E4) : Set E4 :=
  {x | ∃ p ∈ interiorD2, ∃ q ∈ interiorD2,
    p ≠ q ∧ f p=x ∧ f q=x ∧ doublePointDeterminant f p q < 0}

theorem negativeDoubleImages_subset (f : E2 → E4) :
    negativeDoubleImages f ⊆ doubleImages f := by
  rintro x ⟨p,hp,q,hq,hpq,hpx,hqx,_⟩
  exact ⟨p,hp,q,hq,hpq,hpx,hqx⟩

/-- No three interior preimages makes the unordered sheet pair unique.
The fixed determinant is unchanged when the two two-dimensional sheets swap. -/
theorem determinant_eq_of_noTriple (f : E2 → E4)
    (hno : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, ∀ r ∈ interiorD2,
      f p=f q → f p=f r → p=q ∨ p=r ∨ q=r)
    (p q r s : E2) (hp : p∈interiorD2) (hq : q∈interiorD2)
    (hr : r∈interiorD2) (hs : s∈interiorD2) (hpq : p≠q) (hrs : r≠s)
    (heq : f p=f q) (hpr : f p=f r) (hps : f p=f s) :
    doublePointDeterminant f p q=doublePointDeterminant f r s := by
  have classify : ∀ x∈interiorD2, f p=f x → x=p ∨ x=q := by
    intro x hx hpx
    rcases hno p hp q hq x hx heq hpx with h | h | h
    · exact (hpq h).elim
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  rcases classify r hr hpr with h₁ | h₁ <;> rcases classify s hs hps with h₂ | h₂
  · exact (hrs (h₁.trans h₂.symm)).elim
  · rw [h₁,h₂]
  · rw [h₁,h₂]
    exact doublePointDeterminant_swap f p q
  · exact (hrs (h₁.trans h₂.symm)).elim

theorem signedImages_disjoint (f : E2 → E4)
    (hno : ∀ p∈interiorD2, ∀ q∈interiorD2, ∀ r∈interiorD2,
      f p=f q → f p=f r → p=q ∨ p=r ∨ q=r) :
    Disjoint (positiveDoubleImages f) (negativeDoubleImages f) := by
  rw [Set.disjoint_left]
  rintro x ⟨p,hp,q,hq,hpq,hpx,hqx,hpos⟩ ⟨r,hr,s,hs,hrs,hrx,hsx,hneg⟩
  have he := determinant_eq_of_noTriple f hno p q r s hp hq hr hs hpq hrs
    (hpx.trans hqx.symm) (hpx.trans hrx.symm) (hpx.trans hsx.symm)
  rw [← he] at hneg
  exact (not_lt_of_ge hpos.le) hneg

theorem signedImages_partition (f : E2 → E4)
    (htr : ∀ p∈interiorD2, ∀ q∈interiorD2,
      p≠q → f p=f q → doublePointDeterminant f p q≠0) :
    doubleImages f=positiveDoubleImages f ∪ negativeDoubleImages f := by
  apply Set.Subset.antisymm
  · rintro x ⟨p,hp,q,hq,hpq,hpx,hqx⟩
    rcases lt_or_gt_of_ne (htr p hp q hq hpq (hpx.trans hqx.symm)) with hn | hp'
    · exact Or.inr ⟨p,hp,q,hq,hpq,hpx,hqx,hn⟩
    · exact Or.inl ⟨p,hp,q,hq,hpq,hpx,hqx,hp'⟩
  · exact Set.union_subset (positiveDoubleImages_subset f) (negativeDoubleImages_subset f)

/-- Finite cardinality of the disjoint actual sign partition. -/
theorem signedImages_ncard (f : E2 → E4)
    (hno : ∀ p∈interiorD2, ∀ q∈interiorD2, ∀ r∈interiorD2,
      f p=f q → f p=f r → p=q ∨ p=r ∨ q=r)
    (htr : ∀ p∈interiorD2, ∀ q∈interiorD2,
      p≠q → f p=f q → doublePointDeterminant f p q≠0)
    (hfin : (doubleImages f).Finite) :
    (doubleImages f).ncard=(positiveDoubleImages f).ncard+(negativeDoubleImages f).ncard := by
  rw [signedImages_partition f htr]
  exact Set.ncard_union_eq (signedImages_disjoint f hno)
    (hfin.subset (positiveDoubleImages_subset f))
    (hfin.subset (negativeDoubleImages_subset f))

def negativeDoublePointCount {K : Representative} (D : ImmersedDisk K) : ℕ :=
  (negativeDoubleImages D.map).ncard

theorem negativeDoubleImages_finite {K : Representative} (D : ImmersedDisk K) :
    (negativeDoubleImages D.map).Finite :=
  D.finiteDoubleImages.subset (negativeDoubleImages_subset D.map)

theorem negativeDoublePointCount_le_total {K : Representative} (D : ImmersedDisk K) :
    negativeDoublePointCount D≤totalDoublePointCount D :=
  Set.ncard_le_ncard (negativeDoubleImages_subset D.map) D.finiteDoubleImages

theorem disk_signedImages_disjoint {K : Representative} (D : ImmersedDisk K) :
    Disjoint (positiveDoubleImages D.map) (negativeDoubleImages D.map) :=
  signedImages_disjoint D.map D.noTriple

theorem disk_signedImages_partition {K : Representative} (D : ImmersedDisk K) :
    doubleImages D.map=positiveDoubleImages D.map ∪ negativeDoubleImages D.map :=
  signedImages_partition D.map D.transverse

/-- Total equals the sum for each individual actual disk. No infimum-additivity is asserted. -/
theorem disk_total_eq_positive_add_negative {K : Representative} (D : ImmersedDisk K) :
    totalDoublePointCount D=positiveDoublePointCount D+negativeDoublePointCount D :=
  signedImages_ncard D.map D.noTriple D.transverse D.finiteDoubleImages

/-- Local determinant negation suffices for the literal image-set swap. -/
theorem reflection_positiveImages_of_determinant (f : E2 → E4)
    (hdet : ∀ p∈interiorD2, ∀ q∈interiorD2,
      doublePointDeterminant (reflection ∘ f) p q= -doublePointDeterminant f p q) :
    positiveDoubleImages (reflection ∘ f)=reflection '' negativeDoubleImages f := by
  ext x
  constructor
  · rintro ⟨p,hp,q,hq,hpq,hpx,hqx,hpos⟩
    rw [hdet p hp q hq] at hpos
    refine ⟨f p,⟨p,hp,q,hq,hpq,rfl,reflection.injective (hqx.trans hpx.symm),?_⟩,hpx⟩
    exact neg_pos.mp hpos
  · rintro ⟨y,⟨p,hp,q,hq,hpq,hpx,hqx,hneg⟩,rfl⟩
    refine ⟨p,hp,q,hq,hpq,congrArg reflection hpx,congrArg reflection hqx,?_⟩
    rw [hdet p hp q hq]
    exact neg_pos.mpr hneg

theorem reflection_negativeImages_of_determinant (f : E2 → E4)
    (hdet : ∀ p∈interiorD2, ∀ q∈interiorD2,
      doublePointDeterminant (reflection ∘ f) p q= -doublePointDeterminant f p q) :
    negativeDoubleImages (reflection ∘ f)=reflection '' positiveDoubleImages f := by
  ext x
  constructor
  · rintro ⟨p,hp,q,hq,hpq,hpx,hqx,hneg⟩
    rw [hdet p hp q hq] at hneg
    refine ⟨f p,⟨p,hp,q,hq,hpq,rfl,reflection.injective (hqx.trans hpx.symm),?_⟩,hpx⟩
    exact neg_neg_iff_pos.mp hneg
  · rintro ⟨y,⟨p,hp,q,hq,hpq,hpx,hqx,hpos⟩,rfl⟩
    refine ⟨p,hp,q,hq,hpq,congrArg reflection hpx,congrArg reflection hqx,?_⟩
    rw [hdet p hp q hq]
    exact neg_neg_iff_pos.mpr hpos

theorem reflection_determinant_map (f : E2 → E4) (hf : ContDiff ℝ ∞ f) (p q : E2) :
    doublePointDeterminant (reflection ∘ f) p q= -doublePointDeterminant f p q := by
  rw [doublePointDeterminant_transport reflection f hf p q,reflection_determinant,neg_one_mul]

theorem reflection_positiveImages (f : E2 → E4) (hf : ContDiff ℝ ∞ f) :
    positiveDoubleImages (reflection ∘ f)=reflection '' negativeDoubleImages f :=
  reflection_positiveImages_of_determinant f (fun p _ q _ => reflection_determinant_map f hf p q)

theorem reflection_negativeImages (f : E2 → E4) (hf : ContDiff ℝ ∞ f) :
    negativeDoubleImages (reflection ∘ f)=reflection '' positiveDoubleImages f :=
  reflection_negativeImages_of_determinant f (fun p _ q _ => reflection_determinant_map f hf p q)

theorem reflectedDisk_positiveImages {K : Representative} (D : ImmersedDisk K) :
    positiveDoubleImages (reflectedDisk D).map=reflection '' negativeDoubleImages D.map := by
  rw [reflectedDisk_map,reflection_positiveImages D.map D.smooth]

theorem reflectedDisk_negativeImages {K : Representative} (D : ImmersedDisk K) :
    negativeDoubleImages (reflectedDisk D).map=reflection '' positiveDoubleImages D.map := by
  rw [reflectedDisk_map,reflection_negativeImages D.map D.smooth]

@[simp] theorem reflectedDisk_positive {K : Representative} (D : ImmersedDisk K) :
    positiveDoublePointCount (reflectedDisk D)=negativeDoublePointCount D := by
  unfold positiveDoublePointCount negativeDoublePointCount
  rw [reflectedDisk_positiveImages,Set.ncard_image_of_injective _ reflection.injective]

@[simp] theorem reflectedDisk_negative {K : Representative} (D : ImmersedDisk K) :
    negativeDoublePointCount (reflectedDisk D)=positiveDoublePointCount D := by
  unfold positiveDoublePointCount negativeDoublePointCount
  rw [reflectedDisk_negativeImages,Set.ncard_image_of_injective _ reflection.injective]

/-- Actual value and derivative agreement on the open disk preserves negative images. -/
theorem negativeDoubleImages_eq_of_eqOn_interiorD2 {f g : E2 → E4}
    (hEq : EqOn f g interiorD2)
    (hDeriv : EqOn (fderiv ℝ f) (fderiv ℝ g) interiorD2) :
    negativeDoubleImages f=negativeDoubleImages g := by
  have hd : ∀ p∈interiorD2, ∀ q∈interiorD2,
      doublePointDeterminant f p q=doublePointDeterminant g p q := by
    intro p hp q hq
    unfold doublePointDeterminant doublePointMatrix
    rw [hDeriv hp,hDeriv hq]
  ext x
  constructor
  · rintro ⟨p,hp,q,hq,hpq,hpx,hqx,hneg⟩
    exact ⟨p,hp,q,hq,hpq,(hEq hp).symm.trans hpx,(hEq hq).symm.trans hqx,
      by rwa [← hd p hp q hq]⟩
  · rintro ⟨p,hp,q,hq,hpq,hpx,hqx,hneg⟩
    exact ⟨p,hp,q,hq,hpq,(hEq hp).trans hpx,(hEq hq).trans hqx,
      by rwa [hd p hp q hq]⟩

end ActualMirrorSignedDisk12