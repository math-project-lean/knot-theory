import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02

variable {E H M F K B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [TopologicalSpace B] [ChartedSpace K B]
  [IsManifold J ∞ B] [CompactSpace B] [T2Space B]

def signedSlab (B : Type*) (r : ℝ) : Set (B × ℝ) := {z | |z.2| < r}

theorem isOpen_signedSlab (B : Type*) [TopologicalSpace B] (r : ℝ) : IsOpen (signedSlab B r) :=
  isOpen_lt (continuous_abs.comp continuous_snd) continuous_const

theorem signedSlab_eq_product (B : Type*) (r : ℝ) :
    signedSlab B r = (univ : Set B) ×ˢ Ioo (-r) r := by
  ext z
  simp only [signedSlab,mem_setOf_eq,mem_prod,mem_univ,true_and,mem_Ioo,abs_lt]

/-- Use the same map and inverse, restricting only the domains, never the
clock or the tangential coordinates. -/
def signedCollarRestrictionMap
    (C : SignedProductCollarData (M := M) (B := B) I J) (r : ℝ) :
    OpenPartialHomeomorph M (B × ℝ) :=
  (C.toProduct.symm.restr (signedSlab B r)).symm

theorem signedCollarRestrictionMap_source
    (C : SignedProductCollarData (M := M) (B := B) I J) (r : ℝ) :
    (signedCollarRestrictionMap I J C r).source =
      C.toProduct.source ∩ C.toProduct ⁻¹' signedSlab B r := by
  change (C.toProduct.symm.restr (signedSlab B r)).target = _
  rw [OpenPartialHomeomorph.restr_target, (isOpen_signedSlab B r).interior_eq]
  rfl

theorem signedCollarRestrictionMap_target
    (C : SignedProductCollarData (M := M) (B := B) I J) (r : ℝ) (hr : r ≤ C.radius) :
    (signedCollarRestrictionMap I J C r).target = signedSlab B r := by
  change (C.toProduct.symm.restr (signedSlab B r)).source = _
  rw [OpenPartialHomeomorph.restr_source, (isOpen_signedSlab B r).interior_eq]
  apply inter_eq_right.mpr
  intro z hz
  change z ∈ C.toProduct.target
  rw [C.target_eq]
  exact lt_of_lt_of_le hz hr

theorem signedCollarRestrictionMap_apply
    (C : SignedProductCollarData (M := M) (B := B) I J) (r : ℝ) :
    (signedCollarRestrictionMap I J C r : M → B × ℝ) = C.toProduct := rfl

theorem signedCollarRestrictionMap_symm_apply
    (C : SignedProductCollarData (M := M) (B := B) I J) (r : ℝ) :
    ((signedCollarRestrictionMap I J C r).symm : B × ℝ → M) = C.toProduct.symm := rfl

/-- Genuine bismooth signed collar on any smaller positive radius. -/
def restrictSignedProductCollar
    (C : SignedProductCollarData (M := M) (B := B) I J) (r : ℝ)
    (hpos : 0 < r) (hr : r ≤ C.radius) : SignedProductCollarData (M := M) (B := B) I J where
  toProduct := signedCollarRestrictionMap I J C r
  radius := r
  radius_pos := hpos
  target_eq := signedCollarRestrictionMap_target I J C r hr
  smooth := by
    apply C.smooth.mono
    rw [signedCollarRestrictionMap_source]
    exact inter_subset_left
  smooth_inv := by
    apply C.smooth_inv.mono
    rw [signedCollarRestrictionMap_target I J C r hr, C.target_eq]
    intro z hz
    exact lt_of_lt_of_le hz hr

theorem signedCollarRestrictionMap_pullback
    (C : SignedProductCollarData (M := M) (B := B) I J) (r : ℝ)
    (hB : FibreTensor (M := B) J) :
    genericSignedCollarProductPullback I J (signedCollarRestrictionMap I J C r) hB =
      genericSignedCollarProductPullback I J C.toProduct hB := rfl

/-- Exact product tensor on every point of the entire *output* collar.
The original input collar can be larger and is not asserted to carry a
global product metric up to its outer edge. -/
theorem GC02Data_collarProduct_on_entire_restriction {Physical : Type*}
    (old : Physical) (C : SignedProductCollarData (M := M) (B := B) I J)
    (D : GC02Data I J (some C) old) :
    ∃ (C' : SignedProductCollarData (M := M) (B := B) I J)
      (hB : FibreTensor (M := B) J),
      C'.radius = C.radius / 2 ∧
      C'.toProduct.source = C.toProduct.source ∩ C.toProduct ⁻¹' signedSlab B (C.radius / 2) ∧
      C'.toProduct.target = (univ : Set B) ×ˢ Ioo (-(C.radius / 2)) (C.radius / 2) ∧
      (C'.toProduct : M → B × ℝ) = C.toProduct ∧
      (C'.toProduct.symm : B × ℝ → M) = C.toProduct.symm ∧
      IsFiniteChartAssembled J hB ∧
      ChartSmoothTensorOn J hB univ ∧
      (∀ p v, v ≠ 0 → 0 < hB p v v) ∧
      ∀ p ∈ C'.toProduct.source,
        D.metric p = genericSignedCollarProductPullback I J C'.toProduct hB p := by
  let r := C.radius / 2
  have hpos : 0 < r := by dsimp [r]; linarith [C.radius_pos]
  have hr : r ≤ C.radius := by dsimp [r]; linarith [C.radius_pos]
  let C' := restrictSignedProductCollar I J C r hpos hr
  obtain ⟨hB,hfin,hsm,hsymm,hposB,hinside,houtside⟩ := D.collar_product C rfl
  refine ⟨C',hB,rfl,signedCollarRestrictionMap_source I J C r,?_,
    signedCollarRestrictionMap_apply I J C r,signedCollarRestrictionMap_symm_apply I J C r,
    hfin,hsm,hposB,?_⟩
  · exact C'.target_eq.trans (signedSlab_eq_product B r)
  · intro p hp
    change p ∈ (signedCollarRestrictionMap I J C r).source at hp
    rw [signedCollarRestrictionMap_source] at hp
    exact hinside p hp.1 (le_of_lt hp.2)

#print axioms restrictSignedProductCollar
#print axioms GC02Data_collarProduct_on_entire_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
