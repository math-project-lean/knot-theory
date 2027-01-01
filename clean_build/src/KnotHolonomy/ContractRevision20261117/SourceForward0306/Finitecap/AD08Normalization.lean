import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD07Relative

/-!
# Degree-four cochain normalization on the unchanged relative chain complex

The maps in this file are the actual projection and homotopy supplied by AD07.
A given cocycle is retained pointwise: the only new cochains are its composites
with that projection and that homotopy.  In particular no cohomology-class
representative is selected here.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1800000

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD08.Normalization

open KnotHolonomy.Geometry.SurfaceHomology

abbrev R := rationalCoefficient
abbrev C (P : SSetPair.{0}) := P.chainComplex R

/-- Compose the retained four-cochain with the original relative projection. -/
def normalized (P : SSetPair.{0}) (φ : (C P).X 4 ⟶ R) : (C P).X 4 ⟶ R :=
  (AD07.Relative.relativeP P).f 4 ≫ φ

/-- The original descended homotopy gives the relative correction in degree three. -/
def correction (P : SSetPair.{0}) (φ : (C P).X 4 ⟶ R) : (C P).X 3 ⟶ R :=
  (AD07.Relative.relativeHomotopy P).hom 3 4 ≫ φ

/-- The new cochain is closed by the original chain-map identity and the
closedness of the retained cochain. -/
theorem normalized_closed (P : SSetPair.{0}) (φ : (C P).X 4 ⟶ R)
    (hφ : (C P).d 5 4 ≫ φ = 0) :
    (C P).d 5 4 ≫ normalized P φ = 0 := by
  rw [normalized, ← Category.assoc, ← (AD07.Relative.relativeP P).comm 5 4,
    Category.assoc, hφ, comp_zero]

/-- The sign and the differential are those of the unchanged AD07 complex. -/
theorem difference_eq_coboundary (P : SSetPair.{0}) (φ : (C P).X 4 ⟶ R)
    (hφ : (C P).d 5 4 ≫ φ = 0) :
    φ - normalized P φ = (C P).d 4 3 ≫ correction P φ := by
  have h : 𝟙 ((C P).X 4) - (AD07.Relative.relativeP P).f 4 =
      (C P).d 4 3 ≫ (AD07.Relative.relativeHomotopy P).hom 3 4 +
        (AD07.Relative.relativeHomotopy P).hom 4 5 ≫ (C P).d 5 4 := by
    have hcomm := (AD07.Relative.relativeHomotopy P).comm (3 + 1)
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hcomm
    exact sub_eq_iff_eq_add.mpr hcomm
  calc
    φ - normalized P φ = (𝟙 ((C P).X 4) - (AD07.Relative.relativeP P).f 4) ≫ φ := by
      rw [Preadditive.sub_comp, Category.id_comp, normalized]
    _ = ((C P).d 4 3 ≫ (AD07.Relative.relativeHomotopy P).hom 3 4 +
        (AD07.Relative.relativeHomotopy P).hom 4 5 ≫ (C P).d 5 4) ≫ φ := by rw [h]
    _ = (C P).d 4 3 ≫ correction P φ := by
      rw [Preadditive.add_comp, Category.assoc, Category.assoc, hφ, comp_zero,
        add_zero, correction]

/-- Pointwise version, retaining the original cocycle as supplied. -/
theorem difference_apply (P : SSetPair.{0}) (φ : (C P).X 4 ⟶ R)
    (hφ : (C P).d 5 4 ≫ φ = 0) (z : (C P).X 4) :
    φ z - normalized P φ z = correction P φ ((C P).d 4 3 z) :=
  congrArg (fun f : (C P).X 4 ⟶ R => f z) (difference_eq_coboundary P φ hφ)

/-- Normalization preserves evaluation on every actual relative four-cycle. -/
theorem on_cycle (P : SSetPair.{0}) (φ : (C P).X 4 ⟶ R)
    (hφ : (C P).d 5 4 ≫ φ = 0) (z : (C P).X 4)
    (hz : (C P).d 4 3 z = 0) : normalized P φ z = φ z := by
  have h := difference_apply P φ hφ z
  rw [hz, map_zero] at h
  exact (sub_eq_zero.mp h).symm

/-- Pullback of the normalized cochain along the original quotient map. -/
def ambientNormalized (P : SSetPair.{0}) (φ : (C P).X 4 ⟶ R) :
    (P.right.chainComplex R).X 4 ⟶ R :=
  (P.chainComplexπ R).f 4 ≫ normalized P φ

/-- Pullback of the correction along that same quotient in degree three. -/
def ambientCorrection (P : SSetPair.{0}) (φ : (C P).X 4 ⟶ R) :
    (P.right.chainComplex R).X 3 ⟶ R :=
  (P.chainComplexπ R).f 3 ≫ correction P φ

/-- The actual quotient commutes with the projection; normalization therefore
occurs on the actual ambient chains before descent. -/
theorem ambientNormalized_eq (P : SSetPair.{0}) (φ : (C P).X 4 ⟶ R) :
    ambientNormalized P φ =
      (AD07.Normalization.p P.right).f 4 ≫ (P.chainComplexπ R).f 4 ≫ φ := by
  have h := congrArg (fun f => f.f 4) (AD07.Relative.π_relativeP P)
  change (P.chainComplexπ R).f 4 ≫ (AD07.Relative.relativeP P).f 4 =
    (AD07.Normalization.p P.right).f 4 ≫ (P.chainComplexπ R).f 4 at h
  rw [ambientNormalized, normalized, ← Category.assoc, h, Category.assoc]

/-- This is the old homotopy, with its actual preservation of the relative
inclusion, not an independently chosen quotient correction. -/
theorem ambientCorrection_eq (P : SSetPair.{0}) (φ : (C P).X 4 ⟶ R) :
    ambientCorrection P φ =
      AD07.Normalization.H P.right 3 4 ≫ (P.chainComplexπ R).f 4 ≫ φ := by
  rw [ambientCorrection, correction, ← Category.assoc, AD07.Relative.π_relativeH,
    Category.assoc]

/-- The ambient correction is zero on the original relative subspace because
the actual AD07 homotopy preserves its inclusion image. -/
theorem correction_relative (P : SSetPair.{0}) (φ : (C P).X 4 ⟶ R) :
    (SSet.chainComplexMap P.hom R).f 3 ≫ ambientCorrection P φ = 0 := by
  calc
    (SSet.chainComplexMap P.hom R).f 3 ≫ ambientCorrection P φ =
        ((SSet.chainComplexMap P.hom R).f 3 ≫ AD07.Normalization.H P.right 3 4 ≫
          (P.chainComplexπ R).f 4) ≫ φ := by
      simp only [ambientCorrection_eq, Category.assoc]
    _ = 0 := by rw [AD07.Relative.inclusion_H_π, zero_comp]

/-- The normalized ambient cochain remains relative to the same subspace. -/
theorem normalized_relative (P : SSetPair.{0}) (φ : (C P).X 4 ⟶ R) :
    (SSet.chainComplexMap P.hom R).f 4 ≫ ambientNormalized P φ = 0 := by
  rw [ambientNormalized, ← Category.assoc, P.chainComplex_condition_f, zero_comp]

/-- Each actual degeneracy map is annihilated in the ambient chain complex. -/
theorem kills_degeneracy (P : SSetPair.{0}) (φ : (C P).X 4 ⟶ R) (i : Fin 4) :
    AD07.Normalization.degeneracy P.right 3 i ≫ ambientNormalized P φ = 0 := by
  rw [ambientNormalized_eq, ← Category.assoc,
    AD07.Normalization.p_kills_degeneracy, zero_comp]

/-- The original degenerate simplex generators, not replacement generators. -/
theorem kills_degenerate_generator (P : SSetPair.{0}) (φ : (C P).X 4 ⟶ R)
    (i : Fin 4) (s : P.right _⦋3⦌) :
    P.right.ιChainComplex (P.right.σ i s) ≫ ambientNormalized P φ = 0 := by
  rw [← AD07.Normalization.degeneracy_on_generator, Category.assoc,
    kills_degeneracy, comp_zero]

/-- Every element of the span of the original ambient degenerate chains is
annihilated, using AD07's actual degeneracy-elimination theorem. -/
theorem kills_degeneratePart (P : SSetPair.{0}) (φ : (C P).X 4 ⟶ R)
    (z : (P.right.chainComplex R).X 4)
    (hz : z ∈ AD07.Normalization.degeneratePart P.right 4) :
    ambientNormalized P φ z = 0 := by
  have h := congrArg (fun f : (P.right.chainComplex R).X 4 ⟶ R => f z)
    (ambientNormalized_eq P φ)
  change ambientNormalized P φ z =
    φ ((P.chainComplexπ R).f 4 ((AD07.Normalization.p P.right).f 4 z)) at h
  rw [AD07.Normalization.p_kills_degeneratePart P.right 4 z hz,
    map_zero, map_zero] at h
  exact h

#print axioms normalized_closed
#print axioms difference_eq_coboundary
#print axioms on_cycle
#print axioms correction_relative
#print axioms kills_degeneracy
#print axioms kills_degenerate_generator
#print axioms kills_degeneratePart

end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD08.Normalization
