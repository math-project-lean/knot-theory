/-
# Actual positively normalized fibre identifications

The finite-dimensional model map is constructed from two bases.  It carries
the given orientation to the fixed model orientation.  Relative classes are
pulled back through this actual map, without using a reflection-sign theorem.
-/
import KnotHolonomy.ContractRevision20261109.SourcePositiveLinearCohomology

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Bundle CategoryTheory Set Module
open scoped Topology
universe w

namespace KnotHolonomy.ContractRevision20261109.SourceOrientedFiberModel

variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

def normalizeOrientation (hι : Fintype.card ι = finrank ℝ F)
    (o ω : Orientation ℝ F ι) : F ≃L[ℝ] F :=
  ((o.someBasis hι).equiv (ω.someBasis hι) (Equiv.refl ι)).toContinuousLinearEquiv

theorem normalizeOrientation_map (hι : Fintype.card ι = finrank ℝ F)
    (o ω : Orientation ℝ F ι) :
    Orientation.map ι (normalizeOrientation hι o ω).toLinearEquiv o = ω := by
  have hb : (o.someBasis hι).map (normalizeOrientation hι o ω).toLinearEquiv =
      ω.someBasis hι := by
    ext i
    change ((o.someBasis hι).equiv (ω.someBasis hι) (Equiv.refl ι))
      ((o.someBasis hι) i) = (ω.someBasis hι) i
    simp only [Basis.equiv_apply, Equiv.refl_apply]
  calc
    Orientation.map ι (normalizeOrientation hι o ω).toLinearEquiv o =
        ((o.someBasis hι).map (normalizeOrientation hι o ω).toLinearEquiv).orientation := by
      rw [Basis.orientation_map, Orientation.someBasis_orientation]
    _ = ω := by rw [hb, Orientation.someBasis_orientation]

section Bundle

variable {B : Type w} [TopologicalSpace B] {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  (hι : Fintype.card ι = finrank ℝ F) (o : TauCeti.VectorBundleOrientation F E ι)
  (ω : Orientation ℝ F ι)

def positiveFiberEquiv (b : B) : E b ≃L[ℝ] F :=
  let e := trivializationAt F E b
  let hb := mem_baseSet_trivializationAt F E b
  (e.continuousLinearEquivAt ℝ b hb).trans
    (normalizeOrientation hι (e.mapOrientation ι hb (o b)) ω)

theorem positiveFiberEquiv_map (b : B) :
    Orientation.map ι (positiveFiberEquiv hι o ω b).toLinearEquiv (o b) = ω := by
  dsimp only [positiveFiberEquiv]
  rw [ContinuousLinearEquiv.trans_toLinearEquiv, Orientation.map_trans]
  exact normalizeOrientation_map hι _ ω

variable {R M : ModuleCat.{w} ℚ}

def orientedFiberClass
    (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
      R ℚ M (finrank ℝ F)) (b : B) :
    (TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).singularCohomology
      R ℚ M (finrank ℝ F) :=
  TopPair.singularCohomologyMap (positiveFiberEquiv hι o ω b).complZeroPairIso.hom _ g

theorem orientedFiberClass_eq
    (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
      R ℚ M (finrank ℝ F)) (b : B) (a : E b ≃L[ℝ] F)
    (ha : Orientation.map ι a.toLinearEquiv (o b) = ω) :
    TopPair.singularCohomologyMap a.complZeroPairIso.hom _ g =
      orientedFiberClass hι o ω g b := by
  exact SourcePositiveLinearCohomology.same_orientation_fiberClass hι
    (positiveFiberEquiv hι o ω b) a (o b) (ha.trans (positiveFiberEquiv_map hι o ω b).symm) g

end Bundle
end KnotHolonomy.ContractRevision20261109.SourceOrientedFiberModel
