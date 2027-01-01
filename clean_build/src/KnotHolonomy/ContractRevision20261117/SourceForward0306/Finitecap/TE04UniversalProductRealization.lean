import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04UniversalProductOrdinal

/-! Source-only successor to the ordinal face seam. The actual standard
simplex used by TE03 distinguishes paired monotone selectors at its vertices. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Convexity
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct

open TE03.PureAW
open AD07.UniversalSingular

/-- Read one vertex of one selected actual standard identity simplex. -/
theorem actualStandardSelect_vertex {n m : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (m + 1)) :
    (TopCat.toSSetObjEquiv (standardTop n) (Opposite.op ⦋m⦌)
      (selectedSimplex (standardTop n) (identitySimplex n) f))
      (StdSimplex.single (R := ℝ) j) =
      StdSimplex.single (R := ℝ) (f.toOrderHom j) := by
  rw [selectedSimplex_coordinates_apply]
  change (StdSimplex.single (R := ℝ) j).map (fun k => f.toOrderHom k) =
    StdSimplex.single (R := ℝ) (f.toOrderHom j)
  exact StdSimplex.map_single (R := ℝ) j (fun k => f.toOrderHom k)

/-- The two coordinates are evaluated on the same actual input vertex. -/
theorem realizePair_vertex {n m : ℕ} (a : OrdinalPair n m) (j : Fin (m + 1)) :
    (TopCat.toSSetObjEquiv (universalTop n) (Opposite.op ⦋m⦌) (realizePair a))
      (StdSimplex.single (R := ℝ) j) =
      (StdSimplex.single (R := ℝ) (a.1.toOrderHom j),
        StdSimplex.single (R := ℝ) (a.2.toOrderHom j)) := by
  change (TopCat.toSSetObjEquiv (actualProduct (standardTop n) (standardTop n))
      (Opposite.op ⦋m⦌)
      (pairOriginalSimplex (standardTop n) (standardTop n)
        (selectedSimplex (standardTop n) (identitySimplex n) a.1)
        (selectedSimplex (standardTop n) (identitySimplex n) a.2))) _ = _
  rw [pairOriginalSimplex_coordinates]
  exact congrArg₂ Prod.mk (actualStandardSelect_vertex a.1 j) (actualStandardSelect_vertex a.2 j)

/-- Distinct paired monotone selectors are distinct original singular
basis labels, so linear realization can use genuine coefficient projections. -/
theorem realizePair_injective (n m : ℕ) :
    Function.Injective (realizePair (n := n) (m := m)) := by
  intro a b h
  have hv (j : Fin (m + 1)) :
      (StdSimplex.single (R := ℝ) (a.1.toOrderHom j),
          StdSimplex.single (R := ℝ) (a.2.toOrderHom j)) =
        (StdSimplex.single (R := ℝ) (b.1.toOrderHom j),
          StdSimplex.single (R := ℝ) (b.2.toOrderHom j)) :=
    (realizePair_vertex a j).symm.trans
      ((congrArg (fun s : originalSimplex (universalTop n) m =>
        (TopCat.toSSetObjEquiv (universalTop n) (Opposite.op ⦋m⦌) s)
          (StdSimplex.single (R := ℝ) j)) h).trans (realizePair_vertex b j))
  apply Prod.ext
  · apply SimplexCategory.Hom.ext
    ext j
    exact congrArg Fin.val (StdSimplex.single_injective (congrArg Prod.fst (hv j)))
  · apply SimplexCategory.Hom.ext
    ext j
    exact congrArg Fin.val (StdSimplex.single_injective (congrArg Prod.snd (hv j)))

#print axioms actualStandardSelect_vertex
#print axioms realizePair_vertex
#print axioms realizePair_injective

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
