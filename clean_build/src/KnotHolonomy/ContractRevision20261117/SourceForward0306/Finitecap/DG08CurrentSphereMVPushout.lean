import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSphereCoverChains
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import TauCeti.AlgebraicTopology.Singular.Subspace
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Limits TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentSphereMVPushout
universe w
variable {X : TopCat.{w}} (U V : Set X)

theorem currentSmallCoverPushout :
    IsPushout (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V)))))
      (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U)))))
      (toSmallSingularSubcomplex ![U, V] (Matrix.cons_val_zero U ![V]).superset)
      (toSmallSingularSubcomplex ![U, V]
        ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset) := by
  let fI := toSSet.map (ofHom (ContinuousMap.subtypeVal (U ∩ V)))
  let fU := toSSet.map (ofHom (ContinuousMap.subtypeVal U))
  let fV := toSSet.map (ofHom (ContinuousMap.subtypeVal V))
  let A := SSet.Subcomplex.range fI
  let B := SSet.Subcomplex.range fU
  let C := SSet.Subcomplex.range fV
  let D := X.smallSingularSubcomplex ![U, V]
  have h_inf : B ⊓ C = A := by
    ext n σ
    -- The lattice structure on subcomplexes is computed pointwise on their `obj` sets.
    change (σ ∈ B.obj n ∧ σ ∈ C.obj n) ↔ σ ∈ A.obj n
    rw [mem_range_toSSet_subtypeVal_iff U,
      mem_range_toSSet_subtypeVal_iff V,
      mem_range_toSSet_subtypeVal_iff (U ∩ V)]
    exact Set.subset_inter_iff.symm
  have h_sup : B ⊔ C = D := by
    ext n σ
    -- Supremum of subcomplexes is also computed pointwise.
    change (σ ∈ B.obj n ∨ σ ∈ C.obj n) ↔ σ ∈ D.obj n
    rw [mem_range_toSSet_subtypeVal_iff U,
      mem_range_toSSet_subtypeVal_iff V, mem_smallSingularSubcomplex_iff]
    simp only [Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have sq : SSet.Subcomplex.BicartSq A B C D := ⟨h_sup, h_inf⟩
  have hi : Mono fI := Functor.map_mono _ _
  have hu : Mono fU := Functor.map_mono _ _
  have hv : Mono fV := Functor.map_mono _ _
  refine sq.isPushout.of_iso'
    (asIso (SSet.Subcomplex.toRange fI))
    (asIso (SSet.Subcomplex.toRange fU))
    (asIso (SSet.Subcomplex.toRange fV)) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [← cancel_mono B.ι]
    -- `toRange` followed by the range inclusion is the original singular map.
    change fI = toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V)))) ≫ fU
    rw [← Functor.map_comp]
    rfl
  · rw [← cancel_mono C.ι]
    -- `toRange` followed by the range inclusion is the original singular map.
    change fI = toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U)))) ≫ fV
    rw [← Functor.map_comp]
    rfl
  · rw [← cancel_mono D.ι]
    -- The range isomorphism reduces this side to the inclusion into `X.toSSet`.
    change fU = toSmallSingularSubcomplex ![U, V]
      (Matrix.cons_val_zero U ![V]).superset ≫ D.ι
    exact (toSmallSingularSubcomplex_ι _ _).symm
  · rw [← cancel_mono D.ι]
    -- The range isomorphism reduces this side to the inclusion into `X.toSSet`.
    change fV = toSmallSingularSubcomplex ![U, V]
      ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset ≫ D.ι
    exact (toSmallSingularSubcomplex_ι _ _).symm

#print axioms currentSmallCoverPushout
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentSphereMVPushout
