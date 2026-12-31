import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.Category.ModuleCat.Colimits

noncomputable section
open Set CategoryTheory DifferentialGeometry.Topology
open scoped BigOperators _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalIntegralRelativeHomologyFinitePointDecomposition

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B820:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ORIGINAL_RELATIVE_EXCISION_AND_FUNCTORIALITY"

open CategoryTheory.Limits AlgebraicTopology

section SingularPartition

attribute [local instance] Classical.propDecidable

variable {Y : Type u} [TopologicalSpace Y]

private theorem simplexMap_inclusion_supported (d : ℕ) (S : Set Y)
    (σ : integralSingularSimplex d S) :
    range (integralSingularSimplexEquiv d Y
      (integralSingularSimplexMap d (singularSubspaceInclusion S) σ)) ⊆ S := by
  rintro _ ⟨t,rfl⟩
  rw [integralSingularSimplexMap_apply]
  exact (integralSingularSimplexEquiv d S σ t).property

private theorem simplex_supported_in_piece {k : ℕ} (S : Fin k → Set Y)
    (ho : ∀ i, IsOpen (S i)) (hc : ∀ i, IsOpen (S i)ᶜ)
    (hcover : ∀ y : Y, ∃ i, y ∈ S i) (d : ℕ) (σ : integralSingularSimplex d Y) :
    ∃ i, range (integralSingularSimplexEquiv d Y σ) ⊆ S i := by
  let f := integralSingularSimplexEquiv d Y σ
  let vertex : Convexity.StdSimplex ℝ (Fin (d+1)) := Convexity.StdSimplex.single 0
  obtain ⟨i,hi⟩ := hcover (f vertex)
  have hpre : IsPreconnected (range f) := isPreconnected_range f.continuous
  have hDis : Disjoint (S i) (S i)ᶜ := disjoint_compl_right
  have hsub : range f ⊆ S i ∪ (S i)ᶜ := by rw [union_compl_self]; exact subset_univ _
  rcases IsPreconnected.subset_or_subset (ho i) (hc i) hDis hsub hpre with h | h
  · exact ⟨i,h⟩
  · exact False.elim (h ⟨vertex,rfl⟩ hi)

private def pieceProjectionAt (d : ℕ) (S : Set Y) :
    (integralSingularChains Y).X d ⟶ (integralSingularChains S).X d := by
  classical
  exact ModuleCat.ofHom ((integralSingularChainBasis d Y).constr
    (M' := (integralSingularChains S).X d) ℕ
    (fun σ => if h : range (integralSingularSimplexEquiv d Y σ) ⊆ S then
      integralSimplexChain d (integralSingularSimplexRestriction d S σ h) else 0))

private theorem pieceProjectionAt_simplex (d : ℕ) (S : Set Y) (σ : integralSingularSimplex d Y) :
    pieceProjectionAt d S (integralSimplexChain d σ) =
      if h : range (integralSingularSimplexEquiv d Y σ) ⊆ S then
        integralSimplexChain d (integralSingularSimplexRestriction d S σ h) else 0 := by
  classical
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis d Y).constr_basis ℕ _ σ

private theorem inclusion_projection_same (d : ℕ) (S : Set Y) :
    (integralSingularChainMap (singularSubspaceInclusion S)).f d ≫ pieceProjectionAt d S =
      𝟙 ((integralSingularChains S).X d) := by
  apply ModuleCat.hom_ext
  apply (integralSingularChainBasis d S).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  change pieceProjectionAt d S
    ((integralSingularChainMap (singularSubspaceInclusion S)).f d (integralSimplexChain d σ)) =
      integralSimplexChain d σ
  rw [integralSimplexChain_map, pieceProjectionAt_simplex]
  have h := simplexMap_inclusion_supported d S σ
  rw [dite_eq_left h]
  congr 1

private theorem inclusion_projection_disjoint (d : ℕ) {S T : Set Y} (hST : Disjoint S T) :
    (integralSingularChainMap (singularSubspaceInclusion S)).f d ≫ pieceProjectionAt d T = 0 := by
  apply ModuleCat.hom_ext
  apply (integralSingularChainBasis d S).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  change pieceProjectionAt d T
    ((integralSingularChainMap (singularSubspaceInclusion S)).f d (integralSimplexChain d σ)) = 0
  rw [integralSimplexChain_map, pieceProjectionAt_simplex]
  apply dite_eq_right
  intro h
  let τ := integralSingularSimplexMap d (singularSubspaceInclusion S) σ
  let t : Convexity.StdSimplex ℝ (Fin (d+1)) := Convexity.StdSimplex.single 0
  have ht : integralSingularSimplexEquiv d Y τ t ∈ range (integralSingularSimplexEquiv d Y τ) := ⟨t,rfl⟩
  exact Set.disjoint_left.mp hST (simplexMap_inclusion_supported d S σ ht) (h ht)

private theorem degree_map_ext_on_pieces {k : ℕ} (S : Fin k → Set Y)
    (ho : ∀ i, IsOpen (S i)) (hc : ∀ i, IsOpen (S i)ᶜ)
    (hcover : ∀ y : Y, ∃ i, y ∈ S i) (d : ℕ) {M : ModuleCat.{u} ℤ}
    {f g : (integralSingularChains Y).X d ⟶ M}
    (h : ∀ i, (integralSingularChainMap (singularSubspaceInclusion (S i))).f d ≫ f =
      (integralSingularChainMap (singularSubspaceInclusion (S i))).f d ≫ g) : f = g := by
  apply ModuleCat.hom_ext
  apply (integralSingularChainBasis d Y).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  obtain ⟨i,hi⟩ := simplex_supported_in_piece S ho hc hcover d σ
  let τ := integralSingularSimplexRestriction d (S i) σ hi
  have hmap : (integralSingularChainMap (singularSubspaceInclusion (S i))).f d
      (integralSimplexChain d τ) = integralSimplexChain d σ := by
    rw [integralSimplexChain_map, integralSingularSimplexRestriction_inclusion]
  have h' := congrArg (fun k : (integralSingularChains (S i)).X d ⟶ M =>
    k (integralSimplexChain d τ)) (h i)
  change f ((integralSingularChainMap (singularSubspaceInclusion (S i))).f d
    (integralSimplexChain d τ)) = g ((integralSingularChainMap
      (singularSubspaceInclusion (S i))).f d (integralSimplexChain d τ)) at h'
  simpa only [hmap] using h'

private def pieceProjection {k : ℕ} (S : Fin k → Set Y)
    (ho : ∀ i, IsOpen (S i)) (hc : ∀ i, IsOpen (S i)ᶜ)
    (hcover : ∀ y : Y, ∃ i, y ∈ S i) (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (i : Fin k) : integralSingularChains Y ⟶ integralSingularChains (S i) where
  f d := pieceProjectionAt d (S i)
  comm' m n _ := by
    apply degree_map_ext_on_pieces S ho hc hcover m
    intro j
    let incl := integralSingularChainMap (singularSubspaceInclusion (S j))
    have hD := incl.comm m n
    change incl.f m ≫ pieceProjectionAt m (S i) ≫ _ =
      incl.f m ≫ (integralSingularChains Y).d m n ≫ pieceProjectionAt n (S i)
    rw [← Category.assoc (incl.f m) (pieceProjectionAt m (S i)),
      ← Category.assoc (incl.f m) ((integralSingularChains Y).d m n), hD,
      Category.assoc ((integralSingularChains (S j)).d m n)]
    rcases eq_or_ne j i with rfl | hji
    · simp only [incl, inclusion_projection_same, Category.id_comp, Category.comp_id]
    · simp only [incl, inclusion_projection_disjoint _ (hd hji), zero_comp, comp_zero]

private theorem sum_pieceProjection {k : ℕ} (S : Fin k → Set Y)
    (ho : ∀ i, IsOpen (S i)) (hc : ∀ i, IsOpen (S i)ᶜ)
    (hcover : ∀ y : Y, ∃ i, y ∈ S i) (hd : Pairwise fun i j => Disjoint (S i) (S j)) :
    (∑ i, pieceProjection S ho hc hcover hd i ≫
      integralSingularChainMap (singularSubspaceInclusion (S i))) =
        𝟙 (integralSingularChains Y) := by
  classical
  apply HomologicalComplex.hom_ext
  intro d
  let Ev := HomologicalComplex.eval (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) d
  change Ev.map (∑ i, pieceProjection S ho hc hcover hd i ≫
    integralSingularChainMap (singularSubspaceInclusion (S i))) =
      Ev.map (𝟙 (integralSingularChains Y))
  rw [Ev.map_sum, Ev.map_id]
  apply degree_map_ext_on_pieces S ho hc hcover d
  intro j
  let incl (i : Fin k) := (integralSingularChainMap (singularSubspaceInclusion (S i))).f d
  change incl j ≫ (∑ i, pieceProjectionAt d (S i) ≫ incl i) = incl j ≫ 𝟙 _
  rw [Preadditive.comp_sum, Category.comp_id]
  calc
    _ = ∑ i : Fin k, if i = j then incl j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Category.assoc]
      rcases eq_or_ne i j with rfl | hij
      · simp [incl, inclusion_projection_same]
      · simp [incl, inclusion_projection_disjoint _ (hd hij.symm), hij]
    _ = _ := by simp

end SingularPartition

section RelativePartition

variable {Y : Type u} [TopologicalSpace Y]

set_option backward.isDefEq.respectTransparency false in
private theorem piece_projection_kills_carrier (A : Set Y) {k : ℕ} (S : Fin k → Set Y)
    (ho : ∀ i, IsOpen (S i)) (hc : ∀ i, IsOpen (S i)ᶜ)
    (hcover : ∀ y : Y, ∃ i, y ∈ S i) (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (i : Fin k) :
    integralSingularChainMap (singularSubspaceInclusion A) ≫
      (pieceProjection S ho hc hcover hd i ≫
        cokernel.π (integralSingularChainMap (singularSubspaceInclusion (subspaceIntersection A (S i))))) =
      0 := by
  classical
  let Q := subspaceIntersection A (S i)
  let inclQ := integralSingularChainMap (singularSubspaceInclusion Q)
  let πQ : integralSingularChains (S i) ⟶ integralRelativeChains Q := cokernel.π inclQ
  apply HomologicalComplex.hom_ext
  intro d
  apply ModuleCat.hom_ext
  apply (integralSingularChainBasis d A).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  let inclA := singularSubspaceInclusion A
  let σY := integralSingularSimplexMap d inclA σ
  change πQ.f d (pieceProjectionAt d (S i)
    ((integralSingularChainMap inclA).f d (integralSimplexChain d σ))) = 0
  rw [integralSimplexChain_map]
  change πQ.f d (pieceProjectionAt d (S i) (integralSimplexChain d σY)) = 0
  rw [pieceProjectionAt_simplex]
  split
  · rename_i hσ
    let τ := integralSingularSimplexRestriction d (S i) σY hσ
    have hτ : range (integralSingularSimplexEquiv d (S i) τ) ⊆ Q := by
      rintro _ ⟨t,rfl⟩
      change (integralSingularSimplexEquiv d (S i) τ t).val ∈ A
      have ht := congrArg (fun α => integralSingularSimplexEquiv d Y α t)
        (integralSingularSimplexRestriction_inclusion d (S i) σY hσ)
      rw [integralSingularSimplexMap_apply] at ht
      change (integralSingularSimplexEquiv d (S i) τ t).val =
        integralSingularSimplexEquiv d Y σY t at ht
      rw [ht, show σY = integralSingularSimplexMap d inclA σ from rfl,
        integralSingularSimplexMap_apply]
      exact (integralSingularSimplexEquiv d A σ t).property
    let τQ := integralSingularSimplexRestriction d Q τ hτ
    have hImage : inclQ.f d (integralSimplexChain d τQ) = integralSimplexChain d τ := by
      dsimp only [inclQ]
      rw [integralSimplexChain_map, integralSingularSimplexRestriction_inclusion]
    change πQ.f d (integralSimplexChain d τ) = 0
    rw [← hImage]
    have hKill : inclQ.f d ≫ πQ.f d = 0 := by
      have h := congrArg (fun g : integralSingularChains Q ⟶ integralRelativeChains Q => g.f d)
        (cokernel.condition inclQ)
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using h
    exact congrArg (fun g : (integralSingularChains Q).X d ⟶ _ =>
      g (integralSimplexChain d τQ)) hKill
  · exact map_zero _

private def relativePieceProjection (A : Set Y) {k : ℕ} (S : Fin k → Set Y)
    (ho : ∀ i, IsOpen (S i)) (hc : ∀ i, IsOpen (S i)ᶜ)
    (hcover : ∀ y : Y, ∃ i, y ∈ S i) (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (i : Fin k) :
    integralRelativeChains A ⟶ integralRelativeChains (subspaceIntersection A (S i)) :=
  cokernel.desc _ (pieceProjection S ho hc hcover hd i ≫ cokernel.π _)
    (piece_projection_kills_carrier A S ho hc hcover hd i)

private def relativePieceInclusion (A S : Set Y) :
    integralRelativeChains (subspaceIntersection A S) ⟶ integralRelativeChains A :=
  integralRelativeChainMap (singularSubspaceInclusion S) (subspaceIntersection_mapsTo A S)

set_option backward.isDefEq.respectTransparency false in
private theorem sum_relativePieceProjection (A : Set Y) {k : ℕ} (S : Fin k → Set Y)
    (ho : ∀ i, IsOpen (S i)) (hc : ∀ i, IsOpen (S i)ᶜ)
    (hcover : ∀ y : Y, ∃ i, y ∈ S i) (hd : Pairwise fun i j => Disjoint (S i) (S j)) :
    (∑ i, relativePieceProjection A S ho hc hcover hd i ≫ relativePieceInclusion A (S i)) =
      𝟙 (integralRelativeChains A) := by
  let π : integralSingularChains Y ⟶ integralRelativeChains A :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))
  apply (cancel_epi π).mp
  rw [Preadditive.comp_sum, Category.comp_id]
  calc
    _ = ∑ i, pieceProjection S ho hc hcover hd i ≫
        integralSingularChainMap (singularSubspaceInclusion (S i)) ≫ π := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Category.assoc, relativePieceProjection]
      change (cokernel.π _ ≫ cokernel.desc _ _ _) ≫ _ = _
      rw [cokernel.π_desc, Category.assoc, relativePieceInclusion, integralRelativeChainMap_π]
    _ = (∑ i, pieceProjection S ho hc hcover hd i ≫
        integralSingularChainMap (singularSubspaceInclusion (S i))) ≫ π := by
      rw [Preadditive.sum_comp]
      simp only [Category.assoc]
    _ = π := by rw [sum_pieceProjection S ho hc hcover hd, Category.id_comp]

private theorem relativeHomology_sum (n : ℕ) (A : Set Y) {k : ℕ} (S : Fin k → Set Y)
    (ho : ∀ i, IsOpen (S i)) (hc : ∀ i, IsOpen (S i)ᶜ)
    (hcover : ∀ y : Y, ∃ i, y ∈ S i) (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (x : integralRelativeHomology n A) :
    (∑ i, integralRelativeHomologyMap n (singularSubspaceInclusion (S i))
      (subspaceIntersection_mapsTo A (S i))
      ((HomologicalComplex.homologyMap (relativePieceProjection A S ho hc hcover hd i) n).hom x)) =
      x := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n
  have h := congrArg (fun g : integralRelativeChains A ⟶ integralRelativeChains A => F.map g)
    (sum_relativePieceProjection A S ho hc hcover hd)
  rw [F.map_sum, F.map_id] at h
  simp only [Functor.map_comp] at h
  let eval : (F.obj (integralRelativeChains A) ⟶ F.obj (integralRelativeChains A)) →+
      F.obj (integralRelativeChains A) :=
    { toFun := fun g => g x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hPointwise := congrArg eval h
  have hSum := map_sum eval (fun i : Fin k =>
    F.map (relativePieceProjection A S ho hc hcover hd i) ≫
      F.map (relativePieceInclusion A (S i))) Finset.univ
  exact hSum.symm.trans hPointwise

set_option backward.isDefEq.respectTransparency false in
private theorem relativeHomology_zero_of_image_in_carrier {Z : Type u} [TopologicalSpace Z]
    (n : ℕ) (f : C(Y,Z)) {A : Set Y} {B : Set Z} (hf : MapsTo f A B) (hAll : ∀ y, f y ∈ B) :
    integralRelativeHomologyMap n f hf = 0 := by
  have hZero : integralRelativeChainMap f hf = 0 := by
    let through : C(Y,B) := ⟨fun y => ⟨f y,hAll y⟩, f.continuous.subtype_mk _⟩
    have hFactor : f = (singularSubspaceInclusion B).comp through := by
      ext y
      rfl
    apply (cancel_epi (cokernel.π (integralSingularChainMap (singularSubspaceInclusion A)))).mp
    rw [integralRelativeChainMap_π, hFactor, integralSingularChainMap_comp,
      Category.assoc, cokernel.condition, comp_zero]
    exact (comp_zero (f := cokernel.π (integralSingularChainMap (singularSubspaceInclusion A)))).symm
  simp only [integralRelativeHomologyMap, hZero, HomologicalComplex.homologyMap_zero, ModuleCat.hom_zero]

end RelativePartition

private theorem double_neighborhood_map_bijective {X : Type u} [TopologicalSpace X] [T1Space X]
    (n : ℕ) (x : X) (U : Set X) (hU : IsOpen U) (hx : x ∈ U)
    (V : Set U) (hV : IsOpen V) (hxV : (⟨x,hx⟩ : U) ∈ V)
    (A : Set V) (hA : A = ({(⟨⟨x,hx⟩,hxV⟩ : V)}ᶜ : Set V))
    (hf : MapsTo ((singularSubspaceInclusion U).comp (singularSubspaceInclusion V))
      A ({x}ᶜ : Set X)) :
    Function.Bijective (integralRelativeHomologyMap n
      ((singularSubspaceInclusion U).comp (singularSubspaceInclusion V)) hf) := by
  subst A
  rw [integralRelativeHomologyMap_comp n (singularSubspaceInclusion V)
    (singularSubspaceInclusion U)
    (neighborhoodPointComplement_mapsTo (⟨x,hx⟩ : U) V hxV)
    (neighborhoodPointComplement_mapsTo x U hx)]
  let first := (integralLocalHomologyNeighborhoodIso n (⟨x,hx⟩ : U) V hV hxV).toLinearEquiv
  let second := (integralLocalHomologyNeighborhoodIso n x U hU hx).toLinearEquiv
  change Function.Bijective (second.toLinearMap.comp first.toLinearMap)
  exact second.bijective.comp first.bijective

set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_original_integral_relative_homology_decomposes_over_its_finite_points :
∀ (X : Type u) [TopologicalSpace X] [T2Space X] (n k : ℕ)
  (p : Fin k → X), Function.Injective p →
  let F := Set.range p;
  let restrictPoint := fun i : Fin k =>
    integralRelativeHomologyMap n (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) Fᶜ ({p i}ᶜ : Set X) from
        fun y hy h => hy ⟨i, h.symm⟩);
  Function.Bijective (LinearMap.pi restrictPoint) := by
  classical
  intro X _ _ n k p hp F restrictPoint
  let A := Fᶜ
  obtain ⟨Vamb,hVamb,hDisAmb⟩ := (Set.finite_range p).t2_separation
  let V (i : Fin k) : Set X := Vamb (p i)
  have hpV (i : Fin k) : p i ∈ V i := (hVamb (p i)).1
  have hVOpen (i : Fin k) : IsOpen (V i) := (hVamb (p i)).2
  have hVDis : Pairwise fun i j => Disjoint (V i) (V j) := by
    intro i j hij
    exact hDisAmb (Set.mem_range_self i) (Set.mem_range_self j) (fun h => hij (hp h))
  let U : Set X := ⋃ i, V i
  have hU : IsOpen U := isOpen_iUnion hVOpen
  have hFU : F ⊆ U := by
    rintro _ ⟨i,rfl⟩
    exact mem_iUnion.mpr ⟨i,hpV i⟩
  have hAOpen : IsOpen A := (Set.finite_range p).isClosed.isOpen_compl
  have hCover : A ∪ U = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ F
    · exact Or.inr (hFU hx)
    · exact Or.inl hx
  let S (i : Fin k) : Set U := Subtype.val ⁻¹' V i
  have hOpen (i : Fin k) : IsOpen (S i) := (hVOpen i).preimage continuous_subtype_val
  have hDis : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => (Set.disjoint_left.mp (hVDis hij)) hi hj
  have hUcover (y : U) : ∃ i, y ∈ S i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show (y : X) ∈ ⋃ i, V i from y.property)
    exact ⟨i,hi⟩
  have hComplement (i : Fin k) : IsOpen (S i)ᶜ := by
    have hEq : (S i)ᶜ = ⋃ j : {j : Fin k // j ≠ i}, S j.1 := by
      ext y
      constructor
      · intro hy
        obtain ⟨j,hj⟩ := hUcover y
        have hji : j ≠ i := fun h => hy (h ▸ hj)
        exact mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩
      · intro hy hiy
        obtain ⟨j,hj⟩ := mem_iUnion.mp hy
        exact (Set.disjoint_left.mp (hDis j.2)) hj hiy
    rw [hEq]
    exact isOpen_iUnion fun j => hOpen j.1
  run_tac do liftM (recordBoundary "ACTUAL_DISJOINT_OPEN_FIBER_NEIGHBORHOODS")
  let B := subspaceIntersection A U
  let Q (i : Fin k) : Set (S i) := subspaceIntersection B (S i)
  have hPointU (i : Fin k) : p i ∈ U := hFU (Set.mem_range_self i)
  have hPointS (i : Fin k) : (⟨p i,hPointU i⟩ : U) ∈ S i := hpV i
  have hQ (i : Fin k) :
      Q i = ({(⟨⟨p i,hPointU i⟩,hPointS i⟩ : S i)}ᶜ : Set (S i)) := by
    ext q
    change (q.1.1 ∉ F) ↔ q ≠ (⟨⟨p i,hPointU i⟩,hPointS i⟩ : S i)
    constructor
    · intro hNot hEq
      exact hNot ⟨i,(congrArg (fun z : S i => z.1.1) hEq).symm⟩
    · intro hNot hFq
      obtain ⟨j,hj⟩ := hFq
      have hqV : q.1.1 ∈ V i := q.property
      have hpjV : p j ∈ V i := hj.symm ▸ hqV
      have hji : j = i := by
        by_contra hne
        exact (Set.disjoint_left.mp (hVDis hne)) (hpV j) hpjV
      subst j
      apply hNot
      apply Subtype.ext
      apply Subtype.ext
      exact hj.symm
  let under (i : Fin k) : C(S i,X) :=
    (singularSubspaceInclusion U).comp (singularSubspaceInclusion (S i))
  let hInto (i : Fin k) : MapsTo (under i) (Q i) A :=
    (subspaceIntersection_mapsTo A U).comp (subspaceIntersection_mapsTo B (S i))
  let inU (i : Fin k) := integralRelativeHomologyMap n (singularSubspaceInclusion (S i))
    (subspaceIntersection_mapsTo B (S i))
  let inX (i : Fin k) := integralRelativeHomologyMap n (under i) (hInto i)
  let hPoint (i : Fin k) : MapsTo (ContinuousMap.id X) A ({p i}ᶜ : Set X) :=
    fun _ hy h => hy ⟨i,h.symm⟩
  have hRead (i j : Fin k) : (restrictPoint i).comp (inX j) =
      integralRelativeHomologyMap n (under j) ((hPoint i).comp (hInto j)) :=
    (integralRelativeHomologyMap_comp n (under j) (ContinuousMap.id X) (hInto j) (hPoint i)).symm
  have hDiag (i : Fin k) : Function.Bijective ((restrictPoint i).comp (inX i)) := by
    rw [hRead]
    exact double_neighborhood_map_bijective n (p i) U hU (hPointU i) (S i) (hOpen i)
      (hPointS i) (Q i) (hQ i) ((hPoint i).comp (hInto i))
  have hOff {i j : Fin k} (hji : j ≠ i) : (restrictPoint i).comp (inX j) = 0 := by
    rw [hRead]
    apply relativeHomology_zero_of_image_in_carrier
    intro q h
    have hq : q.1.1 ∈ V j := q.property
    have heq : q.1.1 = p i := h
    exact (Set.disjoint_left.mp (hVDis hji)) (heq ▸ hq) (hpV i)
  have hCoord (v : ∀ i : Fin k, integralRelativeHomology n (Q i)) (i : Fin k) :
      restrictPoint i (∑ j : Fin k, inX j (v j)) = restrictPoint i (inX i (v i)) := by
    rw [map_sum, Finset.sum_eq_single i]
    · intro j _ hji
      exact LinearMap.congr_fun (hOff hji) (v j)
    · exact fun h => False.elim (h (Finset.mem_univ i))
  run_tac do liftM (recordBoundary "EXACT_POINT_RESTRICTIONS_ON_THE_RELATIVE_SUMMANDS")
  let excision := (integralRelativeOpenExcisionIso n A U hAOpen hU hCover).toLinearEquiv
  have hInX (i : Fin k) (v : integralRelativeHomology n (Q i)) :
      inX i v = excision (inU i v) := by
    have h := integralRelativeHomologyMap_comp n (singularSubspaceInclusion (S i))
      (singularSubspaceInclusion U) (subspaceIntersection_mapsTo B (S i))
      (subspaceIntersection_mapsTo A U)
    exact LinearMap.congr_fun h v
  constructor
  · intro x y heq
    have hZero (i : Fin k) : restrictPoint i (x-y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrFun heq i)
    let z := excision.symm (x-y)
    let v (i : Fin k) : integralRelativeHomology n (Q i) :=
      (HomologicalComplex.homologyMap (relativePieceProjection B S
        hOpen hComplement hUcover hDis i) n).hom z
    have hSum : (∑ i : Fin k, inX i (v i)) = x-y := by
      calc
        _ = ∑ i : Fin k, excision (inU i (v i)) := Finset.sum_congr rfl fun i _ => hInX i (v i)
        _ = excision (∑ i : Fin k, inU i (v i)) := (map_sum excision _ Finset.univ).symm
        _ = x-y := by
          have hz : (∑ i : Fin k, inU i (v i)) = z :=
            relativeHomology_sum n B S hOpen hComplement hUcover hDis z
          rw [hz]
          exact excision.apply_symm_apply _
    have hv (i : Fin k) : v i = 0 := by
      apply (hDiag i).1
      have hz := hCoord v i
      rw [hSum, hZero] at hz
      simpa only [map_zero, LinearMap.comp_apply] using hz.symm
    apply sub_eq_zero.mp
    rw [← hSum]
    simp only [hv, map_zero, Finset.sum_const_zero]
  · intro z
    have hPreimage (i : Fin k) : ∃ v : integralRelativeHomology n (Q i),
        restrictPoint i (inX i v) = z i := (hDiag i).2 (z i)
    choose v hv using hPreimage
    refine ⟨∑ i : Fin k, inX i (v i),?_⟩
    funext i
    exact (hCoord v i).trans (hv i)

run_cmd recordBoundary "ORIGINAL_POINT_RESTRICTIONS_BIJECTIVE"

end KnotHolonomy.ProofExecution20261113.OriginalIntegralRelativeHomologyFinitePointDecomposition
