import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCharts
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeEmpty
import KnotHolonomy.ProofExecution20261113.OriginalIntegralRelativeHomologyFinitePointDecomposition

noncomputable section
open Set CategoryTheory DifferentialGeometry.Topology
open scoped BigOperators _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalIntegralSingularMapIsTheSumOfItsFiniteLocalMaps

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B825:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B820_AND_LOCAL_CHARTS"

open CategoryTheory.Limits

section Carrier
variable {Y : Type u} [TopologicalSpace Y]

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

end Carrier

private theorem relativeHomology_map_congr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) {A : Set X} {B : Set Y} {f g : ContinuousMap X Y}
    (hf : MapsTo f A B) (hg : MapsTo g A B) (h : f = g) :
    integralRelativeHomologyMap n f hf = integralRelativeHomologyMap n g hg := by
  subst g
  rfl

private theorem chart_map_after_neighborhood {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]
    (n : ℕ) (e : OpenPartialHomeomorph X Y) (x : X) (hx : x ∈ e.source)
    (q : Y) (hval : e x = q) (f : ContinuousMap X Y) (hEq : EqOn e f e.source)
    (hf : MapsTo (f.comp (singularSubspaceInclusion e.source))
      ({(⟨x,hx⟩ : e.source)}ᶜ : Set e.source) ({q}ᶜ : Set Y)) :
    integralRelativeHomologyMap n (f.comp (singularSubspaceInclusion e.source)) hf =
      (Eq.mp (congrArg
        (fun y : Y => integralLocalHomology n x →ₗ[ℤ] integralLocalHomology n y) hval)
        (integralLocalHomologyOpenPartialHomeomorphIso n e x hx).hom.hom).comp
        (integralLocalHomologyNeighborhoodIso n x e.source e.open_source hx).hom.hom := by
  subst q
  let chartMap : ContinuousMap e.source Y := ⟨fun y => e y, e.continuousOn.domRestrict⟩
  have hChart : MapsTo chartMap ({(⟨x,hx⟩ : e.source)}ᶜ : Set e.source) ({e x}ᶜ : Set Y) :=
    fun y hy h => hy (Subtype.ext (e.injOn y.property hx h))
  have hSame : f.comp (singularSubspaceInclusion e.source) = chartMap := by
    ext y
    exact (hEq y.property).symm
  have hNatural := integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n e x
    e.source e.open_source hx Subset.rfl
  exact (relativeHomology_map_congr n hf hChart hSame).trans hNatural.symm

set_option linter.unusedTactic false in
theorem the_original_integral_singular_map_is_the_sum_of_its_finite_local_maps :
∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  (n k : ℕ) (p : Fin k → X) (q : Y) (f : ContinuousMap X Y)
  (e : Fin k → OpenPartialHomeomorph X Y),
  Function.Injective p →
  (∀ x : X, f x = q ↔ x ∈ Set.range p) →
  (hsrc : ∀ i : Fin k, p i ∈ (e i).source) →
  (hval : ∀ i : Fin k, (e i) (p i) = q) →
  (∀ i : Fin k, EqOn (e i) f (e i).source) →
  Pairwise (fun i j : Fin k => Disjoint (e i).source (e j).source) →
  let F := Set.range p;
  let restrictPoint := fun i : Fin k =>
    integralRelativeHomologyMap n (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) Fᶜ ({p i}ᶜ : Set X) from
        fun _ hx h => hx ⟨i, h.symm⟩);
  let localMap := fun i : Fin k =>
    Eq.mp (congrArg
      (fun y : Y => integralLocalHomology n (p i) →ₗ[ℤ] integralLocalHomology n y) (hval i))
      (integralLocalHomologyOpenPartialHomeomorphIso n (e i) (p i) (hsrc i)).hom.hom;
  ∃ hpair : MapsTo f Fᶜ ({q}ᶜ : Set Y),
    integralRelativeHomologyMap n f hpair = ∑ i : Fin k, (localMap i).comp (restrictPoint i) ∧
    (integralAbsoluteToRelative n ({q}ᶜ : Set Y)).comp (integralSingularHomologyMap n f) =
      ∑ i : Fin k, (localMap i).comp (integralAbsoluteToRelative n ({p i}ᶜ : Set X)) := by
  classical
  intro X Y _ _ _ _ n k p q f e hp hFiber hsrc hval hEqOn hDis F restrictPoint localMap
  let A := Fᶜ
  let U (i : Fin k) := (e i).source
  let carrier (i : Fin k) : Set (U i) := ({(⟨p i,hsrc i⟩ : U i)}ᶜ : Set (U i))
  let incl (i : Fin k) : ContinuousMap (U i) X := singularSubspaceInclusion (U i)
  let J (i : Fin k) := integralLocalHomologyNeighborhoodIso n (p i) (U i) (e i).open_source (hsrc i)
  have hInc (i : Fin k) : MapsTo (incl i) (carrier i) A := by
    intro z hz hF
    obtain ⟨j,hj⟩ := hF
    have hzU : (z : X) ∈ U i := z.property
    have hpjU : p j ∈ U i := hj.symm ▸ hzU
    have hji : j = i := by
      by_contra hne
      exact (Set.disjoint_left.mp (hDis hne)) (hsrc j) hpjU
    subst j
    exact hz (Subtype.ext hj.symm)
  let inRel (i : Fin k) := integralRelativeHomologyMap n (incl i) (hInc i)
  let insert (i : Fin k) := (inRel i).comp (J i).inv.hom
  let hPoint (i : Fin k) : MapsTo (ContinuousMap.id X) A ({p i}ᶜ : Set X) :=
    fun _ hx h => hx ⟨i,h.symm⟩
  have hRestrict (i j : Fin k) : (restrictPoint i).comp (inRel j) =
      integralRelativeHomologyMap n (incl j) ((hPoint i).comp (hInc j)) :=
    (integralRelativeHomologyMap_comp n (incl j) (ContinuousMap.id X) (hInc j) (hPoint i)).symm
  have hInv (i : Fin k) :
      (J i).hom.hom.comp (J i).inv.hom = LinearMap.id :=
    congrArg ModuleCat.Hom.hom (J i).inv_hom_id
  have hDiag (i : Fin k) : (restrictPoint i).comp (insert i) = LinearMap.id := by
    change (restrictPoint i).comp ((inRel i).comp (J i).inv.hom) = _
    rw [← LinearMap.comp_assoc, hRestrict]
    exact hInv i
  have hOff {i j : Fin k} (hji : j ≠ i) : (restrictPoint i).comp (insert j) = 0 := by
    change (restrictPoint i).comp ((inRel j).comp (J j).inv.hom) = _
    rw [← LinearMap.comp_assoc, hRestrict]
    have hAll (z : U j) : incl j z ∈ ({p i}ᶜ : Set X) := by
      intro hz
      have hpU : p i ∈ U j := (show (z : X) = p i from hz) ▸ z.property
      exact (Set.disjoint_left.mp (hDis hji)) hpU (hsrc i)
    have hZero : integralRelativeHomologyMap n (incl j) ((hPoint i).comp (hInc j)) = 0 :=
      relativeHomology_zero_of_image_in_carrier n (incl j) ((hPoint i).comp (hInc j)) hAll
    exact (congrArg (fun g => g.comp (J j).inv.hom) hZero).trans (LinearMap.zero_comp _)
  have hInjective : Function.Injective (LinearMap.pi restrictPoint) :=
    (OriginalIntegralRelativeHomologyFinitePointDecomposition.the_original_integral_relative_homology_decomposes_over_its_finite_points
      X n k p hp).1
  have hSplit (z : integralRelativeHomology n A) :
      (∑ i : Fin k, insert i (restrictPoint i z)) = z := by
    apply hInjective
    funext j
    change restrictPoint j (∑ i, insert i (restrictPoint i z)) = restrictPoint j z
    rw [map_sum, Finset.sum_eq_single j]
    · exact LinearMap.congr_fun (hDiag j) (restrictPoint j z)
    · intro i _ hij
      exact LinearMap.congr_fun (hOff hij) (restrictPoint i z)
    · exact fun h => False.elim (h (Finset.mem_univ j))
  run_tac do liftM (recordBoundary "EXACT_POINT_INSERTIONS_AND_FINITE_IDENTITY")
  have hpair : MapsTo f A ({q}ᶜ : Set Y) := by
    intro x hx hq
    exact hx ((hFiber x).mp hq)
  let frel := integralRelativeHomologyMap n f hpair
  have hLocal (i : Fin k) : frel.comp (inRel i) = (localMap i).comp (J i).hom.hom := by
    calc
      _ = integralRelativeHomologyMap n (f.comp (incl i)) (hpair.comp (hInc i)) :=
        (integralRelativeHomologyMap_comp n (incl i) f (hInc i) hpair).symm
      _ = _ := chart_map_after_neighborhood n (e i) (p i) (hsrc i) q (hval i) f
        (hEqOn i) (hpair.comp (hInc i))
  have hFInsert (i : Fin k) : frel.comp (insert i) = localMap i := by
    change frel.comp ((inRel i).comp (J i).inv.hom) = _
    rw [← LinearMap.comp_assoc, hLocal, LinearMap.comp_assoc, hInv, LinearMap.comp_id]
  have hRelative : frel = ∑ i, (localMap i).comp (restrictPoint i) := by
    apply LinearMap.ext
    intro z
    calc
      _ = frel (∑ i : Fin k, insert i (restrictPoint i z)) :=
        congrArg frel (hSplit z).symm
      _ = ∑ i : Fin k, frel (insert i (restrictPoint i z)) := map_sum frel _ Finset.univ
      _ = _ := by
        rw [LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (hFInsert i) (restrictPoint i z)
  refine ⟨hpair,hRelative,?_⟩
  run_tac do liftM (recordBoundary "SAME_LOCAL_CHART_MAPS_ON_THE_ACTUAL_FIBER")
  have hPointAbsolute (i : Fin k) :
      (restrictPoint i).comp (integralAbsoluteToRelative n A) =
        integralAbsoluteToRelative n ({p i}ᶜ : Set X) := by
    have h := integralAbsoluteToRelative_natural n (ContinuousMap.id X) (hPoint i)
    rw [integralSingularHomologyMap_id, LinearMap.comp_id] at h
    exact h.symm
  rw [integralAbsoluteToRelative_natural n f hpair]
  change frel.comp (integralAbsoluteToRelative n A) = _
  rw [hRelative]
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (localMap i) (LinearMap.congr_fun (hPointAbsolute i) z)

run_cmd recordBoundary "ORIGINAL_RELATIVE_AND_ABSOLUTE_FINITE_SUMS"

end KnotHolonomy.ProofExecution20261113.OriginalIntegralSingularMapIsTheSumOfItsFiniteLocalMaps
