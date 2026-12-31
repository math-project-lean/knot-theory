import KnotHolonomy.ProofExecution20261113.OriginalDiskOrderedSignsReadItsSignedDoubleImages
import KnotHolonomy.ProofExecution20261018.Task0302FiniteSourceComponents
import KnotHolonomy.Dots.Development.ImmersedCobordism.SignedCounts
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalBallHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalTop
import Mathlib.Algebra.BigOperators.Finprod

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 17000000
set_option maxRecDepth 14000
open Set Function Topology ContinuousMap
open scoped BigOperators NNReal ContDiff
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType (Representative)
open KnotHolonomy.ProofExecution20261018.Task0302
open FiniteDisjointLocalization FiniteLocalizationNaturality FiniteSourceComponents

namespace KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree

abbrev ProductDiskSpace := E2 × E2
private abbrev P := ProductDiskSpace
abbrev ProductDiskExterior := (Metric.closedBall (0 : P) 1)ᶜ
abbrev puncturedE4 := ({0}ᶜ : Set E4)

private abbrev b₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
private abbrev b₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

private def orderedProductChart : E4 ≃L[ℝ] P :=
  ((b₄.equiv (b₂.prod b₂) (finSumFinEquiv (m := 2) (n := 2)).symm)).toContinuousLinearEquiv

private theorem orderedProductChart_basis (j : Fin 4) :
    orderedProductChart (EuclideanSpace.single j 1) =
      (![(basis2 0,0), (basis2 1,0), (0,basis2 0), (0,basis2 1)] : Fin 4 → P) j := by
  rw [← EuclideanSpace.basisFun_apply]
  change (b₄.equiv (b₂.prod b₂) (finSumFinEquiv (m := 2) (n := 2)).symm) (b₄ j) = _
  rw [Module.Basis.equiv_apply, Module.Basis.prod_apply]
  have h (k : Fin 4) : (finSumFinEquiv (m := 2) (n := 2)).symm k =
      (![Sum.inl (0 : Fin 2), Sum.inl 1, Sum.inr 0, Sum.inr 1] : Fin 4 → Fin 2 ⊕ Fin 2) k := by
    fin_cases k <;> rfl
  rw [h]
  fin_cases j <;> simp [basis2, EuclideanSpace.basisFun_apply]

private theorem orderedProductChart_unique (e : E4 ≃L[ℝ] P)
    (he : ∀ i : Fin 4, e (EuclideanSpace.single i 1) =
      (![(basis2 0,0), (basis2 1,0), (0,basis2 0), (0,basis2 1)] : Fin 4 → P) i) :
    e = orderedProductChart := by
  have h : e.toLinearEquiv.toLinearMap = orderedProductChart.toLinearEquiv.toLinearMap := by
    apply b₄.ext
    intro i
    change e (b₄ i) = orderedProductChart (b₄ i)
    rw [show b₄ i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply _ _ _,
      he i, orderedProductChart_basis i]
  apply DFunLike.ext
  intro x
  exact DFunLike.congr_fun h x

private def shift (p : P) : C(P,P) :=
  ⟨Homeomorph.addRight ((0 : P) - p), (Homeomorph.addRight ((0 : P) - p)).continuous⟩

private theorem shift_apply (p x : P) : shift p x = x - p := by
  change x + (0 - p) = x - p
  abel

private def flatChart : C(P,E4) :=
  ⟨orderedProductChart.symm.toHomeomorph, orderedProductChart.symm.toHomeomorph.continuous⟩

private theorem chart_punctured : MapsTo flatChart ({0}ᶜ : Set P) puncturedE4 := by
  intro x hx h
  apply hx
  have h' : orderedProductChart.symm x = 0 := h
  exact mem_singleton_iff.mpr (orderedProductChart.symm.injective (h'.trans (map_zero _).symm))

private def chartZeroIso :=
  integralRelativeHomologyHomeomorphIso 4 orderedProductChart.symm.toHomeomorph
    ({0}ᶜ : Set P) puncturedE4 chart_punctured (by
      intro x hx h
      apply hx
      have h' : orderedProductChart x = 0 := h
      exact mem_singleton_iff.mpr (orderedProductChart.injective (h'.trans (map_zero _).symm)))

/-- The same generator is used at every root. The chart sends the first disk
coordinates ahead of the second; no orientation is chosen root by root. -/
def targetGenerator : integralRelativeHomology 4 puncturedE4 :=
  (integralEuclideanLocalTopZeroEquiv E4 2 (by simp [E4])).symm 1

/-- The class of the literal max-norm product disk, using the ordered chart at zero. -/
def orderedProductClass : integralRelativeHomology 4 ProductDiskExterior :=
  (integralClosedBallLocalHomologyIso 4 (0 : P) 1 zero_le_one).inv.hom
    (chartZeroIso.inv.hom targetGenerator)

private def coord (p : P) : C(P,E4) := flatChart.comp (shift p)

private theorem coord_apply (p x : P) : coord p x = orderedProductChart.symm (x - p) := by
  simp only [coord, ContinuousMap.comp_apply, shift_apply]
  rfl

private theorem coord_zero (p : P) : coord p p = 0 := by simp [coord_apply]

private theorem coord_punctured (p : P) : MapsTo (coord p) ({p}ᶜ : Set P) puncturedE4 := by
  intro x hx h
  apply hx
  have h' : orderedProductChart.symm (x - p) = 0 := by
    simpa only [mem_singleton_iff, coord_apply] using h
  exact mem_singleton_iff.mpr (sub_eq_zero.mp
    (orderedProductChart.symm.injective (h'.trans (map_zero _).symm)))

private theorem chart_reads_source_class (p : P) (hp : p ∈ Metric.closedBall (0 : P) 1) :
    integralRelativeHomologyMap 4 (coord p) (show MapsTo (coord p) ProductDiskExterior
      puncturedE4 from fun x hx => coord_punctured p (x := x) (fun he => hx
        (by simpa only [mem_singleton_iff.mp he] using hp))) orderedProductClass =
      targetGenerator := by
  have htr : MapsTo (shift p) ({p}ᶜ : Set P) ({0}ᶜ : Set P) := by
    intro x hx h
    exact hx (mem_singleton_iff.mpr (sub_eq_zero.mp (by
      simpa only [mem_singleton_iff, shift_apply] using h)))
  have hsub : MapsTo (ContinuousMap.id P) ProductDiskExterior ({p}ᶜ : Set P) :=
    fun x hx he => by
      change x = p at he
      exact hx (he.symm ▸ hp)
  have hc : MapsTo (ContinuousMap.id P) ProductDiskExterior ({0}ᶜ : Set P) :=
    fun x hx he => by
      change x = 0 at he
      exact hx (he.symm ▸ Metric.mem_closedBall_self zero_le_one)
  let a := orderedProductClass
  have h0 : integralRelativeHomologyMap 4 (ContinuousMap.id P) hc a =
      chartZeroIso.inv.hom targetGenerator := by
    let e := integralClosedBallLocalHomologyIso 4 (0 : P) 1 zero_le_one
    rw [← integralClosedBallLocalHomologyIso_hom 4 (0 : P) 1 zero_le_one]
    exact LinearMap.congr_fun (congrArg (fun z => z.hom) e.inv_hom_id) _
  have hshift : integralRelativeHomologyMap 4 (shift p) htr
      (integralRelativeHomologyMap 4 (ContinuousMap.id P) hsub a) =
        integralRelativeHomologyMap 4 (ContinuousMap.id P) hc a :=
    LinearMap.congr_fun (integralRelativeHomologyMap_closedBall_translation 4 (0 : P) 1 p hp) a
  calc
    _ = integralRelativeHomologyMap 4 flatChart chart_punctured
        (integralRelativeHomologyMap 4 (shift p) htr
          (integralRelativeHomologyMap 4 (ContinuousMap.id P) hsub a)) := by
      rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp,
        ← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
      rfl
    _ = targetGenerator := by
      rw [hshift, h0]
      exact LinearMap.congr_fun (congrArg (fun z => z.hom) chartZeroIso.inv_hom_id) _

private theorem pair_map_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (f g : C(X,Y)) (hf : MapsTo f A B) (hg : MapsTo g A B)
    (h : f = g) : integralRelativeHomologyMap 4 f hf = integralRelativeHomologyMap 4 g hg := by
  subst g
  rfl

private theorem local_reading (p : P) (A : Set P) (U : Set P)
    (hpA : p ∉ A) (L : C(P,E4)) (hL : MapsTo L A puncturedE4)
    (s : ℤ) (r : ℝ) (hr : 0 < r)
    (hU : MapsTo (coord p) U (Metric.ball 0 r))
    (h : C(Metric.ball (0 : E4) r,E4))
    (hh : MapsTo h ({(⟨0,Metric.mem_ball_self hr⟩ : Metric.ball (0 : E4) r)}ᶜ) puncturedE4)
    (hmatch : ∀ x : U, h ⟨coord p x,hU x.property⟩ = L x)
    (hdeg : integralRelativeHomologyMap 4 h hh =
      s • integralRelativeHomologyMap 4 (singularSubspaceInclusion (Metric.ball (0 : E4) r))
        (neighborhoodPointComplement_mapsTo (0 : E4) (Metric.ball (0 : E4) r)
          (Metric.mem_ball_self hr)))
    (w : integralRelativeHomology 4 (subspaceIntersection A U)) :
    integralRelativeHomologyMap 4 (L.comp (singularSubspaceInclusion U))
      (hL.comp (subspaceIntersection_mapsTo A U)) w =
      s • integralRelativeHomologyMap 4 ((coord p).comp (singularSubspaceInclusion U))
        (((coord_punctured p).comp (show MapsTo (ContinuousMap.id P) A ({p}ᶜ : Set P) from
          fun x hx he => by
            change x = p at he
            exact hpA (he ▸ hx))).comp (subspaceIntersection_mapsTo A U)) w := by
  let W := Metric.ball (0 : E4) r
  let V : Set W := {(⟨0,Metric.mem_ball_self hr⟩ : W)}ᶜ
  let k : C(U,W) := singularPairRestriction (coord p) hU
  have hk : MapsTo k (subspaceIntersection A U) V := by
    intro x hx he
    have hxA := subspaceIntersection_mapsTo A U hx
    have hxNE : (x : P) ∈ ({p}ᶜ : Set P) := fun hy => hpA (mem_singleton_iff.mp hy ▸ hxA)
    exact coord_punctured p hxNE
      (mem_singleton_iff.mpr (congrArg Subtype.val (mem_singleton_iff.mp he)))
  have hLk : h.comp k = L.comp (singularSubspaceInclusion U) := by
    apply ContinuousMap.ext
    intro x
    exact hmatch x
  have hi := neighborhoodPointComplement_mapsTo (0 : E4) W (Metric.mem_ball_self hr)
  calc
    _ = integralRelativeHomologyMap 4 h hh (integralRelativeHomologyMap 4 k hk w) := by
      rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
      exact LinearMap.congr_fun (pair_map_congr _ _ _ _ _ _ hLk.symm) w
    _ = s • integralRelativeHomologyMap 4 (singularSubspaceInclusion W) hi
        (integralRelativeHomologyMap 4 k hk w) := by
      rw [hdeg]
      rfl
    _ = _ := by
      rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
      rfl

private theorem finite_chart_h4 (k : ℕ) (p : Fin k → P) (hp : Injective p)
    (hpd : ∀ i, p i ∈ Metric.closedBall (0 : P) 1)
    (L : C(P,E4)) (hL : MapsTo L (Set.range p)ᶜ puncturedE4)
    (hOut : MapsTo L ProductDiskExterior puncturedE4) (s : Fin k → ℤ)
    (hLocal : ∀ i, ∃ (r : ℝ) (hr : 0 < r),
      let W := Metric.ball (0 : E4) r
      let V : Set W := {(⟨0,Metric.mem_ball_self hr⟩ : W)}ᶜ
      ∃ h : C(W,E4), (∀ v : W, h v = L (p i + orderedProductChart (v : E4))) ∧
      ∃ hh : MapsTo h V puncturedE4,
        integralRelativeHomologyMap 4 h hh =
          s i • integralRelativeHomologyMap 4 (singularSubspaceInclusion W)
            (neighborhoodPointComplement_mapsTo (0 : E4) W (Metric.mem_ball_self hr))) :
    integralRelativeHomologyMap 4 L hOut orderedProductClass =
      (∑ i, s i) • targetGenerator := by
  classical
  let A : Set P := (Set.range p)ᶜ
  have hsub : MapsTo (ContinuousMap.id P) ProductDiskExterior A := by
    rintro x hx ⟨i, hi⟩
    change p i = x at hi
    exact hx (hi ▸ hpd i)
  let a := integralRelativeHomologyMap 4 (ContinuousMap.id P) hsub orderedProductClass
  choose r hr h hmatch hh hdeg using hLocal
  obtain ⟨O,hO,hSep⟩ := (Set.finite_range p).t2_separation
  let U (i : Fin k) := O (p i) ∩ (coord (p i)) ⁻¹' Metric.ball (0 : E4) (r i)
  have hU (i : Fin k) : IsOpen (U i) :=
    (hO (p i)).2.inter (Metric.isOpen_ball.preimage (coord (p i)).continuous)
  have hm (i : Fin k) : p i ∈ U i :=
    ⟨(hO (p i)).1, by simpa only [mem_preimage,coord_zero] using Metric.mem_ball_self (hr i)⟩
  have hd : Pairwise (fun i j => Disjoint (U i) (U j)) :=
    fun i j hij => (hSep ⟨i,rfl⟩ ⟨j,rfl⟩ (hp.ne hij)).mono inter_subset_left inter_subset_left
  let E := finiteRelativeEquiv 4 A U (finitePoint_complement_open p) hU hd
    (finitePoint_neighborhood_cover p U hm)
  let w := E.symm a
  have hdecomp :
      (∑ i, integralRelativeHomologyMap 4 (singularSubspaceInclusion (U i))
        (subspaceIntersection_mapsTo A (U i)) (w i)) = a :=
    finiteRelative_decomposition 4 A U (finitePoint_complement_open p) hU hd
      (finitePoint_neighborhood_cover p U hm) a
  have hpoint (i : Fin k) : localPointMap 4 (Set.range p) (U i) (p i) ⟨i,rfl⟩ (w i) =
      pointProjection 4 (Set.range p) (p i) ⟨i,rfl⟩ a := by
    have he := congrArg (pointProjection 4 (Set.range p) (p i) ⟨i,rfl⟩)
      (show finiteRelativeSum 4 A U w = a from E.apply_symm_apply _)
    rw [pointProjection_finiteRelativeSum 4 p U hm hd] at he
    exact he
  have hn (i : Fin k) : integralRelativeHomologyMap 4 (coord (p i)) (coord_punctured (p i))
      (pointProjection 4 (Set.range p) (p i) ⟨i,rfl⟩ a) = targetGenerator := by
    unfold pointProjection
    dsimp only [a]
    rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp,
        ← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
    exact chart_reads_source_class (p i) (hpd i)
  have hlocalSum (i : Fin k) :
      integralRelativeHomologyMap 4 (L.comp (singularSubspaceInclusion (U i)))
        (hL.comp (subspaceIntersection_mapsTo A (U i))) (w i) = s i • targetGenerator := by
    have hmap : MapsTo (coord (p i)) (U i) (Metric.ball (0 : E4) (r i)) := fun _ hx => hx.2
    have hsame (x : U i) : (h i) ⟨coord (p i) x,hmap x.property⟩ = L x := by
      rw [hmatch i]
      change L (p i + orderedProductChart (coord (p i) x)) = L x
      rw [coord_apply,ContinuousLinearEquiv.apply_symm_apply]
      congr 1
      abel
    rw [local_reading (p i) A (U i) (by exact fun hmem => hmem ⟨i,rfl⟩)
      L hL (s i) (r i) (hr i) hmap (h i) (hh i) hsame (hdeg i) (w i)]
    congr 1
    rw [← hn i, ← hpoint i, localPointMap,
      ← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
  calc
    _ = integralRelativeHomologyMap 4 L hL a := by
      rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
      rfl
    _ = ∑ i, integralRelativeHomologyMap 4 (L.comp (singularSubspaceInclusion (U i)))
        (hL.comp (subspaceIntersection_mapsTo A (U i))) (w i) := by
      rw [← hdecomp, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
    _ = ∑ i, s i • targetGenerator := Finset.sum_congr rfl (fun i _ => hlocalSum i)
    _ = _ := by
      have hsum (t : Finset (Fin k)) :
          t.sum (fun i => s i • targetGenerator) = t.sum s • targetGenerator := by
        induction t using Finset.induction_on with
        | empty => simp only [Finset.sum_empty,zero_zsmul]
        | @insert i t hi ht => rw [Finset.sum_insert hi,Finset.sum_insert hi,ht,add_zsmul]
      exact hsum Finset.univ

open scoped ContDiff
open KnotHolonomy.ProofExecution20261113.OriginalDiskOrderedSignsReadItsSignedDoubleImages

abbrev ProductDiskRim := { y : P | ‖y‖ = 1 }

private def clamp (y : P) : P := (max 1 ‖y‖)⁻¹ • y

private theorem clamp_continuous : Continuous clamp := by
  have h : Continuous (fun y : P => (max 1 ‖y‖)⁻¹) :=
    (continuous_const.max continuous_norm).inv₀
      (fun y => ne_of_gt ((zero_lt_one : 0 < (1 : ℝ)).trans_le (le_max_left _ _)))
  exact h.smul continuous_id

private theorem norm_clamp (y : P) : ‖clamp y‖ = min 1 ‖y‖ := by
  have hp : 0 < max 1 ‖y‖ := (zero_lt_one : 0 < (1 : ℝ)).trans_le (le_max_left _ _)
  rw [clamp,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le)]
  rcases le_total ‖y‖ (1 : ℝ) with h | h
  · rw [max_eq_left h, min_eq_right h, inv_one, one_mul]
  · rw [max_eq_right h, min_eq_left h, inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le h))]

private theorem closed_iff (y : P) :
    y ∈ Metric.closedBall (0 : P) 1 ↔ y.1 ∈ closedD2 ∧ y.2 ∈ closedD2 := by
  simp only [closedD2, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]

private theorem clamp_closed (y : P) : clamp y ∈ Metric.closedBall (0 : P) 1 := by
  simpa only [Metric.mem_closedBall,dist_zero_right,norm_clamp] using (min_le_left (1 : ℝ) ‖y‖)

private theorem exterior_clamps_to_rim {y : P} (hy : y ∈ ProductDiskExterior) :
    clamp y ∈ ProductDiskRim := by
  have h : 1 ≤ ‖y‖ := (lt_of_not_ge (fun hh => hy (by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hh))).le
  exact (norm_clamp y).trans (min_eq_left h)

def outerRim : C(ProductDiskExterior,ProductDiskRim) :=
  ⟨fun y => ⟨clamp y,exterior_clamps_to_rim y.property⟩,
    (clamp_continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The rim class is the boundary of that same oriented product class,
transported by radial retraction from the exterior to the literal rim. -/
def orderedProductRimClass : integralSingularHomology 3 ProductDiskRim :=
  integralSingularHomologyMap 3 outerRim
    (integralRelativeConnecting 3 ProductDiskExterior orderedProductClass)

abbrev RealDifferenceDeterminant {K : Representative}
    (d : ImmersedDisk K) (g : E2 → E4) (y : P) : ℝ :=
  let D := fderiv ℝ (fun u : P => d.map u.1 - g u.2) y
  Matrix.det (fun i j =>
    (![D (basis2 0,0), D (basis2 1,0), D (0,basis2 0), D (0,basis2 1)] : Fin 4 → E4) j i)

abbrev PhysicalRoots {K : Representative} (d : ImmersedDisk K) (g : E2 → E4) :=
  {y : P // y.1 ∈ closedD2 ∧ y.2 ∈ closedD2 ∧ d.map y.1 = g y.2}

def PhysicalGlobalDegree {K : Representative}
    (d : ImmersedDisk K) (g : E2 → E4) (n : ℤ) : Prop :=
  ∃ L : C(P,E4),
    (∀ y ∈ Metric.closedBall (0 : P) 1, L y = d.map y.1 - g y.2) ∧
    (∀ y : P, L y = 0 ↔ y.1 ∈ closedD2 ∧ y.2 ∈ closedD2 ∧ d.map y.1 = g y.2) ∧
    ∃ hOut : MapsTo L ProductDiskExterior puncturedE4,
      integralRelativeHomologyMap 4 L hOut orderedProductClass = n • targetGenerator ∧
      ∃ R : C(ProductDiskRim,puncturedE4),
        (∀ y : ProductDiskRim, (R y : E4) = d.map y.1.1 - g y.1.2) ∧
        (∀ x : ProductDiskExterior, (R (outerRim x) : E4) = L x) ∧
        integralSingularHomologyMap 3 R orderedProductRimClass =
          n • integralRelativeConnecting 3 puncturedE4 targetGenerator

private theorem membership_rim {y : P} (hy : y ∈ ProductDiskRim) :
    y.1 ∈ closedD2 ∧ y.2 ∈ closedD2 ∧ (‖y.1‖ = 1 ∨ ‖y.2‖ = 1) := by
  change ‖y‖ = 1 at hy
  have hc := (closed_iff y).mp
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using le_of_eq hy)
  rw [Prod.norm_def] at hy
  refine ⟨hc.1,hc.2,?_⟩
  rcases le_total ‖y.1‖ ‖y.2‖ with h | h
  · exact Or.inr ((max_eq_right h).symm.trans hy)
  · exact Or.inl ((max_eq_left h).symm.trans hy)

set_option linter.style.haveILetI false in
/-- For the actual same immersed disk and its actual second filling, apply
the genuine local determinant theorem at each root, without re-choosing the
common source class or inserting a second ordered-pair counting factor. -/
private theorem physical_global_degree
    {K : Representative} (d : ImmersedDisk K) (g : E2 → E4)
    (hg : ∀ y ∈ closedD2, ContDiffAt ℝ ∞ g y)
    (hRim : ∀ y ∈ closedD2, ∀ z ∈ closedD2, (‖y‖ = 1 ∨ ‖z‖ = 1) →
      d.map y - g z ≠ 0)
    (hFinite : Finite (PhysicalRoots d g))
    (hReg : ∀ q : PhysicalRoots d g, RealDifferenceDeterminant d g q ≠ 0) :
    PhysicalGlobalDegree d g
      (∑ᶠ q : PhysicalRoots d g, if 0 < RealDifferenceDeterminant d g q then 1 else -1) := by
  classical
  let C := PhysicalRoots d g
  letI : Finite C := hFinite
  letI : Fintype C := Fintype.ofFinite C
  let e : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  let p (i : Fin (Fintype.card C)) := (e i : P)
  have hp : Function.Injective p := Subtype.val_injective.comp e.injective
  have hpD (i : Fin (Fintype.card C)) : p i ∈ Metric.closedBall (0 : P) 1 :=
    (closed_iff _).mpr ⟨(e i).2.1,(e i).2.2.1⟩
  have hG : ContinuousOn g closedD2 := fun y hy => (hg y hy).continuousAt.continuousWithinAt
  have hG' : Continuous (fun y : P => g (clamp y).2) :=
    hG.comp_continuous (continuous_snd.comp clamp_continuous)
      (fun y => ((closed_iff _).mp (clamp_closed y)).2)
  have hD' : Continuous (fun y : P => d.map (clamp y).1) :=
    d.smooth.continuous.comp (continuous_fst.comp clamp_continuous)
  let L : C(P,E4) := ⟨fun y => d.map (clamp y).1 - g (clamp y).2,hD'.sub hG'⟩
  have hsame (y : P) (hy : y ∈ Metric.closedBall (0 : P) 1) :
      L y = d.map y.1 - g y.2 := by
    have hN : ‖y‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
    have hClamp : clamp y = y := by rw [clamp,max_eq_left hN,inv_one,one_smul]
    change d.map (clamp y).1 - g (clamp y).2 = _
    rw [hClamp]
  have hOut : MapsTo L ProductDiskExterior puncturedE4 := by
    intro y hy
    obtain ⟨h₁,h₂,hr⟩ := membership_rim (exterior_clamps_to_rim hy)
    exact hRim _ h₁ _ h₂ hr
  have hzero (y : P) : L y = 0 ↔ y.1 ∈ closedD2 ∧ y.2 ∈ closedD2 ∧ d.map y.1 = g y.2 := by
    constructor
    · intro h
      have hy : y ∈ Metric.closedBall (0 : P) 1 := by
        by_contra hn
        exact hOut hn h
      obtain ⟨h₁,h₂⟩ := (closed_iff y).mp hy
      exact ⟨h₁,h₂,sub_eq_zero.mp ((hsame y hy).symm.trans h)⟩
    · rintro ⟨h₁,h₂,he⟩
      rw [hsame y ((closed_iff y).mpr ⟨h₁,h₂⟩),sub_eq_zero.mpr he]
  have hL : MapsTo L (range p)ᶜ puncturedE4 := by
    intro y hy he
    let q : C := ⟨y,(hzero y).mp he⟩
    exact hy ⟨e.symm q,congrArg Subtype.val (e.apply_symm_apply q)⟩
  let s (q : C) : ℤ := if 0 < RealDifferenceDeterminant d g q then 1 else -1
  have hd := finite_chart_h4 _ p hp hpD L hL hOut (fun i => s (e i)) (by
    intro i
    let q : C := e i
    have hN : ‖q.1.1‖ ≠ 1 ∧ ‖q.1.2‖ ≠ 1 := by
      constructor
      · intro h
        exact hRim _ q.2.1 _ q.2.2.1 (Or.inl h) (sub_eq_zero.mpr q.2.2.2)
      · intro h
        exact hRim _ q.2.1 _ q.2.2.1 (Or.inr h) (sub_eq_zero.mpr q.2.2.2)
    have h₁ : q.1.1 ∈ interiorD2 := by
      have h : ‖q.1.1‖ ≤ 1 := by
        simpa only [closedD2,Metric.mem_closedBall,dist_zero_right] using q.2.1
      simpa only [interiorD2,Metric.mem_ball,dist_zero_right] using lt_of_le_of_ne h hN.1
    have h₂ : q.1.2 ∈ interiorD2 := by
      have h : ‖q.1.2‖ ≤ 1 := by
        simpa only [closedD2,Metric.mem_closedBall,dist_zero_right] using q.2.2.1
      simpa only [interiorD2,Metric.mem_ball,dist_zero_right] using lt_of_le_of_ne h hN.2
    obtain ⟨b,hb,r,hr,hInterior,h,hgerm,hh,hdegree⟩ :=
      the_actual_disk_difference_local_h4_has_its_ordered_determinant_sign
        d.map g q d.smooth.contDiffAt (hg _ q.2.2.1) h₁ h₂ q.2.2.2 (hReg q)
    have hB := orderedProductChart_unique b hb
    subst b
    have hsign : (SignType.sign (RealDifferenceDeterminant d g q) : ℤ) = s q := by
      rcases lt_or_gt_of_ne (hReg q) with ht | ht
      · simp [s, not_lt_of_ge ht.le, sign_eq_neg_one_iff.mpr ht]
      · simp [s, ht, sign_eq_one_iff.mpr ht]
    refine ⟨r,hr,h,?_,hh,?_⟩
    · intro v
      obtain ⟨hm₁,hm₂⟩ := hInterior (v : E4) v.property
      have hmem := (closed_iff _).mpr
        ⟨Metric.ball_subset_closedBall hm₁,Metric.ball_subset_closedBall hm₂⟩
      exact (hgerm v).trans (hsame _ hmem).symm
    · exact hdegree.trans (congrArg (fun n : ℤ => n •
        integralRelativeHomologyMap 4 (singularSubspaceInclusion (Metric.ball (0 : E4) r))
          (neighborhoodPointComplement_mapsTo (0 : E4) (Metric.ball (0 : E4) r)
            (Metric.mem_ball_self hr))) hsign))
  have hs : (∑ i, s (e i)) = ∑ᶠ q : C, s q := by
    rw [finsum_eq_sum_of_fintype]
    exact Fintype.sum_equiv e (fun i => s (e i)) s (fun _ => rfl)
  rw [hs] at hd
  have hD : Continuous (fun y : ProductDiskRim => d.map y.1.1) :=
    d.smooth.continuous.comp (continuous_fst.comp continuous_subtype_val)
  have hGR : Continuous (fun y : ProductDiskRim => g y.1.2) :=
    hG.comp_continuous (continuous_snd.comp continuous_subtype_val)
      (fun y => (membership_rim y.property).2.1)
  have hRnonzero (y : ProductDiskRim) : d.map y.1.1 - g y.1.2 ∈ puncturedE4 := by
    obtain ⟨h₁,h₂,hr⟩ := membership_rim y.property
    exact hRim _ h₁ _ h₂ hr
  let R : C(ProductDiskRim,puncturedE4) :=
    ⟨fun y => ⟨d.map y.1.1 - g y.1.2,hRnonzero y⟩,(hD.sub hGR).subtype_mk hRnonzero⟩
  have hrim : R.comp outerRim = singularPairRestriction L hOut := by
    apply ContinuousMap.ext
    intro y
    rfl
  refine ⟨L,hsame,hzero,hOut,hd,R,fun _ => rfl,fun _ => rfl,?_⟩
  unfold orderedProductRimClass
  rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, hrim]
  calc
    _ = integralRelativeConnecting 3 puncturedE4
        (integralRelativeHomologyMap 4 L hOut orderedProductClass) :=
      LinearMap.congr_fun (integralRelativeConnecting_natural 3 L hOut) _
    _ = _ := by
      rw [hd]
      exact map_zsmul (integralRelativeConnecting 3 puncturedE4).toAddMonoidHom _ _

theorem the_actual_immersed_disk_difference_reads_its_signed_roots_on_one_class :
  ∀ {K : Representative} (d : ImmersedDisk K) (g : E2 → E4),
    let V := E2 × E2
    let O := (Metric.closedBall (0 : V) 1)ᶜ
    let Z := ({0}ᶜ : Set E4)
    let Rim : Set V := {y | ‖y‖ = 1}
    let e : E4 ≃L[ℝ] V :=
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
        (finSumFinEquiv (m := 2) (n := 2)).symm).toContinuousLinearEquiv
    let τ := integralRelativeHomologyHomeomorphIso 4 e.symm.toHomeomorph
      ({0}ᶜ : Set V) Z
      (by
        intro y hy he
        change e.symm y = 0 at he
        exact hy (mem_singleton_iff.mpr (e.symm.injective (he.trans (map_zero _).symm))))
      (by
        intro y hy he
        change e y = 0 at he
        exact hy (mem_singleton_iff.mpr (e.injective (he.trans (map_zero _).symm))))
    let ζ : integralRelativeHomology 4 Z :=
      (integralEuclideanLocalTopZeroEquiv E4 2 (by simp [E4])).symm 1
    let a := (integralClosedBallLocalHomologyIso 4 (0 : V) 1 zero_le_one).inv.hom (τ.inv.hom ζ)
    let C := {y : V // y.1 ∈ closedD2 ∧ y.2 ∈ closedD2 ∧ d.map y.1 = g y.2}
    let D (y : V) := fderiv ℝ (fun u : V => d.map u.1 - g u.2) y
    let Det (y : V) := Matrix.det (fun i j =>
      (![D y (basis2 0,0), D y (basis2 1,0), D y (0,basis2 0), D y (0,basis2 1)] : Fin 4 → E4) j i)
    let n : ℤ := ∑ᶠ q : C, if 0 < Det q.1 then 1 else -1
    (∀ y ∈ closedD2, ContDiffAt ℝ ∞ g y) →
    (∀ y ∈ closedD2, ∀ z ∈ closedD2, (‖y‖ = 1 ∨ ‖z‖ = 1) → d.map y - g z ≠ 0) →
    Finite C →
    (∀ q : C, Det q.1 ≠ 0) →
      ∃ L : C(V,E4),
        (∀ y ∈ Metric.closedBall (0 : V) 1, L y = d.map y.1 - g y.2) ∧
        (∀ y : V, L y = 0 ↔ y.1 ∈ closedD2 ∧ y.2 ∈ closedD2 ∧ d.map y.1 = g y.2) ∧
        ∃ hOut : MapsTo L O Z,
          integralRelativeHomologyMap 4 L hOut a = n • ζ ∧
          ∃ (r : C(O,Rim)) (R : C(Rim,Z)),
            (∀ x : O, (r x : V) = (max 1 ‖(x : V)‖)⁻¹ • (x : V)) ∧
            (∀ y : Rim, (R y : E4) = d.map y.1.1 - g y.1.2) ∧
            (∀ x : O, (R (r x) : E4) = L x) ∧
            integralSingularHomologyMap 3 R
              (integralSingularHomologyMap 3 r (integralRelativeConnecting 3 O a)) =
                n • integralRelativeConnecting 3 Z ζ := by
  intro K d g
  dsimp only
  intro hg hRim hFinite hReg
  obtain ⟨L,hL,hRoot,hOut,hd,R,hR,hFactor,hDeg⟩ :=
    physical_global_degree d g hg hRim hFinite hReg
  exact ⟨L,hL,hRoot,hOut,hd,outerRim,R,fun _ => rfl,hR,hFactor,hDeg⟩

end KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree
