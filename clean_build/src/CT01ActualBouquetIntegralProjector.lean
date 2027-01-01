import CT01OriginalRetainedSignedSuppliers
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczPhysicalBasis
open KnotHolonomy.Topology.FiniteMultigraphRealization

namespace CT01ActualBouquetIntegralProjector

/-- Reconstruct an arbitrary actual integral graph class from the two native physical loops. -/
theorem nativeGraphExpansion (z : H1Z Graph) :
    z = (graphH1PhysicalZ z 0) • loopClassZ (graphGeneratorLoop 0) +
        (graphH1PhysicalZ z 1) • loopClassZ (graphGeneratorLoop 1) := by
  apply graphH1PhysicalZ.injective
  rw [map_add,graphH1PhysicalZ_generator,graphH1PhysicalZ_generator]
  ext j
  fin_cases j <;> simp

private theorem classEqOfPointwise {X : Type} [TopologicalSpace X] {a b : X}
    (p : Path a a) (q : Path b b) (h : ∀ t, p t = q t) : loopClassZ p = loopClassZ q := by
  have e : a=b := by simpa using h 0
  subst b
  exact congrArg loopClassZ (Path.ext (funext h))

/-- Geometric calibration: a self-map which keeps edge e pointwise and collapses the
    other genuine edge acts as the literal e-coordinate projector. -/
theorem nativeGraphProjector (P : C(Graph,Graph)) (e : Fin 2)
    (edgeRead : ∀ j s, P (edgeMap source target j s) =
      if j=e then edgeMap source target j s else graphBase)
    (z : H1Z Graph) :
    ((HnFunctorZ 1).map (TopCat.ofHom P)) z =
      (graphH1PhysicalZ z e) • loopClassZ (graphGeneratorLoop e) := by
  let L := (HnFunctorZ 1).map (TopCat.ofHom P)
  have action (j : Fin 2) : L (loopClassZ (graphGeneratorLoop j)) =
      if j=e then loopClassZ (graphGeneratorLoop e) else 0 := by
    have n := loopClassZ_map P (graphGeneratorLoop j)
    change L (loopClassZ (graphGeneratorLoop j)) =
      loopClassZ ((graphGeneratorLoop j).map P.continuous) at n
    rw [n]
    split_ifs with h
    · subst j
      apply classEqOfPointwise
      intro t
      change P (graphGeneratorLoop e t) = graphGeneratorLoop e t
      rw [graphGeneratorLoop_clock,edgeRead,ite_eq_left rfl]
    · trans loopClassZ (Path.refl graphBase)
      · apply classEqOfPointwise
        intro t
        change P (graphGeneratorLoop j t) = graphBase
        rw [graphGeneratorLoop_clock,edgeRead,ite_eq_right h]
      · exact loopClassZ_refl _
  change L z = _
  conv_lhs => rw [nativeGraphExpansion z]
  change L.hom (_ + _) = _
  rw [map_add]
  change L.hom.toAddMonoidHom (_ • _) + L.hom.toAddMonoidHom (_ • _) = _
  rw [map_zsmul,map_zsmul]
  change _ • L (loopClassZ (graphGeneratorLoop 0)) + _ • L (loopClassZ (graphGeneratorLoop 1)) = _
  rw [action,action]
  fin_cases e <;> simp <;> exact zsmul_zero _

/-- If both genuine supported graph projectors kill a class, that class is zero integrally. -/
theorem nativeProjectorsDetect (P : Fin 2 → C(Graph,Graph))
    (edgeRead : ∀ e j s, P e (edgeMap source target j s) =
      if j=e then edgeMap source target j s else graphBase)
    (z : H1Z Graph) (h : ∀ e, ((HnFunctorZ 1).map (TopCat.ofHom (P e))) z = 0) :
    z=0 := by
  have h0 := h 0
  have h1 := h 1
  rw [nativeGraphProjector (P 0) 0 (edgeRead 0) z] at h0
  rw [nativeGraphProjector (P 1) 1 (edgeRead 1) z] at h1
  rw [nativeGraphExpansion z,h0,h1,add_zero]


private def selectRaw (e : Fin 2) : C(Raw Vertex Edge,Graph) := by
  let w : Edge × unitInterval → Graph := fun z => if z.1=e then edgeMap source target z.1 z.2 else graphBase
  have cw : Continuous w := by
    apply continuous_prod_of_discrete_left.mpr
    intro j
    by_cases h : j=e
    · simpa [w,h] using (edgeMap source target j).continuous
    · simpa [w,h] using (continuous_const : Continuous (fun _ : unitInterval => graphBase))
  exact ⟨Sum.elim (fun _ => graphBase) w,continuous_const.sumElim cw⟩

private theorem selectRaw_factors (e : Fin 2) :
    Function.FactorsThrough (selectRaw e) (quotientContinuousMap source target) := by
  intro a b h
  have hh := (quotientMap_eq_iff_eqvGen source target a b).mp h
  clear h
  induction hh with
  | rel a b h =>
    cases h with
    | start j =>
      change (if j=e then edgeMap source target j 0 else graphBase) = graphBase
      rw [edgeMap_zero]
      change (if j=e then graphBase else graphBase) = graphBase
      simp
    | finish j =>
      change (if j=e then edgeMap source target j 1 else graphBase) = graphBase
      rw [edgeMap_one]
      change (if j=e then graphBase else graphBase) = graphBase
      simp
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hi hj => exact hi.trans hj

/-- The actual native bouquet retraction that retains e and collapses the other edge. -/
def actualProjector (e : Fin 2) : C(Graph,Graph) :=
  (isQuotientMap_quotientMap source target).lift (f:=quotientContinuousMap source target)
    (selectRaw e) (selectRaw_factors e)

theorem actualProjector_edge (e j : Fin 2) (s : unitInterval) :
    actualProjector e (edgeMap source target j s) =
      if j=e then edgeMap source target j s else graphBase := by
  exact DFunLike.congr_fun
    ((isQuotientMap_quotientMap source target).lift_comp (f:=quotientContinuousMap source target)
      (selectRaw e) (selectRaw_factors e)) (Sum.inr (j,s))

theorem actualProjector_homology (e : Fin 2) (z : H1Z Graph) :
    ((HnFunctorZ 1).map (TopCat.ofHom (actualProjector e))) z =
      (graphH1PhysicalZ z e) • loopClassZ (graphGeneratorLoop e) :=
  nativeGraphProjector _ e (actualProjector_edge e) z

theorem actualProjectors_jointly_detect (z : H1Z Graph)
    (h : ∀ e, ((HnFunctorZ 1).map (TopCat.ofHom (actualProjector e))) z = 0) : z=0 :=
  nativeProjectorsDetect actualProjector actualProjector_edge z h

#print axioms actualProjector
#print axioms actualProjector_edge
#print axioms actualProjector_homology
#print axioms actualProjectors_jointly_detect
#print axioms nativeGraphExpansion
#print axioms nativeGraphProjector
#print axioms nativeProjectorsDetect

/-- A pair of genuine real lifts of the two *specified native edge projectors*
kills any original graph loop integrally. The base point of the graph loop or
either lift need not be the graph vertex or 0. -/
theorem actualGraphLoopZeroOfRealLifts {v : Graph} (p : Path v v)
    (lifts : ∀ e : Fin 2, ∃ (r : ℝ) (a : Path r r) (E : C(ℝ,Graph)),
      ∀ t, actualProjector e (p t) = E (a t)) : loopClassZ p = 0 := by
  apply actualProjectors_jointly_detect
  intro e
  obtain ⟨r,a,E,read⟩ := lifts e
  have hI : loopClassZ a = 0 :=
    (loopClassZ_homotopic (SimplyConnectedSpace.paths_homotopic a (Path.refl r))).trans
      (loopClassZ_refl r)
  have n := loopClassZ_map E a
  rw [hI,map_zero] at n
  have hpath := classEqOfPointwise (p.map (actualProjector e).continuous) (a.map E.continuous) read
  exact (loopClassZ_map (actualProjector e) p).trans (hpath.trans n.symm)
#print axioms actualGraphLoopZeroOfRealLifts

end CT01ActualBouquetIntegralProjector
