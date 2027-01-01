import CT01OriginalRetainedSignedSuppliers
import CT01ActualBouquetIntegralProjector
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory Topology Filter
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Topology.FiniteMultigraphRealization
open CT01ActualBouquetIntegralProjector
namespace CT01ActualBouquetSignedCutLift

private def q := quotientMap source target
private def selectFlag (e : Fin 2) : C(Raw Vertex Edge,Bool) :=
  ⟨Sum.elim (fun _ => false) (fun z => decide (z.1=e)),
    continuous_const.sumElim ((continuous_of_discreteTopology : Continuous (fun j : Edge => decide (j=e))).comp continuous_fst)⟩
private def clock : C(Raw Vertex Edge,ℝ) :=
  ⟨Sum.elim (fun _ => 0) (fun z => (z.2:ℝ)),
    continuous_const.sumElim (continuous_subtype_val.comp continuous_snd)⟩
private def rawB (e : Fin 2) (u : unitInterval) (r : Raw Vertex Edge) : ℝ :=
  if selectFlag e r then if clock r < u.val then clock r else clock r-1 else 0

private theorem rawB_factors (e : Fin 2) (u : unitInterval) (hu0 : 0 < (u:ℝ)) (hu1 : (u:ℝ)<1) :
    Function.FactorsThrough (rawB e u) q := by
  intro a b h
  have hh := (quotientMap_eq_iff_eqvGen source target a b).mp h
  clear h
  induction hh with
  | rel a b h =>
    cases h with
    | start j =>
      change (if decide (j=e) then (if (0:ℝ)<u then 0 else 0-1) else 0) = 0
      simp [hu0]
    | finish j =>
      change (if decide (j=e) then (if (1:ℝ)<u then 1 else 1-1) else 0) = 0
      simp [not_lt.mpr hu1.le]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

private theorem qsurj : Function.Surjective q := (isQuotientMap_quotientMap source target).surjective

def cutBranch (e : Fin 2) (u : unitInterval) (z : Graph) : ℝ :=
  rawB e u (Classical.choose (qsurj z))

private theorem cutBranch_raw (e : Fin 2) (u : unitInterval) (hu : 0<(u:ℝ) ∧ (u:ℝ)<1)
    (a : Raw Vertex Edge) : cutBranch e u (q a) = rawB e u a :=
  rawB_factors e u hu.1 hu.2 (Classical.choose_spec (qsurj (q a)))

theorem cutBranch_edge (e j : Fin 2) (u s : unitInterval) (hu : 0<(u:ℝ) ∧ (u:ℝ)<1) :
    cutBranch e u (edgeMap source target j s) =
      if j=e then if (s:ℝ)<u then (s:ℝ) else (s:ℝ)-1 else 0 := by
  have h := cutBranch_raw e u hu (Sum.inr (j,s))
  change cutBranch e u (q (Sum.inr (j,s))) = _
  simpa [rawB,selectFlag,clock] using h

theorem cutBranch_vertex (e : Fin 2) (u : unitInterval) (hu : 0<(u:ℝ) ∧ (u:ℝ)<1) :
    cutBranch e u graphBase = 0 :=
  cutBranch_raw e u hu (Sum.inl PUnit.unit)

#print axioms cutBranch_edge
#print axioms cutBranch_vertex

/-- A continuous real branch off the single genuine chosen edge point of the bouquet. -/
theorem cutBranch_continuousOn (e : Fin 2) (u : unitInterval) (hu : 0<(u:ℝ) ∧ (u:ℝ)<1) :
    ContinuousOn (cutBranch e u) ({edgeMap source target e u}ᶜ : Set Graph) := by
  let y := edgeMap source target e u
  let U : Set Graph := {y}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_def.mpr
  intro V hV
  let T : Set (Raw Vertex Edge) := (selectFlag e) ⁻¹' {true}
  have cT : IsClopen T := (isClopen_discrete _).preimage (selectFlag e).continuous
  let W : Set (Raw Vertex Edge) :=
    (T ∩ (({a | clock a < (u:ℝ)} ∩ (clock ⁻¹' V)) ∪
           ({a | (u:ℝ) < clock a} ∩ ((fun a => clock a-1) ⁻¹' V)))) ∪
    (Tᶜ ∩ ((fun _ => (0:ℝ)) ⁻¹' V))
  have hW : IsOpen W := (cT.isOpen.inter
    (((isOpen_lt clock.continuous continuous_const).inter (hV.preimage clock.continuous)).union
    ((isOpen_lt continuous_const clock.continuous).inter (hV.preimage (clock.continuous.sub continuous_const))))).union
    (cT.isClosed.isOpen_compl.inter (hV.preimage continuous_const))
  have main : IsOpen (U ∩ cutBranch e u ⁻¹' V) := by
    apply (isQuotientMap_quotientMap source target).isOpen_preimage.mp
    have eq : (q ⁻¹' (U ∩ cutBranch e u ⁻¹' V)) = (q ⁻¹' U) ∩ W := by
      ext a
      change (q a ∈ U ∧ cutBranch e u (q a) ∈ V) ↔ q a ∈ U ∧ a ∈ W
      rw [cutBranch_raw e u hu]
      constructor <;> intro h <;> refine ⟨h.1,?_⟩
      all_goals
        have nh := h.1
        change q a ≠ edgeMap source target e u at nh
        rcases a with v | ⟨j,s⟩
        · simpa [W,T,selectFlag,rawB,clock] using h.2
        · by_cases je : j=e
          · subst j
            have su : (s:ℝ) ≠ (u:ℝ) := fun hs => nh (congrArg (edgeMap source target e) (Subtype.ext hs))
            rcases lt_or_gt_of_ne su with lt | gt
            · simpa [W,T,selectFlag,rawB,clock,lt,not_lt.mpr lt.le] using h.2
            · simpa [W,T,selectFlag,rawB,clock,gt,not_lt.mpr gt.le] using h.2
          · simpa [W,T,selectFlag,rawB,clock,je] using h.2
    change IsOpen (q ⁻¹' (U ∩ cutBranch e u ⁻¹' V))
    rw [eq]
    exact (hU.preimage (isQuotientMap_quotientMap source target).continuous).inter hW
  have pr := main.preimage (continuous_subtype_val : Continuous ((↑) : U → Graph))
  convert pr using 1
  ext x
  exact ⟨fun h => ⟨x.property,h⟩,fun h => h.2⟩
#print axioms cutBranch_continuousOn

private def clipEdge (e : Fin 2) : C(ℝ,Graph) :=
  (edgeMap source target e).comp ⟨Set.projIcc 0 1 (by norm_num),continuous_projIcc⟩
private theorem clipEdge_read (e : Fin 2) (s : unitInterval) : clipEdge e s = edgeMap source target e s := by
  change edgeMap source target e (Set.projIcc 0 1 (by norm_num) (s:ℝ)) = _
  rw [Set.projIcc_of_mem (by norm_num : (0:ℝ) ≤ 1) s.property]
private theorem edgeEndpoints (e : Fin 2) :
    edgeMap source target e 0 = graphBase ∧ edgeMap source target e 1 = graphBase :=
  ⟨edgeMap_zero source target e,edgeMap_one source target e⟩

/-- Three actual copies of the selected geometric edge with constant exterior tails.
    Periodicity is required only over the bounded range of the glued lift. -/
def tripleEdge (e : Fin 2) : C(ℝ,Graph) := by
  let c := clipEdge e
  have at0 : c 0 = graphBase := (clipEdge_read e 0).trans (edgeEndpoints e).1
  have at1 : c 1 = graphBase := (clipEdge_read e 1).trans (edgeEndpoints e).2
  let k : ℝ → Graph := fun r => if r≤1 then c r else c (r-1)
  have ck : Continuous k := by
    apply c.continuous.if_le (c.continuous.comp (continuous_id.sub continuous_const)) continuous_id continuous_const
    intro r hr
    change r=(1:ℝ) at hr
    subst r
    simpa using at1.trans at0.symm
  refine ⟨fun r => if r≤0 then c (r+1) else k r,?_⟩
  apply (c.continuous.comp (continuous_id.add continuous_const)).if_le ck continuous_id continuous_const
  intro r hr
  change r=(0:ℝ) at hr
  subst r
  simpa [k] using at1.trans at0.symm

theorem tripleEdge_middle (e : Fin 2) (s : unitInterval) :
    tripleEdge e (s:ℝ) = edgeMap source target e s := by
  change (if (s:ℝ)≤0 then clipEdge e ((s:ℝ)+1) else if (s:ℝ)≤1 then clipEdge e s else _) = _
  by_cases h : (s:ℝ) ≤ 0
  · have he : s=0 := Subtype.ext (le_antisymm h s.property.1)
    subst s
    change (if (0:ℝ) ≤ 0 then clipEdge e ((0:ℝ)+1) else _) = _
    rw [ite_eq_left le_rfl,zero_add]
    exact (clipEdge_read e 1).trans ((edgeEndpoints e).2.trans (edgeEndpoints e).1.symm)
  · rw [ite_eq_right h,ite_eq_left s.property.2,clipEdge_read]

theorem tripleEdge_lower (e : Fin 2) (s : unitInterval) :
    tripleEdge e ((s:ℝ)-1) = edgeMap source target e s := by
  change (if (s:ℝ)-1≤0 then clipEdge e (((s:ℝ)-1)+1) else _) = _
  rw [ite_eq_left (sub_nonpos.mpr s.property.2),sub_add_cancel,clipEdge_read]

theorem tripleEdge_upper (e : Fin 2) (s : unitInterval) :
    tripleEdge e ((s:ℝ)+1) = edgeMap source target e s := by
  change (if (s:ℝ)+1≤0 then _ else if (s:ℝ)+1≤1 then _ else clipEdge e (((s:ℝ)+1)-1)) = _
  by_cases hs : (s:ℝ)=0
  · have he : s=0 := Subtype.ext hs
    subst s
    change tripleEdge e ((0:ℝ)+1) = _
    rw [zero_add]
    exact (tripleEdge_middle e 1).trans ((edgeEndpoints e).2.trans (edgeEndpoints e).1.symm)
  · have hp : 0<(s:ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs)
    rw [ite_eq_right (by linarith),ite_eq_right (by linarith),add_sub_cancel_right,clipEdge_read]

theorem cutBranch_eval (e : Fin 2) (u : unitInterval) (hu : 0<(u:ℝ) ∧ (u:ℝ)<1) (z : Graph) :
    tripleEdge e (cutBranch e u z) = actualProjector e z ∧
    tripleEdge e (cutBranch e u z + 1) = actualProjector e z := by
  obtain ⟨a,rfl⟩ := qsurj z
  rcases a with v | ⟨j,s⟩
  · cases v
    have hv : actualProjector e graphBase = graphBase := by
      have h := actualProjector_edge e e 0
      rw [ite_eq_left rfl,(edgeEndpoints e).1] at h
      exact h
    change tripleEdge e (cutBranch e u graphBase) = _ ∧ tripleEdge e (cutBranch e u graphBase+1) = _
    rw [cutBranch_vertex e u hu,zero_add]
    change tripleEdge e 0 = actualProjector e graphBase ∧ tripleEdge e 1 = actualProjector e graphBase
    rw [hv]
    exact ⟨(tripleEdge_middle e 0).trans (edgeEndpoints e).1,(tripleEdge_middle e 1).trans (edgeEndpoints e).2⟩
  · change tripleEdge e (cutBranch e u (edgeMap source target j s)) = actualProjector e (edgeMap source target j s) ∧
      tripleEdge e (cutBranch e u (edgeMap source target j s)+1) = actualProjector e (edgeMap source target j s)
    rw [cutBranch_edge e j u s hu,actualProjector_edge]
    by_cases je : j=e
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl]
      by_cases ss : (s:ℝ)<u
      · rw [ite_eq_left ss]
        exact ⟨tripleEdge_middle e s,tripleEdge_upper e s⟩
      · rw [ite_eq_right ss,sub_add_cancel]
        exact ⟨tripleEdge_lower e s,tripleEdge_middle e s⟩
    · simp only [ite_eq_right je,zero_add]
      exact ⟨(tripleEdge_middle e 0).trans (edgeEndpoints e).1,(tripleEdge_middle e 1).trans (edgeEndpoints e).2⟩
#print axioms cutBranch_eval

/-- The two complementary oriented open arcs on the original parameter circle.
The arc running positive crossing → negative crossing is named high because
its two endpoint germs are on the high side of the genuine edge clock, not
because the whole intervening arc lies inside this edge. Reversing the
parameter interchanges the two crossing labels without changing the data. -/
structure SignedArcs {S : Type} [TopologicalSpace S] (f : C(S,Graph))
    (e : Fin 2) (u : unitInterval) where
  high : Set S
  low : Set S
  highOpen : IsOpen high
  lowOpen : IsOpen low
  disj : Disjoint high low
  off : ∀ x, f x ≠ edgeMap source target e u ↔ x∈high ∨ x∈low
  localClock : ∀ x, f x = edgeMap source target e u →
    ∃ (W : Set S) (s : S → unitInterval), IsOpen W ∧ x∈W ∧ ContinuousOn s W ∧
      (∀ y∈W, f y = edgeMap source target e (s y)) ∧
      (∀ y∈W, y∈high ↔ (u:ℝ)<s y) ∧
      (∀ y∈W, y∈low ↔ (s y:ℝ)<u)

/-- An actual two-flank sign certificate constructs a continuous real lift; no
degree, global winding, traversal word, abstract homology or lift is assumed. -/
theorem lift_of_signed_arcs {S : Type} [TopologicalSpace S] (f : C(S,Graph))
    (e : Fin 2) (u : unitInterval) (hu : 0<(u:ℝ) ∧ (u:ℝ)<1) (D : SignedArcs f e u) :
    ∃ a : C(S,ℝ), ∀ x, actualProjector e (f x) = tripleEdge e (a x) := by
  classical
  let b := fun x => cutBranch e u (f x)
  let a := fun x => if x∈D.high then b x+1 else if x∈D.low then b x else (u:ℝ)
  have bc {x : S} (hx : f x ≠ edgeMap source target e u) : ContinuousAt b x :=
    (((cutBranch_continuousOn e u hu).continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).comp
      f.continuous.continuousAt)
  have ac : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hh : x∈D.high
    · have eq : a =ᶠ[nhds x] (fun z => b z+1) := by
        filter_upwards [D.highOpen.mem_nhds hh] with z hz
        simp [a,hz]
      exact ((bc ((D.off x).mpr (.inl hh))).add continuousAt_const).congr_of_eventuallyEq eq
    by_cases hl : x∈D.low
    · have eq : a =ᶠ[nhds x] b := by
        filter_upwards [D.lowOpen.mem_nhds hl] with z hz
        have hz' : z∉D.high := fun h => Set.disjoint_left.mp D.disj h hz
        simp [a,hz,hz']
      exact (bc ((D.off x).mpr (.inr hl))).congr_of_eventuallyEq eq
    have atCut : f x = edgeMap source target e u := by
      by_contra n
      exact ((D.off x).mp n).elim hh hl
    obtain ⟨W,s,ow,xW,cs,pw,hi,lo⟩ := D.localClock x atCut
    have eq : a =ᶠ[nhds x] (fun z => (s z:ℝ)) := by
      filter_upwards [ow.mem_nhds xW] with z hz
      by_cases h : z∈D.high
      · have hs := (hi z hz).mp h
        simp only [a,ite_eq_left h,b,pw z hz,cutBranch_edge e e u (s z) hu,ite_true,
          ite_eq_right (not_lt.mpr hs.le),sub_add_cancel]
      by_cases l : z∈D.low
      · have hs := (lo z hz).mp l
        simp only [a,ite_eq_right h,ite_eq_left l,b,pw z hz,cutBranch_edge e e u (s z) hu,
          ite_true,ite_eq_left hs]
      have hs : (u:ℝ) = s z := le_antisymm (not_lt.mp (fun k => l ((lo z hz).mpr k)))
        (not_lt.mp (fun k => h ((hi z hz).mpr k)))
      simp [a,h,l,hs]
    exact (continuous_subtype_val.continuousAt.comp (cs.continuousAt (ow.mem_nhds xW))).congr_of_eventuallyEq eq
  refine ⟨⟨a,ac⟩,?_⟩
  intro x
  change actualProjector e (f x) = tripleEdge e (a x)
  by_cases h : x∈D.high
  · simpa [a,b,h] using (cutBranch_eval e u hu (f x)).2.symm
  by_cases l : x∈D.low
  · simpa [a,b,h,l] using (cutBranch_eval e u hu (f x)).1.symm
  have atCut : f x = edgeMap source target e u := by
    by_contra n
    exact ((D.off x).mp n).elim h l
  simp only [a,ite_eq_right h,ite_eq_right l,atCut,actualProjector_edge,ite_true,tripleEdge_middle]

theorem actualGraphLoopZero_of_signed_arcs {S : Type} [TopologicalSpace S] {base : S}
    (f : C(S,Graph)) (p : Path base base) (u : Fin 2 → unitInterval)
    (hu : ∀ e, 0<(u e:ℝ) ∧ (u e:ℝ)<1) (D : ∀ e, SignedArcs f e (u e)) :
    loopClassZ (p.map f.continuous) = 0 := by
  apply actualGraphLoopZeroOfRealLifts
  intro e
  obtain ⟨a,h⟩ := lift_of_signed_arcs f e (u e) (hu e) (D e)
  exact ⟨a base,p.map a.continuous,tripleEdge e,fun t => h (p t)⟩
#print axioms lift_of_signed_arcs
#print axioms actualGraphLoopZero_of_signed_arcs


/-- Pull back the finalized parameter's signed calculation to the literal
original positive-loop source using any continuous reparametrization.
An orientation decision about that map is unnecessary. -/
theorem actualGraphLoopZero_of_reparam_signed_arcs {S T : Type} [TopologicalSpace S]
    [TopologicalSpace T] {base : T} (g : C(T,S)) (f : C(S,Graph)) (p : Path base base)
    (u : Fin 2 → unitInterval) (hu : ∀ e, 0<(u e:ℝ) ∧ (u e:ℝ)<1)
    (D : ∀ e, SignedArcs f e (u e)) :
    loopClassZ (p.map (f.comp g).continuous) = 0 := by
  apply actualGraphLoopZeroOfRealLifts
  intro e
  obtain ⟨a,h⟩ := lift_of_signed_arcs f e (u e) (hu e) (D e)
  exact ⟨a (g base),p.map (a.comp g).continuous,tripleEdge e,fun t => h (g (p t))⟩
#print axioms actualGraphLoopZero_of_reparam_signed_arcs
end CT01ActualBouquetSignedCutLift
