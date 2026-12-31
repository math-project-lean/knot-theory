import KnotHolonomy.Topology.FiniteMultigraphTreeCover
import KnotHolonomy.Topology.DisconnectedVanKampen
import Mathlib.GroupTheory.FreeGroup.Basic

/-! Actual arbitrary-intersection groupoid descent for the original finite
endpoint quotient. Native multiplication is p*q=q.trans p. The endpoint gauge
is 1 on LEFT and r(e) on RIGHT; the generator follows LEFT to RIGHT. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped unitInterval

namespace KnotHolonomy.Topology.FiniteMultigraphPi1
open FiniteMultigraphRealization FiniteMultigraphTreeCover
open BasedVanKampen BasedGroupoidTransport
open DisconnectedVanKampen (pathArrow mappedPath)
attribute [local instance] Classical.propDecidable uliftCategory

universe u
variable {V E : Type u} (src dst : E → V) (T : SpanningTree src dst)
  [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

abbrev Space := Realization src dst
abbrev Upper := CutTreeSet src dst T
abbrev Middle := MiddleSet src dst T
abbrev Intersection := ↥(CutTreeSet src dst T ∩ MiddleSet src dst T)

variable (r : V)
def basePoint : Space src dst := vertexMap src dst r
def baseUpper : Upper src dst T := treeIntoCut src dst T (treeRoot src dst T r)
abbrev leftFunctor := FundamentalGroupoid.map (leftMap (Upper src dst T) (Middle src dst T))
abbrev rightFunctor := FundamentalGroupoid.map (rightMap (Upper src dst T) (Middle src dst T))
abbrev upperFunctor := FundamentalGroupoid.map (ambientMap (Upper src dst T))
abbrev middleFunctor := FundamentalGroupoid.map (ambientMap (Middle src dst T))

def generatorClass (e : NonTreeEdge src dst T) : FundamentalGroup (Space src dst) (basePoint src dst r) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (generatorLoop src dst T r e))

def leftIntersection (e : NonTreeEdge src dst T) : Intersection src dst T :=
  ⟨leftGate src dst T e, leftGate_mem_intersection src dst T e⟩
def rightIntersection (e : NonTreeEdge src dst T) : Intersection src dst T :=
  ⟨rightGate src dst T e, rightGate_mem_intersection src dst T e⟩

private theorem intersectionHomeomorph_map (p : NonTreeEdge src dst T × ArmParameter) :
    intersectionHomeomorph src dst T (intersectionMap src dst T p) = p :=
  (intersectionHomeomorph src dst T).apply_symm_apply p

private def upperMapArrow {x y : FundamentalGroupoid (Upper src dst T)} (f : x ⟶ y) :
    FundamentalGroupoid.mk (x.as.val : Space src dst) ⟶ FundamentalGroupoid.mk (y.as.val : Space src dst) :=
  (upperFunctor src dst T).map (X := x) (Y := y) f

private def middleMapArrow {x y : FundamentalGroupoid (Middle src dst T)} (f : x ⟶ y) :
    FundamentalGroupoid.mk (x.as.val : Space src dst) ⟶ FundamentalGroupoid.mk (y.as.val : Space src dst) :=
  (middleFunctor src dst T).map (X := x) (Y := y) f
private theorem leftIntersection_label (e : NonTreeEdge src dst T) :
    intersectionLabel src dst T (leftIntersection src dst T e) = (e, ArmSide.left) := by
  let p : NonTreeEdge src dst T × ArmParameter := (e, Sum.inl ⟨1 / 3, by norm_num, by norm_num⟩)
  have hp : intersectionMap src dst T p = leftIntersection src dst T e := rfl
  rw [← hp]
  change ((intersectionHomeomorph src dst T (intersectionMap src dst T p)).1,
    armSideMap (intersectionHomeomorph src dst T (intersectionMap src dst T p)).2) = _
  rw [intersectionHomeomorph_map]
  rfl

private theorem rightIntersection_label (e : NonTreeEdge src dst T) :
    intersectionLabel src dst T (rightIntersection src dst T e) = (e, ArmSide.right) := by
  let p : NonTreeEdge src dst T × ArmParameter := (e, Sum.inr ⟨2 / 3, by norm_num, by norm_num⟩)
  have hp : intersectionMap src dst T p = rightIntersection src dst T e := rfl
  rw [← hp]
  change ((intersectionHomeomorph src dst T (intersectionMap src dst T p)).1,
    armSideMap (intersectionHomeomorph src dst T (intersectionMap src dst T p)).2) = _
  rw [intersectionHomeomorph_map]
  rfl

private theorem middleLeft_label (e : NonTreeEdge src dst T) :
    middleLabel src dst T (rightMap (Upper src dst T) (Middle src dst T) (leftIntersection src dst T e)) = e := by
  let p : NonTreeEdge src dst T × Set.Ioo (1 / 4 : ℝ) (3 / 4) := (e, ⟨1 / 3, by norm_num, by norm_num⟩)
  have hp : middleMap src dst T p = rightMap (Upper src dst T) (Middle src dst T) (leftIntersection src dst T e) := rfl
  rw [← hp]
  change (middleHomeomorph src dst T (middleMap src dst T p)).1 = e
  rw [middleHomeomorph_middleMap]

private theorem middleRight_label (e : NonTreeEdge src dst T) :
    middleLabel src dst T (rightMap (Upper src dst T) (Middle src dst T) (rightIntersection src dst T e)) = e := by
  let p : NonTreeEdge src dst T × Set.Ioo (1 / 4 : ℝ) (3 / 4) := (e, ⟨2 / 3, by norm_num, by norm_num⟩)
  have hp : middleMap src dst T p = rightMap (Upper src dst T) (Middle src dst T) (rightIntersection src dst T e) := rfl
  rw [← hp]
  change (middleHomeomorph src dst T (middleMap src dst T p)).1 = e
  rw [middleHomeomorph_middleMap]

private theorem upper_arrow_eq (r : V) {x y : FundamentalGroupoid (Upper src dst T)} (f g : x ⟶ y) : f = g := by
  let : ContractibleSpace (Upper src dst T) := cutTree_contractible src dst T r
  let : SimplyConnectedSpace (Upper src dst T) := SimplyConnectedSpace.ofContractible _
  exact @Subsingleton.elim (Path.Homotopic.Quotient x.as y.as) inferInstance f g

private theorem path_mem_middleFiber {x y : Middle src dst T} (p : Path x y) (t : I) :
    p t ∈ MiddleFiber src dst T (middleLabel src dst T x) := by
  have h := (inferInstance : PreconnectedSpace I).constant
    ((middleLabel src dst T).continuous.comp p.continuous) (x := t) (y := 0)
  simpa [MiddleFiber] using h

private def pathInMiddleFiber {x y : Middle src dst T} (p : Path x y) :
    Path (⟨x, rfl⟩ : MiddleFiber src dst T (middleLabel src dst T x))
      (⟨y, (middle_path_label src dst T p).symm⟩ : MiddleFiber src dst T (middleLabel src dst T x)) where
  toFun t := ⟨p t, path_mem_middleFiber src dst T p t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private theorem middle_paths_homotopic {x y : Middle src dst T} (p q : Path x y) : p.Homotopic q := by
  let : ContractibleSpace (MiddleFiber src dst T (middleLabel src dst T x)) := middleFiber_contractible src dst T _
  let : SimplyConnectedSpace (MiddleFiber src dst T (middleLabel src dst T x)) := SimplyConnectedSpace.ofContractible _
  have h := (SimplyConnectedSpace.paths_homotopic (pathInMiddleFiber src dst T p)
    (pathInMiddleFiber src dst T q)).map (show C(MiddleFiber src dst T (middleLabel src dst T x), Middle src dst T) from
      ⟨Subtype.val, continuous_subtype_val⟩)
  have hp : (pathInMiddleFiber src dst T p).map continuous_subtype_val = p := by ext t; rfl
  have hq : (pathInMiddleFiber src dst T q).map continuous_subtype_val = q := by ext t; rfl
  rw [hp, hq] at h
  exact h

private theorem middle_arrow_eq {x y : FundamentalGroupoid (Middle src dst T)} (f g : x ⟶ y) : f = g := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep f
  obtain ⟨q, rfl⟩ := Quotient.exists_rep g
  exact Quotient.sound (middle_paths_homotopic src dst T p q)

variable (G : Type u) [Group G]

def constantFunctor : FundamentalGroupoid (Upper src dst T) ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map _ := 1
  map_id _ := rfl
  map_comp _ _ := (one_mul (1 : G)).symm

def endpointFunctor (a : FundamentalGroupoid (Middle src dst T) → G) :
    FundamentalGroupoid (Middle src dst T) ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {x y} _ := a y * (a x)⁻¹
  map_id _ := mul_inv_cancel _
  map_comp {x y z} _ _ := by
    change a z * (a x)⁻¹ = (a z * (a y)⁻¹) * (a y * (a x)⁻¹)
    simp [mul_assoc]

def gauge (values : NonTreeEdge src dst T → G) (x : FundamentalGroupoid (Middle src dst T)) : G :=
  if hx : x.as.val ∈ Upper src dst T then
    match (intersectionLabel src dst T (⟨x.as.val, hx, x.as.property⟩ : Intersection src dst T)).2 with
    | .left => 1
    | .right => values (middleLabel src dst T x.as)
  else 1

private theorem gauge_intersection (values : NonTreeEdge src dst T → G) (x : Intersection src dst T) :
    gauge src dst T G values ((rightFunctor src dst T).obj (FundamentalGroupoid.mk x)) =
      match (intersectionLabel src dst T x).2 with
      | .left => 1
      | .right => values (middleLabel src dst T (rightMap (Upper src dst T) (Middle src dst T) x)) := by
  unfold gauge
  change (if hx : x.val ∈ Upper src dst T then
    match (intersectionLabel src dst T (⟨x.val, hx, x.property.2⟩ : Intersection src dst T)).2 with
    | .left => 1
    | .right => values (middleLabel src dst T (rightMap (Upper src dst T) (Middle src dst T) x))
    else 1) = _
  rw [dite_eq_left x.property.1]
private theorem intersection_middleLabel (x : Intersection src dst T) :
    middleLabel src dst T (rightMap (Upper src dst T) (Middle src dst T) x) =
      (intersectionLabel src dst T x).1 := by
  rcases (intersectionMap_bijective src dst T).2 x with ⟨⟨e, t | t⟩, rfl⟩
  · change (middleHomeomorph src dst T ((rightMap (Upper src dst T) (Middle src dst T)) _)).1 =
      (intersectionHomeomorph src dst T (intersectionMap src dst T (e, Sum.inl t))).1
    rw [intersectionHomeomorph_map]
    have hp : rightMap (Upper src dst T) (Middle src dst T) (intersectionMap src dst T (e, Sum.inl t)) =
      middleMap src dst T (e, ⟨t.val, t.property.1, t.property.2.trans_le (by norm_num)⟩) := rfl
    rw [hp, middleHomeomorph_middleMap]
  · change (middleHomeomorph src dst T ((rightMap (Upper src dst T) (Middle src dst T)) _)).1 =
      (intersectionHomeomorph src dst T (intersectionMap src dst T (e, Sum.inr t))).1
    rw [intersectionHomeomorph_map]
    have hp : rightMap (Upper src dst T) (Middle src dst T) (intersectionMap src dst T (e, Sum.inr t)) =
      middleMap src dst T (e, ⟨t.val, (by norm_num : (1 / 4 : ℝ) ≤ 3 / 5).trans_lt t.property.1, t.property.2⟩) := rfl
    rw [hp, middleHomeomorph_middleMap]

theorem functors_agree (values : NonTreeEdge src dst T → G) :
    leftFunctor src dst T ⋙ constantFunctor src dst T G =
      rightFunctor src dst T ⋙ endpointFunctor src dst T G (gauge src dst T G values) := by
  apply Functor.hext (F := leftFunctor src dst T ⋙ constantFunctor src dst T G)
    (G := rightFunctor src dst T ⋙ endpointFunctor src dst T G (gauge src dst T G values)) (fun _ => rfl)
  intro x y f
  apply heq_of_eq
  change (1 : G) = gauge src dst T G values ((rightFunctor src dst T).obj y) *
    (gauge src dst T G values ((rightFunctor src dst T).obj x))⁻¹
  have h := intersection_groupoid_label src dst T f
  rw [gauge_intersection, gauge_intersection, intersection_middleLabel, intersection_middleLabel, h]
  cases (intersectionLabel src dst T y.as).2 <;> simp


/-! Actual based U accesses and each W component's LEFT reference. -/
def upperLeftArrow (e : NonTreeEdge src dst T) : FundamentalGroupoid.mk (baseUpper src dst T r) ⟶
    (leftFunctor src dst T).obj (FundamentalGroupoid.mk (leftIntersection src dst T e)) :=
  pathArrow (leftGateAccess src dst T r e)

def upperRightArrow (e : NonTreeEdge src dst T) : FundamentalGroupoid.mk (baseUpper src dst T r) ⟶
    (leftFunctor src dst T).obj (FundamentalGroupoid.mk (rightIntersection src dst T e)) :=
  pathArrow (rightGateAccess src dst T r e)

def middleGateArrow (e : NonTreeEdge src dst T) :
    (rightFunctor src dst T).obj (FundamentalGroupoid.mk (leftIntersection src dst T e)) ⟶
    (rightFunctor src dst T).obj (FundamentalGroupoid.mk (rightIntersection src dst T e)) :=
  pathArrow (middlePassInMiddle src dst T e)

set_option backward.isDefEq.respectTransparency false in
def coverGenerator (e : NonTreeEdge src dst T) : FundamentalGroup (Space src dst) (basePoint src dst r) :=
  upperMapArrow src dst T (x := FundamentalGroupoid.mk (baseUpper src dst T r))
    (y := (leftFunctor src dst T).obj (FundamentalGroupoid.mk (leftIntersection src dst T e))) (upperLeftArrow src dst T r e) ≫
    middleMapArrow src dst T
      (x := (rightFunctor src dst T).obj (FundamentalGroupoid.mk (leftIntersection src dst T e)))
      (y := (rightFunctor src dst T).obj (FundamentalGroupoid.mk (rightIntersection src dst T e))) (middleGateArrow src dst T e) ≫
      inv (upperMapArrow src dst T (x := FundamentalGroupoid.mk (baseUpper src dst T r))
        (y := (leftFunctor src dst T).obj (FundamentalGroupoid.mk (rightIntersection src dst T e))) (upperRightArrow src dst T r e))

set_option backward.isDefEq.respectTransparency false in
theorem coverGenerator_eq_generatorClass (e : NonTreeEdge src dst T) :
    coverGenerator src dst T r e = generatorClass src dst T r e := by
  unfold coverGenerator
  rw [← Groupoid.inv_eq_inv]
  change ((Path.Homotopic.Quotient.mk (leftGateAccess src dst T r e)).map (ambientMap (Upper src dst T))).trans
    (((Path.Homotopic.Quotient.mk (middlePassInMiddle src dst T e)).map (ambientMap (Middle src dst T))).trans
      ((Path.Homotopic.Quotient.mk (rightGateAccess src dst T r e)).map (ambientMap (Upper src dst T))).symm) =
        Path.Homotopic.Quotient.mk (generatorLoop src dst T r e)
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  exact Quotient.sound (coverGeneratorLoop_homotopic src dst T r e)
def upperWhisker (x : FundamentalGroupoid (Upper src dst T)) :
    FundamentalGroupoid.mk (baseUpper src dst T r) ⟶ x := by
  let : ContractibleSpace (Upper src dst T) := cutTree_contractible src dst T r
  exact chosenWhisker (baseUpper src dst T r) x

@[simp] theorem upperWhisker_base : upperWhisker src dst T r (FundamentalGroupoid.mk (baseUpper src dst T r)) = 𝟙 _ := by
  simp [upperWhisker]

private theorem middleLeft_mem_fiber (e : NonTreeEdge src dst T) :
    rightMap (Upper src dst T) (Middle src dst T) (leftIntersection src dst T e) ∈ MiddleFiber src dst T e :=
  middleLeft_label src dst T e

def middleReferenceArrow (e : NonTreeEdge src dst T) (x : FundamentalGroupoid (Middle src dst T))
    (hx : middleLabel src dst T x.as = e) :
    (rightFunctor src dst T).obj (FundamentalGroupoid.mk (leftIntersection src dst T e)) ⟶ x := by
  let : ContractibleSpace (MiddleFiber src dst T e) := middleFiber_contractible src dst T e
  exact pathArrow ((PathConnectedSpace.somePath
    (⟨rightMap (Upper src dst T) (Middle src dst T) (leftIntersection src dst T e), middleLeft_mem_fiber src dst T e⟩ : MiddleFiber src dst T e)
    (⟨x.as, hx⟩ : MiddleFiber src dst T e)).map continuous_subtype_val)

set_option backward.isDefEq.respectTransparency false in
def referenceWhiskerOfLabel (e : NonTreeEdge src dst T) (x : FundamentalGroupoid (Middle src dst T))
    (hx : middleLabel src dst T x.as = e) : FundamentalGroupoid.mk (basePoint src dst r) ⟶
      (middleFunctor src dst T).obj x :=
  upperMapArrow src dst T (x := FundamentalGroupoid.mk (baseUpper src dst T r))
    (y := (leftFunctor src dst T).obj (FundamentalGroupoid.mk (leftIntersection src dst T e))) (upperLeftArrow src dst T r e) ≫
    middleMapArrow src dst T
      (x := (rightFunctor src dst T).obj (FundamentalGroupoid.mk (leftIntersection src dst T e)))
      (y := x) (middleReferenceArrow src dst T e x hx)

def referenceWhisker (x : FundamentalGroupoid (Middle src dst T)) :
    FundamentalGroupoid.mk (basePoint src dst r) ⟶ (middleFunctor src dst T).obj x :=
  referenceWhiskerOfLabel src dst T r (middleLabel src dst T x.as) x rfl

private theorem referenceWhisker_as (e : NonTreeEdge src dst T) (x : FundamentalGroupoid (Middle src dst T))
    (hx : middleLabel src dst T x.as = e) :
    referenceWhisker src dst T r x = referenceWhiskerOfLabel src dst T r e x hx := by
  subst e
  rfl

private theorem outside_upper_mem_middle (x : Space src dst) (hx : x ∉ Upper src dst T) : x ∈ Middle src dst T :=
  (show x ∈ Upper src dst T ∪ Middle src dst T from (cut_middle_cover src dst T).symm ▸ Set.mem_univ x).resolve_left hx

def ambientWhisker (x : FundamentalGroupoid (Space src dst)) :
    FundamentalGroupoid.mk (basePoint src dst r) ⟶ x :=
  if hx : x.as ∈ Upper src dst T then upperMapArrow src dst T
    (upperWhisker src dst T r (FundamentalGroupoid.mk (⟨x.as, hx⟩ : Upper src dst T)))
  else referenceWhisker src dst T r
    (FundamentalGroupoid.mk (⟨x.as, outside_upper_mem_middle src dst T x.as hx⟩ : Middle src dst T))

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem ambientWhisker_base : ambientWhisker src dst T r (FundamentalGroupoid.mk (basePoint src dst r)) = 𝟙 _ := by
  unfold ambientWhisker basePoint
  rw [dite_eq_left (vertex_mem_cut src dst T r)]
  change upperMapArrow src dst T (x := FundamentalGroupoid.mk (baseUpper src dst T r))
    (y := FundamentalGroupoid.mk (baseUpper src dst T r))
    (upperWhisker src dst T r (FundamentalGroupoid.mk (baseUpper src dst T r))) = _
  rw [upperWhisker_base]
  exact (upperFunctor src dst T).map_id _
set_option backward.isDefEq.respectTransparency false in
theorem ambientWhisker_upper (x : FundamentalGroupoid (Upper src dst T)) :
    ambientWhisker src dst T r ((upperFunctor src dst T).obj x) =
      (upperFunctor src dst T).map (upperWhisker src dst T r x) := by
  unfold ambientWhisker
  rw [dite_eq_left (show ((upperFunctor src dst T).obj x).as ∈ Upper src dst T from x.as.property)]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem ambientWhisker_middle_outside (x : FundamentalGroupoid (Middle src dst T)) (hx : x.as.val ∉ Upper src dst T) :
    ambientWhisker src dst T r ((middleFunctor src dst T).obj x) = referenceWhisker src dst T r x := by
  unfold ambientWhisker
  rw [dite_eq_right (show ((middleFunctor src dst T).obj x).as ∉ Upper src dst T from hx)]
  rfl

def lowerLoop (x : FundamentalGroupoid (Middle src dst T)) : FundamentalGroup (Space src dst) (basePoint src dst r) :=
  ambientWhisker src dst T r ((middleFunctor src dst T).obj x) ≫ inv (referenceWhisker src dst T r x)

theorem lowerLoop_outside (x : FundamentalGroupoid (Middle src dst T)) (hx : x.as.val ∉ Upper src dst T) :
    lowerLoop src dst T r x = 1 := by
  unfold lowerLoop
  rw [ambientWhisker_middle_outside src dst T r x hx]
  exact CategoryTheory.IsIso.hom_inv_id _

private theorem ambient_intersection_arrow {x y : FundamentalGroupoid (Intersection src dst T)} (f : x ⟶ y) :
    (upperFunctor src dst T).map ((leftFunctor src dst T).map f) =
      (middleFunctor src dst T).map ((rightFunctor src dst T).map f) := by
  change (f.map (leftMap (Upper src dst T) (Middle src dst T))).map (ambientMap (Upper src dst T)) =
    (f.map (rightMap (Upper src dst T) (Middle src dst T))).map (ambientMap (Middle src dst T))
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem referenceWhisker_arrow {x y : FundamentalGroupoid (Middle src dst T)} (f : x ⟶ y) :
    referenceWhisker src dst T r x ≫ (middleFunctor src dst T).map (X := x) (Y := y) f = referenceWhisker src dst T r y := by
  let e := middleLabel src dst T x.as
  have hx : middleLabel src dst T x.as = e := rfl
  have hy : middleLabel src dst T y.as = e := (middle_groupoid_label src dst T f).symm
  rw [referenceWhisker_as src dst T r e x hx, referenceWhisker_as src dst T r e y hy]
  have h : middleReferenceArrow src dst T e x hx ≫ f = middleReferenceArrow src dst T e y hy :=
    middle_arrow_eq src dst T _ _
  simp only [referenceWhiskerOfLabel, upperMapArrow, middleMapArrow, Category.assoc, ← Functor.map_comp]
  rw [h]

set_option backward.isDefEq.respectTransparency false in
private theorem lower_whisker_formula {x y : FundamentalGroupoid (Middle src dst T)} (f : x ⟶ y) :
    ambientWhisker src dst T r ((middleFunctor src dst T).obj x) ≫ (middleFunctor src dst T).map (X := x) (Y := y) f ≫
      inv (ambientWhisker src dst T r ((middleFunctor src dst T).obj y)) =
        lowerLoop src dst T r x ≫ inv (lowerLoop src dst T r y) := by
  have hf : (middleFunctor src dst T).map (X := x) (Y := y) f =
      inv (referenceWhisker src dst T r x) ≫ referenceWhisker src dst T r y := by
    rw [← referenceWhisker_arrow src dst T r f]
    simp [Category.assoc]
  rw [hf]
  simp [lowerLoop, Category.assoc]

private def intersectionAnchor (i : NonTreeEdge src dst T × ArmSide) : Intersection src dst T :=
  match i.2 with | .left => leftIntersection src dst T i.1 | .right => rightIntersection src dst T i.1

private theorem intersectionAnchor_label (i : NonTreeEdge src dst T × ArmSide) :
    intersectionLabel src dst T (intersectionAnchor src dst T i) = i := by
  rcases i with ⟨e, side⟩
  cases side
  · exact leftIntersection_label src dst T e
  · exact rightIntersection_label src dst T e

private def componentArrow (i : NonTreeEdge src dst T × ArmSide) (x : FundamentalGroupoid (Intersection src dst T))
    (hx : intersectionLabel src dst T x.as = i) : FundamentalGroupoid.mk (intersectionAnchor src dst T i) ⟶ x := by
  let : ContractibleSpace (IntersectionFiber src dst T i) := intersectionFiber_contractible src dst T i
  exact pathArrow ((PathConnectedSpace.somePath
    (⟨intersectionAnchor src dst T i, intersectionAnchor_label src dst T i⟩ : IntersectionFiber src dst T i)
    (⟨x.as, hx⟩ : IntersectionFiber src dst T i)).map continuous_subtype_val)

/-! Same-ARM actual traces identify the normalized endpoint loops. -/
set_option backward.isDefEq.respectTransparency false in
private theorem lowerLoop_left (e : NonTreeEdge src dst T) (x : FundamentalGroupoid (Intersection src dst T))
    (hx : intersectionLabel src dst T x.as = (e, ArmSide.left)) :
    lowerLoop src dst T r ((rightFunctor src dst T).obj x) = 1 := by
  let q := componentArrow src dst T (e, ArmSide.left) x hx
  have hm : middleLabel src dst T ((rightFunctor src dst T).obj x).as = e :=
    (intersection_middleLabel src dst T x.as).trans (congrArg Prod.fst hx)
  have hu : upperWhisker src dst T r ((leftFunctor src dst T).obj x) =
      upperLeftArrow src dst T r e ≫ (leftFunctor src dst T).map
        (X := FundamentalGroupoid.mk (leftIntersection src dst T e)) (Y := x) q :=
    upper_arrow_eq src dst T r _ _
  have hw : middleReferenceArrow src dst T e ((rightFunctor src dst T).obj x) hm =
      (rightFunctor src dst T).map (X := FundamentalGroupoid.mk (leftIntersection src dst T e)) (Y := x) q :=
    middle_arrow_eq src dst T _ _
  change ambientWhisker src dst T r ((upperFunctor src dst T).obj ((leftFunctor src dst T).obj x)) ≫
    inv (referenceWhisker src dst T r ((rightFunctor src dst T).obj x)) = _
  rw [ambientWhisker_upper, hu, referenceWhisker_as src dst T r e ((rightFunctor src dst T).obj x) hm]
  simp only [referenceWhiskerOfLabel, upperMapArrow, middleMapArrow, hw, Functor.map_comp]
  rw [ambient_intersection_arrow src dst T q]
  simp [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem lowerLoop_right (e : NonTreeEdge src dst T) (x : FundamentalGroupoid (Intersection src dst T))
    (hx : intersectionLabel src dst T x.as = (e, ArmSide.right)) :
    lowerLoop src dst T r ((rightFunctor src dst T).obj x) = (generatorClass src dst T r e)⁻¹ := by
  let q := componentArrow src dst T (e, ArmSide.right) x hx
  have hm : middleLabel src dst T ((rightFunctor src dst T).obj x).as = e :=
    (intersection_middleLabel src dst T x.as).trans (congrArg Prod.fst hx)
  have hu : upperWhisker src dst T r ((leftFunctor src dst T).obj x) =
      upperRightArrow src dst T r e ≫ (leftFunctor src dst T).map
        (X := FundamentalGroupoid.mk (rightIntersection src dst T e)) (Y := x) q :=
    upper_arrow_eq src dst T r _ _
  have hw : middleReferenceArrow src dst T e ((rightFunctor src dst T).obj x) hm =
      middleGateArrow src dst T e ≫ (rightFunctor src dst T).map
        (X := FundamentalGroupoid.mk (rightIntersection src dst T e)) (Y := x) q :=
    middle_arrow_eq src dst T _ _
  change ambientWhisker src dst T r ((upperFunctor src dst T).obj ((leftFunctor src dst T).obj x)) ≫
    inv (referenceWhisker src dst T r ((rightFunctor src dst T).obj x)) = _
  rw [ambientWhisker_upper, hu, referenceWhisker_as src dst T r e ((rightFunctor src dst T).obj x) hm]
  rw [← coverGenerator_eq_generatorClass]
  change _ = Groupoid.inv (coverGenerator src dst T r e)
  rw [Groupoid.inv_eq_inv]
  simp only [referenceWhiskerOfLabel, upperMapArrow, middleMapArrow, hw, Functor.map_comp]
  rw [ambient_intersection_arrow src dst T q]
  simp [coverGenerator, upperMapArrow, middleMapArrow, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem gauge_from_generators (values : NonTreeEdge src dst T → G)
    (k : FundamentalGroup (Space src dst) (basePoint src dst r) →* G)
    (hk : ∀ e, k (generatorClass src dst T r e) = values e) (x : FundamentalGroupoid (Middle src dst T)) :
    gauge src dst T G values x = (k (lowerLoop src dst T r x))⁻¹ := by
  by_cases hx : x.as.val ∈ Upper src dst T
  · let z : Intersection src dst T := ⟨x.as.val, hx, x.as.property⟩
    change gauge src dst T G values ((rightFunctor src dst T).obj (FundamentalGroupoid.mk z)) =
      (k (lowerLoop src dst T r ((rightFunctor src dst T).obj (FundamentalGroupoid.mk z))))⁻¹
    have hm := intersection_middleLabel src dst T z
    rw [gauge_intersection src dst T G values z, hm]
    rcases h : intersectionLabel src dst T z with ⟨e, side⟩
    cases side
    · have hl := lowerLoop_left src dst T r e (FundamentalGroupoid.mk z) h
      rw [hl, k.map_one, inv_one]
    · have hl := lowerLoop_right src dst T r e (FundamentalGroupoid.mk z) h
      rw [hl, k.map_inv, hk, inv_inv]
  · rw [lowerLoop_outside src dst T r x hx]
    simp only [gauge, dite_eq_right hx, k.map_one, inv_one]
/-! Every actual based hom has its normalized restrictions fixed by generator values. -/
set_option backward.isDefEq.respectTransparency false in
theorem normalized_upper (k : FundamentalGroup (Space src dst) (basePoint src dst r) →* G) :
    upperFunctor src dst T ⋙ transportFunctor (FundamentalGroupoid.mk (basePoint src dst r))
      (ambientWhisker src dst T r) k = constantFunctor src dst T G := by
  apply Functor.hext (F := upperFunctor src dst T ⋙ transportFunctor
    (FundamentalGroupoid.mk (basePoint src dst r)) (ambientWhisker src dst T r) k)
    (G := constantFunctor src dst T G) (fun _ => rfl)
  intro x y f
  apply heq_of_eq
  change k (ambientWhisker src dst T r ((upperFunctor src dst T).obj x) ≫
    (upperFunctor src dst T).map (X := x) (Y := y) f ≫
      inv (ambientWhisker src dst T r ((upperFunctor src dst T).obj y))) = 1
  rw [ambientWhisker_upper, ambientWhisker_upper]
  have hu : upperWhisker src dst T r x ≫ f ≫ inv (upperWhisker src dst T r y) = 𝟙 _ :=
    upper_arrow_eq src dst T r _ _
  have he : (upperFunctor src dst T).map (upperWhisker src dst T r x) ≫
      (upperFunctor src dst T).map (X := x) (Y := y) f ≫
      inv ((upperFunctor src dst T).map (upperWhisker src dst T r y)) =
      (upperFunctor src dst T).map (upperWhisker src dst T r x ≫ f ≫ inv (upperWhisker src dst T r y)) := by
    simp only [Functor.map_comp, Functor.map_inv]
  rw [he, hu, (upperFunctor src dst T).map_id]
  exact k.map_one

set_option backward.isDefEq.respectTransparency false in
theorem normalized_middle (values : NonTreeEdge src dst T → G)
    (k : FundamentalGroup (Space src dst) (basePoint src dst r) →* G)
    (hk : ∀ e, k (generatorClass src dst T r e) = values e) :
    middleFunctor src dst T ⋙ transportFunctor (FundamentalGroupoid.mk (basePoint src dst r))
      (ambientWhisker src dst T r) k = endpointFunctor src dst T G (gauge src dst T G values) := by
  apply Functor.hext (F := middleFunctor src dst T ⋙ transportFunctor
    (FundamentalGroupoid.mk (basePoint src dst r)) (ambientWhisker src dst T r) k)
    (G := endpointFunctor src dst T G (gauge src dst T G values)) (fun _ => rfl)
  intro x y f
  apply heq_of_eq
  change k (ambientWhisker src dst T r ((middleFunctor src dst T).obj x) ≫
    (middleFunctor src dst T).map (X := x) (Y := y) f ≫
      inv (ambientWhisker src dst T r ((middleFunctor src dst T).obj y))) =
        gauge src dst T G values y * (gauge src dst T G values x)⁻¹
  rw [lower_whisker_formula]
  rw [← Groupoid.inv_eq_inv (lowerLoop src dst T r y)]
  change k ((lowerLoop src dst T r y)⁻¹ * lowerLoop src dst T r x) = _
  rw [k.map_mul, k.map_inv, gauge_from_generators src dst T r G values k hk y,
    gauge_from_generators src dst T r G values k hk x]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Actual arbitrary-intersection SVK gives the original-edge generator universal property. -/
theorem generatorUniversal (values : NonTreeEdge src dst T → G) :
    ∃! h : FundamentalGroup (Space src dst) (basePoint src dst r) →* G,
      ∀ e, h (generatorClass src dst T r e) = values e := by
  let A := upperFunctor src dst T
  let B := middleFunctor src dst T
  let L := leftFunctor src dst T
  let R := rightFunctor src dst T
  let FU := constantFunctor src dst T G
  let FV := endpointFunctor src dst T G (gauge src dst T G values)
  have push : IsPushout L.toCatHom R.toCatHom A.toCatHom B.toCatHom :=
    ClassicalSVK.classicalOpenCoverPushout (Upper src dst T) (Middle src dst T)
      (isOpen_cutTree src dst T) (isOpen_middle src dst T) (cut_middle_cover src dst T)
  let up : SingleObj G ⥤ ULift.{u} (SingleObj G) := ULift.upFunctor
  let down : ULift.{u} (SingleObj G) ⥤ SingleObj G := ULift.downFunctor
  have hcommLift : L.toCatHom ≫ (FU ⋙ up).toCatHom = R.toCatHom ≫ (FV ⋙ up).toCatHom := by
    apply Cat.ext
    change (L ⋙ FU) ⋙ up = (R ⋙ FV) ⋙ up
    rw [functors_agree]
  let desc : FundamentalGroupoid (Space src dst) ⥤ ULift.{u} (SingleObj G) :=
    (push.desc (FU ⋙ up).toCatHom (FV ⋙ up).toCatHom hcommLift).toFunctor
  let D := desc ⋙ down
  have D_upper : A ⋙ D = FU := by
    have hh := congrArg Cat.Hom.toFunctor
      (push.inl_desc (FU ⋙ up).toCatHom (FV ⋙ up).toCatHom hcommLift)
    change A ⋙ desc = FU ⋙ up at hh
    change (A ⋙ desc) ⋙ down = FU
    rw [hh]
    rfl
  have D_middle : B ⋙ D = FV := by
    have hh := congrArg Cat.Hom.toFunctor
      (push.inr_desc (FU ⋙ up).toCatHom (FV ⋙ up).toCatHom hcommLift)
    change B ⋙ desc = FV ⋙ up at hh
    change (B ⋙ desc) ⋙ down = FV
    rw [hh]
    rfl
  let h := basedHom D (FundamentalGroupoid.mk (basePoint src dst r))
  have hvalues : ∀ e, h (generatorClass src dst T r e) = values e := by
    intro e
    have hl : D.map (upperMapArrow src dst T
        (x := FundamentalGroupoid.mk (baseUpper src dst T r))
        (y := L.obj (FundamentalGroupoid.mk (leftIntersection src dst T e)))
        (upperLeftArrow src dst T r e)) = (1 : G) := by
      change (A ⋙ D).map (upperLeftArrow src dst T r e) = 1
      rw [D_upper]
      rfl
    have hr : D.map (upperMapArrow src dst T
        (x := FundamentalGroupoid.mk (baseUpper src dst T r))
        (y := L.obj (FundamentalGroupoid.mk (rightIntersection src dst T e)))
        (upperRightArrow src dst T r e)) = (1 : G) := by
      change (A ⋙ D).map (upperRightArrow src dst T r e) = 1
      rw [D_upper]
      rfl
    have hm : D.map (middleMapArrow src dst T
        (x := R.obj (FundamentalGroupoid.mk (leftIntersection src dst T e)))
        (y := R.obj (FundamentalGroupoid.mk (rightIntersection src dst T e)))
        (middleGateArrow src dst T e)) = values e := by
      change (B ⋙ D).map (middleGateArrow src dst T e) = values e
      rw [D_middle]
      change gauge src dst T G values (R.obj (FundamentalGroupoid.mk (rightIntersection src dst T e))) *
        (gauge src dst T G values (R.obj (FundamentalGroupoid.mk (leftIntersection src dst T e))))⁻¹ = values e
      rw [gauge_intersection, gauge_intersection, rightIntersection_label, leftIntersection_label,
        middleRight_label]
      simp
    change D.map (generatorClass src dst T r e) = values e
    rw [← coverGenerator_eq_generatorClass]
    simp only [coverGenerator, Functor.map_comp, Functor.map_inv, hl, hm, hr,
      SingleObj.comp_as_mul, SingleObj.inv_as_inv, inv_one, one_mul, mul_one]
  refine ⟨h, hvalues, ?_⟩
  intro k hk
  let K := transportFunctor (FundamentalGroupoid.mk (basePoint src dst r)) (ambientWhisker src dst T r) k
  let H := transportFunctor (FundamentalGroupoid.mk (basePoint src dst r)) (ambientWhisker src dst T r) h
  have K_upper : A ⋙ K = FU := normalized_upper src dst T r G k
  have H_upper : A ⋙ H = FU := normalized_upper src dst T r G h
  have K_middle : B ⋙ K = FV := normalized_middle src dst T r G values k hk
  have H_middle : B ⋙ H = FV := normalized_middle src dst T r G values h hvalues
  have heqLift : (K ⋙ up).toCatHom = (H ⋙ up).toCatHom := by
    apply push.hom_ext
    · apply Cat.ext
      change (A ⋙ K) ⋙ up = (A ⋙ H) ⋙ up
      rw [K_upper, H_upper]
    · apply Cat.ext
      change (B ⋙ K) ⋙ up = (B ⋙ H) ⋙ up
      rw [K_middle, H_middle]
  have heq : K = H := by
    have hd := congrArg (fun F : FundamentalGroupoid (Space src dst) ⥤ ULift.{u} (SingleObj G) => F ⋙ down)
      (congrArg Cat.Hom.toFunctor heqLift)
    exact hd
  have hb := congrArg (fun F : FundamentalGroupoid (Space src dst) ⥤ SingleObj G =>
    basedHom F (FundamentalGroupoid.mk (basePoint src dst r))) heq
  change basedHom (transportFunctor (FundamentalGroupoid.mk (basePoint src dst r))
      (ambientWhisker src dst T r) k) (FundamentalGroupoid.mk (basePoint src dst r)) =
    basedHom (transportFunctor (FundamentalGroupoid.mk (basePoint src dst r))
      (ambientWhisker src dst T r) h) (FundamentalGroupoid.mk (basePoint src dst r)) at hb
  rw [basedHom_transport _ _ (ambientWhisker_base src dst T r) k,
    basedHom_transport _ _ (ambientWhisker_base src dst T r) h] at hb
  exact hb

/-- The hom is selected from the actual proved universal property, with no extra certificate. -/
def generatorHom (values : NonTreeEdge src dst T → G) :
    FundamentalGroup (Space src dst) (basePoint src dst r) →* G :=
  (generatorUniversal src dst T r G values).exists.choose

@[simp] theorem generatorHom_generator (values : NonTreeEdge src dst T → G) (e : NonTreeEdge src dst T) :
    generatorHom src dst T r G values (generatorClass src dst T r e) = values e :=
  (generatorUniversal src dst T r G values).exists.choose_spec e

theorem generatorHom_unique (values : NonTreeEdge src dst T → G)
    (k : FundamentalGroup (Space src dst) (basePoint src dst r) →* G)
    (hk : ∀ e, k (generatorClass src dst T r e) = values e) :
    k = generatorHom src dst T r G values :=
  (generatorUniversal src dst T r G values).unique hk (generatorHom_generator src dst T r G values)

def graphEncode : FundamentalGroup (Space src dst) (basePoint src dst r) →* FreeGroup (NonTreeEdge src dst T) :=
  generatorHom src dst T r (FreeGroup (NonTreeEdge src dst T)) FreeGroup.of

def graphDecode : FreeGroup (NonTreeEdge src dst T) →* FundamentalGroup (Space src dst) (basePoint src dst r) :=
  FreeGroup.lift (generatorClass src dst T r)

@[simp] theorem graphEncode_generator (e : NonTreeEdge src dst T) :
    graphEncode src dst T r (generatorClass src dst T r e) = FreeGroup.of e :=
  generatorHom_generator src dst T r _ _ e

@[simp] theorem graphDecode_of (e : NonTreeEdge src dst T) :
    graphDecode src dst T r (FreeGroup.of e) = generatorClass src dst T r e :=
  FreeGroup.lift_apply_of

theorem graphEncode_comp_graphDecode :
    (graphEncode src dst T r).comp (graphDecode src dst T r) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro e
  simp

theorem graphDecode_comp_graphEncode :
    (graphDecode src dst T r).comp (graphEncode src dst T r) = MonoidHom.id _ := by
  have h₁ : (graphDecode src dst T r).comp (graphEncode src dst T r) =
      generatorHom src dst T r (FundamentalGroup (Space src dst) (basePoint src dst r)) (generatorClass src dst T r) :=
    generatorHom_unique src dst T r _ _ _ (by intro e; simp)
  have h₂ : MonoidHom.id (FundamentalGroup (Space src dst) (basePoint src dst r)) =
      generatorHom src dst T r (FundamentalGroup (Space src dst) (basePoint src dst r)) (generatorClass src dst T r) :=
    generatorHom_unique src dst T r _ _ _ (by intro e; rfl)
  exact h₁.trans h₂.symm

/-- Genuine two-sided equivalence for the SAME original quotient and original generator paths. -/
def graphPi1EquivFree :
    FundamentalGroup (Space src dst) (basePoint src dst r) ≃* FreeGroup (NonTreeEdge src dst T) where
  toFun := graphEncode src dst T r
  invFun := graphDecode src dst T r
  left_inv x := DFunLike.congr_fun (graphDecode_comp_graphEncode src dst T r) x
  right_inv x := DFunLike.congr_fun (graphEncode_comp_graphDecode src dst T r) x
  map_mul' := (graphEncode src dst T r).map_mul

@[simp] theorem graphPi1EquivFree_generator (e : NonTreeEdge src dst T) :
    graphPi1EquivFree src dst T r (generatorClass src dst T r e) = FreeGroup.of e :=
  graphEncode_generator src dst T r e

@[simp] theorem graphPi1EquivFree_symm_of (e : NonTreeEdge src dst T) :
    (graphPi1EquivFree src dst T r).symm (FreeGroup.of e) = generatorClass src dst T r e :=
  graphDecode_of src dst T r e

/-- Actual finite-label enumeration preserves original edge labels before reducing their universe. -/
def nonTreeEquivFin : NonTreeEdge src dst T ≃ Fin (cycleRank (V := V) (E := E)) :=
  (Fintype.equivFin (NonTreeEdge src dst T)).trans (finCongr (nonTree_card src dst T))

section Reindex
universe v
variable {A : Type u} {B : Type v}

/-- Cross-universe FreeGroup equivalence using the literal two functorial maps. -/
def freeGroupReindex (i : A ≃ B) : FreeGroup A ≃* FreeGroup B where
  toFun := FreeGroup.map i
  invFun := FreeGroup.map i.symm
  left_inv x := by
    rw [FreeGroup.map.comp]
    simp
  right_inv x := by
    rw [FreeGroup.map.comp]
    simp
  map_mul' := (FreeGroup.map i).map_mul

@[simp] theorem freeGroupReindex_of (i : A ≃ B) (a : A) :
    freeGroupReindex i (FreeGroup.of a) = FreeGroup.of (i a) :=
  FreeGroup.map.of

@[simp] theorem freeGroupReindex_symm_of (i : A ≃ B) (b : B) :
    (freeGroupReindex i).symm (FreeGroup.of b) = FreeGroup.of (i.symm b) :=
  FreeGroup.map.of
end Reindex

def graphPi1EquivFinFree :
    FundamentalGroup (Space src dst) (basePoint src dst r) ≃* FreeGroup (Fin (cycleRank (V := V) (E := E))) :=
  (graphPi1EquivFree src dst T r).trans (freeGroupReindex (nonTreeEquivFin src dst T))

@[simp] theorem graphPi1EquivFinFree_generator (e : NonTreeEdge src dst T) :
    graphPi1EquivFinFree src dst T r (generatorClass src dst T r e) =
      FreeGroup.of (nonTreeEquivFin src dst T e) := by
  simp [graphPi1EquivFinFree]

/-- Connected graph convenience; no spanning-tree or free-group witness is an input. -/
def connectedGraphPi1EquivFinFree (h : (underlying src dst).Connected) :
    FundamentalGroup (Space src dst) (basePoint src dst r) ≃*
      FreeGroup (Fin (cycleRank (V := V) (E := E))) :=
  graphPi1EquivFinFree src dst (spanningTreeOfConnected src dst h) r

@[simp] theorem connectedGraphPi1EquivFinFree_generator (h : (underlying src dst).Connected)
    (e : NonTreeEdge src dst (spanningTreeOfConnected src dst h)) :
    connectedGraphPi1EquivFinFree src dst r h
      (generatorClass src dst (spanningTreeOfConnected src dst h) r e) =
        FreeGroup.of (nonTreeEquivFin src dst (spanningTreeOfConnected src dst h) e) :=
  graphPi1EquivFinFree_generator src dst _ r e

end KnotHolonomy.Topology.FiniteMultigraphPi1