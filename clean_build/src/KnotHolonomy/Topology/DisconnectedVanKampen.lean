import ClassicalSVK.Pushout
import KnotHolonomy.Topology.BasedVanKampen
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
Actual disconnected-intersection van Kampen. Inputs contain actual open sets,
actual contractibility, actual clopen path-connected components, and actual
paths only. The desired based-group universal property is not an input.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits Set
open KnotHolonomy.Topology.BasedVanKampen KnotHolonomy.Topology.BasedGroupoidTransport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.Topology.DisconnectedVanKampen
attribute [local instance] Classical.propDecidable uliftCategory

/-- Actual geometric data; no universal property or group classification field. -/
structure CoverData (X : Type u) [TopologicalSpace X] where
  upper : Set X
  lower : Set X
  upper_open : IsOpen upper
  lower_open : IsOpen lower
  cover : upper ∪ lower = univ
  upper_contractible : ContractibleSpace upper
  lower_contractible : ContractibleSpace lower
  base : X
  base_mem : base ∈ upper
  component : Fin 3 → Set (upper ∩ lower : Set X)
  component_clopen : ∀ j, IsClopen (component j)
  component_partition : ∀ p : (upper ∩ lower : Set X), ∃! j, p ∈ component j
  component_pathConnected : ∀ j, PathConnectedSpace ↥(component j)
  anchor : ∀ j, ↥(component j)
  master : Fin 3
  upperPath : ∀ j, Path (⟨base, base_mem⟩ : upper) (leftMap upper lower (anchor j).val)
  lowerPath : ∀ j, Path (rightMap upper lower (anchor j).val)
    (rightMap upper lower (anchor master).val)

variable {X : Type u} [TopologicalSpace X] (d : CoverData X)
local instance : ContractibleSpace d.upper := d.upper_contractible
local instance : ContractibleSpace d.lower := d.lower_contractible
local instance (j : Fin 3) : PathConnectedSpace ↥(d.component j) := d.component_pathConnected j

private instance upperHomSubsingleton (x y : FundamentalGroupoid d.upper) : Subsingleton (x ⟶ y) := by
  let : ContractibleSpace d.upper := d.upper_contractible
  let : SimplyConnectedSpace d.upper := SimplyConnectedSpace.ofContractible _
  exact inferInstanceAs (Subsingleton (Path.Homotopic.Quotient x.as y.as))
private instance lowerHomSubsingleton (x y : FundamentalGroupoid d.lower) : Subsingleton (x ⟶ y) := by
  let : ContractibleSpace d.lower := d.lower_contractible
  let : SimplyConnectedSpace d.lower := SimplyConnectedSpace.ofContractible _
  exact inferInstanceAs (Subsingleton (Path.Homotopic.Quotient x.as y.as))

/-- Typed actual path class; its source space is fixed before composing ambient images. -/
def pathArrow {Y : Type u} [TopologicalSpace Y] {a b : Y} (p : Path a b) :
    FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b := Path.Homotopic.Quotient.mk p
/-- Typed actual ambient image fixes both domain objects before composition inference. -/
def mappedPath {Y : Type u} [TopologicalSpace Y] {a b : Y} (f : C(Y, X)) (p : Path a b) :
    FundamentalGroupoid.mk (f a) ⟶ FundamentalGroupoid.mk (f b) :=
  (FundamentalGroupoid.map f).map (X := FundamentalGroupoid.mk a) (Y := FundamentalGroupoid.mk b) (pathArrow p)
abbrev Intersection := (d.upper ∩ d.lower : Set X)
abbrev Upper := d.upper
abbrev Lower := d.lower
abbrev baseUpper : d.upper := ⟨d.base, d.base_mem⟩
abbrev leftFunctor := FundamentalGroupoid.map (leftMap d.upper d.lower)
abbrev rightFunctor := FundamentalGroupoid.map (rightMap d.upper d.lower)
abbrev upperFunctor := FundamentalGroupoid.map (ambientMap d.upper)
abbrev lowerFunctor := FundamentalGroupoid.map (ambientMap d.lower)

def label (p : Intersection d) : Fin 3 := (d.component_partition p).choose

theorem label_mem (p : Intersection d) : p ∈ d.component (label d p) :=
  (d.component_partition p).choose_spec.1

theorem label_eq_of_mem (p : Intersection d) (j : Fin 3) (hj : p ∈ d.component j) : label d p = j :=
  ((d.component_partition p).choose_spec.2 j hj).symm

@[simp] theorem label_anchor (j : Fin 3) : label d (d.anchor j).val = j :=
  label_eq_of_mem d _ j (d.anchor j).property

/-- Every actual intersection arrow stays in one actual clopen component. -/
theorem label_arrow {x y : FundamentalGroupoid (Intersection d)} (f : x ⟶ y) :
    label d x.as = label d y.as := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep f
  have hy : y.as ∈ d.component (label d x.as) :=
    (d.component_clopen _).connectedComponent_subset (label_mem d x.as)
      (pathComponent_subset_component x.as (show Joined x.as y.as from ⟨p⟩))
  exact (label_eq_of_mem d y.as _ hy).symm

/-- Actual component path class from its literal anchor to an arbitrary point. -/
def componentArrow (x : FundamentalGroupoid (Intersection d)) :
    FundamentalGroupoid.mk (d.anchor (label d x.as)).val ⟶ x :=
  ⟦(PathConnectedSpace.somePath (d.anchor (label d x.as))
    (⟨x.as, label_mem d x.as⟩ : ↥(d.component (label d x.as)))).map continuous_subtype_val⟧

theorem ambient_intersection_arrow {x y : FundamentalGroupoid (Intersection d)} (f : x ⟶ y) :
    (upperFunctor d).map ((leftFunctor d).map f) =
      (lowerFunctor d).map ((rightFunctor d).map f) := by
  change (f.map (leftMap d.upper d.lower)).map (ambientMap d.upper) =
    (f.map (rightMap d.upper d.lower)).map (ambientMap d.lower)
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  rfl

/-- Literal generator class with the native chronological composition convention. -/
def generator (j : Fin 3) : FundamentalGroup X d.base :=
  mappedPath (ambientMap d.upper) (d.upperPath j) ≫
    mappedPath (ambientMap d.lower) (d.lowerPath j) ≫ inv (mappedPath (ambientMap d.upper) (d.upperPath d.master))

@[simp] theorem generator_master : generator d d.master = 1 := by
  have hm : ((pathArrow (d.lowerPath d.master)) :
      FundamentalGroupoid.mk (rightMap d.upper d.lower (d.anchor d.master).val) ⟶
      FundamentalGroupoid.mk (rightMap d.upper d.lower (d.anchor d.master).val)) = 𝟙 _ :=
    Subsingleton.elim _ _
  unfold generator mappedPath
  rw [hm, (FundamentalGroupoid.map (ambientMap d.lower)).map_id]
  let f : FundamentalGroupoid.mk d.base ⟶ FundamentalGroupoid.mk (d.anchor d.master).val.val :=
    mappedPath (ambientMap d.upper) (d.upperPath d.master)
  change f ≫ 𝟙 (FundamentalGroupoid.mk (d.anchor d.master).val.val) ≫ inv f = 𝟙 _
  rw [Category.id_comp]
  exact CategoryTheory.IsIso.hom_inv_id f

def upperWhisker (x : FundamentalGroupoid d.upper) :
    FundamentalGroupoid.mk (baseUpper d) ⟶ x := chosenWhisker (baseUpper d) x

def lowerWhisker (x : FundamentalGroupoid d.lower) :
    FundamentalGroupoid.mk (rightMap d.upper d.lower (d.anchor d.master).val) ⟶ x :=
  chosenWhisker (rightMap d.upper d.lower (d.anchor d.master).val) x

def masterWhisker : FundamentalGroupoid.mk d.base ⟶
    FundamentalGroupoid.mk (d.anchor d.master).val.val :=
  mappedPath (ambientMap d.upper) (d.upperPath d.master)

/-- Actual ambient whiskers choose upper paths first, and master-lower paths otherwise. -/
def ambientWhisker (x : FundamentalGroupoid X) : FundamentalGroupoid.mk d.base ⟶ x :=
  if hx : x.as ∈ d.upper then
    (upperFunctor d).map (upperWhisker d (FundamentalGroupoid.mk (⟨x.as, hx⟩ : d.upper)))
  else
    masterWhisker d ≫ (lowerFunctor d).map
      (lowerWhisker d (FundamentalGroupoid.mk (⟨x.as,
        (show x.as ∈ d.upper ∪ d.lower from d.cover.symm ▸ mem_univ x.as).resolve_left hx⟩ : d.lower)))

@[simp] theorem ambientWhisker_base : ambientWhisker d (FundamentalGroupoid.mk d.base) = 𝟙 _ := by
  simp only [ambientWhisker, dite_eq_left d.base_mem, upperWhisker, chosenWhisker_base]
  exact (upperFunctor d).map_id _

theorem ambientWhisker_upper (x : FundamentalGroupoid d.upper) :
    ambientWhisker d ((upperFunctor d).obj x) = (upperFunctor d).map (upperWhisker d x) := by
  unfold ambientWhisker
  rw [dite_eq_left (show ((upperFunctor d).obj x).as ∈ d.upper from x.as.property)]
  rfl

theorem ambientWhisker_lower_outside (x : FundamentalGroupoid d.lower) (hx : x.as.val ∉ d.upper) :
    ambientWhisker d ((lowerFunctor d).obj x) = masterWhisker d ≫ (lowerFunctor d).map (lowerWhisker d x) := by
  unfold ambientWhisker
  rw [dite_eq_right (show ¬ ((lowerFunctor d).obj x).as ∈ d.upper from hx)]
  rfl
/-- Compare actual upper-first whiskers to the master-lower whisker. -/
def lowerLoop (x : FundamentalGroupoid d.lower) : FundamentalGroup X d.base :=
  ambientWhisker d ((lowerFunctor d).obj x) ≫
    inv (masterWhisker d ≫ (lowerFunctor d).map (lowerWhisker d x))

theorem lowerLoop_outside (x : FundamentalGroupoid d.lower) (hx : x.as.val ∉ d.upper) :
    lowerLoop d x = 1 := by
  unfold lowerLoop
  rw [ambientWhisker_lower_outside d x hx]
  exact CategoryTheory.IsIso.hom_inv_id _

/-- Actual component paths and thin U/V groupoids give the component generator comparison. -/
theorem lowerLoop_intersection (x : FundamentalGroupoid (Intersection d)) :
    lowerLoop d ((rightFunctor d).obj x) = generator d (label d x.as) := by
  let j := label d x.as
  let q := componentArrow d x
  have hu : upperWhisker d ((leftFunctor d).obj x) =
      ((pathArrow (d.upperPath j)) : FundamentalGroupoid.mk (baseUpper d) ⟶
        FundamentalGroupoid.mk (leftMap d.upper d.lower (d.anchor j).val)) ≫ (leftFunctor d).map q :=
    Subsingleton.elim _ _
  have hv : lowerWhisker d ((rightFunctor d).obj x) =
      inv ((pathArrow (d.lowerPath j)) : FundamentalGroupoid.mk (rightMap d.upper d.lower (d.anchor j).val) ⟶
        FundamentalGroupoid.mk (rightMap d.upper d.lower (d.anchor d.master).val)) ≫ (rightFunctor d).map q :=
    Subsingleton.elim _ _
  change ambientWhisker d ((upperFunctor d).obj ((leftFunctor d).obj x)) ≫
    inv (masterWhisker d ≫ (lowerFunctor d).map (lowerWhisker d ((rightFunctor d).obj x))) = _
  rw [ambientWhisker_upper, hu, hv]
  simp only [Functor.map_comp, Functor.map_inv]
  rw [ambient_intersection_arrow]
  simp [generator, masterWhisker, mappedPath, Category.assoc, j]

/-- Endpoint gauge functor; SingleObj composition is g*f, so the endpoint order is explicit. -/
def endpointFunctor (G : Type u) [Group G] (a : FundamentalGroupoid d.lower → G) :
    FundamentalGroupoid d.lower ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {x y} _ := a y * (a x)⁻¹
  map_id x := by
    change a x * (a x)⁻¹ = 1
    exact mul_inv_cancel _
  map_comp {x y z} _ _ := by
    change a z * (a x)⁻¹ = (a z * (a y)⁻¹) * (a y * (a x)⁻¹)
    simp [mul_assoc]

def constantFunctor (G : Type u) [Group G] : FundamentalGroupoid d.upper ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map _ := 1
  map_id _ := rfl
  map_comp _ _ := by exact (one_mul (1 : G)).symm

def gauge (G : Type u) [Group G] (r : Fin 3 → G) (x : FundamentalGroupoid d.lower) : G :=
  if hx : x.as.val ∈ d.upper then (r (label d (⟨x.as.val, hx, x.as.property⟩ : Intersection d)))⁻¹ else 1

/-- Gauge evaluation on an actual intersection point, before any predicate unfolding. -/
theorem gauge_intersection (G : Type u) [Group G] (r : Fin 3 → G) (p : Intersection d) :
    gauge d G r (FundamentalGroupoid.mk (rightMap d.upper d.lower p)) = (r (label d p))⁻¹ := by
  unfold gauge
  change (if hx : p.val ∈ d.upper then
    (r (label d (⟨p.val, hx, p.property.2⟩ : Intersection d)))⁻¹ else 1) = _
  rw [dite_eq_left p.property.1]
/-- Actual component-path constancy gives strict agreement of the two literal functors on I. -/
theorem functors_agree (G : Type u) [Group G] (r : Fin 3 → G) :
    leftFunctor d ⋙ constantFunctor d G = rightFunctor d ⋙ endpointFunctor d G (gauge d G r) := by
  apply Functor.hext (F := leftFunctor d ⋙ constantFunctor d G)
    (G := rightFunctor d ⋙ endpointFunctor d G (gauge d G r)) (fun _ => rfl)
  intro x y f
  apply heq_of_eq
  change (1 : G) = gauge d G r ((rightFunctor d).obj y) * (gauge d G r ((rightFunctor d).obj x))⁻¹
  change (1 : G) = gauge d G r (FundamentalGroupoid.mk (rightMap d.upper d.lower y.as)) *
    (gauge d G r (FundamentalGroupoid.mk (rightMap d.upper d.lower x.as)))⁻¹
  rw [gauge_intersection d G r y.as, gauge_intersection d G r x.as, label_arrow d f]
  simp



/-- Thin lower groupoid reduces every normalized arrow to its actual endpoint loops. -/
theorem lower_whisker_formula {x y : FundamentalGroupoid d.lower} (f : x ⟶ y) :
    ambientWhisker d ((lowerFunctor d).obj x) ≫ (lowerFunctor d).map f ≫
      inv (ambientWhisker d ((lowerFunctor d).obj y)) =
        lowerLoop d x ≫ inv (lowerLoop d y) := by
  have hf : f = inv (lowerWhisker d x) ≫ lowerWhisker d y := Subsingleton.elim _ _
  rw [hf, (lowerFunctor d).map_comp, (lowerFunctor d).map_inv]
  simp [lowerLoop, Category.assoc]

/-- A candidate's actual generator values fix its endpoint gauge at every lower point. -/
theorem gauge_from_generators (G : Type u) [Group G] (r : Fin 3 → G)
    (k : FundamentalGroup X d.base →* G) (hk : ∀ j, k (generator d j) = r j)
    (x : FundamentalGroupoid d.lower) : gauge d G r x = (k (lowerLoop d x))⁻¹ := by
  by_cases hx : x.as.val ∈ d.upper
  · let z : Intersection d := ⟨x.as.val, hx, x.as.property⟩
    have hl : lowerLoop d x = generator d (label d z) :=
      lowerLoop_intersection d (FundamentalGroupoid.mk z)
    simp only [gauge, dite_eq_left hx]
    rw [hl, hk]
  · rw [lowerLoop_outside d x hx]
    simp only [gauge, dite_eq_right hx]
    rw [k.map_one, inv_one]

/-- Every candidate normalized functor has the actual constant restriction on contractible U. -/
theorem normalized_upper (G : Type u) [Group G] (k : FundamentalGroup X d.base →* G) :
    upperFunctor d ⋙ transportFunctor (FundamentalGroupoid.mk d.base) (ambientWhisker d) k =
      constantFunctor d G := by
  apply Functor.hext (F := upperFunctor d ⋙ transportFunctor (FundamentalGroupoid.mk d.base) (ambientWhisker d) k)
    (G := constantFunctor d G) (fun _ => rfl)
  intro x y f
  apply heq_of_eq
  change k (ambientWhisker d ((upperFunctor d).obj x) ≫ (upperFunctor d).map f ≫
    inv (ambientWhisker d ((upperFunctor d).obj y))) = 1
  rw [ambientWhisker_upper, ambientWhisker_upper]
  have hu : upperWhisker d x ≫ f ≫ inv (upperWhisker d y) = 𝟙 _ := Subsingleton.elim _ _
  have he : (upperFunctor d).map (upperWhisker d x) ≫ (upperFunctor d).map f ≫
      inv ((upperFunctor d).map (upperWhisker d y)) =
      (upperFunctor d).map (upperWhisker d x ≫ f ≫ inv (upperWhisker d y)) := by
    simp only [Functor.map_comp, Functor.map_inv]
  rw [he, hu, (upperFunctor d).map_id]
  exact k.map_one

/-- Actual endpoint-loop comparison gives the strict candidate restriction on V. -/
theorem normalized_lower (G : Type u) [Group G] (r : Fin 3 → G)
    (k : FundamentalGroup X d.base →* G) (hk : ∀ j, k (generator d j) = r j) :
    lowerFunctor d ⋙ transportFunctor (FundamentalGroupoid.mk d.base) (ambientWhisker d) k =
      endpointFunctor d G (gauge d G r) := by
  apply Functor.hext (F := lowerFunctor d ⋙ transportFunctor (FundamentalGroupoid.mk d.base) (ambientWhisker d) k)
    (G := endpointFunctor d G (gauge d G r)) (fun _ => rfl)
  intro x y f
  apply heq_of_eq
  change k (ambientWhisker d ((lowerFunctor d).obj x) ≫ (lowerFunctor d).map f ≫
      inv (ambientWhisker d ((lowerFunctor d).obj y))) =
      gauge d G r y * (gauge d G r x)⁻¹
  rw [lower_whisker_formula]
  rw [← Groupoid.inv_eq_inv (lowerLoop d y)]
  change k ((lowerLoop d y)⁻¹ * lowerLoop d x) = _
  rw [k.map_mul, k.map_inv, gauge_from_generators d G r k hk y, gauge_from_generators d G r k hk x]
  simp

/-- The actual groupoid pushout gives one and only one based hom with the two independent values.
The master value1 is necessary because its literal generator is already actual nullhomotopic. -/
theorem threeComponentUniversal (G : Type u) [Group G] (r : Fin 3 → G)
    (hr : r d.master = 1) :
    ∃! h : FundamentalGroup X d.base →* G, ∀ j, h (generator d j) = r j := by
  let A := upperFunctor d
  let B := lowerFunctor d
  let L := leftFunctor d
  let R := rightFunctor d
  let FU := constantFunctor d G
  let FV := endpointFunctor d G (gauge d G r)
  have push : IsPushout L.toCatHom R.toCatHom A.toCatHom B.toCatHom :=
    ClassicalSVK.classicalOpenCoverPushout d.upper d.lower d.upper_open d.lower_open d.cover
  let up : SingleObj G ⥤ ULift.{u} (SingleObj G) := ULift.upFunctor
  let down : ULift.{u} (SingleObj G) ⥤ SingleObj G := ULift.downFunctor
  have hcommLift : L.toCatHom ≫ (FU ⋙ up).toCatHom = R.toCatHom ≫ (FV ⋙ up).toCatHom := by
    apply Cat.ext
    change (L ⋙ FU) ⋙ up = (R ⋙ FV) ⋙ up
    rw [functors_agree]
  let desc : FundamentalGroupoid X ⥤ ULift.{u} (SingleObj G) :=
    (push.desc (FU ⋙ up).toCatHom (FV ⋙ up).toCatHom hcommLift).toFunctor
  let D := desc ⋙ down
  have D_upper : A ⋙ D = FU := by
    have hh := congrArg Cat.Hom.toFunctor
      (push.inl_desc (FU ⋙ up).toCatHom (FV ⋙ up).toCatHom hcommLift)
    change A ⋙ desc = FU ⋙ up at hh
    change (A ⋙ desc) ⋙ down = FU
    rw [hh]
    rfl
  have D_lower : B ⋙ D = FV := by
    have hh := congrArg Cat.Hom.toFunctor
      (push.inr_desc (FU ⋙ up).toCatHom (FV ⋙ up).toCatHom hcommLift)
    change B ⋙ desc = FV ⋙ up at hh
    change (B ⋙ desc) ⋙ down = FV
    rw [hh]
    rfl
  let h := basedHom D (FundamentalGroupoid.mk d.base)
  have hvalues : ∀ j, h (generator d j) = r j := by
    intro j
    have hs : D.map (mappedPath (ambientMap d.upper) (d.upperPath j)) = (1 : G) := by
      change (A ⋙ D).map (pathArrow (d.upperPath j)) = 1
      rw [D_upper]
      rfl
    have hm : D.map (mappedPath (ambientMap d.upper) (d.upperPath d.master)) = (1 : G) := by
      change (A ⋙ D).map (pathArrow (d.upperPath d.master)) = 1
      rw [D_upper]
      rfl
    have ht : D.map (mappedPath (ambientMap d.lower) (d.lowerPath j)) = r j := by
      change (B ⋙ D).map (pathArrow (d.lowerPath j)) = r j
      rw [D_lower]
      change gauge d G r (FundamentalGroupoid.mk (rightMap d.upper d.lower (d.anchor d.master).val)) *
        (gauge d G r (FundamentalGroupoid.mk (rightMap d.upper d.lower (d.anchor j).val)))⁻¹ = r j
      rw [gauge_intersection d G r (d.anchor d.master).val, gauge_intersection d G r (d.anchor j).val,
        label_anchor, label_anchor, hr]
      simp
    change D.map (generator d j) = r j
    simp only [generator, Functor.map_comp, Functor.map_inv, hs, ht, hm]
    simp only [SingleObj.comp_as_mul, SingleObj.inv_as_inv, inv_one, one_mul, mul_one]
  refine ⟨h, hvalues, ?_⟩
  intro k hk
  let K := transportFunctor (FundamentalGroupoid.mk d.base) (ambientWhisker d) k
  let H := transportFunctor (FundamentalGroupoid.mk d.base) (ambientWhisker d) h
  have K_upper : A ⋙ K = FU := normalized_upper d G k
  have H_upper : A ⋙ H = FU := normalized_upper d G h
  have K_lower : B ⋙ K = FV := normalized_lower d G r k hk
  have H_lower : B ⋙ H = FV := normalized_lower d G r h hvalues
  have heqLift : (K ⋙ up).toCatHom = (H ⋙ up).toCatHom := by
    apply push.hom_ext
    · apply Cat.ext
      change (A ⋙ K) ⋙ up = (A ⋙ H) ⋙ up
      rw [K_upper, H_upper]
    · apply Cat.ext
      change (B ⋙ K) ⋙ up = (B ⋙ H) ⋙ up
      rw [K_lower, H_lower]
  have heq : K = H := by
    have hd := congrArg (fun F : FundamentalGroupoid X ⥤ ULift.{u} (SingleObj G) => F ⋙ down)
      (congrArg Cat.Hom.toFunctor heqLift)
    exact hd
  have hb := congrArg (fun F : FundamentalGroupoid X ⥤ SingleObj G =>
    basedHom F (FundamentalGroupoid.mk d.base)) heq
  change basedHom (transportFunctor (FundamentalGroupoid.mk d.base) (ambientWhisker d) k)
      (FundamentalGroupoid.mk d.base) =
    basedHom (transportFunctor (FundamentalGroupoid.mk d.base) (ambientWhisker d) h)
      (FundamentalGroupoid.mk d.base) at hb
  rw [basedHom_transport _ _ (ambientWhisker_base d) k,
    basedHom_transport _ _ (ambientWhisker_base d) h] at hb
  exact hb




/-- Actual U/V/U loop calculation, useful for literal cut-circle half paths.
Chronological composition corresponds to generator(target)^-1 * generator(source). -/
theorem mixed_loop_word (x y : Intersection d)
    (p : Path (baseUpper d) (leftMap d.upper d.lower x))
    (q : Path (rightMap d.upper d.lower x) (rightMap d.upper d.lower y))
    (r : Path (leftMap d.upper d.lower y) (baseUpper d)) :
    (show FundamentalGroup X d.base from
      mappedPath (ambientMap d.upper) p ≫ mappedPath (ambientMap d.lower) q ≫ mappedPath (ambientMap d.upper) r) =
      (generator d (label d y))⁻¹ * generator d (label d x) := by
  let G := FundamentalGroup X d.base
  let T := transportFunctor (FundamentalGroupoid.mk d.base) (ambientWhisker d) (MonoidHom.id G)
  have hTU : upperFunctor d ⋙ T = constantFunctor d G := normalized_upper d G (MonoidHom.id G)
  have hTV : lowerFunctor d ⋙ T = endpointFunctor d G (gauge d G (generator d)) :=
    normalized_lower d G (generator d) (MonoidHom.id G) (fun _ => rfl)
  have hp : T.map (mappedPath (ambientMap d.upper) p) = (1 : G) := by
    change (upperFunctor d ⋙ T).map (pathArrow p) = (1 : G)
    rw [hTU]
    rfl
  have hr : T.map (mappedPath (ambientMap d.upper) r) = (1 : G) := by
    change (upperFunctor d ⋙ T).map (pathArrow r) = (1 : G)
    rw [hTU]
    rfl
  have hq : T.map (mappedPath (ambientMap d.lower) q) =
      (generator d (label d y))⁻¹ * generator d (label d x) := by
    change (lowerFunctor d ⋙ T).map (pathArrow q) = _
    rw [hTV]
    change gauge d G (generator d) (FundamentalGroupoid.mk (rightMap d.upper d.lower y)) *
      (gauge d G (generator d) (FundamentalGroupoid.mk (rightMap d.upper d.lower x)))⁻¹ = _
    rw [gauge_intersection d G (generator d) y, gauge_intersection d G (generator d) x]
    exact congrArg (fun z : G => (generator d (label d y))⁻¹ * z) (inv_inv (generator d (label d x)))
  let a : FundamentalGroup X d.base :=
    mappedPath (ambientMap d.upper) p ≫ mappedPath (ambientMap d.lower) q ≫ mappedPath (ambientMap d.upper) r
  have ha : T.map a = a := by
    change basedHom T (FundamentalGroupoid.mk d.base) a = a
    rw [basedHom_transport _ _ (ambientWhisker_base d)]
    rfl
  calc
    a = T.map a := ha.symm
    _ = (generator d (label d y))⁻¹ * generator d (label d x) := by
      simp only [a, Functor.map_comp, hp, hq, hr, SingleObj.comp_as_mul]
      exact (mul_one ((1 : G) * ((generator d (label d y))⁻¹ * generator d (label d x)))).trans
        (one_mul _)

end KnotHolonomy.Topology.DisconnectedVanKampen





