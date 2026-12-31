import ClassicalSVK.Pushout
import KnotHolonomy.Topology.BasedGroupoidTransport

/-!
Based van Kampen from the actual ordinary fundamental-groupoid pushout.
Whiskers on U and V are chosen coherently on their intersection.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits
open KnotHolonomy.Topology.BasedGroupoidTransport

universe u

namespace KnotHolonomy.Topology.BasedVanKampen

noncomputable section

attribute [local instance] Classical.propDecidable uliftCategory

variable {X : Type u} [TopologicalSpace X]

/-- Actual intersection inclusion into the left open set. -/
def leftMap (U V : Set X) : C((U ∩ V : Set X), U) :=
  ⟨fun x => ⟨x.1, x.2.1⟩,
    Continuous.subtype_mk continuous_subtype_val (fun x => x.2.1)⟩

/-- Actual intersection inclusion into the right open set. -/
def rightMap (U V : Set X) : C((U ∩ V : Set X), V) :=
  ⟨fun x => ⟨x.1, x.2.2⟩,
    Continuous.subtype_mk continuous_subtype_val (fun x => x.2.2)⟩

/-- Actual subtype inclusion into the ambient space. -/
def ambientMap (U : Set X) : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- A genuine chosen path class, normalized to the identity at the basepoint. -/
def chosenWhisker {Y : Type u} [TopologicalSpace Y] [PathConnectedSpace Y]
    (p : Y) (x : FundamentalGroupoid Y) : FundamentalGroupoid.mk p ⟶ x :=
  if h : x = FundamentalGroupoid.mk p then eqToHom h.symm
  else ⟦PathConnectedSpace.somePath p x.as⟧

@[simp] theorem chosenWhisker_base {Y : Type u} [TopologicalSpace Y]
    [PathConnectedSpace Y] (p : Y) :
    chosenWhisker p (FundamentalGroupoid.mk p) = 𝟙 _ := by
  simp [chosenWhisker]

variable (U V : Set X) (p : X) (hp : p ∈ U ∩ V)

/-- Whiskers in U use the selected intersection path wherever possible. -/
def leftWhisker [PathConnectedSpace U] [PathConnectedSpace (U ∩ V : Set X)]
    (x : FundamentalGroupoid U) : FundamentalGroupoid.mk (⟨p, hp.1⟩ : U) ⟶ x :=
  if hx : x.as.1 ∈ V then
    (FundamentalGroupoid.map (leftMap U V)).map
      (chosenWhisker (⟨p, hp⟩ : (U ∩ V : Set X))
        (FundamentalGroupoid.mk (⟨x.as.1, ⟨x.as.2, hx⟩⟩ : (U ∩ V : Set X))))
  else chosenWhisker (⟨p, hp.1⟩ : U) x

/-- Whiskers in V use precisely the same intersection path. -/
def rightWhisker [PathConnectedSpace V] [PathConnectedSpace (U ∩ V : Set X)]
    (x : FundamentalGroupoid V) : FundamentalGroupoid.mk (⟨p, hp.2⟩ : V) ⟶ x :=
  if hx : x.as.1 ∈ U then
    (FundamentalGroupoid.map (rightMap U V)).map
      (chosenWhisker (⟨p, hp⟩ : (U ∩ V : Set X))
        (FundamentalGroupoid.mk (⟨x.as.1, ⟨hx, x.as.2⟩⟩ : (U ∩ V : Set X))))
  else chosenWhisker (⟨p, hp.2⟩ : V) x

@[simp] theorem leftWhisker_base [PathConnectedSpace U]
    [PathConnectedSpace (U ∩ V : Set X)] :
    leftWhisker U V p hp (FundamentalGroupoid.mk (⟨p, hp.1⟩ : U)) = 𝟙 _ := by
  simp only [leftWhisker, dite_eq_left hp.2, chosenWhisker_base]
  exact (FundamentalGroupoid.map (leftMap U V)).map_id _

@[simp] theorem rightWhisker_base [PathConnectedSpace V]
    [PathConnectedSpace (U ∩ V : Set X)] :
    rightWhisker U V p hp (FundamentalGroupoid.mk (⟨p, hp.2⟩ : V)) = 𝟙 _ := by
  simp only [rightWhisker, dite_eq_left hp.1, chosenWhisker_base]
  exact (FundamentalGroupoid.map (rightMap U V)).map_id _

theorem leftWhisker_intersection [PathConnectedSpace U]
    [PathConnectedSpace (U ∩ V : Set X)] (x : FundamentalGroupoid (U ∩ V : Set X)) :
    leftWhisker U V p hp ((FundamentalGroupoid.map (leftMap U V)).obj x) =
      (FundamentalGroupoid.map (leftMap U V)).map
        (chosenWhisker (⟨p, hp⟩ : (U ∩ V : Set X)) x) := by
  unfold leftWhisker
  rw [dite_eq_left (show ((FundamentalGroupoid.map (leftMap U V)).obj x).as.1 ∈ V from x.as.2.2)]
  rfl

theorem rightWhisker_intersection [PathConnectedSpace V]
    [PathConnectedSpace (U ∩ V : Set X)] (x : FundamentalGroupoid (U ∩ V : Set X)) :
    rightWhisker U V p hp ((FundamentalGroupoid.map (rightMap U V)).obj x) =
      (FundamentalGroupoid.map (rightMap U V)).map
        (chosenWhisker (⟨p, hp⟩ : (U ∩ V : Set X)) x) := by
  unfold rightWhisker
  rw [dite_eq_left (show ((FundamentalGroupoid.map (rightMap U V)).obj x).as.1 ∈ U from x.as.2.1)]
  rfl

/-- Whiskers in X are chosen from U first and otherwise from V. -/
def ambientWhisker [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (U ∩ V : Set X)] (hUV : U ∪ V = Set.univ)
    (x : FundamentalGroupoid X) : FundamentalGroupoid.mk p ⟶ x :=
  if hx : x.as ∈ U then
    (FundamentalGroupoid.map (ambientMap U)).map
      (leftWhisker U V p hp (FundamentalGroupoid.mk (⟨x.as, hx⟩ : U)))
  else
    (FundamentalGroupoid.map (ambientMap V)).map
      (rightWhisker U V p hp
        (FundamentalGroupoid.mk (⟨x.as,
          (show x.as ∈ U ∪ V from hUV.symm ▸ Set.mem_univ x.as).resolve_left hx⟩ : V)))

@[simp] theorem ambientWhisker_base [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (U ∩ V : Set X)] (hUV : U ∪ V = Set.univ) :
    ambientWhisker U V p hp hUV (FundamentalGroupoid.mk p) = 𝟙 _ := by
  simp only [ambientWhisker, dite_eq_left hp.1, leftWhisker_base]
  exact (FundamentalGroupoid.map (ambientMap U)).map_id _

theorem ambientWhisker_left [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (U ∩ V : Set X)] (hUV : U ∪ V = Set.univ)
    (x : FundamentalGroupoid U) :
    ambientWhisker U V p hp hUV ((FundamentalGroupoid.map (ambientMap U)).obj x) =
      (FundamentalGroupoid.map (ambientMap U)).map (leftWhisker U V p hp x) := by
  unfold ambientWhisker
  rw [dite_eq_left (show ((FundamentalGroupoid.map (ambientMap U)).obj x).as ∈ U from x.as.2)]
  rfl

theorem ambientWhisker_right [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (U ∩ V : Set X)] (hUV : U ∪ V = Set.univ)
    (x : FundamentalGroupoid V) :
    ambientWhisker U V p hp hUV ((FundamentalGroupoid.map (ambientMap V)).obj x) =
      (FundamentalGroupoid.map (ambientMap V)).map (rightWhisker U V p hp x) := by
  by_cases hx : x.as.1 ∈ U
  · unfold ambientWhisker
    rw [dite_eq_left (show ((FundamentalGroupoid.map (ambientMap V)).obj x).as ∈ U from hx)]
    change (FundamentalGroupoid.map (ambientMap U)).map
      (leftWhisker U V p hp (FundamentalGroupoid.mk (⟨x.as.1, hx⟩ : U))) = _
    rw [leftWhisker, dite_eq_left x.as.2, rightWhisker, dite_eq_left hx]
    let q := chosenWhisker (⟨p, hp⟩ : (U ∩ V : Set X))
      (FundamentalGroupoid.mk (⟨x.as.1, ⟨hx, x.as.2⟩⟩ : (U ∩ V : Set X)))
    change (q.map (leftMap U V)).map (ambientMap U) =
      (q.map (rightMap U V)).map (ambientMap V)
    rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
    rfl
  · unfold ambientWhisker
    rw [dite_eq_right (show ¬ ((FundamentalGroupoid.map (ambientMap V)).obj x).as ∈ U from hx)]
    rfl


/-- Based-group van Kampen: compatible actual inclusion-induced group homomorphisms
have one and only one extension to the actual fundamental group of X. -/
theorem basedOpenCoverUniversal (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (U ∩ V : Set X)]
    (G : Type u) [Group G]
    (fU : FundamentalGroup U (⟨p, hp.1⟩ : U) →* G)
    (fV : FundamentalGroup V (⟨p, hp.2⟩ : V) →* G)
    (hf : fU.comp (FundamentalGroup.map (leftMap U V) (⟨p, hp⟩ : (U ∩ V : Set X))) =
      fV.comp (FundamentalGroup.map (rightMap U V) (⟨p, hp⟩ : (U ∩ V : Set X)))) :
    ∃! h : FundamentalGroup X p →* G,
      h.comp (FundamentalGroup.map (ambientMap U) (⟨p, hp.1⟩ : U)) = fU ∧
      h.comp (FundamentalGroup.map (ambientMap V) (⟨p, hp.2⟩ : V)) = fV := by
  let pI : (U ∩ V : Set X) := ⟨p, hp⟩
  let pU : U := ⟨p, hp.1⟩
  let pV : V := ⟨p, hp.2⟩
  let L := FundamentalGroupoid.map (leftMap U V)
  let R := FundamentalGroupoid.map (rightMap U V)
  let A := FundamentalGroupoid.map (ambientMap U)
  let B := FundamentalGroupoid.map (ambientMap V)
  let cI := chosenWhisker pI
  let cU := leftWhisker U V p hp
  let cV := rightWhisker U V p hp
  let cX := ambientWhisker U V p hp hUV
  let FU := transportFunctor (FundamentalGroupoid.mk pU) cU fU
  let FV := transportFunctor (FundamentalGroupoid.mk pV) cV fV
  have hLI : L ⋙ FU = transportFunctor (FundamentalGroupoid.mk pI) cI
      (fU.comp (L.mapEnd (FundamentalGroupoid.mk pI))) :=
    transport_naturality L (FundamentalGroupoid.mk pI) cI cU
      (leftWhisker_intersection U V p hp) fU
  have hRI : R ⋙ FV = transportFunctor (FundamentalGroupoid.mk pI) cI
      (fV.comp (R.mapEnd (FundamentalGroupoid.mk pI))) :=
    transport_naturality R (FundamentalGroupoid.mk pI) cI cV
      (rightWhisker_intersection U V p hp) fV
  change fU.comp (L.mapEnd (FundamentalGroupoid.mk pI)) =
    fV.comp (R.mapEnd (FundamentalGroupoid.mk pI)) at hf
  have hcomm : L ⋙ FU = R ⋙ FV := by rw [hLI, hRI, hf]
  have push : IsPushout L.toCatHom R.toCatHom A.toCatHom B.toCatHom :=
    ClassicalSVK.classicalOpenCoverPushout U V hU hV hUV
  let up : SingleObj G ⥤ ULift.{u} (SingleObj G) := ULift.upFunctor
  let down : ULift.{u} (SingleObj G) ⥤ SingleObj G := ULift.downFunctor
  have hcommLift : L.toCatHom ≫ (FU ⋙ up).toCatHom =
      R.toCatHom ≫ (FV ⋙ up).toCatHom := by
    apply Cat.ext
    change (L ⋙ FU) ⋙ up = (R ⋙ FV) ⋙ up
    rw [hcomm]
  let desc : FundamentalGroupoid X ⥤ ULift.{u} (SingleObj G) :=
    (push.desc (FU ⋙ up).toCatHom (FV ⋙ up).toCatHom hcommLift).toFunctor
  let D := desc ⋙ down
  have D_left : A ⋙ D = FU := by
    have hdesc := congrArg Cat.Hom.toFunctor
      (push.inl_desc (FU ⋙ up).toCatHom (FV ⋙ up).toCatHom hcommLift)
    change A ⋙ desc = FU ⋙ up at hdesc
    change (A ⋙ desc) ⋙ down = FU
    rw [hdesc]
    rfl
  have D_right : B ⋙ D = FV := by
    have hdesc := congrArg Cat.Hom.toFunctor
      (push.inr_desc (FU ⋙ up).toCatHom (FV ⋙ up).toCatHom hcommLift)
    change B ⋙ desc = FV ⋙ up at hdesc
    change (B ⋙ desc) ⋙ down = FV
    rw [hdesc]
    rfl
  let h := basedHom D (FundamentalGroupoid.mk p)
  have h_left : h.comp (FundamentalGroup.map (ambientMap U) pU) = fU := by
    change basedHom (A ⋙ D) (FundamentalGroupoid.mk pU) = fU
    rw [D_left]
    exact basedHom_transport _ _ (leftWhisker_base U V p hp) _
  have h_right : h.comp (FundamentalGroup.map (ambientMap V) pV) = fV := by
    change basedHom (B ⋙ D) (FundamentalGroupoid.mk pV) = fV
    rw [D_right]
    exact basedHom_transport _ _ (rightWhisker_base U V p hp) _
  refine ⟨h, ⟨h_left, h_right⟩, ?_⟩
  intro k hk
  let K := transportFunctor (FundamentalGroupoid.mk p) cX k
  let H := transportFunctor (FundamentalGroupoid.mk p) cX h
  have K_left : A ⋙ K = FU := by
    change A ⋙ transportFunctor (A.obj (FundamentalGroupoid.mk pU)) cX k = FU
    rw [transport_naturality A (FundamentalGroupoid.mk pU) cU cX
      (ambientWhisker_left U V p hp hUV)]
    change transportFunctor (FundamentalGroupoid.mk pU) cU
      (k.comp (FundamentalGroup.map (ambientMap U) pU)) = FU
    rw [hk.1]
  have K_right : B ⋙ K = FV := by
    change B ⋙ transportFunctor (B.obj (FundamentalGroupoid.mk pV)) cX k = FV
    rw [transport_naturality B (FundamentalGroupoid.mk pV) cV cX
      (ambientWhisker_right U V p hp hUV)]
    change transportFunctor (FundamentalGroupoid.mk pV) cV
      (k.comp (FundamentalGroup.map (ambientMap V) pV)) = FV
    rw [hk.2]
  have H_left : A ⋙ H = FU := by
    change A ⋙ transportFunctor (A.obj (FundamentalGroupoid.mk pU)) cX h = FU
    rw [transport_naturality A (FundamentalGroupoid.mk pU) cU cX
      (ambientWhisker_left U V p hp hUV)]
    change transportFunctor (FundamentalGroupoid.mk pU) cU
      (h.comp (FundamentalGroup.map (ambientMap U) pU)) = FU
    rw [h_left]
  have H_right : B ⋙ H = FV := by
    change B ⋙ transportFunctor (B.obj (FundamentalGroupoid.mk pV)) cX h = FV
    rw [transport_naturality B (FundamentalGroupoid.mk pV) cV cX
      (ambientWhisker_right U V p hp hUV)]
    change transportFunctor (FundamentalGroupoid.mk pV) cV
      (h.comp (FundamentalGroup.map (ambientMap V) pV)) = FV
    rw [h_right]
  have heqLift : (K ⋙ up).toCatHom = (H ⋙ up).toCatHom := by
    apply push.hom_ext
    · apply Cat.ext
      change (A ⋙ K) ⋙ up = (A ⋙ H) ⋙ up
      rw [K_left, H_left]
    · apply Cat.ext
      change (B ⋙ K) ⋙ up = (B ⋙ H) ⋙ up
      rw [K_right, H_right]
  have heq : K = H := by
    have hd := congrArg (fun F : FundamentalGroupoid X ⥤ ULift.{u} (SingleObj G) => F ⋙ down)
      (congrArg Cat.Hom.toFunctor heqLift)
    exact hd
  have hbase := ambientWhisker_base U V p hp hUV
  have hb := congrArg (fun F : FundamentalGroupoid X ⥤ SingleObj G =>
    basedHom F (FundamentalGroupoid.mk p)) heq
  change basedHom (transportFunctor (FundamentalGroupoid.mk p) cX k) (FundamentalGroupoid.mk p) =
    basedHom (transportFunctor (FundamentalGroupoid.mk p) cX h) (FundamentalGroupoid.mk p) at hb
  rw [basedHom_transport _ _ hbase k, basedHom_transport _ _ hbase h] at hb
  exact hb

end

end KnotHolonomy.Topology.BasedVanKampen


