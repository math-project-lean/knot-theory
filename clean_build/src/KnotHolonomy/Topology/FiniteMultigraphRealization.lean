import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-! The actual finite endpoint quotient. Normal forms below are set theoretic;
no disjoint-union topology on normal forms is used for the realization. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open Set Topology
open scoped unitInterval

namespace KnotHolonomy.Topology.FiniteMultigraphRealization

universe u v
variable {V E : Type u}

abbrev Raw (V E : Type u) := V ⊕ (E × I)
abbrev InteriorParameter := Set.Ioo (0 : ℝ) 1
abbrev Normal (V E : Type u) := V ⊕ (E × InteriorParameter)

variable (src dst : E → V)

def normalize : Raw V E → Normal V E
  | .inl v => .inl v
  | .inr (e, t) =>
    if h0 : (t : ℝ) = 0 then .inl (src e)
    else if h1 : (t : ℝ) = 1 then .inl (dst e)
    else .inr (e, ⟨t, lt_of_le_of_ne t.property.1 (Ne.symm h0),
      lt_of_le_of_ne t.property.2 h1⟩)

@[simp] theorem normalize_vertex (v : V) : normalize src dst (.inl v) = .inl v := rfl
@[simp] theorem normalize_zero (e : E) : normalize src dst (.inr (e, 0)) = .inl (src e) := by
  simp [normalize]
@[simp] theorem normalize_one (e : E) : normalize src dst (.inr (e, 1)) = .inl (dst e) := by
  simp [normalize]

@[simp] theorem normalize_interior (e : E) (t : InteriorParameter) :
    normalize src dst (.inr (e, ⟨t, t.property.1.le, t.property.2.le⟩)) = .inr (e, t) := by
  simp [normalize, ne_of_gt t.property.1, ne_of_lt t.property.2]

def representative : Normal V E → Raw V E
  | .inl v => .inl v
  | .inr (e, t) => .inr (e, ⟨t, t.property.1.le, t.property.2.le⟩)

@[simp] theorem normalize_representative (n : Normal V E) :
    normalize src dst (representative n) = n := by
  rcases n with v | ⟨e, t⟩ <;> simp [representative]

def endpointSetoid : Setoid (Raw V E) where
  r a b := normalize src dst a = normalize src dst b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

abbrev Realization := Quotient (endpointSetoid src dst)

inductive EndpointRel : Raw V E → Raw V E → Prop
  | start (e : E) : EndpointRel (.inr (e, 0)) (.inl (src e))
  | finish (e : E) : EndpointRel (.inr (e, 1)) (.inl (dst e))

private theorem endpointRel_normal {a b : Raw V E} (h : EndpointRel src dst a b) :
    normalize src dst a = normalize src dst b := by
  cases h <;> simp

private theorem raw_eqv_representative (a : Raw V E) :
    Relation.EqvGen (EndpointRel src dst) a (representative (normalize src dst a)) := by
  rcases a with v | ⟨e, t⟩
  · exact .refl _
  · by_cases h0 : (t : ℝ) = 0
    · have ht : t = 0 := Subtype.ext h0
      subst t
      simpa [representative] using Relation.EqvGen.rel _ _ (EndpointRel.start (src := src) (dst := dst) e)
    · by_cases h1 : (t : ℝ) = 1
      · have ht : t = 1 := Subtype.ext h1
        subst t
        simpa [representative] using Relation.EqvGen.rel _ _ (EndpointRel.finish (src := src) (dst := dst) e)
      · simp only [normalize, h0, ↓reduceDIte, h1, representative]
        exact .refl _

theorem normalize_eq_iff_eqvGen (a b : Raw V E) :
    normalize src dst a = normalize src dst b ↔ Relation.EqvGen (EndpointRel src dst) a b := by
  constructor
  · intro h
    have ha := raw_eqv_representative src dst a
    have hb := raw_eqv_representative src dst b
    rw [h] at ha
    exact .trans _ _ _ ha (.symm _ _ hb)
  · intro h
    induction h with
    | rel _ _ h => exact endpointRel_normal src dst h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def quotientMap : Raw V E → Realization src dst := Quotient.mk (endpointSetoid src dst)

@[simp] theorem quotientMap_eq_iff (a b : Raw V E) :
    quotientMap src dst a = quotientMap src dst b ↔ normalize src dst a = normalize src dst b :=
  Quotient.eq

theorem quotientMap_eq_iff_eqvGen (a b : Raw V E) :
    quotientMap src dst a = quotientMap src dst b ↔ Relation.EqvGen (EndpointRel src dst) a b :=
  (quotientMap_eq_iff src dst a b).trans (normalize_eq_iff_eqvGen src dst a b)

def normalForm : Realization src dst → Normal V E :=
  Quotient.lift (normalize src dst) (fun _ _ h => h)

@[simp] theorem normalForm_mk (a : Raw V E) :
    normalForm src dst (quotientMap src dst a) = normalize src dst a := rfl

theorem normalForm_injective : Function.Injective (normalForm src dst) := by
  intro a b
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      exact fun h => Quotient.sound h

theorem quotientMap_surjective : Function.Surjective (quotientMap src dst) :=
  @Quotient.mk'_surjective (Raw V E) (endpointSetoid src dst)

section Topology
variable [TopologicalSpace V] [DiscreteTopology V]
  [TopologicalSpace E] [DiscreteTopology E]

theorem continuous_quotientMap : Continuous (quotientMap src dst) := continuous_quotient_mk'
theorem isQuotientMap_quotientMap : IsQuotientMap (quotientMap src dst) :=
  isQuotientMap_quotient_mk'

def quotientContinuousMap : C(Raw V E, Realization src dst) :=
  ⟨quotientMap src dst, continuous_quotientMap src dst⟩

def vertexMap : C(V, Realization src dst) :=
  ⟨fun v => quotientMap src dst (.inl v), (continuous_quotientMap src dst).comp continuous_inl⟩

def edgeMap (e : E) : C(I, Realization src dst) :=
  ⟨fun t => quotientMap src dst (.inr (e, t)),
    (continuous_quotientMap src dst).comp (continuous_inr.comp (continuous_const.prodMk continuous_id))⟩

@[simp] theorem edgeMap_zero (e : E) : edgeMap src dst e 0 = vertexMap src dst (src e) := by
  apply Quotient.sound
  change normalize src dst _ = normalize src dst _
  simp
@[simp] theorem edgeMap_one (e : E) : edgeMap src dst e 1 = vertexMap src dst (dst e) := by
  apply Quotient.sound
  change normalize src dst _ = normalize src dst _
  simp

def edgePath (e : E) : Path (vertexMap src dst (src e)) (vertexMap src dst (dst e)) where
  toContinuousMap := edgeMap src dst e
  source' := edgeMap_zero src dst e
  target' := edgeMap_one src dst e

theorem vertexMap_injective : Function.Injective (vertexMap src dst) := by
  intro a b h
  have hn := (quotientMap_eq_iff src dst (.inl a) (.inl b)).mp h
  exact Sum.inl.inj hn

def interiorMap (e : E) : C(InteriorParameter, Realization src dst) :=
  (edgeMap src dst e).comp ⟨fun t => ⟨t, t.property.1.le, t.property.2.le⟩,
    continuous_subtype_val.subtype_mk _⟩

@[simp] theorem normalForm_interiorMap (e : E) (t : InteriorParameter) :
    normalForm src dst (interiorMap src dst e t) = .inr (e, t) := normalize_interior src dst e t

theorem interior_eq_iff (e f : E) (s t : InteriorParameter) :
    interiorMap src dst e s = interiorMap src dst f t ↔ e = f ∧ s = t := by
  constructor
  · intro h
    have hn := congrArg (normalForm src dst) h
    simpa using hn
  · rintro ⟨rfl, rfl⟩
    rfl

theorem interiorMap_injective (e : E) : Function.Injective (interiorMap src dst e) :=
  fun _ _ h => ((interior_eq_iff src dst e e _ _).mp h).2

theorem parallel_interiors_ne {e f : E} (hef : e ≠ f) (s t : InteriorParameter) :
    interiorMap src dst e s ≠ interiorMap src dst f t :=
  fun h => hef ((interior_eq_iff src dst e f s t).mp h).1

theorem loop_edgeMap_not_injective (e : E) (h : src e = dst e) :
    ¬ Function.Injective (edgeMap src dst e) := by
  intro hinj
  have he : edgeMap src dst e 0 = edgeMap src dst e 1 := by simp [h]
  have : (0 : I) = 1 := hinj he
  exact zero_ne_one (congrArg (fun t : I => (t : ℝ)) this)

/-! An actual polynomial fingerprint, used to prove separation and recover open edge coordinates. -/

variable [DecidableEq V] [DecidableEq E]
abbrev FeatureSpace (V E : Type u) := (V → ℝ) × ((E → ℝ) × (E → ℝ))

def normalFingerprint : Normal V E → FeatureSpace V E
  | .inl v => (Pi.single v 1, 0, 0)
  | .inr (e, t) =>
    ((1 - (t : ℝ)) • Pi.single (src e) 1 + (t : ℝ) • Pi.single (dst e) 1,
      ((t : ℝ) * (1 - t)) • Pi.single e 1,
      ((t : ℝ) * ((t : ℝ) * (1 - t))) • Pi.single e 1)

def rawFingerprint : Raw V E → FeatureSpace V E
  | .inl v => (Pi.single v 1, 0, 0)
  | .inr (e, t) =>
    ((1 - (t : ℝ)) • Pi.single (src e) 1 + (t : ℝ) • Pi.single (dst e) 1,
      ((t : ℝ) * (1 - t)) • Pi.single e 1,
      ((t : ℝ) * ((t : ℝ) * (1 - t))) • Pi.single e 1)

theorem rawFingerprint_normalize (a : Raw V E) :
    rawFingerprint src dst a = normalFingerprint src dst (normalize src dst a) := by
  rcases a with v | ⟨e, t⟩
  · rfl
  · by_cases h0 : (t : ℝ) = 0
    · simp [normalize, rawFingerprint, normalFingerprint, h0]
    · by_cases h1 : (t : ℝ) = 1
      · simp [normalize, rawFingerprint, normalFingerprint, h0, h1]
      · simp [normalize, rawFingerprint, normalFingerprint, h0, h1]

private theorem normalFingerprint_injective : Function.Injective (normalFingerprint src dst) := by
  intro a b h
  rcases a with v | ⟨e, s⟩ <;> rcases b with w | ⟨f, t⟩
  · have hv := congrArg (fun x : FeatureSpace V E => x.1 v) h
    have hvw : v = w := by simpa [normalFingerprint, Pi.single_apply] using hv.symm
    exact congrArg Sum.inl hvw
  · have he := congrArg (fun x : FeatureSpace V E => x.2.1 f) h
    have hp : 0 < (t : ℝ) * (1 - t) := mul_pos t.property.1 (sub_pos.mpr t.property.2)
    simp only [normalFingerprint, Prod.fst, Prod.snd, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at he
    linarith
  · have he := congrArg (fun x : FeatureSpace V E => x.2.1 e) h
    have hp : 0 < (s : ℝ) * (1 - s) := mul_pos s.property.1 (sub_pos.mpr s.property.2)
    simp only [normalFingerprint, Prod.fst, Prod.snd, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at he
    linarith
  · have ha := congrArg (fun x : FeatureSpace V E => x.2.1 e) h
    have hb := congrArg (fun x : FeatureSpace V E => x.2.2 e) h
    have hp : 0 < (s : ℝ) * (1 - s) := mul_pos s.property.1 (sub_pos.mpr s.property.2)
    have hef : e = f := by
      by_contra hne
      simp only [normalFingerprint, Prod.fst, Prod.snd, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, smul_eq_mul, mul_one, mul_zero] at ha
      linarith
    subst f
    simp [normalFingerprint] at ha hb
    have hst : (s : ℝ) = t := by
      apply mul_right_cancel₀ (ne_of_gt hp)
      simpa only [← ha] using hb
    have ht : s = t := Subtype.ext hst
    subst t
    rfl

private theorem continuous_rawFingerprint : Continuous (rawFingerprint src dst) := by
  apply continuous_sum_dom.mpr
  constructor
  · exact continuous_of_discreteTopology
  · change Continuous (fun p : E × I =>
      ((1 - (p.2 : ℝ)) • Pi.single (src p.1) 1 + (p.2 : ℝ) • Pi.single (dst p.1) 1,
        ((p.2 : ℝ) * (1 - p.2)) • Pi.single p.1 1,
        ((p.2 : ℝ) * ((p.2 : ℝ) * (1 - p.2))) • Pi.single p.1 1))
    have hs : Continuous (fun p : E × I => (Pi.single (src p.1) (1 : ℝ) : V → ℝ)) :=
      (show Continuous (fun e : E => (Pi.single (src e) (1 : ℝ) : V → ℝ)) from continuous_of_discreteTopology).comp continuous_fst
    have hd : Continuous (fun p : E × I => (Pi.single (dst p.1) (1 : ℝ) : V → ℝ)) :=
      (show Continuous (fun e : E => (Pi.single (dst e) (1 : ℝ) : V → ℝ)) from continuous_of_discreteTopology).comp continuous_fst
    have he : Continuous (fun p : E × I => (Pi.single p.1 (1 : ℝ) : E → ℝ)) :=
      (show Continuous (fun e : E => (Pi.single e (1 : ℝ) : E → ℝ)) from continuous_of_discreteTopology).comp continuous_fst
    have ht : Continuous (fun p : E × I => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
    exact (((continuous_const.sub ht).smul hs).add (ht.smul hd)).prodMk
      (((ht.mul (continuous_const.sub ht)).smul he).prodMk
        ((ht.mul (ht.mul (continuous_const.sub ht))).smul he))

def fingerprint : C(Realization src dst, FeatureSpace V E) :=
  ⟨Quotient.lift (rawFingerprint src dst) (fun a b h => by
    rw [rawFingerprint_normalize src dst a, rawFingerprint_normalize src dst b, h]),
    (continuous_rawFingerprint src dst).quotient_lift _⟩

@[simp] theorem fingerprint_mk (a : Raw V E) :
    fingerprint src dst (quotientMap src dst a) = rawFingerprint src dst a := rfl

theorem fingerprint_normalForm (x : Realization src dst) :
    fingerprint src dst x = normalFingerprint src dst (normalForm src dst x) := by
  induction x using Quotient.inductionOn with | _ a => exact rawFingerprint_normalize src dst a

theorem fingerprint_injective : Function.Injective (fingerprint src dst) := by
  intro a b h
  apply normalForm_injective src dst
  apply normalFingerprint_injective src dst
  simpa only [fingerprint_normalForm] using h

instance realizationT2Space : T2Space (Realization src dst) :=
  T2Space.of_injective_continuous (fingerprint_injective src dst) (fingerprint src dst).continuous

variable [Fintype V] [Fintype E]

instance realizationCompactSpace : CompactSpace (Realization src dst) := inferInstance

theorem quotientMap_proper : IsProperMap (quotientMap src dst) :=
  (continuous_quotientMap src dst).isProperMap

theorem quotientMap_closed : IsClosedMap (quotientMap src dst) :=
  (quotientMap_proper src dst).isClosedMap

def restrictedQuotient (S : Set (Realization src dst)) :
    C((quotientMap src dst) ⁻¹' S, S) := (quotientContinuousMap src dst).restrictPreimage S

theorem restrictedQuotient_proper (S : Set (Realization src dst)) :
    IsProperMap (restrictedQuotient src dst S) :=
  (quotientMap_proper src dst).restrictPreimage S

theorem restrictedQuotient_surjective (S : Set (Realization src dst)) :
    Function.Surjective (restrictedQuotient src dst S) :=
  (quotientMap_surjective src dst).restrictPreimage S

theorem restrictedQuotient_isQuotientMap (S : Set (Realization src dst)) :
    IsQuotientMap (restrictedQuotient src dst S) :=
  (restrictedQuotient_proper src dst S).isClosedMap.isQuotientMap
    (restrictedQuotient src dst S).continuous (restrictedQuotient_surjective src dst S)

/-! Saturated open edge charts and all-incident vertex stars. -/

theorem realization_cases (x : Realization src dst) :
    (∃ v, x = vertexMap src dst v) ∨ ∃ e t, x = interiorMap src dst e t := by
  rcases hn : normalForm src dst x with v | ⟨e, t⟩
  · left
    refine ⟨v, normalForm_injective src dst ?_⟩
    simpa [vertexMap] using hn
  · right
    refine ⟨e, t, normalForm_injective src dst ?_⟩
    simpa using hn

@[simp] theorem fingerprint_vertex (v : V) :
    fingerprint src dst (vertexMap src dst v) = (Pi.single v 1, 0, 0) := rfl
@[simp] theorem fingerprint_interior (e : E) (t : InteriorParameter) :
    fingerprint src dst (interiorMap src dst e t) = normalFingerprint src dst (.inr (e, t)) := rfl

def edgeOpen (e : E) : Set (Realization src dst) := Set.range (interiorMap src dst e)

@[simp] theorem interior_mem_edgeOpen (e f : E) (t : InteriorParameter) :
    interiorMap src dst f t ∈ edgeOpen src dst e ↔ f = e := by
  constructor
  · rintro ⟨s, hs⟩
    exact ((interior_eq_iff src dst e f s t).mp hs).1.symm
  · rintro rfl
    exact ⟨t, rfl⟩

@[simp] theorem vertex_not_mem_edgeOpen (e : E) (v : V) :
    vertexMap src dst v ∉ edgeOpen src dst e := by
  rintro ⟨s, hs⟩
  have hn := congrArg (normalForm src dst) hs
  simp [vertexMap] at hn

theorem edgeOpen_eq_positive (e : E) :
    edgeOpen src dst e = {x | 0 < (fingerprint src dst x).2.1 e} := by
  ext x
  rcases realization_cases src dst x with ⟨v, rfl⟩ | ⟨f, t, rfl⟩
  · simp
  · have hp : 0 < (t : ℝ) * (1 - t) := mul_pos t.property.1 (sub_pos.mpr t.property.2)
    by_cases hef : f = e
    · subst f
      simp [normalFingerprint, hp]
    · simp [normalFingerprint, Pi.single_apply, hef, Ne.symm hef]

theorem isOpen_edgeOpen (e : E) : IsOpen (edgeOpen src dst e) := by
  rw [edgeOpen_eq_positive]
  exact isOpen_lt continuous_const ((continuous_apply e).comp (fingerprint src dst).continuous.snd.fst)

def edgeCoordinate (e : E) (x : edgeOpen src dst e) : InteriorParameter :=
  ⟨(fingerprint src dst x).2.2 e / (fingerprint src dst x).2.1 e, by
    rcases x.property with ⟨t, ht⟩
    rw [← ht]
    have hp : (t : ℝ) * (1 - t) ≠ 0 :=
      ne_of_gt (mul_pos t.property.1 (sub_pos.mpr t.property.2))
    simp [normalFingerprint, hp]⟩

@[simp] theorem edgeCoordinate_interior (e : E) (t : InteriorParameter) :
    edgeCoordinate src dst e ⟨interiorMap src dst e t, ⟨t, rfl⟩⟩ = t := by
  apply Subtype.ext
  have hp : (t : ℝ) * (1 - t) ≠ 0 :=
    ne_of_gt (mul_pos t.property.1 (sub_pos.mpr t.property.2))
  simp [edgeCoordinate, normalFingerprint, hp]

theorem continuous_edgeCoordinate (e : E) : Continuous (edgeCoordinate src dst e) := by
  apply Continuous.subtype_mk
  apply Continuous.div
  · exact ((continuous_apply e).comp ((fingerprint src dst).continuous.comp continuous_subtype_val).snd.snd)
  · exact ((continuous_apply e).comp ((fingerprint src dst).continuous.comp continuous_subtype_val).snd.fst)
  · intro x
    exact ne_of_gt ((Set.ext_iff.mp (edgeOpen_eq_positive src dst e) x.val).mp x.property)

def interiorChart (e : E) : InteriorParameter ≃ₜ edgeOpen src dst e where
  toFun t := ⟨interiorMap src dst e t, ⟨t, rfl⟩⟩
  invFun := edgeCoordinate src dst e
  left_inv := edgeCoordinate_interior src dst e
  right_inv x := by
    rcases x with ⟨x, t, rfl⟩
    apply Subtype.ext
    simp
  continuous_toFun := (interiorMap src dst e).continuous.subtype_mk _
  continuous_invFun := continuous_edgeCoordinate src dst e

theorem interiorMap_isOpenEmbedding (e : E) : IsOpenEmbedding (interiorMap src dst e) :=
  (isOpen_edgeOpen src dst e).isOpenEmbedding_subtypeVal.comp (interiorChart src dst e).isOpenEmbedding

private def starNormal (v : V) (ε : ℝ) : Normal V E → Prop
  | .inl w => w = v
  | .inr (e, t) => (src e = v ∧ (t : ℝ) < ε) ∨ (dst e = v ∧ 1 - ε < (t : ℝ))

def vertexStar (v : V) (ε : ℝ) : Set (Realization src dst) :=
  {x | starNormal src dst v ε (normalForm src dst x)}

@[simp] theorem vertex_mem_vertexStar (v w : V) (ε : ℝ) :
    vertexMap src dst w ∈ vertexStar src dst v ε ↔ w = v := Iff.rfl

@[simp] theorem interior_mem_vertexStar (v : V) (ε : ℝ) (e : E) (t : InteriorParameter) :
    interiorMap src dst e t ∈ vertexStar src dst v ε ↔
      (src e = v ∧ (t : ℝ) < ε) ∨ (dst e = v ∧ 1 - ε < (t : ℝ)) := by
  simp only [vertexStar, mem_ofPred_eq, normalForm_interiorMap, starNormal]

theorem raw_edge_mem_vertexStar (v : V) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (e : E) (t : I) : quotientMap src dst (.inr (e, t)) ∈ vertexStar src dst v ε ↔
      (src e = v ∧ (t : ℝ) < ε) ∨ (dst e = v ∧ 1 - ε < (t : ℝ)) := by
  by_cases h0 : (t : ℝ) = 0
  · have hlow : ¬ 1 - ε < (0 : ℝ) := by linarith
    simp [vertexStar, normalize, h0, starNormal, hε, hlow]
  · by_cases h1 : (t : ℝ) = 1
    · have hhigh : ¬ (1 : ℝ) < ε := by linarith
      have hlow : 1 - ε < (1 : ℝ) := by linarith
      simp [vertexStar, normalize, h0, h1, starNormal, hhigh, hlow]
    · simp [vertexStar, normalize, h0, h1, starNormal]

theorem isOpen_vertexStar (v : V) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    IsOpen (vertexStar src dst v ε) := by
  apply (isQuotientMap_quotientMap src dst).isCoinducing.isOpen_preimage.mp
  apply isOpen_sum_iff.mpr
  constructor
  · change IsOpen {w : V | w = v}
    exact isOpen_discrete _
  · have ht : Continuous (fun p : E × I => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
    have hs : IsOpen {p : E × I | src p.1 = v ∧ (p.2 : ℝ) < ε} :=
      ((isOpen_discrete {e : E | src e = v}).preimage continuous_fst).inter
        (isOpen_lt ht continuous_const)
    have hd : IsOpen {p : E × I | dst p.1 = v ∧ 1 - ε < (p.2 : ℝ)} :=
      ((isOpen_discrete {e : E | dst e = v}).preimage continuous_fst).inter
        (isOpen_lt continuous_const ht)
    have heq : Sum.inr ⁻¹' ((quotientMap src dst) ⁻¹' vertexStar src dst v ε) =
        {p : E × I | src p.1 = v ∧ (p.2 : ℝ) < ε} ∪
        {p : E × I | dst p.1 = v ∧ 1 - ε < (p.2 : ℝ)} := by
      ext ⟨e, t⟩
      exact raw_edge_mem_vertexStar src dst v ε hε hε' e t
    rw [heq]
    exact hs.union hd

theorem vertexStar_saturated (v : V) (ε : ℝ) {a b : Raw V E}
    (h : Relation.EqvGen (EndpointRel src dst) a b) :
    quotientMap src dst a ∈ vertexStar src dst v ε ↔
      quotientMap src dst b ∈ vertexStar src dst v ε := by
  rw [(quotientMap_eq_iff_eqvGen src dst a b).mpr h]

theorem source_arm_mem_vertexStar (v : V) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (e : E) (he : src e = v) (t : I) (ht : (t : ℝ) < ε) :
    edgeMap src dst e t ∈ vertexStar src dst v ε :=
  (raw_edge_mem_vertexStar src dst v ε hε hε' e t).mpr (Or.inl ⟨he, ht⟩)

theorem target_arm_mem_vertexStar (v : V) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (e : E) (he : dst e = v) (t : I) (ht : 1 - ε < (t : ℝ)) :
    edgeMap src dst e t ∈ vertexStar src dst v ε :=
  (raw_edge_mem_vertexStar src dst v ε hε hε' e t).mpr (Or.inr ⟨he, ht⟩)
/-! Proper time products justify joint continuous descent, including arbitrary subsets. -/

def timeQuotient : C(I × Raw V E, I × Realization src dst) :=
  (ContinuousMap.id I).prodMap (quotientContinuousMap src dst)

theorem timeQuotient_proper : IsProperMap (timeQuotient src dst) :=
  isProperMap_id.prodMap (quotientMap_proper src dst)

theorem timeQuotient_surjective : Function.Surjective (timeQuotient src dst) := by
  rintro ⟨t, x⟩
  rcases quotientMap_surjective src dst x with ⟨a, ha⟩
  exact ⟨(t, a), Prod.ext rfl ha⟩

theorem timeQuotient_isQuotientMap : IsQuotientMap (timeQuotient src dst) :=
  (timeQuotient_proper src dst).isClosedMap.isQuotientMap
    (timeQuotient src dst).continuous (timeQuotient_surjective src dst)

variable {Y : Type v} [TopologicalSpace Y]

def jointDescent (f : C(I × Raw V E, Y))
    (h : ∀ t a b, normalize src dst a = normalize src dst b → f (t, a) = f (t, b)) :
    C(I × Realization src dst, Y) where
  toFun p := Quotient.lift (fun a => f (p.1, a)) (h p.1) p.2
  continuous_toFun := (timeQuotient_isQuotientMap src dst).continuous_iff.mpr f.continuous

@[simp] theorem jointDescent_mk (f : C(I × Raw V E, Y))
    (h : ∀ t a b, normalize src dst a = normalize src dst b → f (t, a) = f (t, b))
    (t : I) (a : Raw V E) : jointDescent src dst f h (t, quotientMap src dst a) = f (t, a) := rfl

theorem jointDescent_unique (f : C(I × Raw V E, Y))
    (h : ∀ t a b, normalize src dst a = normalize src dst b → f (t, a) = f (t, b))
    (g : C(I × Realization src dst, Y))
    (hg : ∀ t a, g (t, quotientMap src dst a) = f (t, a)) : g = jointDescent src dst f h := by
  ext ⟨t, x⟩
  rcases quotientMap_surjective src dst x with ⟨a, rfl⟩
  exact hg t a

def timeRestrictedQuotient (S : Set (Realization src dst)) :
    C(I × (quotientMap src dst) ⁻¹' S, I × S) :=
  (ContinuousMap.id I).prodMap (restrictedQuotient src dst S)

theorem timeRestrictedQuotient_proper (S : Set (Realization src dst)) :
    IsProperMap (timeRestrictedQuotient src dst S) :=
  isProperMap_id.prodMap (restrictedQuotient_proper src dst S)

theorem timeRestrictedQuotient_surjective (S : Set (Realization src dst)) :
    Function.Surjective (timeRestrictedQuotient src dst S) := by
  rintro ⟨t, x⟩
  rcases restrictedQuotient_surjective src dst S x with ⟨a, ha⟩
  exact ⟨(t, a), Prod.ext rfl ha⟩

theorem timeRestrictedQuotient_isQuotientMap (S : Set (Realization src dst)) :
    IsQuotientMap (timeRestrictedQuotient src dst S) :=
  (timeRestrictedQuotient_proper src dst S).isClosedMap.isQuotientMap
    (timeRestrictedQuotient src dst S).continuous (timeRestrictedQuotient_surjective src dst S)

private def restrictedSection (S : Set (Realization src dst)) (x : S) :
    (quotientMap src dst) ⁻¹' S := (restrictedQuotient_surjective src dst S x).choose

private theorem restrictedSection_spec (S : Set (Realization src dst)) (x : S) :
    restrictedQuotient src dst S (restrictedSection src dst S x) = x :=
  (restrictedQuotient_surjective src dst S x).choose_spec

def restrictedJointDescent (S : Set (Realization src dst))
    (f : C(I × (quotientMap src dst) ⁻¹' S, Y))
    (h : ∀ t a b, restrictedQuotient src dst S a = restrictedQuotient src dst S b →
      f (t, a) = f (t, b)) : C(I × S, Y) where
  toFun p := f (p.1, restrictedSection src dst S p.2)
  continuous_toFun := by
    apply (timeRestrictedQuotient_isQuotientMap src dst S).continuous_iff.mpr
    convert f.continuous using 1
    ext ⟨t, a⟩
    exact h t _ _ (restrictedSection_spec src dst S (restrictedQuotient src dst S a))

@[simp] theorem restrictedJointDescent_mk (S : Set (Realization src dst))
    (f : C(I × (quotientMap src dst) ⁻¹' S, Y))
    (h : ∀ t a b, restrictedQuotient src dst S a = restrictedQuotient src dst S b →
      f (t, a) = f (t, b)) (t : I) (a : (quotientMap src dst) ⁻¹' S) :
    restrictedJointDescent src dst S f h (t, restrictedQuotient src dst S a) = f (t, a) :=
  h t _ _ (restrictedSection_spec src dst S (restrictedQuotient src dst S a))

theorem restrictedJointDescent_unique (S : Set (Realization src dst))
    (f : C(I × (quotientMap src dst) ⁻¹' S, Y))
    (h : ∀ t a b, restrictedQuotient src dst S a = restrictedQuotient src dst S b →
      f (t, a) = f (t, b)) (g : C(I × S, Y))
    (hg : ∀ t a, g (t, restrictedQuotient src dst S a) = f (t, a)) :
    g = restrictedJointDescent src dst S f h := by
  ext ⟨t, x⟩
  rcases restrictedQuotient_surjective src dst S x with ⟨a, rfl⟩
  rw [restrictedJointDescent_mk]
  exact hg t a
end Topology

/-! The full endpoint multigraph retains loops and parallel edges. Its auxiliary
simple graph is used only for vertex reachability. -/

def endpointGraph : Graph V E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e v w := (src e = v ∧ dst e = w) ∨ (src e = w ∧ dst e = v)
  isLink_symm := by
    intro e _
    constructor
    intro v w h
    exact h.elim (fun h => Or.inr h) (fun h => Or.inl h)
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w h h'
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> aesop
  edge_mem_iff_exists_isLink := by
    intro e
    exact ⟨fun _ => ⟨src e, dst e, Or.inl ⟨rfl, rfl⟩⟩, fun _ => Set.mem_univ _⟩
  left_mem_of_isLink := by
    intro e x y h
    exact Set.mem_univ x

@[simp] theorem endpointGraph_isLink (e : E) (v w : V) :
    (endpointGraph src dst).IsLink e v w ↔
      (src e = v ∧ dst e = w) ∨ (src e = w ∧ dst e = v) := Iff.rfl

@[simp] theorem endpointGraph_vertexSet : (endpointGraph src dst).vertexSet = Set.univ := rfl
@[simp] theorem endpointGraph_edgeSet : (endpointGraph src dst).edgeSet = Set.univ := rfl

def underlying : SimpleGraph V where
  Adj v w := v ≠ w ∧ ∃ e, (endpointGraph src dst).IsLink e v w
  symm := by
    constructor
    intro v w h
    rcases h with ⟨hne, e, he⟩
    exact ⟨hne.symm, e, he.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem underlying_adj (v w : V) : (underlying src dst).Adj v w ↔
    v ≠ w ∧ ∃ e, (src e = v ∧ dst e = w) ∨ (src e = w ∧ dst e = v) := Iff.rfl

theorem endpoints_reachable (e : E) : (underlying src dst).Reachable (src e) (dst e) := by
  by_cases h : src e = dst e
  · rw [h]
  · exact (show (underlying src dst).Adj (src e) (dst e) from
      ⟨h, e, Or.inl ⟨rfl, rfl⟩⟩).reachable

/-! A finite discrete component index is a label space, not the realization topology. -/

def ComponentIndex := (underlying src dst).ConnectedComponent
instance componentIndexTopology : TopologicalSpace (ComponentIndex src dst) := ⊥
instance componentIndexDiscrete : DiscreteTopology (ComponentIndex src dst) := ⟨rfl⟩
instance componentIndexFinite [Finite V] : Finite (ComponentIndex src dst) :=
  inferInstanceAs (Finite (underlying src dst).ConnectedComponent)

def componentVertex (v : V) : ComponentIndex src dst := (underlying src dst).connectedComponentMk v

@[simp] theorem componentVertex_eq_iff (v w : V) :
    componentVertex src dst v = componentVertex src dst w ↔ (underlying src dst).Reachable v w :=
  SimpleGraph.ConnectedComponent.eq

theorem componentVertex_endpoints (e : E) : componentVertex src dst (src e) = componentVertex src dst (dst e) :=
  SimpleGraph.ConnectedComponent.sound (endpoints_reachable src dst e)

private def rawComponentLabel : Raw V E → ComponentIndex src dst
  | .inl v => componentVertex src dst v
  | .inr (e, _) => componentVertex src dst (src e)

private theorem rawComponentLabel_compatible {a b : Raw V E}
    (h : normalize src dst a = normalize src dst b) :
    rawComponentLabel src dst a = rawComponentLabel src dst b := by
  have he := (normalize_eq_iff_eqvGen src dst a b).mp h
  clear h
  induction he with
  | rel _ _ h =>
    cases h with
    | start => rfl
    | finish e => exact componentVertex_endpoints src dst e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

section ConnectedTopology
variable [TopologicalSpace V] [DiscreteTopology V]
  [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def componentMap : C(Realization src dst, ComponentIndex src dst) :=
  ⟨Quotient.lift (rawComponentLabel src dst) (fun _ _ h => rawComponentLabel_compatible src dst h), by
    apply Continuous.quotient_lift
    apply continuous_sum_dom.mpr
    constructor
    · exact continuous_of_discreteTopology
    · exact (show Continuous (fun e : E => componentVertex src dst (src e)) from
        continuous_of_discreteTopology).comp continuous_fst⟩

@[simp] theorem componentMap_vertex (v : V) :
    componentMap src dst (vertexMap src dst v) = componentVertex src dst v := rfl

@[simp] theorem componentMap_edge (e : E) (t : I) :
    componentMap src dst (edgeMap src dst e t) = componentVertex src dst (src e) := rfl

theorem componentMap_surjective : Function.Surjective (componentMap src dst) := by
  intro c
  change (underlying src dst).ConnectedComponent at c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v => exact ⟨vertexMap src dst v, rfl⟩

def adjPath {v w : V} (h : (underlying src dst).Adj v w) :
    Path (vertexMap src dst v) (vertexMap src dst w) := by
  let e : E := h.2.choose
  have he : (src e = v ∧ dst e = w) ∨ (src e = w ∧ dst e = v) := h.2.choose_spec
  by_cases hd : src e = v ∧ dst e = w
  · exact (edgePath src dst e).cast (congrArg (vertexMap src dst) hd.1.symm)
      (congrArg (vertexMap src dst) hd.2.symm)
  · have hr := he.resolve_left hd
    exact (edgePath src dst e).symm.cast (congrArg (vertexMap src dst) hr.2.symm)
      (congrArg (vertexMap src dst) hr.1.symm)

def walkPath {v w : V} (p : (underlying src dst).Walk v w) :
    Path (vertexMap src dst v) (vertexMap src dst w) := by
  induction p with
  | nil => exact Path.refl _
  | cons h p ih => exact (adjPath src dst h).trans ih

theorem vertices_joined_of_reachable {v w : V} (h : (underlying src dst).Reachable v w) :
    Joined (vertexMap src dst v) (vertexMap src dst w) := ⟨walkPath src dst h.some⟩

def intervalPrefix (t : I) : Path (0 : I) t where
  toFun s := ⟨(s : ℝ) * (t : ℝ), mul_nonneg s.property.1 t.property.1, by
    nlinarith [s.property.1, s.property.2, t.property.1, t.property.2]⟩
  continuous_toFun := (continuous_subtype_val.mul continuous_const).subtype_mk _
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp

def edgePrefixPath (e : E) (t : I) :
    Path (vertexMap src dst (src e)) (edgeMap src dst e t) :=
  ((intervalPrefix t).map (edgeMap src dst e).continuous).cast (edgeMap_zero src dst e).symm rfl

private theorem root_joined_all (r : V) (h : ∀ v, (underlying src dst).Reachable r v)
    (x : Realization src dst) : Joined (vertexMap src dst r) x := by
  rcases realization_cases src dst x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
  · exact vertices_joined_of_reachable src dst (h v)
  · exact (vertices_joined_of_reachable src dst (h (src e))).trans
      ⟨edgePrefixPath src dst e ⟨t, t.property.1.le, t.property.2.le⟩⟩

theorem pathConnectedSpace_of_connected (h : (underlying src dst).Connected) :
    PathConnectedSpace (Realization src dst) := by
  let r : V := Classical.choice h.nonempty
  exact ⟨⟨vertexMap src dst r⟩, fun x y =>
    (root_joined_all src dst r (h r) x).symm.trans (root_joined_all src dst r (h r) y)⟩

theorem realization_nonempty_iff : Nonempty (Realization src dst) ↔ Nonempty V := by
  constructor
  · rintro ⟨x⟩
    rcases realization_cases src dst x with ⟨v, _⟩ | ⟨e, _, _⟩
    · exact ⟨v⟩
    · exact ⟨src e⟩
  · rintro ⟨v⟩
    exact ⟨vertexMap src dst v⟩

theorem connected_of_connectedSpace (h : ConnectedSpace (Realization src dst)) :
    (underlying src dst).Connected := by
  let :=  h
  let : ConnectedSpace (ComponentIndex src dst) :=
    (componentMap_surjective src dst).connectedSpace (componentMap src dst).continuous
  have : Subsingleton (ComponentIndex src dst) := subsingleton_of_preconnected_totallyDisconnected
  let : Nonempty V := (realization_nonempty_iff src dst).mp inferInstance
  exact ⟨fun v w => (componentVertex_eq_iff src dst v w).mp (Subsingleton.elim _ _)⟩

theorem connectedSpace_iff : ConnectedSpace (Realization src dst) ↔ (underlying src dst).Connected := by
  constructor
  · exact connected_of_connectedSpace src dst
  · intro h
    let :=  pathConnectedSpace_of_connected src dst h
    infer_instance

theorem pathConnectedSpace_iff : PathConnectedSpace (Realization src dst) ↔ (underlying src dst).Connected := by
  constructor
  · intro h
    let :=  h
    exact connected_of_connectedSpace src dst inferInstance
  · exact pathConnectedSpace_of_connected src dst

instance realizationIsEmpty [IsEmpty V] : IsEmpty (Realization src dst) := by
  constructor
  intro x
  rcases realization_cases src dst x with ⟨v, _⟩ | ⟨e, _, _⟩
  · exact isEmptyElim v
  · exact isEmptyElim (src e)

theorem not_connectedSpace_of_empty [IsEmpty V] : ¬ ConnectedSpace (Realization src dst) := by
  intro h
  have hn := (realization_nonempty_iff src dst).mp h.toNonempty
  exact not_nonempty_iff.mpr inferInstance hn

private def noEdgeValue [IsEmpty E] (x : Realization src dst) : V :=
  Sum.elim id (fun p => isEmptyElim p.1) (normalForm src dst x)

def noEdgeHomeomorph [IsEmpty E] : Realization src dst ≃ₜ V where
  toFun := noEdgeValue src dst
  invFun := vertexMap src dst
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ a =>
      rcases a with v | ⟨e, t⟩
      · rfl
      · exact isEmptyElim e
  right_inv _ := rfl
  continuous_toFun := by
    apply (isQuotientMap_quotientMap src dst).continuous_iff.mpr
    apply continuous_sum_dom.mpr
    constructor
    · exact continuous_of_discreteTopology
    · rw [continuous_iff_continuousAt]
      intro p
      exact isEmptyElim p.1
  continuous_invFun := (vertexMap src dst).continuous

theorem singleton_noEdge_pathConnectedSpace [IsEmpty E] [Unique V] :
    PathConnectedSpace (Realization src dst) := by
  apply pathConnectedSpace_of_connected
  exact SimpleGraph.Connected.of_subsingleton

theorem vertexStar_eq_singleton_of_isolated (v : V) (ε : ℝ)
    (h : ∀ e, src e ≠ v ∧ dst e ≠ v) : vertexStar src dst v ε = {vertexMap src dst v} := by
  ext x
  rcases realization_cases src dst x with ⟨w, rfl⟩ | ⟨e, t, rfl⟩
  · simpa only [vertex_mem_vertexStar, Set.mem_singleton_iff] using
      (vertexMap_injective src dst).eq_iff.symm
  · have hnv : interiorMap src dst e t ≠ vertexMap src dst v := by
      intro he
      have hn := congrArg (normalForm src dst) he
      simp [vertexMap] at hn
    simp [h e, hnv]

theorem isolated_vertex_isOpen (v : V) (h : ∀ e, src e ≠ v ∧ dst e ≠ v) :
    IsOpen ({vertexMap src dst v} : Set (Realization src dst)) := by
  rw [← vertexStar_eq_singleton_of_isolated src dst v (1 / 3) h]
  exact isOpen_vertexStar src dst v (1 / 3) (by norm_num) (by norm_num)

end ConnectedTopology

section FiniteNeighborhoods
variable [TopologicalSpace V] [DiscreteTopology V]
  [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem vertexStar_basis (v : V) (U : Set (Realization src dst)) (hU : IsOpen U)
    (hv : vertexMap src dst v ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ vertexStar src dst v ε ⊆ U := by
  let As : E → Set I := fun e => if src e = v then (edgeMap src dst e) ⁻¹' U else Set.univ
  let At : E → Set I := fun e => if dst e = v then (edgeMap src dst e) ⁻¹' U else Set.univ
  have hAs : IsOpen (⋂ e, As e) := isOpen_iInter_of_finite (fun e => by
    dsimp [As]
    split_ifs
    · exact hU.preimage (edgeMap src dst e).continuous
    · exact isOpen_univ)
  have hAt : IsOpen (⋂ e, At e) := isOpen_iInter_of_finite (fun e => by
    dsimp [At]
    split_ifs
    · exact hU.preimage (edgeMap src dst e).continuous
    · exact isOpen_univ)
  have hs0 : (0 : I) ∈ ⋂ e, As e := by
    simp only [Set.mem_iInter]
    intro e
    dsimp [As]
    split_ifs with he
    · simpa [he] using hv
    · exact Set.mem_univ _
  have ht1 : (1 : I) ∈ ⋂ e, At e := by
    simp only [Set.mem_iInter]
    intro e
    dsimp [At]
    split_ifs with he
    · simpa [he] using hv
    · exact Set.mem_univ _
  rcases Metric.isOpen_iff.mp hAs 0 hs0 with ⟨δs, hδs, hBs⟩
  rcases Metric.isOpen_iff.mp hAt 1 ht1 with ⟨δt, hδt, hBt⟩
  let ε := min δs (min δt (1 / 3))
  have hε : 0 < ε := lt_min hδs (lt_min hδt (by norm_num))
  have hεs : ε ≤ δs := min_le_left _ _
  have hεt : ε ≤ δt := (min_le_right _ _).trans (min_le_left _ _)
  have hεc : ε ≤ 1 / 3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, by linarith, ?_⟩
  intro x hx
  rcases realization_cases src dst x with ⟨w, rfl⟩ | ⟨e, t, rfl⟩
  · have hw := (vertex_mem_vertexStar src dst v w ε).mp hx
    simpa [hw] using hv
  · rcases (interior_mem_vertexStar src dst v ε e t).mp hx with ⟨he, ht⟩ | ⟨he, ht⟩
    · let t' : I := ⟨t, t.property.1.le, t.property.2.le⟩
      have hb : t' ∈ Metric.ball (0 : I) δs := by
        change dist (t : ℝ) 0 < δs
        simpa [Real.dist_eq, abs_of_nonneg t.property.1.le] using lt_of_lt_of_le ht hεs
      have hm := Set.mem_iInter.mp (hBs hb) e
      simpa [As, he, t', interiorMap, ContinuousMap.comp_apply] using hm
    · let t' : I := ⟨t, t.property.1.le, t.property.2.le⟩
      have hb : t' ∈ Metric.ball (1 : I) δt := by
        change dist (t : ℝ) 1 < δt
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.property.2.le)]
        linarith
      have hm := Set.mem_iInter.mp (hBt hb) e
      simpa [At, he, t', interiorMap, ContinuousMap.comp_apply] using hm

def edgeImage (e : E) : Set (Realization src dst) := Set.range (edgeMap src dst e)

theorem edgeImage_compact (e : E) : IsCompact (edgeImage src dst e) :=
  isCompact_range (edgeMap src dst e).continuous

theorem edgeImage_closed (e : E) : IsClosed (edgeImage src dst e) :=
  (edgeImage_compact src dst e).isClosed

theorem vertexImage_finite : Set.Finite (Set.range (vertexMap src dst)) := Set.finite_range _

theorem realization_closed_cover :
    Set.range (vertexMap src dst) ∪ (⋃ e, edgeImage src dst e) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  rcases realization_cases src dst x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr (Set.mem_iUnion.mpr ⟨e, ⟨⟨t, t.property.1.le, t.property.2.le⟩, rfl⟩⟩)

theorem quotient_fiber_compact (x : Realization src dst) :
    IsCompact ((quotientMap src dst) ⁻¹' {x}) :=
  (quotientMap_proper src dst).isCompact_preimage isCompact_singleton

theorem restrictedQuotient_closed (S : Set (Realization src dst)) :
    IsClosedMap (restrictedQuotient src dst S) := (restrictedQuotient_proper src dst S).isClosedMap

end FiniteNeighborhoods
end KnotHolonomy.Topology.FiniteMultigraphRealization