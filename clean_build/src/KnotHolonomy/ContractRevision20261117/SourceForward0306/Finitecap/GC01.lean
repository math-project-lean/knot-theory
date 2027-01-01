import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.ContDiff.Basic
import KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorModel

/-!
GC01 auxiliary scalar double, not the physical closed X.
The construction below is parametric in the literal original carrier F and
its actual boundary subset. No alternative carrier is renamed ActualF.
The original cap and its produced smooth collar must be bound separately;
this prefix does not claim the full GC01 smooth atlas or actual consumer.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Only the two copies of a boundary point are identified. -/
def doubleSetoid {F : Type*} (B : Set F) : Setoid (Bool × F) where
  r x y := x.2 = y.2 ∧ (x.1 = y.1 ∨ x.2 ∈ B)
  iseqv := by
    constructor
    · intro x; exact ⟨rfl, Or.inl rfl⟩
    · intro x y h
      refine ⟨h.1.symm, ?_⟩
      rcases h.2 with hs | hb
      · exact Or.inl hs.symm
      · exact Or.inr (h.1 ▸ hb)
    · intro x y z hxy hyz
      refine ⟨hxy.1.trans hyz.1, ?_⟩
      rcases hxy.2 with hs | hb
      · rcases hyz.2 with ht | hb
        · exact Or.inl (hs.trans ht)
        · exact Or.inr (hxy.1.symm ▸ hb)
      · exact Or.inr hb

/-- The genuine quotient of the two copies of the original F. -/
def Double {F : Type*} (B : Set F) := Quotient (doubleSetoid B)

def inclusion {F : Type*} (B : Set F) (side : Bool) (x : F) : Double B :=
  Quotient.mk (doubleSetoid B) (side,x)

theorem inclusion_eq_iff {F : Type*} (B : Set F) (s t : Bool) (x y : F) :
    inclusion B s x = inclusion B t y ↔ x = y ∧ (s = t ∨ x ∈ B) := by
  exact Quotient.eq

theorem inclusion_injective {F : Type*} (B : Set F) (side : Bool) :
    Injective (inclusion B side) := by
  intro x y h
  exact ((inclusion_eq_iff B side side x y).1 h).1

theorem seam_eq_iff {F : Type*} (B : Set F) (x y : F) :
    inclusion B true x = inclusion B false y ↔ x = y ∧ x ∈ B := by
  rw [inclusion_eq_iff]
  simp

def projection {F : Type*} (B : Set F) : Double B → F :=
  Quotient.lift (fun x : Bool × F => x.2) (fun _ _ h => h.1)

@[simp] theorem projection_inclusion {F : Type*} (B : Set F) (s : Bool) (x : F) :
    projection B (inclusion B s x) = x := rfl

theorem every_point_on_original_copy {F : Type*} (B : Set F) (z : Double B) :
    ∃ side x, inclusion B side x = z := by
  induction z using Quotient.inductionOn with
  | h z => exact ⟨z.1,z.2,rfl⟩

/-- Reflection exchanges the two original copies and fixes their seam. -/
def reflection {F : Type*} (B : Set F) : Double B → Double B :=
  Quotient.lift (fun x : Bool × F => inclusion B (!x.1) x.2) (by
    intro x y h
    apply (inclusion_eq_iff B _ _ _ _).2
    refine ⟨h.1, ?_⟩
    rcases h.2 with hs | hb
    · exact Or.inl (congrArg Bool.not hs)
    · exact Or.inr hb)

@[simp] theorem reflection_inclusion {F : Type*} (B : Set F) (s : Bool) (x : F) :
    reflection B (inclusion B s x) = inclusion B (!s) x := rfl

theorem reflection_involutive {F : Type*} (B : Set F) : Involutive (reflection B) := by
  intro z
  induction z using Quotient.inductionOn with
  | h z =>
    rcases z with ⟨s,x⟩
    cases s <;> rfl

theorem reflection_fixed_iff {F : Type*} (B : Set F) (z : Double B) :
    reflection B z = z ↔ projection B z ∈ B := by
  induction z using Quotient.inductionOn with
  | h z =>
    change inclusion B (!z.1) z.2 = inclusion B z.1 z.2 ↔ z.2 ∈ B
    rw [inclusion_eq_iff]
    cases z.1 <;> simp

instance doubleTopology {F : Type*} [TopologicalSpace F] (B : Set F) : TopologicalSpace (Double B) :=
  inferInstanceAs (TopologicalSpace (Quotient (doubleSetoid B)))

instance doubleCompact {F : Type*} [TopologicalSpace F] [CompactSpace F] (B : Set F) :
    CompactSpace (Double B) :=
  inferInstanceAs (CompactSpace (Quotient (doubleSetoid B)))

theorem inclusion_continuous {F : Type*} [TopologicalSpace F] (B : Set F) (side : Bool) :
    Continuous (inclusion B side) := by
  exact continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

theorem projection_continuous {F : Type*} [TopologicalSpace F] (B : Set F) :
    Continuous (projection B) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact continuous_snd

theorem reflection_continuous {F : Type*} [TopologicalSpace F] (B : Set F) :
    Continuous (reflection B) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact (continuous_quotient_mk' (s := doubleSetoid B)).comp
    ((continuous_of_discreteTopology : Continuous Bool.not).comp continuous_fst |>.prodMk continuous_snd)

/-- Interior opens of a single original copy are genuine quotient opens. -/
theorem inclusion_image_open {F : Type*} [TopologicalSpace F] (B U : Set F)
    (hU : IsOpen U) (hUB : U ⊆ Bᶜ) (side : Bool) :
    IsOpen (inclusion B side '' U) := by
  change IsOpen ((Quotient.mk (doubleSetoid B) : Bool × F → Quotient (doubleSetoid B)) ⁻¹' (inclusion B side '' U))
  have he : (Quotient.mk (doubleSetoid B) : Bool × F → Quotient (doubleSetoid B)) ⁻¹' (inclusion B side '' U) =
      {side} ×ˢ U := by
    ext z
    constructor
    · rintro ⟨x,hx,he⟩
      have hh := (inclusion_eq_iff B side z.1 x z.2).1 he
      refine ⟨?_, hh.1 ▸ hx⟩
      rcases hh.2 with hs | hb
      · exact hs.symm
      · exact False.elim (hUB hx hb)
    · rintro ⟨hs,hx⟩
      exact ⟨z.2,hx,by change inclusion B side z.2 = inclusion B z.1 z.2; rw [hs]⟩
  rw [he]
  exact (isOpen_discrete {side}).prod hU

/-- Hausdorffness is proved for the actual quotient, rather than added to
its output Data. Distinct projected points separate in F; the remaining
case separates in the two open interiors away from the closed boundary. -/
theorem doubleHausdorff {F : Type*} [TopologicalSpace F] [T2Space F]
    (B : Set F) (hB : IsClosed B) : T2Space (Double B) := by
  apply (t2Space_iff (Double B)).2
  intro z w hne
  obtain ⟨s,x,rfl⟩ := every_point_on_original_copy B z
  obtain ⟨t,y,rfl⟩ := every_point_on_original_copy B w
  by_cases hxy : x = y
  · subst y
    have hst : s ≠ t := by intro hs; subst t; exact hne rfl
    have hxB : x ∉ B := by
      intro hb
      exact hne ((inclusion_eq_iff B s t x x).2 ⟨rfl,Or.inr hb⟩)
    refine ⟨inclusion B s '' Bᶜ, inclusion B t '' Bᶜ,
      inclusion_image_open B Bᶜ hB.isOpen_compl (Subset.refl _) s,
      inclusion_image_open B Bᶜ hB.isOpen_compl (Subset.refl _) t,
      ⟨x,hxB,rfl⟩, ⟨x,hxB,rfl⟩, ?_⟩
    apply Set.disjoint_left.mpr
    rintro v ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
    have hh := (inclusion_eq_iff B t s b a).1 he
    rcases hh.2 with hs | hmem
    · exact hst hs.symm
    · exact hb hmem
  · obtain ⟨U,V,hU,hV,hx,hy,hd⟩ := t2_separation hxy
    refine ⟨projection B ⁻¹' U, projection B ⁻¹' V,
      hU.preimage (projection_continuous B), hV.preimage (projection_continuous B), hx, hy, ?_⟩
    exact hd.preimage (projection B)

/-- Local half-collar model. It will be transported through the actual
original collar, not identified with the original cap by a type rename. -/
abbrev HalfProduct (Y : Type*) := Y × {t : ℝ // 0 ≤ t}

def halfBoundary (Y : Type*) : Set (HalfProduct Y) := {z | z.2.val = 0}

def signedNormal (side : Bool) (t : ℝ) : ℝ := if side then t else -t

def halfSeamForward {Y : Type*} : Double (halfBoundary Y) → Y × ℝ :=
  Quotient.lift (fun z : Bool × HalfProduct Y => (z.2.1, signedNormal z.1 z.2.2.val)) (by
    intro z w h
    rcases z with ⟨s,y,t⟩
    rcases w with ⟨r,y',t'⟩
    change (y,t) = (y',t') ∧ (s = r ∨ t.val = 0) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h.1
    rcases h.2 with hs | ht
    · rw [hs]
    · simp [signedNormal, ht])

def halfSeamInverse {Y : Type*} (z : Y × ℝ) : Double (halfBoundary Y) :=
  if h : 0 ≤ z.2 then inclusion (halfBoundary Y) true (z.1,⟨z.2,h⟩)
  else inclusion (halfBoundary Y) false (z.1,⟨-z.2,le_of_lt (neg_pos.mpr (lt_of_not_ge h))⟩)

theorem halfSeamForward_inverse {Y : Type*} (z : Y × ℝ) :
    halfSeamForward (halfSeamInverse z) = z := by
  rcases z with ⟨y,t⟩
  by_cases h : 0 ≤ t
  · simp [halfSeamInverse, h, halfSeamForward, inclusion, signedNormal]
  · simp [halfSeamInverse, h, halfSeamForward, inclusion, signedNormal]

theorem halfSeamInverse_forward {Y : Type*} (z : Double (halfBoundary Y)) :
    halfSeamInverse (halfSeamForward z) = z := by
  induction z using Quotient.inductionOn with
  | h z =>
    rcases z with ⟨s,y,t⟩
    cases s with
    | true =>
      change halfSeamInverse (y,t.val) = inclusion (halfBoundary Y) true (y,t)
      simp only [halfSeamInverse, dif_pos t.property]
    | false =>
      change halfSeamInverse (y,-t.val) = inclusion (halfBoundary Y) false (y,t)
      by_cases ht : 0 ≤ -t.val
      · have hz : t.val = 0 := le_antisymm (neg_nonneg.mp ht) t.property
        rw [halfSeamInverse, dif_pos ht]
        apply (inclusion_eq_iff (halfBoundary Y) true false _ _).2
        refine ⟨?_, Or.inr ?_⟩
        · apply Prod.ext
          · rfl
          · apply Subtype.ext
            simp [hz]
        · change -t.val = 0
          simp [hz]
      · rw [halfSeamInverse, dif_neg ht]
        congr 1
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          exact neg_neg t.val

/-- Explicit seam inverse, including equality of the two representatives
at t=0. No unknown inverse-chart law is an input. -/
def halfSeamEquiv (Y : Type*) : Double (halfBoundary Y) ≃ Y × ℝ where
  toFun := halfSeamForward
  invFun := halfSeamInverse
  left_inv := halfSeamInverse_forward
  right_inv := halfSeamForward_inverse

theorem halfSeamForward_continuous {Y : Type*} [TopologicalSpace Y] :
    Continuous (halfSeamForward : Double (halfBoundary Y) → Y × ℝ) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  have he : (halfSeamForward ∘ Quotient.mk (doubleSetoid (halfBoundary Y))) =
      fun z : Bool × HalfProduct Y => (z.2.1, (if z.1 then (1 : ℝ) else -1) * z.2.2.val) := by
    funext z
    change (z.2.1, signedNormal z.1 z.2.2.val) = _
    cases z.1 <;> simp [signedNormal]
  change Continuous (halfSeamForward ∘ Quotient.mk (doubleSetoid (halfBoundary Y)))
  rw [he]
  exact continuous_snd.fst.prodMk
    (((continuous_of_discreteTopology : Continuous (fun s : Bool => if s then (1 : ℝ) else -1)).comp
      continuous_fst).mul (continuous_subtype_val.comp continuous_snd.snd))

def positiveSeamBranch {Y : Type*} (z : Y × ℝ) : Double (halfBoundary Y) :=
  inclusion (halfBoundary Y) true (z.1,⟨max z.2 0,le_max_right _ _⟩)

def negativeSeamBranch {Y : Type*} (z : Y × ℝ) : Double (halfBoundary Y) :=
  inclusion (halfBoundary Y) false (z.1,⟨max (-z.2) 0,le_max_right _ _⟩)

theorem halfSeamInverse_continuous {Y : Type*} [TopologicalSpace Y] :
    Continuous (halfSeamInverse : Y × ℝ → Double (halfBoundary Y)) := by
  have hp : Continuous (positiveSeamBranch : Y × ℝ → Double (halfBoundary Y)) :=
    (inclusion_continuous (halfBoundary Y) true).comp
      (continuous_fst.prodMk ((continuous_snd.max continuous_const).subtype_mk _))
  have hn : Continuous (negativeSeamBranch : Y × ℝ → Double (halfBoundary Y)) :=
    (inclusion_continuous (halfBoundary Y) false).comp
      (continuous_fst.prodMk ((continuous_snd.neg.max continuous_const).subtype_mk _))
  have he : (halfSeamInverse : Y × ℝ → Double (halfBoundary Y)) =
      fun z => if (0 : ℝ) ≤ z.2 then positiveSeamBranch z else negativeSeamBranch z := by
    funext z
    by_cases hz : 0 ≤ z.2
    · simp only [halfSeamInverse, dif_pos hz, if_pos hz, positiveSeamBranch, max_eq_left hz]
    · have hh : 0 ≤ -z.2 := le_of_lt (neg_pos.mpr (lt_of_not_ge hz))
      simp only [halfSeamInverse, dif_neg hz, if_neg hz, negativeSeamBranch, max_eq_left hh]
  rw [he]
  apply hp.if_le hn continuous_const continuous_snd
  intro z hz
  apply (inclusion_eq_iff (halfBoundary Y) true false _ _).2
  refine ⟨?_, Or.inr ?_⟩
  · apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [hz.symm]
  · change max z.2 0 = 0
    simp [hz.symm]

/-- The actual signed seam chart is a homeomorphism; both directions
are continuous at the glued zero locus by the proved matching equation. -/
def halfSeamHomeomorph (Y : Type*) [TopologicalSpace Y] :
    Double (halfBoundary Y) ≃ₜ Y × ℝ where
  toEquiv := halfSeamEquiv Y
  continuous_toFun := halfSeamForward_continuous
  continuous_invFun := halfSeamInverse_continuous

/-- Each original copy retains exactly its old topology in the double. -/
def copyRangeHomeomorph {F : Type*} [TopologicalSpace F] (B : Set F) (side : Bool) :
    F ≃ₜ Set.range (inclusion B side) where
  toFun x := ⟨inclusion B side x,⟨x,rfl⟩⟩
  invFun z := projection B z.val
  left_inv x := rfl
  right_inv z := by
    apply Subtype.ext
    obtain ⟨x,hx⟩ := z.property
    change inclusion B side (projection B z.val) = z.val
    rw [← hx, projection_inclusion]
  continuous_toFun := (inclusion_continuous B side).subtype_mk _
  continuous_invFun := (projection_continuous B).comp continuous_subtype_val

def interiorProjection {F : Type*} (B : Set F) (side : Bool)
    (z : inclusion B side '' Bᶜ) : ↥(Bᶜ) :=
  ⟨projection B z.val, by
    obtain ⟨x,hx,he⟩ := z.property
    rw [← he, projection_inclusion]
    exact hx⟩

/-- The literal interior inclusion is a homeomorphism onto its actual
open image, not a new smoothing of the original coarse branched model. -/
def interiorRangeHomeomorph {F : Type*} [TopologicalSpace F] (B : Set F) (side : Bool) :
    ↥(Bᶜ) ≃ₜ (inclusion B side '' Bᶜ) where
  toFun x := ⟨inclusion B side x.val,⟨x.val,x.property,rfl⟩⟩
  invFun := interiorProjection B side
  left_inv x := by apply Subtype.ext; rfl
  right_inv z := by
    apply Subtype.ext
    obtain ⟨x,hx,he⟩ := z.property
    change inclusion B side (projection B z.val) = z.val
    rw [← he, projection_inclusion]
  continuous_toFun := ((inclusion_continuous B side).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((projection_continuous B).comp continuous_subtype_val).subtype_mk _

/-- The seam hyperplane and the two signs have their exact original meaning. -/
theorem halfSeamForward_inclusion {Y : Type*} (side : Bool) (y : Y) (t : {r : ℝ // 0 ≤ r}) :
    halfSeamForward (inclusion (halfBoundary Y) side (y,t)) = (y,signedNormal side t.val) := rfl

theorem halfSeam_positive {Y : Type*} (y : Y) (t : {r : ℝ // 0 ≤ r}) :
    (halfSeamEquiv Y) (inclusion (halfBoundary Y) true (y,t)) = (y,t.val) := rfl

theorem halfSeam_negative {Y : Type*} (y : Y) (t : {r : ℝ // 0 ≤ r}) :
    (halfSeamEquiv Y) (inclusion (halfBoundary Y) false (y,t)) = (y,-t.val) := rfl

/-- Literal functorial map between boundary gluings. Boundary preservation
is supplied only for the underlying map, not for any desired double law. -/
def map {F G : Type*} (B : Set F) (C : Set G) (f : F → G) (hf : MapsTo f B C) :
    Double B → Double C :=
  Quotient.lift (fun z : Bool × F => inclusion C z.1 (f z.2)) (by
    intro x y h
    apply (inclusion_eq_iff C _ _ _ _).2
    refine ⟨congrArg f h.1, ?_⟩
    rcases h.2 with hs | hb
    · exact Or.inl hs
    · exact Or.inr (hf hb))

@[simp] theorem map_inclusion {F G : Type*} (B : Set F) (C : Set G)
    (f : F → G) (hf : MapsTo f B C) (side : Bool) (x : F) :
    map B C f hf (inclusion B side x) = inclusion C side (f x) := rfl

theorem map_injective {F G : Type*} (B : Set F) (C : Set G)
    (f : F → G) (hf : MapsTo f B C) (hinj : Injective f)
    (hreflect : ∀ x, f x ∈ C → x ∈ B) : Injective (map B C f hf) := by
  intro z w he
  obtain ⟨s,x,rfl⟩ := every_point_on_original_copy B z
  obtain ⟨t,y,rfl⟩ := every_point_on_original_copy B w
  have hh := (inclusion_eq_iff C s t (f x) (f y)).1 he
  apply (inclusion_eq_iff B s t x y).2
  refine ⟨hinj hh.1, ?_⟩
  rcases hh.2 with hs | hb
  · exact Or.inl hs
  · exact Or.inr (hreflect x hb)

theorem map_continuous {F G : Type*} [TopologicalSpace F] [TopologicalSpace G]
    (B : Set F) (C : Set G) (f : F → G) (hf : MapsTo f B C) (hc : Continuous f) :
    Continuous (map B C f hf) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact (continuous_quotient_mk' (s := doubleSetoid C)).comp
    (continuous_fst.prodMk (hc.comp continuous_snd))

/-- A genuine collar homeomorphism induces an actual double homeomorphism;
this constructor does not manufacture the missing original collar. -/
def mapHomeomorph {F G : Type*} [TopologicalSpace F] [TopologicalSpace G]
    (B : Set F) (C : Set G) (e : F ≃ₜ G) (hB : ∀ x, e x ∈ C ↔ x ∈ B) :
    Double B ≃ₜ Double C where
  toFun := map B C e (fun _ hx => (hB _).2 hx)
  invFun := map C B e.symm (fun y hy => (hB (e.symm y)).1 (by simpa using hy))
  left_inv z := by
    obtain ⟨s,x,rfl⟩ := every_point_on_original_copy B z
    change inclusion B s (e.symm (e x)) = inclusion B s x
    rw [e.symm_apply_apply]
  right_inv z := by
    obtain ⟨s,x,rfl⟩ := every_point_on_original_copy C z
    change inclusion C s (e (e.symm x)) = inclusion C s x
    rw [e.apply_symm_apply]
  continuous_toFun := map_continuous B C e _ e.continuous
  continuous_invFun := map_continuous C B e.symm _ e.symm.continuous

/-- Boundary-chart changes leave the signed normal coordinate unchanged,
including at the actual seam. This is the reflected product readback. -/
theorem halfSeam_transition {Y Z : Type*} (f : Y → Z)
    (z : Double (halfBoundary Y)) :
    halfSeamForward (map (halfBoundary Y) (halfBoundary Z)
      (fun a : HalfProduct Y => (f a.1,a.2)) (fun _ h => h) z) =
      (f (halfSeamForward z).1, (halfSeamForward z).2) := by
  obtain ⟨s,⟨y,t⟩,rfl⟩ := every_point_on_original_copy (halfBoundary Y) z
  rfl

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The actual native boundary of the unchanged original n-fold filled cap. -/
def actualBoundary (x : TargetSpectralPoint) (d : SourceEndpointContracts.SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) : Set (CapFilledCarrier x d n) :=
  (capInteriorOpen x d n hn : Set (CapFilledCarrier x d n))ᶜ

/-- Actual auxiliary double. The parameter F has now been bound to the
literal retained CapFilledCarrier, not replaced by an abstract record. -/
abbrev ActualAuxiliaryDouble (x : TargetSpectralPoint) (d : SourceEndpointContracts.SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) := Double (actualBoundary x d n hn)

theorem actualBoundary_closed (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    IsClosed (actualBoundary x d n hn) :=
  (capInteriorOpen x d n hn).isOpen.isClosed_compl

theorem actualAuxiliaryDouble_compact (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    CompactSpace (ActualAuxiliaryDouble x d n hn) := by
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  exact doubleCompact (actualBoundary x d n hn)

theorem actualAuxiliaryDouble_hausdorff (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    T2Space (ActualAuxiliaryDouble x d n hn) := by
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  exact doubleHausdorff (actualBoundary x d n hn) (actualBoundary_closed x d n hn)

def actualInteriorInclusion (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    capInteriorOpen x d n hn → ActualAuxiliaryDouble x d n hn :=
  fun p => inclusion (actualBoundary x d n hn) true p.val

theorem actualInteriorInclusion_injective (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    Injective (actualInteriorInclusion x d n hn) := by
  intro p q he
  apply Subtype.ext
  exact inclusion_injective (actualBoundary x d n hn) true he

theorem actualInteriorInclusion_continuous (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    Continuous (actualInteriorInclusion x d n hn) :=
  (inclusion_continuous (actualBoundary x d n hn) true).comp continuous_subtype_val

theorem actualInteriorInclusion_open_range (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    IsOpen (Set.range (actualInteriorInclusion x d n hn)) := by
  have he : Set.range (actualInteriorInclusion x d n hn) =
      inclusion (actualBoundary x d n hn) true '' (capInteriorOpen x d n hn : Set _) := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩; exact ⟨p.val,p.property,rfl⟩
    · rintro ⟨p,hp,rfl⟩; exact ⟨⟨p,hp⟩,rfl⟩
  rw [he]
  apply inclusion_image_open _ _ (capInteriorOpen x d n hn).isOpen
  intro p hp
  exact fun hb => hb hp

/-- Reflected seam charts reverse only the signed normal coordinate. -/
def normalReflectionLinear (d : ℕ) : (Fin (d+1) → ℝ) →ₗ[ℝ] (Fin (d+1) → ℝ) where
  toFun x i := if i = 0 then -x i else x i
  map_add' x y := by
    funext i
    by_cases hi : i = 0 <;> simp [hi, neg_add, add_comm]
  map_smul' c x := by
    funext i
    by_cases hi : i = 0 <;> simp [hi]

theorem normalReflectionLinear_involutive (d : ℕ) : Involutive (normalReflectionLinear d) := by
  intro x
  funext i
  by_cases hi : i = 0 <;> simp [normalReflectionLinear, hi]

/-- The negative copy has determinant -1, with no unrelated ambient
orientation or physical cap sign folded into this local calculation. -/
theorem normalReflectionLinear_det (d : ℕ) : LinearMap.det (normalReflectionLinear d) = -1 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin (d+1)))]
  have he : LinearMap.toMatrix (Pi.basisFun ℝ (Fin (d+1))) (Pi.basisFun ℝ (Fin (d+1)))
      (normalReflectionLinear d) = Matrix.diagonal (fun i : Fin (d+1) => if i = 0 then (-1 : ℝ) else 1) := by
    ext i j
    change (if i = 0 then -(Pi.single j 1 : Fin (d+1) → ℝ) i else (Pi.single j 1 : Fin (d+1) → ℝ) i) = _
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hij : i = j <;>
      simp [Matrix.diagonal_apply, Pi.single_apply, hi, hj, hij, eq_comm]
  rw [he, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp

def normalReflectionDerivative (d : ℕ) : (Fin (d+1) → ℝ) →L[ℝ] (Fin (d+1) → ℝ) :=
  (normalReflectionLinear d).toContinuousLinearMap

theorem normalReflection_smooth (d : ℕ) : ContDiff ℝ ∞ (normalReflectionDerivative d) :=
  (normalReflectionDerivative d).contDiff

theorem productTransition_smooth {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (f : E → E') (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : E × ℝ => (f z.1,z.2)) :=
  (hf.comp contDiff_fst).prodMk contDiff_snd

theorem actualBoundary_compact (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    IsCompact (actualBoundary x d n hn) := by
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  exact (actualBoundary_closed x d n hn).isCompact

/-- A finite cover by the actual original native halfspace charts, with
centres on the actual native boundary. This is not a convex good cover. -/
theorem actualBoundary_finite_chart_cover (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    ∃ t : Finset (actualBoundary x d n hn),
      actualBoundary x d n hn ⊆ ⋃ p ∈ t,
        (SourceCapFilledChartedSpace.capFilledChartAt x d n hn p.val).source := by
  classical
  apply (actualBoundary_compact x d n hn).elim_finite_subcover
    (fun p : actualBoundary x d n hn => (SourceCapFilledChartedSpace.capFilledChartAt x d n hn p.val).source)
    (fun p => (SourceCapFilledChartedSpace.capFilledChartAt x d n hn p.val).open_source)
  intro p hp
  exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,
    SourceCapFilledChartedSpace.capFilledChartAt_mem_source x d n hn p⟩

/-- The fixed original halfspace manifold boundary, not an ambient sphere
or the two-dimensional divisor boundary, is the double's gluing locus. -/
theorem actualBoundary_model_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    p ∈ actualBoundary x d n hn ↔ (modelWithCornersEuclideanHalfSpace 4).IsBoundaryPoint p := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
  rfl

def actualBoundaryChartCentres (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    Finset (actualBoundary x d n hn) :=
  Classical.choose (actualBoundary_finite_chart_cover x d n hn)

abbrev ActualBoundaryChartIndex (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :=
  ↥(actualBoundaryChartCentres x d n hn)

def actualBoundaryChartSource (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) : Set (CapFilledCarrier x d n) :=
  (SourceCapFilledChartedSpace.capFilledChartAt x d n hn i.val.val).source

theorem actualBoundaryChartSource_cover (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    actualBoundary x d n hn ⊆ ⋃ i : ActualBoundaryChartIndex x d n hn,
      actualBoundaryChartSource x d n hn i := by
  intro p hp
  have h := Classical.choose_spec (actualBoundary_finite_chart_cover x d n hn) hp
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp h
  obtain ⟨hqt,hp⟩ := Set.mem_iUnion.mp hq
  exact Set.mem_iUnion.mpr ⟨⟨q,hqt⟩,hp⟩

/-- Actual smooth localization on the original full native cap, generated
from its proved finite boundary-chart cover. No collar is assumed. -/
theorem actualBoundaryPartition_exists (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ∃ f : SmoothPartitionOfUnity (ActualBoundaryChartIndex x d n hn)
      (modelWithCornersEuclideanHalfSpace 4) (CapFilledCarrier x d n) (actualBoundary x d n hn),
      f.IsSubordinate (actualBoundaryChartSource x d n hn) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  exact SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersEuclideanHalfSpace 4)
    (actualBoundary_closed x d n hn) (actualBoundaryChartSource x d n hn)
    (fun i => (SourceCapFilledChartedSpace.capFilledChartAt x d n hn i.val.val).open_source)
    (actualBoundaryChartSource_cover x d n hn)

def actualBoundaryPartition (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    SmoothPartitionOfUnity (ActualBoundaryChartIndex x d n hn)
      (modelWithCornersEuclideanHalfSpace 4) (CapFilledCarrier x d n) (actualBoundary x d n hn) :=
  Classical.choose (actualBoundaryPartition_exists x d n hn)

theorem actualBoundaryPartition_subordinate (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    (actualBoundaryPartition x d n hn).IsSubordinate (actualBoundaryChartSource x d n hn) :=
  Classical.choose_spec (actualBoundaryPartition_exists x d n hn)

theorem actualBoundaryPartition_sum (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ∑ᶠ i : ActualBoundaryChartIndex x d n hn, (actualBoundaryPartition x d n hn i) p = 1 := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  exact (actualBoundaryPartition x d n hn).sum_eq_one hp

/-- Smooth zero-extension by an actual supported weight. The unweighted
chart coefficient is not asserted smooth outside its genuine chart source. -/
theorem weighted_chart_smooth {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (U : Set M) (hU : IsOpen U) (w g : M → ℝ)
    (hw : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ w)
    (hg : ContMDiffOn I (modelWithCornersSelf ℝ ℝ) ∞ g U)
    (hs : tsupport w ⊆ U) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun p => w p * g p) := by
  intro p
  by_cases hp : p ∈ U
  · exact hw.contMDiffAt.mul ((hg p hp).contMDiffAt (hU.mem_nhds hp))
  · have hn : p ∉ tsupport w := fun h => hp (hs h)
    have hz : ∀ᶠ q in 𝓝 p, w q = 0 := by
      filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hn] with q hq
      by_contra h
      exact hq (subset_closure h)
    apply (contMDiff_const : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun _ : M => (0 : ℝ))).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [hz] with q hq
    simp only [hq, zero_mul]

def actualBoundaryChartHeight (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) : CapFilledCarrier x d n → ℝ := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  exact fun p => (EuclideanSpace.proj (0 : Fin 4))
    (extChartAt (modelWithCornersEuclideanHalfSpace 4) i.val.val p)

theorem actualBoundaryChartHeight_smoothOn (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ContMDiffOn (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
      (actualBoundaryChartHeight x d n hn i) (actualBoundaryChartSource x d n hn i) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  exact (EuclideanSpace.proj (0 : Fin 4)).contMDiff.comp_contMDiffOn
    (contMDiffOn_extChartAt (n := ∞) (I := modelWithCornersEuclideanHalfSpace 4) (x := i.val.val))

def actualWeightedBoundaryHeight (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) : CapFilledCarrier x d n → ℝ :=
  fun p => (actualBoundaryPartition x d n hn i) p * actualBoundaryChartHeight x d n hn i p

theorem actualWeightedBoundaryHeight_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
      (actualWeightedBoundaryHeight x d n hn i) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  exact weighted_chart_smooth (modelWithCornersEuclideanHalfSpace 4)
    (actualBoundaryChartSource x d n hn i)
    (SourceCapFilledChartedSpace.capFilledChartAt x d n hn i.val.val).open_source
    (actualBoundaryPartition x d n hn i) (actualBoundaryChartHeight x d n hn i)
    (actualBoundaryPartition x d n hn i).contMDiff (actualBoundaryChartHeight_smoothOn x d n hn i)
    (actualBoundaryPartition_subordinate x d n hn i)

/-- Actual smooth candidate for a native boundary defining function.
Transversality and the resulting collar flow are separate remaining proofs. -/
def actualBoundaryDefiningCandidate (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    CapFilledCarrier x d n → ℝ :=
  fun p => ∑ i : ActualBoundaryChartIndex x d n hn, actualWeightedBoundaryHeight x d n hn i p

theorem actualBoundaryDefiningCandidate_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
      (actualBoundaryDefiningCandidate x d n hn) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  exact ContMDiff.sum (fun i _ => actualWeightedBoundaryHeight_smooth x d n hn i)

/-- Every original chart takes values in the genuine half-space, even before
restricting its source. Thus these actual height coefficients are nonnegative. -/
theorem actualBoundaryChartHeight_nonneg (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) (p : CapFilledCarrier x d n) :
    0 ≤ actualBoundaryChartHeight x d n hn i p := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  exact (chartAt (EuclideanHalfSpace 4) i.val.val p).property

theorem actualBoundaryDefiningCandidate_nonneg (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) : 0 ≤ actualBoundaryDefiningCandidate x d n hn p := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg ((actualBoundaryPartition x d n hn).nonneg i p)
    (actualBoundaryChartHeight_nonneg x d n hn i p)

/-- Boundary height vanishes in every actual chart meeting the point, not
just the preferred chart at that point. -/
theorem actualBoundaryChartHeight_zero (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) (p : CapFilledCarrier x d n)
    (hp : p ∈ actualBoundary x d n hn)
    (hs : p ∈ actualBoundaryChartSource x d n hn i) :
    actualBoundaryChartHeight x d n hn i p = 0 := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := chartAt (EuclideanHalfSpace 4) i.val.val
  have hsource : p ∈ e.source := hs
  have hb := (actualBoundary_model_readback x d n hn p).mp hp
  have hnot := (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint p).mp hb
  apply le_antisymm _ (actualBoundaryChartHeight_nonneg x d n hn i p)
  by_contra h
  have hpos : 0 < actualBoundaryChartHeight x d n hn i p := lt_of_not_ge h
  apply hnot
  apply (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace 4) i.val.val) hsource).mpr
  have hes : p ∈ (e.extend I).source := by simpa only [OpenPartialHomeomorph.extend_source] using hsource
  have ht := (e.extend I).map_source hes
  rw [OpenPartialHomeomorph.extend_target] at ht ⊢
  rw [interior_inter, (e.open_target.preimage I.continuous_symm).interior_eq]
  refine ⟨ht.1, ?_⟩
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact hpos

/-- The actual globally smooth candidate vanishes on the original boundary;
unsupported chart values never enter this assertion. -/
theorem actualBoundaryDefiningCandidate_zero (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    actualBoundaryDefiningCandidate x d n hn p = 0 := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  apply Finset.sum_eq_zero
  intro i _
  change (actualBoundaryPartition x d n hn i) p * actualBoundaryChartHeight x d n hn i p = 0
  by_cases hs : p ∈ actualBoundaryChartSource x d n hn i
  · rw [actualBoundaryChartHeight_zero x d n hn i p hp hs, mul_zero]
  · have hw : (actualBoundaryPartition x d n hn i) p = 0 := by
      by_contra h
      exact hs (actualBoundaryPartition_subordinate x d n hn i (subset_closure h))
    rw [hw, zero_mul]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.seam_eq_iff
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.reflection_fixed_iff
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.doubleCompact
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.inclusion_continuous

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.doubleHausdorff

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.halfSeamEquiv

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.halfSeamHomeomorph

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.interiorRangeHomeomorph

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.mapHomeomorph

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualAuxiliaryDouble_compact
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualAuxiliaryDouble_hausdorff
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualInteriorInclusion_open_range

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.normalReflectionLinear_det
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.productTransition_smooth

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualBoundary_finite_chart_cover
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualBoundary_model_readback

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualBoundaryPartition
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualBoundaryPartition_sum

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualBoundaryDefiningCandidate_smooth

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualBoundaryDefiningCandidate_nonneg

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualBoundaryChartHeight_zero

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualBoundaryDefiningCandidate_zero
