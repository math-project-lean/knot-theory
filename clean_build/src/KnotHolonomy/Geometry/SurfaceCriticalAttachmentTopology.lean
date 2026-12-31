import KnotHolonomy.Geometry.SurfaceCriticalHandleModification
import KnotHolonomy.Geometry.SurfaceRegularSublevelAtlas
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Logic.Relation

/-! Actual seam-generated adjunction topology and original-carrier rounding.
The raw max-profile recognition is topological; no smooth corner claim is made. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v w
namespace KnotHolonomy.Geometry.SurfaceCriticalAttachmentTopology

abbrev OldCut {X : Type u} (h : X → ℝ) (a : ℝ) : Type u := {x : X // h x ≤ a}
abbrev GlueSeam {X : Type u} {C : Type v}
    (h : X → ℝ) (a : ℝ) (j : C → X) : Type v := {z : C // h (j z) ≤ a}
def glueOld {X : Type u} {C : Type v}
    (h : X → ℝ) (a : ℝ) (j : C → X) (z : GlueSeam h a j) : OldCut h a :=
  ⟨j z.val, z.property⟩
def glueRel {X : Type u} {C : Type v}
    (h : X → ℝ) (a : ℝ) (j : C → X) (x y : OldCut h a ⊕ C) : Prop :=
  ∃ z : GlueSeam h a j, x = Sum.inl (glueOld h a j z) ∧ y = Sum.inr z.val
def glueSetoid {X : Type u} {C : Type v}
    (h : X → ℝ) (a : ℝ) (j : C → X) : Setoid (OldCut h a ⊕ C) :=
  Relation.EqvGen.setoid (glueRel h a j)
abbrev Adjunction {X : Type u} {C : Type v}
    (h : X → ℝ) (a : ℝ) (j : C → X) : Type (max u v) := Quotient (glueSetoid h a j)
def classOf {X : Type u} {C : Type v}
    (h : X → ℝ) (a : ℝ) (j : C → X) : OldCut h a ⊕ C → Adjunction h a j :=
  @Quotient.mk' _ (glueSetoid h a j)
abbrev UnionCarrier {X : Type u} {C : Type v}
    (h : X → ℝ) (a : ℝ) (j : C → X) : Type u := {x : X // h x ≤ a ∨ x ∈ range j}
def fold {X : Type u} {C : Type v}
    (h : X → ℝ) (a : ℝ) (j : C → X) : OldCut h a ⊕ C → UnionCarrier h a j
  | Sum.inl q => ⟨q.val, Or.inl q.property⟩
  | Sum.inr z => ⟨j z, Or.inr ⟨z,rfl⟩⟩

theorem attaching_maps_continuous
    {X : Type u} {C : Type v} [TopologicalSpace X] [TopologicalSpace C]
    (h : X → ℝ) (a : ℝ) (j : C → X) (hj : Continuous j) :
    Continuous (glueOld h a j) ∧ Continuous (Subtype.val : GlueSeam h a j → C) :=
  ⟨(hj.comp continuous_subtype_val).subtype_mk _, continuous_subtype_val⟩

theorem generated_relation_iff_fold
    {X : Type u} {C : Type v} (h : X → ℝ) (a : ℝ) (j : C → X)
    (hj : Injective j) (x y : OldCut h a ⊕ C) :
    Relation.EqvGen (glueRel h a j) x y ↔ fold h a j x = fold h a j y := by
  constructor
  · intro hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨z,rfl,rfl⟩ := hxy
      rfl
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro he
    have hv := congrArg Subtype.val he
    cases x with
    | inl q =>
      cases y with
      | inl r =>
        have heq : q = r := Subtype.ext hv
        subst r
        exact .refl _
      | inr z =>
        change q.val = j z at hv
        let s : GlueSeam h a j := ⟨z, by rw [← hv]; exact q.property⟩
        exact .rel _ _ ⟨s, congrArg Sum.inl (Subtype.ext hv), rfl⟩
    | inr z =>
      cases y with
      | inl q =>
        change j z = q.val at hv
        let s : GlueSeam h a j := ⟨z, by rw [hv]; exact q.property⟩
        exact .symm _ _ (.rel _ _ ⟨s, congrArg Sum.inl (Subtype.ext hv.symm), rfl⟩)
      | inr w =>
        change j z = j w at hv
        have heq := hj hv
        subst w
        exact .refl _

theorem fold_continuous
    {X : Type u} {C : Type v} [TopologicalSpace X] [TopologicalSpace C]
    (h : X → ℝ) (a : ℝ) (j : C → X) (hj : Continuous j) :
    Continuous (fold h a j) := by
  have hL : Continuous (fun q : OldCut h a =>
      (⟨q.val,Or.inl q.property⟩ : UnionCarrier h a j)) :=
    continuous_subtype_val.subtype_mk _
  have hR : Continuous (fun z : C =>
      (⟨j z,Or.inr ⟨z,rfl⟩⟩ : UnionCarrier h a j)) := hj.subtype_mk _
  convert hL.sumElim hR using 1
  funext z
  cases z <;> rfl

theorem fold_isClosedMap
    {X : Type u} {C : Type v} [TopologicalSpace X] [TopologicalSpace C]
    [T2Space X] [CompactSpace C]
    (h : X → ℝ) (a : ℝ) (j : C → X)
    (hh : Continuous h) (hj : Continuous j) : IsClosedMap (fold h a j) := by
  have hOld : IsClosed {x : X | h x ≤ a} := isClosed_le hh continuous_const
  have hL : IsClosedMap (fun q : OldCut h a =>
      (⟨q.val,Or.inl q.property⟩ : UnionCarrier h a j)) :=
    hOld.isClosedMap_subtype_val.subtype_mk _
  have hR : IsClosedMap (fun z : C =>
      (⟨j z,Or.inr ⟨z,rfl⟩⟩ : UnionCarrier h a j)) := hj.isClosedMap.subtype_mk _
  convert hL.sumElim hR using 1
  funext z
  cases z <;> rfl

theorem fold_surjective {X : Type u} {C : Type v}
    (h : X → ℝ) (a : ℝ) (j : C → X) : Surjective (fold h a j) := by
  intro q
  rcases q.property with hq | ⟨z,hz⟩
  · exact ⟨Sum.inl ⟨q.val,hq⟩, Subtype.ext rfl⟩
  · exact ⟨Sum.inr z, Subtype.ext hz⟩

theorem adjunction_to_union
    {X : Type u} {C : Type v} [TopologicalSpace X] [TopologicalSpace C]
    [T2Space X] [CompactSpace C]
    (h : X → ℝ) (a : ℝ) (j : C → X)
    (hh : Continuous h) (hc : Continuous j) (hi : Injective j) :
    ∃ e : Adjunction h a j ≃ₜ UnionCarrier h a j,
      (∀ z : OldCut h a ⊕ C, e (classOf h a j z) = fold h a j z) ∧
      (∀ z : OldCut h a ⊕ C, e.symm (fold h a j z) = classOf h a j z) ∧
      Topology.IsQuotientMap (fold h a j) := by
  have hFC := fold_continuous h a j hc
  have hFQ := (fold_isClosedMap h a j hh hc).isQuotientMap hFC (fold_surjective h a j)
  have hRespect : ∀ x y, (glueSetoid h a j).r x y → fold h a j x = fold h a j y :=
    fun x y hxy => (generated_relation_iff_fold h a j hi x y).mp hxy
  let qMap : Adjunction h a j → UnionCarrier h a j := Quotient.lift (fold h a j) hRespect
  have hMap : Continuous qMap := hFC.quotient_lift hRespect
  have hInj : Injective qMap := by
    intro x y he
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        exact Quotient.sound ((generated_relation_iff_fold h a j hi x y).mpr he)
  have hSurj : Surjective qMap := by
    intro q
    obtain ⟨z,hz⟩ := fold_surjective h a j q
    exact ⟨classOf h a j z,hz⟩
  let e : Adjunction h a j ≃ UnionCarrier h a j := Equiv.ofBijective qMap ⟨hInj,hSurj⟩
  have hComp : e.symm ∘ fold h a j = classOf h a j := by
    funext z
    change e.symm (e (classOf h a j z)) = classOf h a j z
    exact e.symm_apply_apply _
  have hInv : Continuous e.symm := hFQ.continuous_iff.mpr (by
    rw [hComp]
    exact continuous_quotient_mk')
  let E : Adjunction h a j ≃ₜ UnionCarrier h a j :=
    { toEquiv := e, continuous_toFun := hMap, continuous_invFun := hInv }
  refine ⟨E,fun _ => rfl,?_,hFQ⟩
  intro z
  change E.symm (E (classOf h a j z)) = _
  exact E.symm_apply_apply _

theorem adjunction_universal
    {X : Type u} {C : Type v} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace C] [TopologicalSpace T]
    (h : X → ℝ) (a : ℝ) (j : C → X)
    (kOld : C(OldCut h a, T)) (kCell : C(C, T))
    (hMatch : ∀ z : GlueSeam h a j, kOld (glueOld h a j z) = kCell z.val) :
    ∃! k : C(Adjunction h a j, T),
      (∀ q : OldCut h a, k (classOf h a j (Sum.inl q)) = kOld q) ∧
      (∀ z : C, k (classOf h a j (Sum.inr z)) = kCell z) := by
  let F : OldCut h a ⊕ C → T := Sum.elim kOld kCell
  have hRespect : ∀ x y, (glueSetoid h a j).r x y → F x = F y := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨z,rfl,rfl⟩ := hxy
      exact hMatch z
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let k : C(Adjunction h a j,T) :=
    ⟨Quotient.lift F hRespect, (kOld.continuous.sumElim kCell.continuous).quotient_lift hRespect⟩
  refine ⟨k,⟨fun _ => rfl,fun _ => rfl⟩,?_⟩
  intro k' hk'
  apply ContinuousMap.ext
  intro x
  induction x using Quotient.inductionOn with
  | h z =>
    cases z with
    | inl q => exact hk'.1 q
    | inr z => exact hk'.2 z


open SurfaceLocalGeometry SurfaceCriticalHandleModification
open SurfaceRegularLevelFlow SurfaceRegularLevelAtlas
open StandardDiskManifold

def cellDomain (idx : Fin 3) (ε : ℝ) : Set Plane :=
  if idx.val = 0 then Metric.closedBall 0 (Real.sqrt (2 * ε))
  else if idx.val = 1 then {z | z 1 ^ 2 ≤ ε ∧ z 0 ^ 2 ≤ ε + z 1 ^ 2}
  else Metric.closedBall 0 (Real.sqrt ε)
abbrev Cell (idx : Fin 3) (ε : ℝ) : Type := ↥(cellDomain idx ε)

private theorem pair_zero (p : ℝ × ℝ) : pairPlaneEquiv p 0 = p.1 := by
  have h := pairPlaneEquiv.symm_apply_apply p
  change (pairPlaneEquiv p 0,pairPlaneEquiv p 1) = p at h
  exact congrArg Prod.fst h
private theorem pair_one (p : ℝ × ℝ) : pairPlaneEquiv p 1 = p.2 := by
  have h := pairPlaneEquiv.symm_apply_apply p
  change (pairPlaneEquiv p 0,pairPlaneEquiv p 1) = p at h
  exact congrArg Prod.snd h
private theorem norm_sq (z : Plane) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two]
private theorem eval_zero_continuous : Continuous (fun z : Plane => z 0) :=
  continuous_fst.comp pairPlaneEquiv.symm.continuous
private theorem eval_one_continuous : Continuous (fun z : Plane => z 1) :=
  continuous_snd.comp pairPlaneEquiv.symm.continuous

theorem cell_norm_sq_bound (idx : Fin 3) (ε : ℝ) (hε : 0 < ε)
    (z : Plane) (hz : z ∈ cellDomain idx ε) : ‖z‖ ^ 2 ≤ 3 * ε := by
  fin_cases idx
  · change z ∈ Metric.closedBall 0 (Real.sqrt (2 * ε)) at hz
    have hn : ‖z‖ ≤ Real.sqrt (2 * ε) := by simpa using hz
    have hs := Real.sq_sqrt (by positivity : 0 ≤ 2 * ε)
    nlinarith [norm_nonneg z,Real.sqrt_nonneg (2 * ε)]
  · change z 1 ^ 2 ≤ ε ∧ z 0 ^ 2 ≤ ε + z 1 ^ 2 at hz
    rw [norm_sq]
    linarith [hz.1,hz.2]
  · change z ∈ Metric.closedBall 0 (Real.sqrt ε) at hz
    have hn : ‖z‖ ≤ Real.sqrt ε := by simpa using hz
    have hs := Real.sq_sqrt hε.le
    nlinarith [norm_nonneg z,Real.sqrt_nonneg ε]

theorem cell_isCompact (idx : Fin 3) (ε : ℝ) (hε : 0 < ε) :
    IsCompact (cellDomain idx ε) := by
  fin_cases idx
  · exact isCompact_closedBall _ _
  · change IsCompact {z : Plane | z 1 ^ 2 ≤ ε ∧ z 0 ^ 2 ≤ ε + z 1 ^ 2}
    have hClosed : IsClosed {z : Plane | z 1 ^ 2 ≤ ε ∧ z 0 ^ 2 ≤ ε + z 1 ^ 2} :=
      (isClosed_le (eval_one_continuous.pow 2) continuous_const).inter
        (isClosed_le (eval_zero_continuous.pow 2)
          (continuous_const.add (eval_one_continuous.pow 2)))
    apply (isCompact_closedBall (0 : Plane) (Real.sqrt (3 * ε))).of_isClosed_subset hClosed
    intro z hz
    have hn := cell_norm_sq_bound 1 ε hε z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    have hs := Real.sq_sqrt (by positivity : 0 ≤ 3 * ε)
    nlinarith [norm_nonneg z,Real.sqrt_nonneg (3 * ε)]
  · exact isCompact_closedBall _ _

/-- Literal positive scaling of the unchanged actual unit disk. -/
def scaledDiskHomeo (R : ℝ) (hR : 0 < R) :
    Disk ≃ₜ ↥(Metric.closedBall (0 : Plane) R) where
  toFun d := ⟨R • (d : Plane),by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_le_mul_of_nonneg_left (disk_norm_le_one d) hR.le).trans_eq (mul_one R)⟩
  invFun z := ⟨R⁻¹ • z.val,by
    change R⁻¹ • z.val ∈ Metric.closedBall (0 : Plane) 1
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    have hz : ‖z.val‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property
    have he : R⁻¹ * R = 1 := inv_mul_cancel₀ hR.ne'
    exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hR.le)).trans_eq he⟩
  left_inv d := by
    apply Subtype.ext
    simp [smul_smul,hR.ne']
  right_inv z := by
    apply Subtype.ext
    simp [smul_smul,hR.ne']
  continuous_toFun := by
    apply Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    change Continuous (fun d : Disk => R • (d : Plane))
    exact (continuous_const : Continuous (fun _ : Disk => R)).smul
      (continuous_subtype_val : Continuous (Subtype.val : Disk → Plane))
  continuous_invFun := by
    apply (Topology.IsEmbedding.subtypeVal
      (p := fun z : Plane => z ∈ KnotHolonomy.Dots.SharedGeometry.closedD2)).isInducing.continuous_iff.mpr
    change Continuous (fun z : ↥(Metric.closedBall (0 : Plane) R) => (R⁻¹ : ℝ) • z.val)
    exact (continuous_const : Continuous
      (fun _ : ↥(Metric.closedBall (0 : Plane) R) => (R⁻¹ : ℝ))).smul
      (continuous_subtype_val : Continuous
        (Subtype.val : ↥(Metric.closedBall (0 : Plane) R) → Plane))


private theorem J_sq (x : J) : (x : ℝ) ^ 2 ≤ 1 := by
  have hl := x.property.1
  have hh := x.property.2
  have hp := mul_nonneg (show 0 ≤ 1 - (x : ℝ) by linarith)
    (show 0 ≤ 1 + (x : ℝ) by linarith)
  nlinarith

private theorem J_mem_of_sq {x : ℝ} (hx : x ^ 2 ≤ 1) : x ∈ Icc (-1 : ℝ) 1 := by
  constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)]

theorem rawCoord_continuous (ε : ℝ) : Continuous (rawCoord ε) := by
  have hX : Continuous (fun z : Rect => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hY : Continuous (fun z : Rect => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact pairPlaneEquiv.continuous.comp
    ((hX.mul (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul (hY.pow 2))))).prodMk
      (continuous_const.mul hY))

theorem rawCoord_mem_cell (ε : ℝ) (hε : 0 < ε) (z : Rect) :
    rawCoord ε z ∈ cellDomain 1 ε := by
  change (rawCoord ε z) 1 ^ 2 ≤ ε ∧
    (rawCoord ε z) 0 ^ 2 ≤ ε + (rawCoord ε z) 1 ^ 2
  have hArg : 0 ≤ ε + ε * (z.2 : ℝ) ^ 2 := by positivity
  simp only [rawCoord,pair_zero,pair_one,mul_pow,Real.sq_sqrt hε.le,
    Real.sq_sqrt hArg]
  constructor
  · nlinarith [J_sq z.2]
  · have hm := mul_le_mul_of_nonneg_right (J_sq z.1) hArg
    simpa only [one_mul] using hm

theorem rawCoord_injective (ε : ℝ) (hε : 0 < ε) : Injective (rawCoord ε) := by
  intro z w he
  have hY := congrArg (fun x : Plane => x 1) he
  simp only [rawCoord,pair_one] at hY
  have hEqY : (z.2 : ℝ) = (w.2 : ℝ) :=
    mul_left_cancel₀ (Real.sqrt_pos.mpr hε).ne' hY
  have hX := congrArg (fun x : Plane => x 0) he
  simp only [rawCoord,pair_zero,hEqY] at hX
  have hEqX : (z.1 : ℝ) = (w.1 : ℝ) :=
    mul_right_cancel₀ (by positivity : Real.sqrt (ε + ε * (w.2 : ℝ) ^ 2) ≠ 0) hX
  exact Prod.ext (Subtype.ext hEqX) (Subtype.ext hEqY)

private theorem div_sqrt_sq {x A : ℝ} (hA : 0 < A) (hx : x ^ 2 ≤ A) :
    (x / Real.sqrt A) ^ 2 ≤ 1 := by
  rw [div_pow,Real.sq_sqrt hA.le]
  exact (div_le_one hA).mpr hx

def rectInverse (ε : ℝ) (hε : 0 < ε) (z : Cell 1 ε) : Rect :=
  (⟨z.val 0 / Real.sqrt (ε + z.val 1 ^ 2),J_mem_of_sq
    (div_sqrt_sq (by positivity : 0 < ε + z.val 1 ^ 2) z.property.2)⟩,
   ⟨z.val 1 / Real.sqrt ε,J_mem_of_sq (div_sqrt_sq hε z.property.1)⟩)

theorem rawCoord_rectInverse (ε : ℝ) (hε : 0 < ε) (z : Cell 1 ε) :
    rawCoord ε (rectInverse ε hε z) = z.val := by
  have hY : (z.val 1 / Real.sqrt ε) ^ 2 = z.val 1 ^ 2 / ε := by
    rw [div_pow,Real.sq_sqrt hε.le]
  have hArg : ε + ε * (z.val 1 / Real.sqrt ε) ^ 2 = ε + z.val 1 ^ 2 := by
    rw [hY]
    field_simp [hε.ne']
  ext i
  fin_cases i
  · change (rawCoord ε (rectInverse ε hε z)) 0 = z.val 0
    simp only [rawCoord,rectInverse,pair_zero]
    rw [hArg]
    exact div_mul_cancel₀ _ (by positivity : Real.sqrt (ε + z.val 1 ^ 2) ≠ 0)
  · change (rawCoord ε (rectInverse ε hε z)) 1 = z.val 1
    simp only [rawCoord,rectInverse,pair_one]
    field_simp [(Real.sqrt_pos.mpr hε).ne']

theorem rectInverse_continuous (ε : ℝ) (hε : 0 < ε) :
    Continuous (rectInverse ε hε) := by
  have h0 : Continuous (fun z : Cell 1 ε => z.val 0) :=
    eval_zero_continuous.comp continuous_subtype_val
  have h1 : Continuous (fun z : Cell 1 ε => z.val 1) :=
    eval_one_continuous.comp continuous_subtype_val
  have hDen : Continuous (fun z : Cell 1 ε => Real.sqrt (ε + z.val 1 ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (h1.pow 2))
  exact ((h0.div hDen (fun z => by positivity)).subtype_mk _).prodMk
    ((h1.div_const (Real.sqrt ε)).subtype_mk _)

def rectCellHomeo (ε : ℝ) (hε : 0 < ε) : Rect ≃ₜ Cell 1 ε where
  toFun z := ⟨rawCoord ε z,rawCoord_mem_cell ε hε z⟩
  invFun := rectInverse ε hε
  left_inv z := by
    apply rawCoord_injective ε hε
    exact rawCoord_rectInverse ε hε ⟨rawCoord ε z,rawCoord_mem_cell ε hε z⟩
  right_inv z := Subtype.ext (rawCoord_rectInverse ε hε z)
  continuous_toFun := (rawCoord_continuous ε).subtype_mk _
  continuous_invFun := rectInverse_continuous ε hε

theorem coordinate_cell_homeomorphisms (ε : ℝ) (hε : 0 < ε) :
    ∃ (κ0 : Disk ≃ₜ Cell 0 ε) (κ1 : Rect ≃ₜ Cell 1 ε)
      (κ2 : Disk ≃ₜ Cell 2 ε),
      (∀ d : Disk, (κ0 d : Plane) = Real.sqrt (2 * ε) • (d : Plane)) ∧
      (∀ z : Rect, (κ1 z : Plane) = rawCoord ε z) ∧
      (∀ d : Disk, (κ2 d : Plane) = Real.sqrt ε • (d : Plane)) ∧
      (∀ z : Cell 1 ε,
        ((κ1.symm z).1 : ℝ) = z.val 0 / Real.sqrt (ε + z.val 1 ^ 2) ∧
        ((κ1.symm z).2 : ℝ) = z.val 1 / Real.sqrt ε) ∧
      (∀ z : Cell 0 ε, (κ0.symm z : Plane) =
        (Real.sqrt (2 * ε))⁻¹ • z.val) ∧
      (∀ z : Cell 2 ε, (κ2.symm z : Plane) = (Real.sqrt ε)⁻¹ • z.val) := by
  refine ⟨scaledDiskHomeo (Real.sqrt (2 * ε)) (by positivity),
    rectCellHomeo ε hε,scaledDiskHomeo (Real.sqrt ε) (by positivity),
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => ⟨rfl,rfl⟩,fun _ => rfl,fun _ => rfl⟩


def R (ε u : ℝ) : ℝ := max (u ^ 2 - ε) ε
def hraw (ε : ℝ) (z : Plane) : Plane :=
  pairPlaneEquiv (z 0,z 1 * Real.sqrt (B ε (z 0) / R ε (z 0)))
def hrawInv (ε : ℝ) (z : Plane) : Plane :=
  pairPlaneEquiv (z 0,z 1 * Real.sqrt (R ε (z 0) / B ε (z 0)))

private theorem R_pos (ε : ℝ) (hε : 0 < ε) (u : ℝ) : 0 < R ε u :=
  hε.trans_le (le_max_right _ _)
private theorem B_pos (ε : ℝ) (hε : 0 < ε) (u : ℝ) : 0 < B ε u :=
  hε.trans_le (B_bounds ε hε u).1
theorem R_continuous (ε : ℝ) : Continuous (R ε) :=
  ((continuous_id.pow 2).sub continuous_const).max continuous_const

theorem hraw_continuous (ε : ℝ) (hε : 0 < ε) : Continuous (hraw ε) := by
  have hb := (B_contDiff ε).continuous.comp eval_zero_continuous
  have hr := (R_continuous ε).comp eval_zero_continuous
  exact pairPlaneEquiv.continuous.comp
    (eval_zero_continuous.prodMk (eval_one_continuous.mul
      (Real.continuous_sqrt.comp (hb.div hr (fun z => (R_pos ε hε (z 0)).ne')))))
theorem hrawInv_continuous (ε : ℝ) (hε : 0 < ε) : Continuous (hrawInv ε) := by
  have hb := (B_contDiff ε).continuous.comp eval_zero_continuous
  have hr := (R_continuous ε).comp eval_zero_continuous
  exact pairPlaneEquiv.continuous.comp
    (eval_zero_continuous.prodMk (eval_one_continuous.mul
      (Real.continuous_sqrt.comp (hr.div hb (fun z => (B_pos ε hε (z 0)).ne')))))

private theorem ratio_sqrt_cancel (ε : ℝ) (hε : 0 < ε) (u : ℝ) :
    Real.sqrt (B ε u / R ε u) * Real.sqrt (R ε u / B ε u) = 1 := by
  rw [Real.sqrt_div (B_pos ε hε u).le (R ε u),
    Real.sqrt_div (R_pos ε hε u).le (B ε u)]
  field_simp [(Real.sqrt_pos.mpr (B_pos ε hε u)).ne',
    (Real.sqrt_pos.mpr (R_pos ε hε u)).ne']

theorem hraw_left_inverse (ε : ℝ) (hε : 0 < ε) : LeftInverse (hrawInv ε) (hraw ε) := by
  intro z
  simp only [hraw,hrawInv,pair_zero,pair_one,mul_assoc,
    ratio_sqrt_cancel ε hε (z 0),mul_one]
  exact pairPlaneEquiv.apply_symm_apply z
theorem hraw_right_inverse (ε : ℝ) (hε : 0 < ε) : RightInverse (hrawInv ε) (hraw ε) := by
  intro z
  have he : Real.sqrt (R ε (z 0) / B ε (z 0)) *
      Real.sqrt (B ε (z 0) / R ε (z 0)) = 1 := by
    rw [mul_comm]
    exact ratio_sqrt_cancel ε hε (z 0)
  simp only [hraw,hrawInv,pair_zero,pair_one,mul_assoc,he,mul_one]
  exact pairPlaneEquiv.apply_symm_apply z

def roundingPlaneHomeo (ε : ℝ) (hε : 0 < ε) : Plane ≃ₜ Plane where
  toFun := hraw ε
  invFun := hrawInv ε
  left_inv := hraw_left_inverse ε hε
  right_inv := hraw_right_inverse ε hε
  continuous_toFun := hraw_continuous ε hε
  continuous_invFun := hrawInv_continuous ε hε

theorem hraw_profile_iff (ε : ℝ) (hε : 0 < ε) (z : Plane) :
    z 1 ^ 2 ≤ R ε (z 0) ↔ (hraw ε z) 1 ^ 2 ≤ B ε ((hraw ε z) 0) := by
  have hRatio : 0 < B ε (z 0) / R ε (z 0) :=
    div_pos (B_pos ε hε (z 0)) (R_pos ε hε (z 0))
  have hCancel : R ε (z 0) * (B ε (z 0) / R ε (z 0)) = B ε (z 0) := by
    field_simp [(R_pos ε hε (z 0)).ne']
  simp only [hraw,pair_zero,pair_one,mul_pow,Real.sq_sqrt hRatio.le]
  constructor
  · intro hz
    exact (mul_le_mul_of_nonneg_right hz hRatio.le).trans_eq hCancel
  · intro hz
    by_contra hn
    have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hRatio
    nlinarith [hCancel]

private theorem B_eq_R_of_gap (ε : ℝ) (hε : 0 < ε) (u : ℝ)
    (hGap : ε / 4 ≤ |u ^ 2 - 2 * ε|) : B ε u = R ε u := by
  apply smoothMax_eq_max (ε / 4) (by positivity) (u ^ 2 - ε) ε
  convert hGap using 1
  congr 1
  ring

theorem hraw_eq_self_of_gap (ε : ℝ) (hε : 0 < ε) (z : Plane)
    (hGap : ε / 4 ≤ |z 0 ^ 2 - 2 * ε|) : hraw ε z = z := by
  unfold hraw
  rw [B_eq_R_of_gap ε hε (z 0) hGap,div_self (R_pos ε hε (z 0)).ne',
    Real.sqrt_one,mul_one]
  exact pairPlaneEquiv.apply_symm_apply z

theorem hrawInv_eq_self_of_gap (ε : ℝ) (hε : 0 < ε) (z : Plane)
    (hGap : ε / 4 ≤ |z 0 ^ 2 - 2 * ε|) : hrawInv ε z = z := by
  unfold hrawInv
  rw [B_eq_R_of_gap ε hε (z 0) hGap,div_self (R_pos ε hε (z 0)).ne',
    Real.sqrt_one,mul_one]
  exact pairPlaneEquiv.apply_symm_apply z

theorem coordinate_rounding (ε : ℝ) (hε : 0 < ε) :
    ∃ H : Plane ≃ₜ Plane,
      (∀ z : Plane,H z = hraw ε z) ∧ (∀ z : Plane,H.symm z = hrawInv ε z) ∧
      (∀ z : Plane,z 1 ^ 2 ≤ R ε (z 0) ↔ (H z) 1 ^ 2 ≤ B ε ((H z) 0)) ∧
      (∀ z : Plane,ε / 4 ≤ |z 0 ^ 2 - 2 * ε| → H z = z) :=
  ⟨roundingPlaneHomeo ε hε,fun _ => rfl,fun _ => rfl,
    hraw_profile_iff ε hε, hraw_eq_self_of_gap ε hε⟩


section SurfaceCells
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

def cellMap (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (idx : Fin 3) (ε : ℝ) (z : Cell idx ε) : S := (ψ.symm z.val : S)

theorem signed_chart_cell_target
    (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) : cellDomain idx ε ⊆ ψ.target := by
  obtain ⟨_,_,_,_,_,_,_,hr,hBall⟩ := hSigned.1
  intro z hz
  apply hBall
  rw [Metric.mem_closedBall,dist_zero_right]
  have hN := cell_norm_sq_bound idx ε hSigned.2.1 z hz
  have hSmall := hSigned.2.2.1
  nlinarith [norm_nonneg z]

theorem signed_chart_cell_continuous
    (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) : Continuous (cellMap ψ idx ε) := by
  obtain ⟨_,_,_,_,_,hLift,_,_,_⟩ := hSigned.1
  exact (hLift.continuousOn.mono
    (signed_chart_cell_target f p idx ψ ε r hSigned)).domRestrict

theorem signed_chart_cell_injective
    (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) : Injective (cellMap ψ idx ε) := by
  intro z w he
  have hi : ψ.symm z.val = ψ.symm w.val := Subtype.ext he
  have hc := congrArg ψ hi
  have ht := signed_chart_cell_target f p idx ψ ε r hSigned
  rw [ψ.right_inv (ht z.property),ψ.right_inv (ht w.property)] at hc
  exact Subtype.ext hc

theorem signed_chart_cell_range
    (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) :
    range (cellMap ψ idx ε) = imageψ ψ (cellDomain idx ε) := by
  have ht := signed_chart_cell_target f p idx ψ ε r hSigned
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z.val,⟨ht z.property,z.property⟩,rfl⟩
  · rintro ⟨z,⟨_,hz⟩,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩

theorem signed_chart_cell_closedEmbedding [T2Space S]
    (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) :
    Topology.IsClosedEmbedding (cellMap ψ idx ε) := by
  letI : CompactSpace (Cell idx ε) :=
    isCompact_iff_compactSpace.mp (cell_isCompact idx ε hSigned.2.1)
  exact (signed_chart_cell_continuous f p idx ψ ε r hSigned).isClosedEmbedding
    (signed_chart_cell_injective f p idx ψ ε r hSigned)

/-- Actual original chart source, using its genuine inherited topology. -/
def sourceOriginalHomeo (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) :
    ψ.source ≃ₜ ↥(Uψ ψ) := by
  let F : ψ.source → S := fun q => (q.val : S)
  have hF : Topology.IsEmbedding F :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hRange : range F = Uψ ψ := by
    ext q
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  exact hF.toHomeomorph.trans (Homeomorph.setCongr hRange)

def originalChartHomeo (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) :
    ↥(Uψ ψ) ≃ₜ ψ.target :=
  (sourceOriginalHomeo ψ).symm.trans ψ.toHomeomorphSourceTarget

omit [IsManifold boundaryModel ∞ S] in
theorem sourceOriginalHomeo_value
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (q : ψ.source) :
    (sourceOriginalHomeo ψ q : S) = (q.val : S) := rfl

omit [IsManifold boundaryModel ∞ S] in
theorem originalChartHomeo_symm_value
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (z : ψ.target) :
    ((originalChartHomeo ψ).symm z : S) = (ψ.symm z.val : S) := rfl

omit [IsManifold boundaryModel ∞ S] in
theorem chart_image_iff (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (E : Set Plane) (q : SurfaceInterior S) :
    (q : S) ∈ imageψ ψ E ↔ q ∈ ψ.source ∧ ψ q ∈ E := by
  constructor
  · rintro ⟨z,⟨hz,hzE⟩,he⟩
    have hi : ψ.symm z = q := Subtype.ext he
    have hs : q ∈ ψ.source := by rw [← hi]; exact ψ.map_target hz
    have hc : ψ q = z := by rw [← hi,ψ.right_inv hz]
    exact ⟨hs,by rwa [hc]⟩
  · rintro ⟨hq,hqE⟩
    exact ⟨ψ q,⟨ψ.map_source hq,hqE⟩,
      congrArg (fun x : SurfaceInterior S => (x : S)) (ψ.left_inv hq)⟩

omit [IsManifold boundaryModel ∞ S] in
theorem image_subset_original_chart
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (E : Set Plane) :
    imageψ ψ E ⊆ Uψ ψ := by
  rintro q ⟨z,⟨hz,_⟩,rfl⟩
  exact ⟨ψ.symm z,ψ.map_target hz,rfl⟩

end SurfaceCells


theorem raw_profile_moved_bounds (ε : ℝ) (hε : 0 < ε) (z : Plane)
    (hz : z 1 ^ 2 ≤ R ε (z 0)) (hne : hraw ε z ≠ z) :
    ‖z‖ ^ 2 < 4 * ε ∧ ‖hraw ε z‖ ^ 2 < 4 * ε := by
  have hGap : |z 0 ^ 2 - 2 * ε| < ε / 4 :=
    lt_of_not_ge (fun h => hne (hraw_eq_self_of_gap ε hε z h))
  have hUpper : z 0 ^ 2 < 9 * ε / 4 := by
    have ha := (abs_lt.mp hGap).2
    linarith
  have hR : R ε (z 0) ≤ 5 * ε / 4 := by
    apply max_le
    · linarith
    · linarith
  have hB : B ε (z 0) ≤ 11 * ε / 8 := by
    have hb := (smoothMax_bounds (ε / 4) (by positivity) (z 0 ^ 2 - ε) ε).2
    change B ε (z 0) ≤ R ε (z 0) + (ε / 4) / 2 at hb
    linarith
  have hProfile := (hraw_profile_iff ε hε z).mp hz
  simp only [hraw,pair_zero] at hProfile
  constructor
  · rw [norm_sq]
    linarith
  · rw [norm_sq]
    simp only [hraw,pair_zero]
    linarith

theorem rounded_profile_moved_bounds (ε : ℝ) (hε : 0 < ε) (z : Plane)
    (hz : z 1 ^ 2 ≤ B ε (z 0)) (hne : hrawInv ε z ≠ z) :
    ‖z‖ ^ 2 < 4 * ε ∧ ‖hrawInv ε z‖ ^ 2 < 4 * ε := by
  have hGap : |z 0 ^ 2 - 2 * ε| < ε / 4 :=
    lt_of_not_ge (fun h => hne (hrawInv_eq_self_of_gap ε hε z h))
  have hUpper : z 0 ^ 2 < 9 * ε / 4 := by
    have ha := (abs_lt.mp hGap).2
    linarith
  have hR : R ε (z 0) ≤ 5 * ε / 4 := by
    apply max_le <;> linarith
  have hB : B ε (z 0) ≤ 11 * ε / 8 := by
    have hb := (smoothMax_bounds (ε / 4) (by positivity) (z 0 ^ 2 - ε) ε).2
    change B ε (z 0) ≤ R ε (z 0) + (ε / 4) / 2 at hb
    linarith
  have hProfile : (hrawInv ε z) 1 ^ 2 ≤ R ε ((hrawInv ε z) 0) := by
    apply (hraw_profile_iff ε hε (hrawInv ε z)).mpr
    rw [hraw_right_inverse ε hε z]
    exact hz
  simp only [hrawInv,pair_zero] at hProfile
  constructor
  · rw [norm_sq]
    linarith
  · rw [norm_sq]
    simp only [hrawInv,pair_zero]
    linarith


abbrev RectFaces := {z : Rect // z.1 = face 0 ∨ z.1 = face 1}
def facesMap : J ⊕ J → RectFaces
  | Sum.inl y => ⟨(face 0,y),Or.inl rfl⟩
  | Sum.inr y => ⟨(face 1,y),Or.inr rfl⟩

private theorem face_ne : face 0 ≠ face 1 := by
  intro he
  have hv := congrArg Subtype.val he
  norm_num [face,σ] at hv

theorem facesMap_continuous : Continuous facesMap := by
  have hL : Continuous (fun y : J => (⟨(face 0,y),Or.inl rfl⟩ : RectFaces)) :=
    (continuous_const.prodMk continuous_id).subtype_mk _
  have hR : Continuous (fun y : J => (⟨(face 1,y),Or.inr rfl⟩ : RectFaces)) :=
    (continuous_const.prodMk continuous_id).subtype_mk _
  convert hL.sumElim hR using 1
  funext z
  cases z <;> rfl

theorem facesMap_injective : Injective facesMap := by
  intro x y he
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (congrArg (fun q : RectFaces => q.val.2) he)
    | inr y =>
      have h := congrArg (fun q : RectFaces => q.val.1) he
      exact False.elim (face_ne h)
  | inr x =>
    cases y with
    | inl y =>
      have h := congrArg (fun q : RectFaces => q.val.1) he
      exact False.elim (face_ne h.symm)
    | inr y => exact congrArg Sum.inr (congrArg (fun q : RectFaces => q.val.2) he)

theorem facesMap_surjective : Surjective facesMap := by
  intro q
  rcases q.property with hq | hq
  · exact ⟨Sum.inl q.val.2,Subtype.ext (Prod.ext hq.symm rfl)⟩
  · exact ⟨Sum.inr q.val.2,Subtype.ext (Prod.ext hq.symm rfl)⟩

def rectFacesHomeo : (J ⊕ J) ≃ₜ RectFaces :=
  (Equiv.ofBijective facesMap ⟨facesMap_injective,facesMap_surjective⟩).toHomeomorphOfContinuousClosed facesMap_continuous facesMap_continuous.isClosedMap

@[simp] theorem rectFacesHomeo_inl (y : J) :
    (rectFacesHomeo (Sum.inl y)).val = (face 0,y) := rfl
@[simp] theorem rectFacesHomeo_inr (y : J) :
    (rectFacesHomeo (Sum.inr y)).val = (face 1,y) := rfl

section SurfaceGeometry
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

abbrev SurfaceSeam (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) :=
  GlueSeam (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε)
abbrev RawCarrier (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) :=
  ↥(cut (f : S → ℝ) (f (p : S) - ε) ∪ imageψ ψ (cellDomain idx ε))
abbrev ModifiedCarrier (f M : Scalar (S := S)) (p : SurfaceInterior S) (ε : ℝ) :=
  SurfaceRegularSublevelAtlas.Sublevel (fun q : S => f q - M q) (f (p : S) - ε)

def oldToRaw (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (q : OldCut (f : S → ℝ) (f (p : S) - ε)) : RawCarrier f p idx ψ ε :=
  ⟨q.val,Or.inl q.property⟩
def cellToRaw (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (hTarget : cellDomain idx ε ⊆ ψ.target) (z : Cell idx ε) :
    RawCarrier f p idx ψ ε :=
  ⟨cellMap ψ idx ε z,Or.inr ⟨z.val,⟨hTarget z.property,z.property⟩,rfl⟩⟩

def CellGeometry (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) : Prop :=
  cellDomain idx ε ⊆ ψ.target ∧ IsCompact (cellDomain idx ε) ∧
  Continuous (cellMap ψ idx ε) ∧ Injective (cellMap ψ idx ε) ∧
  range (cellMap ψ idx ε) = imageψ ψ (cellDomain idx ε) ∧
  IsClosed (cut (f : S → ℝ) (f (p : S) - ε) ∪ imageψ ψ (cellDomain idx ε))

theorem signed_chart_cell_geometry [T2Space S]
    (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) : CellGeometry f p idx ψ ε := by
  have hRange := signed_chart_cell_range f p idx ψ ε r hSigned
  have hClosed := (signed_chart_cell_closedEmbedding f p idx ψ ε r hSigned).isClosed_range
  rw [hRange] at hClosed
  refine ⟨signed_chart_cell_target f p idx ψ ε r hSigned,
    cell_isCompact idx ε hSigned.2.1,
    signed_chart_cell_continuous f p idx ψ ε r hSigned,
    signed_chart_cell_injective f p idx ψ ε r hSigned,hRange,?_⟩
  exact (isClosed_le f.contMDiff.continuous continuous_const).union hClosed

theorem signed_cell_value
    (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (z : Cell idx ε) :
    f (cellMap ψ idx ε z) = f (p : S) + Q idx z.val := by
  obtain ⟨_,_,_,_,_,_,hEq,_,_⟩ := hSigned.1
  have ht := signed_chart_cell_target f p idx ψ ε r hSigned z.property
  have he := hEq (ψ.symm z.val) (ψ.map_target ht)
  rw [ψ.right_inv ht] at he
  exact he

theorem saddle_seam_condition
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (z : Cell 1 ε) :
    f (cellMap ψ 1 ε z) ≤ f (p : S) - ε ↔ z.val 0 ^ 2 = ε + z.val 1 ^ 2 := by
  rw [signed_cell_value f p 1 ψ ε r hSigned z]
  simp only [Q,Fin.val_one,one_ne_zero,ite_false,ite_true]
  have hUpper : z.val 0 ^ 2 ≤ ε + z.val 1 ^ 2 := z.property.2
  constructor <;> intro h <;> linarith

theorem cap_seam_condition
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r) (z : Cell 2 ε) :
    f (cellMap ψ 2 ε z) ≤ f (p : S) - ε ↔ ‖z.val‖ ^ 2 = ε := by
  have hValue := signed_cell_value f p 2 ψ ε r hSigned z
  have hQ : Q 2 z.val = -(‖z.val‖ ^ 2) := by
    rw [norm_sq]
    simp [Q] <;> ring
  rw [hQ] at hValue
  have hn : ‖z.val‖ ≤ Real.sqrt ε := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (show z.val ∈ Metric.closedBall (0 : Plane) (Real.sqrt ε) from z.property)
  have hs := Real.sq_sqrt hSigned.2.1.le
  have hBound : ‖z.val‖ ^ 2 ≤ ε := by
    nlinarith [norm_nonneg z.val,Real.sqrt_nonneg ε]
  rw [hValue]
  constructor <;> intro h <;> linarith

theorem birth_seam_empty
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 0 ψ ε r) :
    IsEmpty (SurfaceSeam f p 0 ψ ε) := by
  refine ⟨fun z => ?_⟩
  have he := signed_cell_value f p 0 ψ ε r hSigned z.val
  have hq : Q 0 z.val.val = ‖z.val.val‖ ^ 2 := by
    rw [norm_sq]
    simp [Q]
  rw [hq] at he
  have hs := z.property
  have hε := hSigned.2.1
  nlinarith [sq_nonneg ‖z.val.val‖]

theorem seam_original_value
    (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (z : SurfaceSeam f p idx ψ ε) :
    f (cellMap ψ idx ε z.val) = f (p : S) - ε := by
  fin_cases idx
  · exact False.elim ((birth_seam_empty f p ψ ε r hSigned).false z)
  · change f (cellMap ψ 1 ε z.val) = f (p : S) - ε
    have he := (saddle_seam_condition f p ψ ε r hSigned z.val).mp z.property
    rw [signed_cell_value f p 1 ψ ε r hSigned z.val]
    simp only [Q,Fin.val_one,one_ne_zero,ite_false,ite_true]
    linarith
  · change f (cellMap ψ 2 ε z.val) = f (p : S) - ε
    have he := (cap_seam_condition f p ψ ε r hSigned z.val).mp z.property
    rw [signed_cell_value f p 2 ψ ε r hSigned z.val]
    have hQ : Q 2 z.val.val = -(‖z.val.val‖ ^ 2) := by
      rw [norm_sq]
      simp [Q] <;> ring
    rw [hQ,he]
    ring


theorem attachment_quotient_t2 [T2Space S]
    (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) :
    T2Space (Adjunction (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε)) := by
  letI : CompactSpace (Cell idx ε) :=
    isCompact_iff_compactSpace.mp (cell_isCompact idx ε hSigned.2.1)
  obtain ⟨E,_,_,_⟩ := adjunction_to_union (f : S → ℝ) (f (p : S) - ε)
    (cellMap ψ idx ε) f.contMDiff.continuous
    (signed_chart_cell_continuous f p idx ψ ε r hSigned)
    (signed_chart_cell_injective f p idx ψ ε r hSigned)
  exact E.symm.t2Space

theorem adjunction_to_raw [T2Space S]
    (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) :
    ∃ E : Adjunction (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) ≃ₜ
        RawCarrier f p idx ψ ε,
      (∀ q : OldCut (f : S → ℝ) (f (p : S) - ε),
        E (classOf (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) (Sum.inl q)) =
          oldToRaw f p idx ψ ε q) ∧
      (∀ z : Cell idx ε,
        E (classOf (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) (Sum.inr z)) =
          cellToRaw f p idx ψ ε (signed_chart_cell_target f p idx ψ ε r hSigned) z) := by
  letI : CompactSpace (Cell idx ε) :=
    isCompact_iff_compactSpace.mp (cell_isCompact idx ε hSigned.2.1)
  obtain ⟨e,he,_,_⟩ := adjunction_to_union (f : S → ℝ) (f (p : S) - ε)
    (cellMap ψ idx ε) f.contMDiff.continuous
    (signed_chart_cell_continuous f p idx ψ ε r hSigned)
    (signed_chart_cell_injective f p idx ψ ε r hSigned)
  have hEq : {q : S | f q ≤ f (p : S) - ε ∨ q ∈ range (cellMap ψ idx ε)} =
      cut (f : S → ℝ) (f (p : S) - ε) ∪ imageψ ψ (cellDomain idx ε) := by
    rw [signed_chart_cell_range f p idx ψ ε r hSigned]
    rfl
  let E := e.trans (Homeomorph.setCongr hEq)
  refine ⟨E,?_,?_⟩
  · intro q
    apply Subtype.ext
    have h := congrArg Subtype.val (he (Sum.inl q))
    exact h
  · intro z
    apply Subtype.ext
    have h := congrArg Subtype.val (he (Sum.inr z))
    exact h

theorem attachment_carriers_compact [T2Space S] [CompactSpace S]
    (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S := S)) :
    CompactSpace (OldCut (f : S → ℝ) (f (p : S) - ε)) ∧
      CompactSpace (RawCarrier f p idx ψ ε) ∧
      CompactSpace (ModifiedCarrier f M p ε) ∧
      CompactSpace (Adjunction (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε)) := by
  have hOld : IsCompact {q : S | f q ≤ f (p : S) - ε} :=
    (isClosed_le f.contMDiff.continuous continuous_const).isCompact
  have hRaw : IsCompact
      (cut (f : S → ℝ) (f (p : S) - ε) ∪ imageψ ψ (cellDomain idx ε)) :=
    (signed_chart_cell_geometry f p idx ψ ε r hSigned).2.2.2.2.2.isCompact
  have hMod : IsCompact {q : S | f q - M q ≤ f (p : S) - ε} :=
    (isClosed_le (f.contMDiff.continuous.sub M.contMDiff.continuous) continuous_const).isCompact
  letI : CompactSpace (OldCut (f : S → ℝ) (f (p : S) - ε)) := isCompact_iff_compactSpace.mp hOld
  letI : CompactSpace (Cell idx ε) :=
    isCompact_iff_compactSpace.mp (cell_isCompact idx ε hSigned.2.1)
  exact ⟨inferInstance,isCompact_iff_compactSpace.mp hRaw,
    isCompact_iff_compactSpace.mp hMod,inferInstance⟩


theorem saddle_closed_faces_iff
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (z : Rect) :
    f (rawRect ψ ε z) ≤ f (p : S) - ε ↔ z.1 = face 0 ∨ z.1 = face 1 := by
  have hε := hSigned.2.1
  have hA : 0 < ε + ε * (z.2 : ℝ) ^ 2 := by positivity
  rw [rawRect_chart_value f p 1 ψ ε r hSigned z]
  simp only [Q,Fin.val_one,one_ne_zero,ite_false,ite_true,rawCoord,
    pair_zero,pair_one,mul_pow,Real.sq_sqrt hε.le,Real.sq_sqrt hA.le]
  constructor
  · intro h
    have hLe : (1 - (z.1 : ℝ) ^ 2) * (ε + ε * (z.2 : ℝ) ^ 2) ≤ 0 := by nlinarith
    have hGe : 0 ≤ (1 - (z.1 : ℝ) ^ 2) * (ε + ε * (z.2 : ℝ) ^ 2) :=
      mul_nonneg (by linarith [J_sq z.1]) hA.le
    have hZero := le_antisymm hLe hGe
    have hX := (mul_eq_zero.mp hZero).resolve_right hA.ne'
    have hFactor : ((z.1 : ℝ) - 1) * ((z.1 : ℝ) + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hFactor with hP | hM
    · right
      apply Subtype.ext
      norm_num [face,σ]
      linarith
    · left
      apply Subtype.ext
      norm_num [face,σ]
      linarith
  · rintro (h | h) <;> rw [h] <;> norm_num [face,σ]

def saddleSeamHomeo
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) :
    (J ⊕ J) ≃ₜ SurfaceSeam f p 1 ψ ε := by
  have hIff : ∀ z : Rect, (z.1 = face 0 ∨ z.1 = face 1) ↔
      f (cellMap ψ 1 ε (rectCellHomeo ε hSigned.2.1 z)) ≤ f (p : S) - ε :=
    fun z => (saddle_closed_faces_iff f p ψ ε r hSigned z).symm
  exact rectFacesHomeo.trans ((rectCellHomeo ε hSigned.2.1).subtype hIff)

theorem saddleSeamHomeo_inl
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (y : J) :
    (saddleSeamHomeo f p ψ ε r hSigned (Sum.inl y)).val.val = arcCoord ε 0 y := rfl
theorem saddleSeamHomeo_inr
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (y : J) :
    (saddleSeamHomeo f p ψ ε r hSigned (Sum.inr y)).val.val = arcCoord ε 1 y := rfl

end SurfaceGeometry

local instance circle_finrank_fact : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  Complex.finrank_real_complex_fact

abbrev DiskBoundary := {d : Disk // d ∈ range boundaryCircle}
def circleBoundaryMap (z : Circle) : DiskBoundary := ⟨boundaryCircle z,⟨z,rfl⟩⟩

theorem circleBoundaryMap_continuous : Continuous circleBoundaryMap := by
  have hc : Continuous (boundaryCircle : Circle → Disk) :=
    KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.continuous.subtype_mk _
  exact hc.subtype_mk _

theorem circleBoundaryMap_injective : Injective circleBoundaryMap := by
  intro z w he
  have hd := congrArg Subtype.val he
  apply KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective
  exact congrArg Subtype.val hd

theorem circleBoundaryMap_surjective : Surjective circleBoundaryMap := by
  intro d
  obtain ⟨z,hz⟩ := d.property
  exact ⟨z,Subtype.ext hz⟩

def boundaryCircleHomeo : Circle ≃ₜ DiskBoundary :=
  (Equiv.ofBijective circleBoundaryMap
    ⟨circleBoundaryMap_injective,circleBoundaryMap_surjective⟩).toHomeomorphOfContinuousClosed circleBoundaryMap_continuous
      circleBoundaryMap_continuous.isClosedMap

theorem disk_boundaryCircle_iff_norm (d : Disk) :
    d ∈ range boundaryCircle ↔ ‖(d : Plane)‖ = 1 := by
  constructor
  · rintro ⟨z,rfl⟩
    exact KnotHolonomy.Dots.SharedGeometry.circlePoint_norm z
  · intro hd
    obtain ⟨z,hz⟩ := KnotHolonomy.Dots.SharedGeometry.exists_circlePoint_of_norm_eq_one (d : Plane) hd
    exact ⟨z,Subtype.ext hz⟩

section CapSeam
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

def capSeamHomeo
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r) : Circle ≃ₜ SurfaceSeam f p 2 ψ ε := by
  have hε := hSigned.2.1
  let κ : Disk ≃ₜ Cell 2 ε := scaledDiskHomeo (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  have hIff : ∀ d : Disk, d ∈ range boundaryCircle ↔
      f (cellMap ψ 2 ε (κ d)) ≤ f (p : S) - ε := by
    intro d
    rw [cap_seam_condition f p ψ ε r hSigned,disk_boundaryCircle_iff_norm]
    have hNorm : ‖(κ d : Plane)‖ ^ 2 = ε * ‖(d : Plane)‖ ^ 2 := by
      change ‖Real.sqrt ε • (d : Plane)‖ ^ 2 = ε * ‖(d : Plane)‖ ^ 2
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg ε),
        mul_pow,Real.sq_sqrt hSigned.2.1.le]
    rw [hNorm]
    constructor
    · intro hd
      rw [hd]
      ring
    · intro hd
      have hε := hSigned.2.1
      have hn : ‖(d : Plane)‖ ^ 2 = 1 := by nlinarith
      nlinarith [norm_nonneg (d : Plane)]
  exact boundaryCircleHomeo.trans (κ.subtype hIff)

theorem capSeamHomeo_value
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r) (z : Circle) :
    (capSeamHomeo f p ψ ε r hSigned z).val.val = Real.sqrt ε • γ z := rfl

end CapSeam


section CompleteSeams
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

theorem rawRect_cellMap (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε : ℝ) (hε : 0 < ε) (z : Rect) :
    cellMap ψ 1 ε (rectCellHomeo ε hε z) = rawRect ψ ε z := rfl

theorem rawRect_range_eq_image
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) :
    range (rawRect ψ ε) = imageψ ψ (cellDomain 1 ε) := by
  rw [← signed_chart_cell_range f p 1 ψ ε r hSigned]
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨rectCellHomeo ε hSigned.2.1 z,rfl⟩
  · rintro ⟨z,rfl⟩
    refine ⟨(rectCellHomeo ε hSigned.2.1).symm z,?_⟩
    rw [← rawRect_cellMap ψ ε hSigned.2.1]
    rw [Homeomorph.apply_symm_apply]

theorem saddle_intersection_faces
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) :
    cut (f : S → ℝ) (f (p : S) - ε) ∩ imageψ ψ (cellDomain 1 ε) =
      range (fun y : J => rawRect ψ ε (face 0,y)) ∪
      range (fun y : J => rawRect ψ ε (face 1,y)) := by
  rw [← rawRect_range_eq_image f p ψ ε r hSigned]
  ext q
  constructor
  · rintro ⟨hq,⟨z,rfl⟩⟩
    rcases (saddle_closed_faces_iff f p ψ ε r hSigned z).mp hq with h | h
    · left
      exact ⟨z.2,by rw [← h]⟩
    · right
      exact ⟨z.2,by rw [← h]⟩
  · rintro (⟨y,rfl⟩ | ⟨y,rfl⟩)
    · exact ⟨(saddle_closed_faces_iff f p ψ ε r hSigned _).mpr (Or.inl rfl),
        ⟨(face 0,y),rfl⟩⟩
    · exact ⟨(saddle_closed_faces_iff f p ψ ε r hSigned _).mpr (Or.inr rfl),
        ⟨(face 1,y),rfl⟩⟩

theorem saddle_faces_disjoint
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) :
    Disjoint (range (fun y : J => rawRect ψ ε (face 0,y)))
      (range (fun y : J => rawRect ψ ε (face 1,y))) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨y,hy⟩ ⟨z,hz⟩
  have hc := signed_chart_cell_injective f p 1 ψ ε r hSigned (show
    cellMap ψ 1 ε (rectCellHomeo ε hSigned.2.1 (face 0,y)) =
      cellMap ψ 1 ε (rectCellHomeo ε hSigned.2.1 (face 1,z)) from hy.trans hz.symm)
  have he := (rectCellHomeo ε hSigned.2.1).injective hc
  exact face_ne (congrArg Prod.fst he)

theorem cap_disk_boundary_iff
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r) (d : Disk) :
    f (diskMap ψ (Real.sqrt ε) d) ≤ f (p : S) - ε ↔ d ∈ range boundaryCircle := by
  let κ : Disk ≃ₜ Cell 2 ε := scaledDiskHomeo (Real.sqrt ε)
    (Real.sqrt_pos.mpr hSigned.2.1)
  change f (cellMap ψ 2 ε (κ d)) ≤ f (p : S) - ε ↔ d ∈ range boundaryCircle
  rw [cap_seam_condition f p ψ ε r hSigned (κ d),disk_boundaryCircle_iff_norm]
  change ‖Real.sqrt ε • (d : Plane)‖ ^ 2 = ε ↔ ‖(d : Plane)‖ = 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg ε),
    mul_pow,Real.sq_sqrt hSigned.2.1.le]
  have hε := hSigned.2.1
  constructor <;> intro h
  · have hn : ‖(d : Plane)‖ ^ 2 = 1 :=
      mul_left_cancel₀ hε.ne' (show ε * ‖(d : Plane)‖ ^ 2 = ε * 1 by simpa using h)
    nlinarith [norm_nonneg (d : Plane)]
  · rw [h]; ring

theorem cap_intersection_circle
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r) :
    cut (f : S → ℝ) (f (p : S) - ε) ∩ imageψ ψ (cellDomain 2 ε) =
      range (fun z : Circle => diskMap ψ (Real.sqrt ε) (boundaryCircle z)) := by
  let κ : Disk ≃ₜ Cell 2 ε := scaledDiskHomeo (Real.sqrt ε)
    (Real.sqrt_pos.mpr hSigned.2.1)
  rw [← signed_chart_cell_range f p 2 ψ ε r hSigned]
  ext q
  constructor
  · rintro ⟨hq,⟨z,rfl⟩⟩
    let d := κ.symm z
    have hd : cellMap ψ 2 ε z = diskMap ψ (Real.sqrt ε) d := by
      change cellMap ψ 2 ε z = cellMap ψ 2 ε (κ (κ.symm z))
      rw [Homeomorph.apply_symm_apply]
    have hb := (cap_disk_boundary_iff f p ψ ε r hSigned d).mp (by rwa [← hd])
    obtain ⟨w,hw⟩ := hb
    exact ⟨w,(congrArg (diskMap ψ (Real.sqrt ε)) hw).trans hd.symm⟩
  · rintro ⟨w,rfl⟩
    exact ⟨(cap_disk_boundary_iff f p ψ ε r hSigned _).mpr ⟨w,rfl⟩,
      ⟨κ (boundaryCircle w),rfl⟩⟩

theorem cap_intersection_sphere
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r) :
    cut (f : S → ℝ) (f (p : S) - ε) ∩ imageψ ψ (cellDomain 2 ε) =
      imageψ ψ (Metric.sphere 0 (Real.sqrt ε)) := by
  ext q
  constructor
  · rintro ⟨hq,⟨z,⟨ht,hz⟩,rfl⟩⟩
    have hn := (cap_seam_condition f p ψ ε r hSigned ⟨z,hz⟩).mp hq
    refine ⟨z,⟨ht,?_⟩,rfl⟩
    rw [Metric.mem_sphere,dist_zero_right]
    nlinarith [norm_nonneg z,Real.sqrt_nonneg ε,Real.sq_sqrt hSigned.2.1.le]
  · rintro ⟨z,⟨ht,hz⟩,rfl⟩
    have hnorm : ‖z‖ = Real.sqrt ε := by
      simpa only [Metric.mem_sphere,dist_zero_right] using hz
    have hcell : z ∈ cellDomain 2 ε := by
      change z ∈ Metric.closedBall 0 (Real.sqrt ε)
      rw [Metric.mem_closedBall,dist_zero_right,hnorm]
    exact ⟨(cap_seam_condition f p ψ ε r hSigned ⟨z,hcell⟩).mpr (by
      rw [hnorm,Real.sq_sqrt hSigned.2.1.le]),⟨z,⟨ht,hcell⟩,rfl⟩⟩
def SeamGeometry (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) : Prop :=
  (∀ z : SurfaceSeam f p idx ψ ε,
    f (cellMap ψ idx ε z.val) = f (p : S) - ε) ∧
  if idx.val = 0 then
    IsEmpty (SurfaceSeam f p idx ψ ε) ∧
    Disjoint (cut (f : S → ℝ) (f (p : S) - ε)) (imageψ ψ (cellDomain idx ε))
  else if idx.val = 1 then
    (∃ e : (J ⊕ J) ≃ₜ SurfaceSeam f p idx ψ ε,
      (∀ y : J,(e (Sum.inl y)).val.val = arcCoord ε 0 y) ∧
      (∀ y : J,(e (Sum.inr y)).val.val = arcCoord ε 1 y)) ∧
    (∀ z : Rect,f (rawRect ψ ε z) ≤ f (p : S) - ε ↔
      z.1 = face 0 ∨ z.1 = face 1) ∧
    cut (f : S → ℝ) (f (p : S) - ε) ∩ imageψ ψ (cellDomain idx ε) =
      range (fun y : J => rawRect ψ ε (face 0,y)) ∪
      range (fun y : J => rawRect ψ ε (face 1,y)) ∧
    Disjoint (range (fun y : J => rawRect ψ ε (face 0,y)))
      (range (fun y : J => rawRect ψ ε (face 1,y)))
  else
    (∃ e : Circle ≃ₜ SurfaceSeam f p idx ψ ε,
      ∀ z : Circle,(e z).val.val = Real.sqrt ε • γ z) ∧
    (∀ d : Disk,f (diskMap ψ (Real.sqrt ε) d) ≤ f (p : S) - ε ↔
      d ∈ range boundaryCircle) ∧
    cut (f : S → ℝ) (f (p : S) - ε) ∩ imageψ ψ (cellDomain idx ε) =
      range (fun z : Circle => diskMap ψ (Real.sqrt ε) (boundaryCircle z)) ∧
    cut (f : S → ℝ) (f (p : S) - ε) ∩ imageψ ψ (cellDomain idx ε) =
      imageψ ψ (Metric.sphere 0 (Real.sqrt ε))

theorem signed_chart_seam_geometry [T2Space S]
    (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) : SeamGeometry f p idx ψ ε := by
  refine ⟨seam_original_value f p idx ψ ε r hSigned,?_⟩
  fin_cases idx
  · simp only [Fin.zero_eta,Fin.val_zero,ite_true]
    refine ⟨birth_seam_empty f p ψ ε r hSigned,?_⟩
    apply Set.disjoint_left.mpr
    intro q hq hCell
    obtain ⟨z,hz⟩ := (signed_chart_cell_range f p 0 ψ ε r hSigned).symm ▸ hCell
    have hSeam : SurfaceSeam f p 0 ψ ε := ⟨z,by rwa [hz]⟩
    exact (birth_seam_empty f p ψ ε r hSigned).false hSeam
  · simp only [Fin.val_one,one_ne_zero,ite_false,ite_true]
    exact ⟨⟨saddleSeamHomeo f p ψ ε r hSigned,
      saddleSeamHomeo_inl f p ψ ε r hSigned,saddleSeamHomeo_inr f p ψ ε r hSigned⟩,
      saddle_closed_faces_iff f p ψ ε r hSigned,
      saddle_intersection_faces f p ψ ε r hSigned,
      saddle_faces_disjoint f p ψ ε r hSigned⟩
  · simp only [Fin.reduceFinMk,OfNat.ofNat_ne_zero,OfNat.one_ne_ofNat,ite_false]
    exact ⟨⟨capSeamHomeo f p ψ ε r hSigned,capSeamHomeo_value f p ψ ε r hSigned⟩,
      cap_disk_boundary_iff f p ψ ε r hSigned,
      cap_intersection_circle f p ψ ε r hSigned,cap_intersection_sphere f p ψ ε r hSigned⟩

end CompleteSeams

section PatchTopology
variable {X : Type u} [TopologicalSpace X]

def swapCarrier (A U : Set X) : {x : A // x.val ∈ U} ≃ₜ {x : U // x.val ∈ A} where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_val.subtype_mk _).subtype_mk _

def carrierPatch {A B U : Set X}
    (E : {x : A // x.val ∈ U} ≃ₜ {x : B // x.val ∈ U})
    (hOutside : ∀ x : X,x ∉ U → (x ∈ A ↔ x ∈ B)) (x : A) : B :=
  by
    classical
    exact if hx : x.val ∈ U then (E ⟨x,hx⟩).val else ⟨x.val,(hOutside x.val hx).mp x.property⟩

theorem carrierPatch_inside {A B U : Set X}
    (E : {x : A // x.val ∈ U} ≃ₜ {x : B // x.val ∈ U})
    (hOutside : ∀ x : X,x ∉ U → (x ∈ A ↔ x ∈ B)) (x : A) (hx : x.val ∈ U) :
    carrierPatch E hOutside x = (E ⟨x,hx⟩).val := by
  simp only [carrierPatch,dite_eq_left hx]

theorem carrierPatch_outside {A B U : Set X}
    (E : {x : A // x.val ∈ U} ≃ₜ {x : B // x.val ∈ U})
    (hOutside : ∀ x : X,x ∉ U → (x ∈ A ↔ x ∈ B)) (x : A) (hx : x.val ∉ U) :
    (carrierPatch E hOutside x : X) = x.val := by
  simp only [carrierPatch,dite_eq_right hx]

theorem carrierPatch_left_inv {A B U : Set X}
    (E : {x : A // x.val ∈ U} ≃ₜ {x : B // x.val ∈ U})
    (hOutside : ∀ x : X,x ∉ U → (x ∈ A ↔ x ∈ B)) (x : A) :
    carrierPatch E.symm (fun x hx => (hOutside x hx).symm)
      (carrierPatch E hOutside x) = x := by
  by_cases hx : x.val ∈ U
  · rw [carrierPatch_inside E hOutside x hx]
    have hy := (E ⟨x,hx⟩).property
    rw [carrierPatch_inside E.symm _ _ hy]
    exact congrArg Subtype.val (E.symm_apply_apply ⟨x,hx⟩)
  · apply Subtype.ext
    have he := carrierPatch_outside E hOutside x hx
    rw [carrierPatch_outside E.symm _ _ (by rwa [he]),he]

theorem carrierPatch_continuous {A B U K : Set X}
    (E : {x : A // x.val ∈ U} ≃ₜ {x : B // x.val ∈ U})
    (hOutside : ∀ x : X,x ∉ U → (x ∈ A ↔ x ∈ B))
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hFix : ∀ x : {x : A // x.val ∈ U},x.val.val ∉ K → (E x).val.val = x.val.val) :
    Continuous (carrierPatch E hOutside) := by
  have hC : Continuous (fun x : A => (carrierPatch E hOutside x : X)) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x.val ∈ U
    · have hRestrict : Continuous
          (fun y : {x : A // x.val ∈ U} => (carrierPatch E hOutside y.val : X)) := by
        have hc : Continuous (fun y : {x : A // x.val ∈ U} => (E y).val.val) :=
          E.continuous.subtype_val.subtype_val
        convert hc using 1
        funext y
        rw [carrierPatch_inside E hOutside y.val y.property]
      have hOn : ContinuousOn (fun x : A => (carrierPatch E hOutside x : X))
          {x : A | x.val ∈ U} := continuousOn_iff_continuous_domRestrict.mpr hRestrict
      exact hOn.continuousAt ((hU.preimage continuous_subtype_val).mem_nhds hx)
    · have hxK : x.val ∉ K := fun h => hx (hKU h)
      apply continuous_subtype_val.continuousAt.congr
      filter_upwards [(hK.isOpen_compl.preimage continuous_subtype_val).mem_nhds hxK] with y hy
      by_cases hyU : y.val ∈ U
      · rw [carrierPatch_inside E hOutside y hyU]
        exact (hFix ⟨y,hyU⟩ hy).symm
      · exact (carrierPatch_outside E hOutside y hyU).symm
  exact continuous_induced_rng.mpr hC

def extendCarrierHomeo {A B U K : Set X}
    (E : {x : A // x.val ∈ U} ≃ₜ {x : B // x.val ∈ U})
    (hOutside : ∀ x : X,x ∉ U → (x ∈ A ↔ x ∈ B))
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hFix : ∀ x : {x : A // x.val ∈ U},x.val.val ∉ K → (E x).val.val = x.val.val)
    (hInvFix : ∀ y : {x : B // x.val ∈ U},y.val.val ∉ K → (E.symm y).val.val = y.val.val) :
    A ≃ₜ B where
  toFun := carrierPatch E hOutside
  invFun := carrierPatch E.symm (fun x hx => (hOutside x hx).symm)
  left_inv := carrierPatch_left_inv E hOutside
  right_inv := carrierPatch_left_inv E.symm (fun x hx => (hOutside x hx).symm)
  continuous_toFun := carrierPatch_continuous E hOutside hU hK hKU hFix
  continuous_invFun := carrierPatch_continuous E.symm
    (fun x hx => (hOutside x hx).symm) hU hK hKU hInvFix

end PatchTopology

section ChartRoundGuards
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S] [T2Space S]

theorem small_support_ball_target
    (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) :
    Metric.closedBall (0 : Plane) (Real.sqrt (4 * ε)) ⊆ ψ.target := by
  obtain ⟨_,_,_,_,_,_,_,hr,hBall⟩ := hSigned.1
  intro z hz
  apply hBall
  rw [Metric.mem_closedBall,dist_zero_right] at hz ⊢
  have hε := hSigned.2.1
  have hSmall := hSigned.2.2.1
  nlinarith [Real.sqrt_nonneg (4 * ε),Real.sq_sqrt (show 0 ≤ 4 * ε by positivity)]

theorem small_support_image_compact
    (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) :
    IsCompact (imageψ ψ (Metric.closedBall 0 (Real.sqrt (4 * ε)))) := by
  have ht := small_support_ball_target f p idx ψ ε r hSigned
  have hc := hSigned.1.2.2.2.2.2.1.continuousOn.mono ht
  have hEq : imageψ ψ (Metric.closedBall 0 (Real.sqrt (4 * ε))) =
      (fun z : Plane => (ψ.symm z : S)) '' Metric.closedBall 0 (Real.sqrt (4 * ε)) := by
    unfold imageψ
    rw [inter_eq_right.mpr ht]
  rw [hEq]
  exact (isCompact_closedBall (0 : Plane) (Real.sqrt (4 * ε))).image_of_continuousOn hc

theorem norm_sq_small_mem_support (ε : ℝ) (hε : 0 < ε) (z : Plane)
    (hz : ‖z‖ ^ 2 < 4 * ε) :
    z ∈ Metric.closedBall (0 : Plane) (Real.sqrt (4 * ε)) := by
  rw [Metric.mem_closedBall,dist_zero_right]
  nlinarith [Real.sqrt_nonneg (4 * ε),Real.sq_sqrt (show 0 ≤ 4 * ε by positivity),norm_nonneg z]

theorem chart_raw_profile
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S := S))
    (hCov : EndpointCoverage f p 1 ψ ε M) (q : ↥(Uψ ψ)) :
    q.val ∈ cut (f : S → ℝ) (f (p : S) - ε) ∪ imageψ ψ (cellDomain 1 ε) ↔
      (originalChartHomeo ψ q).val 1 ^ 2 ≤ R ε ((originalChartHomeo ψ q).val 0) := by
  let z := originalChartHomeo ψ q
  have he : (ψ.symm z.val : S) = q.val :=
    congrArg Subtype.val ((originalChartHomeo ψ).symm_apply_apply q)
  have hc := hCov.2.1 (ψ.symm z.val) (ψ.map_target z.property)
  rw [ψ.right_inv z.property] at hc
  rw [← rawRect_range_eq_image f p ψ ε r hSigned,← he]
  exact hc.2

theorem chart_modified_profile
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) (M : Scalar (S := S))
    (hCov : EndpointCoverage f p 1 ψ ε M) (q : ↥(Uψ ψ)) :
    f q.val - M q.val ≤ f (p : S) - ε ↔
      (originalChartHomeo ψ q).val 1 ^ 2 ≤ B ε ((originalChartHomeo ψ q).val 0) := by
  let z := originalChartHomeo ψ q
  have he : (ψ.symm z.val : S) = q.val :=
    congrArg Subtype.val ((originalChartHomeo ψ).symm_apply_apply q)
  have hc := hCov.2.1 (ψ.symm z.val) (ψ.map_target z.property)
  rw [ψ.right_inv z.property] at hc
  rw [← he]
  exact hc.1

abbrev RawTarget (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) :=
  {z : ψ.target // z.val 1 ^ 2 ≤ R ε (z.val 0)}
abbrev RoundedTarget (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) :=
  {z : ψ.target // z.val 1 ^ 2 ≤ B ε (z.val 0)}

theorem hraw_target
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (z : RawTarget ψ ε) : hraw ε z.val.val ∈ ψ.target := by
  by_cases he : hraw ε z.val.val = z.val.val
  · rw [he]; exact z.val.property
  · exact small_support_ball_target f p 1 ψ ε r hSigned
      (norm_sq_small_mem_support ε hSigned.2.1 _
        (raw_profile_moved_bounds ε hSigned.2.1 _ z.property he).2)

theorem hrawInv_target
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (z : RoundedTarget ψ ε) : hrawInv ε z.val.val ∈ ψ.target := by
  by_cases he : hrawInv ε z.val.val = z.val.val
  · rw [he]; exact z.val.property
  · exact small_support_ball_target f p 1 ψ ε r hSigned
      (norm_sq_small_mem_support ε hSigned.2.1 _
        (rounded_profile_moved_bounds ε hSigned.2.1 _ z.property he).2)

def targetRoundingHomeo
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) : RawTarget ψ ε ≃ₜ RoundedTarget ψ ε := by
  have hInverseProfile : ∀ z : RoundedTarget ψ ε,
      (hrawInv ε z.val.val) 1 ^ 2 ≤ R ε ((hrawInv ε z.val.val) 0) := by
    intro z
    apply (hraw_profile_iff ε hSigned.2.1 (hrawInv ε z.val.val)).mpr
    rw [hraw_right_inverse ε hSigned.2.1 z.val.val]
    exact z.property
  refine {
    toFun := fun z => ⟨⟨hraw ε z.val.val,hraw_target f p ψ ε r hSigned z⟩,
      (hraw_profile_iff ε hSigned.2.1 z.val.val).mp z.property⟩
    invFun := fun z => ⟨⟨hrawInv ε z.val.val,hrawInv_target f p ψ ε r hSigned z⟩,
      hInverseProfile z⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro z
    exact Subtype.ext (Subtype.ext (hraw_left_inverse ε hSigned.2.1 z.val.val))
  · intro z
    exact Subtype.ext (Subtype.ext (hraw_right_inverse ε hSigned.2.1 z.val.val))
  · exact (((hraw_continuous ε hSigned.2.1).comp
      (continuous_subtype_val.subtype_val : Continuous (fun z : RawTarget ψ ε => z.val.val))).subtype_mk _).subtype_mk _
  · exact (((hrawInv_continuous ε hSigned.2.1).comp
      (continuous_subtype_val.subtype_val : Continuous (fun z : RoundedTarget ψ ε => z.val.val))).subtype_mk _).subtype_mk _
end ChartRoundGuards

section ActualWholeRounding
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S] [T2Space S]

def localRawChart
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S := S))
    (hCov : EndpointCoverage f p 1 ψ ε M) :
    {x : RawCarrier f p 1 ψ ε // x.val ∈ Uψ ψ} ≃ₜ RawTarget ψ ε :=
  (swapCarrier _ _).trans ((originalChartHomeo ψ).subtype
    (chart_raw_profile f p ψ ε r hSigned M hCov))

def localModifiedChart
    (f M : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (hCov : EndpointCoverage f p 1 ψ ε M) :
    {x : ModifiedCarrier f M p ε // x.val ∈ Uψ ψ} ≃ₜ RoundedTarget ψ ε :=
  (swapCarrier _ _).trans ((originalChartHomeo ψ).subtype
    (chart_modified_profile f p ψ ε M hCov))

def localSaddleRounding
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S := S))
    (hCov : EndpointCoverage f p 1 ψ ε M) :
    {x : RawCarrier f p 1 ψ ε // x.val ∈ Uψ ψ} ≃ₜ
      {x : ModifiedCarrier f M p ε // x.val ∈ Uψ ψ} :=
  (localRawChart f p ψ ε r hSigned M hCov).trans
    ((targetRoundingHomeo f p ψ ε r hSigned).trans
      (localModifiedChart f M p ψ ε hCov).symm)

theorem localSaddleRounding_value
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S := S))
    (hCov : EndpointCoverage f p 1 ψ ε M)
    (x : {x : RawCarrier f p 1 ψ ε // x.val ∈ Uψ ψ}) :
    (localSaddleRounding f p ψ ε r hSigned M hCov x).val.val =
      (ψ.symm (hraw ε (originalChartHomeo ψ ⟨x.val.val,x.property⟩).val) : S) := rfl

theorem localSaddleRounding_symm_value
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S := S))
    (hCov : EndpointCoverage f p 1 ψ ε M)
    (y : {x : ModifiedCarrier f M p ε // x.val ∈ Uψ ψ}) :
    ((localSaddleRounding f p ψ ε r hSigned M hCov).symm y).val.val =
      (ψ.symm (hrawInv ε (originalChartHomeo ψ ⟨y.val.val,y.property⟩).val) : S) := rfl

theorem localSaddleRounding_fixed
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S := S))
    (hCov : EndpointCoverage f p 1 ψ ε M)
    (x : {x : RawCarrier f p 1 ψ ε // x.val ∈ Uψ ψ})
    (hx : x.val.val ∉ imageψ ψ (Metric.closedBall 0 (Real.sqrt (4 * ε)))) :
    (localSaddleRounding f p ψ ε r hSigned M hCov x).val.val = x.val.val := by
  let z := localRawChart f p ψ ε r hSigned M hCov x
  have hEq : (ψ.symm z.val.val : S) = x.val.val :=
    congrArg Subtype.val ((originalChartHomeo ψ).symm_apply_apply ⟨x.val.val,x.property⟩)
  have hz : hraw ε z.val.val = z.val.val := by
    by_contra he
    have hSmall := (raw_profile_moved_bounds ε hSigned.2.1 _ z.property he).1
    apply hx
    exact ⟨z.val.val,⟨z.val.property,norm_sq_small_mem_support ε hSigned.2.1 _ hSmall⟩,hEq⟩
  rw [localSaddleRounding_value]
  change (ψ.symm (hraw ε z.val.val) : S) = x.val.val
  rw [hz]
  exact hEq

theorem localSaddleRounding_symm_fixed
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S := S))
    (hCov : EndpointCoverage f p 1 ψ ε M)
    (y : {x : ModifiedCarrier f M p ε // x.val ∈ Uψ ψ})
    (hy : y.val.val ∉ imageψ ψ (Metric.closedBall 0 (Real.sqrt (4 * ε)))) :
    ((localSaddleRounding f p ψ ε r hSigned M hCov).symm y).val.val = y.val.val := by
  let z := localModifiedChart f M p ψ ε hCov y
  have hEq : (ψ.symm z.val.val : S) = y.val.val :=
    congrArg Subtype.val ((originalChartHomeo ψ).symm_apply_apply ⟨y.val.val,y.property⟩)
  have hz : hrawInv ε z.val.val = z.val.val := by
    by_contra he
    have hSmall := (rounded_profile_moved_bounds ε hSigned.2.1 _ z.property he).1
    apply hy
    exact ⟨z.val.val,⟨z.val.property,norm_sq_small_mem_support ε hSigned.2.1 _ hSmall⟩,hEq⟩
  rw [localSaddleRounding_symm_value]
  change (ψ.symm (hrawInv ε z.val.val) : S) = y.val.val
  rw [hz]
  exact hEq

theorem carrier_outside_chart_iff
    (f M : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (hZero : ∀ q : S,q ∉ Uψ ψ → M q = 0) (q : S) (hq : q ∉ Uψ ψ) :
    q ∈ cut (f : S → ℝ) (f (p : S) - ε) ∪ imageψ ψ (cellDomain idx ε) ↔
      f q - M q ≤ f (p : S) - ε := by
  have hCell : q ∉ imageψ ψ (cellDomain idx ε) :=
    fun h => hq (image_subset_original_chart ψ _ h)
  rw [hZero q hq,sub_zero]
  exact or_iff_left hCell

def wholeSaddleRounding
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S := S))
    (hCov : EndpointCoverage f p 1 ψ ε M)
    (hZero : ∀ q : S,q ∉ Uψ ψ → M q = 0) :
    RawCarrier f p 1 ψ ε ≃ₜ ModifiedCarrier f M p ε :=
  extendCarrierHomeo (localSaddleRounding f p ψ ε r hSigned M hCov)
    (carrier_outside_chart_iff f M p 1 ψ ε hZero)
    hSigned.1.2.2.1 (small_support_image_compact f p 1 ψ ε r hSigned).isClosed
    (image_subset_original_chart ψ _)
    (localSaddleRounding_fixed f p ψ ε r hSigned M hCov)
    (localSaddleRounding_symm_fixed f p ψ ε r hSigned M hCov)

theorem originalChartHomeo_on_source
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (q : SurfaceInterior S)
    (hq : q ∈ ψ.source) :
    (originalChartHomeo ψ ⟨(q : S),⟨q,hq,rfl⟩⟩).val = ψ q := by
  let z := originalChartHomeo ψ ⟨(q : S),⟨q,hq,rfl⟩⟩
  have he : (ψ.symm z.val : S) = (q : S) :=
    congrArg (fun x : ↥(Uψ ψ) => x.val) ((originalChartHomeo ψ).symm_apply_apply ⟨(q : S),⟨q,hq,rfl⟩⟩)
  have hI : ψ.symm z.val = q := Subtype.ext he
  have hC := congrArg ψ hI
  rwa [ψ.right_inv z.property] at hC

theorem wholeSaddleRounding_on_source
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S := S))
    (hCov : EndpointCoverage f p 1 ψ ε M)
    (hZero : ∀ q : S,q ∉ Uψ ψ → M q = 0) (q : SurfaceInterior S)
    (hqRaw : (q : S) ∈ cut (f : S → ℝ) (f (p : S) - ε) ∪ imageψ ψ (cellDomain 1 ε))
    (hq : q ∈ ψ.source) :
    (wholeSaddleRounding f p ψ ε r hSigned M hCov hZero ⟨(q : S),hqRaw⟩ : S) =
      (ψ.symm (hraw ε (ψ q)) : S) := by
  have hU : (q : S) ∈ Uψ ψ := ⟨q,hq,rfl⟩
  change (carrierPatch (localSaddleRounding f p ψ ε r hSigned M hCov)
    (carrier_outside_chart_iff f M p 1 ψ ε hZero) ⟨(q : S),hqRaw⟩ : S) = _
  have he := carrierPatch_inside
    (A := cut (f : S → ℝ) (f (p : S) - ε) ∪ imageψ ψ (cellDomain 1 ε))
    (B := cut (fun x : S => f x - M x) (f (p : S) - ε))
    (localSaddleRounding f p ψ ε r hSigned M hCov)
    (carrier_outside_chart_iff f M p 1 ψ ε hZero) ⟨(q : S),hqRaw⟩ hU
  have hev := congrArg (fun x : ModifiedCarrier f M p ε => x.val) he
  exact hev.trans ((localSaddleRounding_value f p ψ ε r hSigned M hCov
    ⟨⟨(q : S),hqRaw⟩,hU⟩).trans
      (congrArg (fun z : Plane => (ψ.symm (hraw ε z) : S))
        (originalChartHomeo_on_source ψ q hq)))

theorem wholeSaddleRounding_symm_on_source
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S := S))
    (hCov : EndpointCoverage f p 1 ψ ε M)
    (hZero : ∀ q : S,q ∉ Uψ ψ → M q = 0) (q : SurfaceInterior S)
    (hqMod : f (q : S) - M (q : S) ≤ f (p : S) - ε) (hq : q ∈ ψ.source) :
    ((wholeSaddleRounding f p ψ ε r hSigned M hCov hZero).symm ⟨(q : S),hqMod⟩ : S) =
      (ψ.symm (hrawInv ε (ψ q)) : S) := by
  have hU : (q : S) ∈ Uψ ψ := ⟨q,hq,rfl⟩
  change (carrierPatch (localSaddleRounding f p ψ ε r hSigned M hCov).symm
    (fun q hq => (carrier_outside_chart_iff f M p 1 ψ ε hZero q hq).symm)
    ⟨(q : S),hqMod⟩ : S) = _
  have he := carrierPatch_inside
    (A := cut (fun x : S => f x - M x) (f (p : S) - ε))
    (B := cut (f : S → ℝ) (f (p : S) - ε) ∪ imageψ ψ (cellDomain 1 ε))
    (localSaddleRounding f p ψ ε r hSigned M hCov).symm
    (fun q hq => (carrier_outside_chart_iff f M p 1 ψ ε hZero q hq).symm)
    ⟨(q : S),hqMod⟩ hU
  have hev := congrArg (fun x : RawCarrier f p 1 ψ ε => x.val) he
  exact hev.trans ((localSaddleRounding_symm_value f p ψ ε r hSigned M hCov
    ⟨⟨(q : S),hqMod⟩,hU⟩).trans
      (congrArg (fun z : Plane => (ψ.symm (hrawInv ε z) : S))
        (originalChartHomeo_on_source ψ q hq)))

end ActualWholeRounding

section MovedClosureTopology
variable {X : Type u} [TopologicalSpace X] [T2Space X]

theorem carrierPatch_fixed {A B U K : Set X}
    (E : {x : A // x.val ∈ U} ≃ₜ {x : B // x.val ∈ U})
    (hOutside : ∀ x : X,x ∉ U → (x ∈ A ↔ x ∈ B))
    (hFix : ∀ x : {x : A // x.val ∈ U},x.val.val ∉ K → (E x).val.val = x.val.val)
    (x : A) (hx : x.val ∉ K) : (carrierPatch E hOutside x : X) = x.val := by
  by_cases hU : x.val ∈ U
  · rw [carrierPatch_inside E hOutside x hU]
    exact hFix ⟨x,hU⟩ hx
  · exact carrierPatch_outside E hOutside x hU

theorem compact_moved_closure {A : Set X} {Y : Type v} [TopologicalSpace Y]
    (F : A → Y) (j : Y → X) (K : Set X) (hA : IsClosed A) (hK : IsCompact K)
    (hFix : ∀ x : A,x.val ∉ K → j (F x) = x.val) :
    IsCompact (closure {x : A | j (F x) ≠ x.val}) ∧
    (Subtype.val : A → X) '' closure {x : A | j (F x) ≠ x.val} ⊆ K := by
  have hc : IsClosed ((Subtype.val : A → X) ⁻¹' K) := hK.isClosed.preimage continuous_subtype_val
  have hm : {x : A | j (F x) ≠ x.val} ⊆ (Subtype.val : A → X) ⁻¹' K := by
    intro x hx
    by_contra hk
    exact hx (hFix x hk)
  have hs := closure_minimal hm hc
  exact ⟨((hA.isClosedEmbedding_subtypeVal).isCompact_preimage hK).of_isClosed_subset
    isClosed_closure hs,by rintro _ ⟨x,hx,rfl⟩; exact hs hx⟩

end MovedClosureTopology

section WholeRoundingContract
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S] [T2Space S]

def RoundingContract (f M : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (H : RawCarrier f p idx ψ ε ≃ₜ ModifiedCarrier f M p ε) : Prop :=
  (∀ (q : SurfaceInterior S)
      (hq : (q : S) ∈ cut (f : S → ℝ) (f (p : S) - ε) ∪ imageψ ψ (cellDomain idx ε)),
    q ∈ ψ.source → (H ⟨(q : S),hq⟩ : S) =
      if idx.val = 1 then (ψ.symm (hraw ε (ψ q)) : S) else (q : S)) ∧
  (∀ (q : SurfaceInterior S) (hq : f (q : S) - M (q : S) ≤ f (p : S) - ε),
    q ∈ ψ.source → (H.symm ⟨(q : S),hq⟩ : S) =
      if idx.val = 1 then (ψ.symm (hrawInv ε (ψ q)) : S) else (q : S)) ∧
  (idx.val ≠ 1 → ∀ x : RawCarrier f p idx ψ ε,(H x : S) = x.val) ∧
  (∀ q : S,q ∉ Uψ ψ → ∃ N : Set S,IsOpen N ∧ q ∈ N ∧
    (∀ x : RawCarrier f p idx ψ ε,x.val ∈ N → (H x : S) = x.val) ∧
    (∀ y : ModifiedCarrier f M p ε,y.val ∈ N → (H.symm y : S) = y.val)) ∧
  IsCompact (closure {x : RawCarrier f p idx ψ ε | (H x : S) ≠ x.val}) ∧
  IsCompact (closure {y : ModifiedCarrier f M p ε | (H.symm y : S) ≠ y.val}) ∧
  (Subtype.val : RawCarrier f p idx ψ ε → S) ''
      closure {x : RawCarrier f p idx ψ ε | (H x : S) ≠ x.val} ⊆
    imageψ ψ (Metric.closedBall 0 (Real.sqrt (4 * ε))) ∧
  (Subtype.val : ModifiedCarrier f M p ε → S) ''
      closure {y : ModifiedCarrier f M p ε | (H.symm y : S) ≠ y.val} ⊆
    imageψ ψ (Metric.closedBall 0 (Real.sqrt (4 * ε)))

theorem wholeSaddleRounding_fixed
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S := S))
    (hCov : EndpointCoverage f p 1 ψ ε M)
    (hZero : ∀ q : S,q ∉ Uψ ψ → M q = 0) (x : RawCarrier f p 1 ψ ε)
    (hx : x.val ∉ imageψ ψ (Metric.closedBall 0 (Real.sqrt (4 * ε)))) :
    (wholeSaddleRounding f p ψ ε r hSigned M hCov hZero x : S) = x.val :=
  carrierPatch_fixed (localSaddleRounding f p ψ ε r hSigned M hCov)
    (carrier_outside_chart_iff f M p 1 ψ ε hZero)
    (localSaddleRounding_fixed f p ψ ε r hSigned M hCov) x hx

theorem wholeSaddleRounding_symm_fixed
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S := S))
    (hCov : EndpointCoverage f p 1 ψ ε M)
    (hZero : ∀ q : S,q ∉ Uψ ψ → M q = 0) (y : ModifiedCarrier f M p ε)
    (hy : y.val ∉ imageψ ψ (Metric.closedBall 0 (Real.sqrt (4 * ε)))) :
    ((wholeSaddleRounding f p ψ ε r hSigned M hCov hZero).symm y : S) = y.val :=
  carrierPatch_fixed (localSaddleRounding f p ψ ε r hSigned M hCov).symm
    (fun q hq => (carrier_outside_chart_iff f M p 1 ψ ε hZero q hq).symm)
    (localSaddleRounding_symm_fixed f p ψ ε r hSigned M hCov) y hy

theorem wholeSaddleRounding_contract
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (M : Scalar (S := S))
    (hCov : EndpointCoverage f p 1 ψ ε M)
    (hZero : ∀ q : S,q ∉ Uψ ψ → M q = 0) :
    RoundingContract f M p 1 ψ ε (wholeSaddleRounding f p ψ ε r hSigned M hCov hZero) := by
  let H := wholeSaddleRounding f p ψ ε r hSigned M hCov hZero
  let K := imageψ ψ (Metric.closedBall 0 (Real.sqrt (4 * ε)))
  have hK : IsCompact K := small_support_image_compact f p 1 ψ ε r hSigned
  have hFix := wholeSaddleRounding_fixed f p ψ ε r hSigned M hCov hZero
  have hInvFix := wholeSaddleRounding_symm_fixed f p ψ ε r hSigned M hCov hZero
  have hRawClosed := (signed_chart_cell_geometry f p 1 ψ ε r hSigned).2.2.2.2.2
  have hModClosed : IsClosed {q : S | f q - M q ≤ f (p : S) - ε} :=
    isClosed_le (f.contMDiff.continuous.sub M.contMDiff.continuous) continuous_const
  have hRawSupport := compact_moved_closure H (Subtype.val : ModifiedCarrier f M p ε → S)
    K hRawClosed hK hFix
  have hModSupport := compact_moved_closure H.symm (Subtype.val : RawCarrier f p 1 ψ ε → S)
    K hModClosed hK hInvFix
  refine ⟨?_,?_,?_,?_,hRawSupport.1,hModSupport.1,hRawSupport.2,hModSupport.2⟩
  · intro q hq hs
    exact wholeSaddleRounding_on_source f p ψ ε r hSigned M hCov hZero q hq hs
  · intro q hq hs
    exact wholeSaddleRounding_symm_on_source f p ψ ε r hSigned M hCov hZero q hq hs
  · intro h
    exact False.elim (h rfl)
  · intro q hq
    refine ⟨Kᶜ,hK.isClosed.isOpen_compl,?_,hFix,hInvFix⟩
    exact fun h => hq (image_subset_original_chart ψ _ h)

theorem identity_rounding_contract
    (f M : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (hIdx : idx.val ≠ 1)
    (H : RawCarrier f p idx ψ ε ≃ₜ ModifiedCarrier f M p ε)
    (hForward : ∀ x : RawCarrier f p idx ψ ε,(H x : S) = x.val) :
    RoundingContract f M p idx ψ ε H := by
  have hInverse : ∀ y : ModifiedCarrier f M p ε,(H.symm y : S) = y.val := by
    intro y
    rw [← hForward (H.symm y),H.apply_symm_apply]
  have hRawEmpty : {x : RawCarrier f p idx ψ ε | (H x : S) ≠ x.val} = ∅ := by
    ext x
    simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
    exact not_not.mpr (hForward x)
  have hModEmpty : {y : ModifiedCarrier f M p ε | (H.symm y : S) ≠ y.val} = ∅ := by
    ext y
    simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
    exact not_not.mpr (hInverse y)
  refine ⟨?_,?_,fun _ => hForward,?_,?_,?_,?_,?_⟩
  · intro q hq _
    simpa only [ite_eq_right hIdx] using hForward ⟨(q : S),hq⟩
  · intro q hq _
    simpa only [ite_eq_right hIdx] using hInverse ⟨(q : S),hq⟩
  · intro q _
    exact ⟨univ,isOpen_univ,mem_univ q,fun x _ => hForward x,fun y _ => hInverse y⟩
  · rw [hRawEmpty,closure_empty]; exact isCompact_empty
  · rw [hModEmpty,closure_empty]; exact isCompact_empty
  · rw [hRawEmpty,closure_empty,image_empty]; exact empty_subset _
  · rw [hModEmpty,closure_empty,image_empty]; exact empty_subset _

theorem signed_chart_whole_rounding
    (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S := S))
    (Φ : Time → OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p idx ψ ε r M Φ) :
    ∃ H : RawCarrier f p idx ψ ε ≃ₜ ModifiedCarrier f M p ε,
      RoundingContract f M p idx ψ ε H := by
  have hCov := modification_endpoint_coverage f p idx ψ ε r hSigned M Φ hMod
  have hZero := hMod.2.2.2.2.1
  by_cases hIdx : idx = 1
  · subst idx
    exact ⟨wholeSaddleRounding f p ψ ε r hSigned M hCov hZero,
      wholeSaddleRounding_contract f p ψ ε r hSigned M hCov hZero⟩
  · have hn : idx.val ≠ 1 := fun h => hIdx (Fin.ext h)
    have he : cut (fun q : S => f q - M q) (f (p : S) - ε) =
        cut (f : S → ℝ) (f (p : S) - ε) ∪ imageψ ψ (cellDomain idx ε) := by
      fin_cases idx
      · exact hCov.1
      · exact False.elim (hIdx rfl)
      · exact hCov.1
    let H : RawCarrier f p idx ψ ε ≃ₜ ModifiedCarrier f M p ε := Homeomorph.setCongr he.symm
    exact ⟨H,identity_rounding_contract f M p idx ψ ε hn H (fun _ => rfl)⟩

end WholeRoundingContract

section AttachmentRecognition
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S] [T2Space S]
open SurfaceRelativeMorse

def AttachmentRecognition (f M : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) : Prop :=
  ∃ (hTarget : cellDomain idx ε ⊆ ψ.target)
    (H : RawCarrier f p idx ψ ε ≃ₜ ModifiedCarrier f M p ε)
    (E : Adjunction (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) ≃ₜ RawCarrier f p idx ψ ε)
    (D : Adjunction (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) ≃ₜ ModifiedCarrier f M p ε),
    RoundingContract f M p idx ψ ε H ∧ D = E.trans H ∧
    (∀ q : OldCut (f : S → ℝ) (f (p : S) - ε),
      E (classOf (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) (Sum.inl q)) =
        oldToRaw f p idx ψ ε q) ∧
    (∀ z : Cell idx ε,
      E (classOf (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) (Sum.inr z)) =
        cellToRaw f p idx ψ ε hTarget z) ∧
    (∀ y : ModifiedCarrier f M p ε,D.symm y = E.symm (H.symm y)) ∧
    (∀ x y : OldCut (f : S → ℝ) (f (p : S) - ε) ⊕ Cell idx ε,
      classOf (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) x =
        classOf (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) y ↔
      fold (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) x =
        fold (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) y)

theorem classOf_eq_iff_fold {X : Type u} {C : Type v}
    (h : X → ℝ) (a : ℝ) (j : C → X) (hj : Injective j) (x y : OldCut h a ⊕ C) :
    classOf h a j x = classOf h a j y ↔ fold h a j x = fold h a j y :=
  Quotient.eq.trans (generated_relation_iff_fold h a j hj x y)

theorem classOf_seam {X : Type u} {C : Type v}
    (h : X → ℝ) (a : ℝ) (j : C → X) (z : GlueSeam h a j) :
    classOf h a j (Sum.inl (glueOld h a j z)) = classOf h a j (Sum.inr z.val) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨z,rfl,rfl⟩)

theorem signed_chart_attachment_recognition
    (f : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p idx ψ ε r) (M : Scalar (S := S))
    (Φ : Time → OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p idx ψ ε r M Φ) :
    CellGeometry f p idx ψ ε ∧ SeamGeometry f p idx ψ ε ∧
      AttachmentRecognition f M p idx ψ ε := by
  obtain ⟨H,hH⟩ := signed_chart_whole_rounding f p idx ψ ε r hSigned M Φ hMod
  obtain ⟨E,hOld,hCell⟩ := adjunction_to_raw f p idx ψ ε r hSigned
  exact ⟨signed_chart_cell_geometry f p idx ψ ε r hSigned,
    signed_chart_seam_geometry f p idx ψ ε r hSigned,
    signed_chart_cell_target f p idx ψ ε r hSigned,H,E,E.trans H,hH,rfl,
    hOld,hCell,fun _ => rfl,
    classOf_eq_iff_fold _ _ _ (signed_chart_cell_injective f p idx ψ ε r hSigned)⟩

theorem recognition_characteristic_maps
    (f M : Scalar (S := S)) (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ)
    (hRecognition : AttachmentRecognition f M p idx ψ ε) :
    ∃ (hTarget : cellDomain idx ε ⊆ ψ.target)
      (H : RawCarrier f p idx ψ ε ≃ₜ ModifiedCarrier f M p ε)
      (E : Adjunction (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) ≃ₜ RawCarrier f p idx ψ ε)
      (D : Adjunction (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) ≃ₜ ModifiedCarrier f M p ε),
      RoundingContract f M p idx ψ ε H ∧ D = E.trans H ∧
      (∀ q : OldCut (f : S → ℝ) (f (p : S) - ε),
        D (classOf (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) (Sum.inl q)) =
          H (oldToRaw f p idx ψ ε q)) ∧
      (∀ z : Cell idx ε,
        (D (classOf (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) (Sum.inr z)) : S) =
          if idx.val = 1 then (ψ.symm (hraw ε z.val) : S) else cellMap ψ idx ε z) ∧
      (∀ q : OldCut (f : S → ℝ) (f (p : S) - ε),
        D.symm (H (oldToRaw f p idx ψ ε q)) =
          classOf (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) (Sum.inl q)) ∧
      (∀ z : Cell idx ε,
        D.symm (H (cellToRaw f p idx ψ ε hTarget z)) =
          classOf (f : S → ℝ) (f (p : S) - ε) (cellMap ψ idx ε) (Sum.inr z)) ∧
      (∀ y : ModifiedCarrier f M p ε,D.symm y = E.symm (H.symm y)) ∧
      (∀ y : ModifiedCarrier f M p ε,D (D.symm y) = y) := by
  obtain ⟨hTarget,H,E,D,hH,hD,hOld,hCell,hInv,_⟩ := hRecognition
  subst D
  refine ⟨hTarget,H,E,E.trans H,hH,rfl,?_,?_,?_,?_,hInv,?_⟩
  · intro q
    change H (E _) = _
    rw [hOld]
  · intro z
    change (H (E _) : S) = _
    rw [hCell]
    have hq := hH.1 (ψ.symm z.val) (show
      (ψ.symm z.val : S) ∈ cut (f : S → ℝ) (f (p : S) - ε) ∪ imageψ ψ (cellDomain idx ε) from
        Or.inr ⟨z.val,⟨hTarget z.property,z.property⟩,rfl⟩) (ψ.map_target (hTarget z.property))
    rw [ψ.right_inv (hTarget z.property)] at hq
    exact hq
  · intro q
    rw [← hOld]
    exact (E.trans H).symm_apply_apply _
  · intro z
    rw [← hCell]
    exact (E.trans H).symm_apply_apply _
  · exact (E.trans H).apply_symm_apply

theorem exists_single_critical_attachment_topology
    (f : Scalar (S := S))
    (hBoundary : ∀ q : S,boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (hp : IsNondegenerateInteriorCriticalPoint f p)
    (hc : f (p : S) < 1) (hFinite : (criticalLocus f).Finite)
    (hValues : InjOn f (criticalLocus f)) :
    ∃ (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ),
      SignedChartCore f p idx ψ r ∧
      ∀ (εUpper : ℝ),0 < εUpper →
      ∃ (ε : ℝ) (M : Scalar (S := S))
        (Φ : Time → OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
        (ha : f (p : S) - ε < 1)
        (hRA : ∀ q : S,f q = f (p : S) - ε → ¬IsCritical f q),
        ε < εUpper ∧ SignedChart f p idx ψ ε r ∧
        Modification f p idx ψ ε r M Φ ∧ EndpointCoverage f p idx ψ ε M ∧
        EndpointMaps f hBoundary p idx ψ ε ha hRA ∧
        CellGeometry f p idx ψ ε ∧ SeamGeometry f p idx ψ ε ∧
        AttachmentRecognition f M p idx ψ ε := by
  obtain ⟨idx,ψ,r,hCore,hFactory⟩ :=
    exists_single_critical_modification f hBoundary p hp hc hFinite hValues
  refine ⟨idx,ψ,r,hCore,?_⟩
  intro εUpper hUpper
  obtain ⟨ε,M,Φ,ha,hRA,hSmall,hSigned,hMod,hCov,hMaps⟩ := hFactory εUpper hUpper
  obtain ⟨hCells,hSeams,hRecognition⟩ :=
    signed_chart_attachment_recognition f p idx ψ ε r hSigned M Φ hMod
  exact ⟨ε,M,Φ,ha,hRA,hSmall,hSigned,hMod,hCov,hMaps,hCells,hSeams,hRecognition⟩

end AttachmentRecognition
end KnotHolonomy.Geometry.SurfaceCriticalAttachmentTopology
