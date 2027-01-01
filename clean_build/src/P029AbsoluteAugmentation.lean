import P029AbsoluteTotal
import P029AbsoluteEmpty
import P029HomogeneousTotal

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16384
open Set Function CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Absolute
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier GC01 SC01 DR01
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02RelativeWeightRestriction DR02ActualRelativeHorizontal
open DR02ActualOrdinaryWeighted DR02ActualOrdinaryHorizontal
open DR02ActualRelativeSignedSquares

attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "L" => P023DR04Labels.Label x d n hn raw
local notation "C" => AbsFamily x d n hn raw
local notation "A" => All x d n hn raw
local instance : LinearOrder L := slotOrder x d n hn raw
@[instance_reducible] local instance : DecidableEq L :=
  letI : DecidableEq (Double (actualBoundary x d n hn)) := Classical.decEq _
  fun a b => a.instDecidableEq b
local instance : ∀ q, AddCommGroup (C q) := fun _ => inferInstance
local instance : ∀ q, Module ℂ (C q) := fun _ => inferInstance
local instance : ∀ q, AddCommGroup (OmegaF x d n hn q) := fun _ => inferInstance
local instance : ∀ q, Module ℂ (OmegaF x d n hn q) := fun _ => inferInstance

abbrev Cells (q : ℕ) (s : Finset L) : Type := localForms x d n hn (W x d n hn raw s) q
local instance : ∀q s, AddCommGroup (Cells x d n hn raw q s) := fun _ _ => inferInstance
local instance : ∀q s, Module ℂ (Cells x d n hn raw q s) := fun _ _ => inferInstance

abbrev Pos := P029Homogeneous.Pos L (Cells x d n hn raw)
abbrev Total (N : ℕ) : Type := P029Homogeneous.Total L (Cells x d n hn raw) N
local instance : ∀q, AddCommGroup (Total x d n hn raw q) := fun _ => inferInstance
local instance : ∀q, Module ℂ (Total x d n hn raw q) := fun _ => inferInstance

theorem Delta_empty (a : A) (q : ℕ) : Delta x d n hn raw a q ∅ = 0 := by
  rw [Delta_apply, absDelta_apply]
  exact Finset.sum_eq_zero fun i _ => upward_no x d n hn raw q i ∅ (by simp) _

def positiveD : Module.End ℂ (Pos x d n hn raw) where
  toFun a := ⟨D x d n hn raw a.val, by
    intro q
    cases q with
    | zero =>
      rw [D_zero]
      exact Delta_empty x d n hn raw a.val 0
    | succ q =>
      change Delta x d n hn raw a.val (q+1) ∅ + absV x d n hn raw q (a.val q) ∅ = 0
      rw [Delta_empty, absV_apply, a.property q, map_zero, smul_zero, add_zero]⟩
  map_add' a b := Subtype.ext (map_add _ _ _)
  map_smul' r a := Subtype.ext (map_smul _ _ _)

theorem positiveD_raises (t : ℕ) (a : Pos x d n hn raw)
    (ha : a ∈ P029Homogeneous.pure L (Cells x d n hn raw) t) :
    positiveD x d n hn raw a ∈ P029Homogeneous.pure L (Cells x d n hn raw) (t+1) :=
  D_raises x d n hn raw ha

def differential (N : ℕ) : Total x d n hn raw N →ₗ[ℂ] Total x d n hn raw (N+1) :=
  P029Homogeneous.gradedD L (Cells x d n hn raw) (positiveD x d n hn raw)
    (positiveD_raises x d n hn raw) N

theorem differential_sq (N : ℕ) :
    (differential x d n hn raw (N+1)).comp (differential x d n hn raw N) = 0 := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  apply Subtype.ext
  exact LinearMap.congr_fun (D_sq x d n hn raw) a.val.val

/-- Extension supported at the original empty Čech cell, in one genuine form degree. -/
def emptyExtend (N : ℕ) : OmegaF x d n hn N →ₗ[ℂ] A :=
  (LinearMap.single ℂ (fun q => C q) N).comp
    ((LinearMap.single ℂ (fun s : Finset L => Cells x d n hn raw N s) ∅).comp
      (intoEmpty x d n hn raw N))

@[simp] theorem extend_same (N : ℕ) (a : OmegaF x d n hn N) :
    emptyExtend x d n hn raw N a N ∅ = intoEmpty x d n hn raw N a := by
  simp [emptyExtend]
theorem extend_degree_ne (N q : ℕ) (hq : q≠N) (a : OmegaF x d n hn N) :
    emptyExtend x d n hn raw N a q = 0 := by simp [emptyExtend,hq]
theorem extend_cell_ne (N : ℕ) (s : Finset L) (hs : s≠∅) (a : OmegaF x d n hn N) :
    emptyExtend x d n hn raw N a N s = 0 := by simp [emptyExtend,hs]

theorem extend_pure (N : ℕ) (a : OmegaF x d n hn N) :
    Pure x d n hn raw N (emptyExtend x d n hn raw N a) := by
  intro q s h
  by_cases hq : q=N
  · subst q
    exact extend_cell_ne x d n hn raw N s (by intro hs; subst s; simp at h) a
  · rw [extend_degree_ne x d n hn raw N q hq a]
    rfl

def inclusion (N : ℕ) : OmegaF x d n hn N →ₗ[ℂ] Total x d n hn raw N where
  toFun a := ⟨⟨Delta x d n hn raw (emptyExtend x d n hn raw N a),
    Delta_empty x d n hn raw _⟩, Delta_raises x d n hn raw (extend_pure x d n hn raw N a)⟩
  map_add' a b := by
    apply Subtype.ext
    apply Subtype.ext
    change Delta x d n hn raw (emptyExtend x d n hn raw N (a+b)) =
      Delta x d n hn raw (emptyExtend x d n hn raw N a) + Delta x d n hn raw (emptyExtend x d n hn raw N b)
    rw [map_add,map_add]
  map_smul' r a := by
    apply Subtype.ext
    apply Subtype.ext
    change Delta x d n hn raw (emptyExtend x d n hn raw N (r • a)) =
      r • Delta x d n hn raw (emptyExtend x d n hn raw N a)
    rw [map_smul,map_smul]

theorem Vert_extend (N : ℕ) (a : OmegaF x d n hn N) :
    Vert x d n hn raw (emptyExtend x d n hn raw N a) =
      -emptyExtend x d n hn raw (N+1) (dFilled x d n hn N a) := by
  funext q
  cases q with
  | zero =>
    rw [Vert_zero]
    change (0 : C 0) = -(emptyExtend x d n hn raw (N+1) (dFilled x d n hn N a) 0)
    rw [extend_degree_ne x d n hn raw (N+1) 0 (by omega), neg_zero]
  | succ q =>
    rw [Vert_succ]
    by_cases hq : q=N
    · subst q
      funext s
      change absV x d n hn raw N (emptyExtend x d n hn raw N a N) s =
        -(emptyExtend x d n hn raw (N+1) (dFilled x d n hn N a) (N+1) s)
      rw [absV_apply]
      by_cases hs : s=∅
      · subst s
        rw [extend_same,extend_same,intoEmpty_chain]
        simp only [Finset.card_empty,verticalSign_empty,neg_one_smul]
      · rw [extend_cell_ne x d n hn raw N s hs a,
          extend_cell_ne x d n hn raw (N+1) s hs, map_zero,smul_zero,neg_zero]
    · rw [extend_degree_ne x d n hn raw N q hq a,map_zero]
      change (0 : C (q+1)) = -(emptyExtend x d n hn raw (N+1) (dFilled x d n hn N a) (q+1))
      rw [extend_degree_ne x d n hn raw (N+1) (q+1) (by omega),neg_zero]

theorem D_extend (N : ℕ) (a : OmegaF x d n hn N) :
    D x d n hn raw (emptyExtend x d n hn raw N a) =
      (inclusion x d n hn raw N a).val.val -
        emptyExtend x d n hn raw (N+1) (dFilled x d n hn N a) := by
  change Delta x d n hn raw (emptyExtend x d n hn raw N a) +
    Vert x d n hn raw (emptyExtend x d n hn raw N a) = _
  rw [Vert_extend]
  rfl

theorem inclusion_chain (N : ℕ) (a : OmegaF x d n hn N) :
    differential x d n hn raw N (inclusion x d n hn raw N a) =
      inclusion x d n hn raw (N+1) (dFilled x d n hn N a) := by
  apply Subtype.ext
  apply Subtype.ext
  have h := LinearMap.congr_fun (D_sq x d n hn raw) (emptyExtend x d n hn raw N a)
  change D x d n hn raw (D x d n hn raw (emptyExtend x d n hn raw N a)) = 0 at h
  have hds := LinearMap.congr_fun (dFilled_sq x d n hn N) a
  change dFilled x d n hn (N+1) (dFilled x d n hn N a)=0 at hds
  rw [D_extend,map_sub,D_extend,hds,map_zero,sub_zero] at h
  exact sub_eq_zero.mp h

def emptyValue (N : ℕ) : A →ₗ[ℂ] OmegaF x d n hn N :=
  (outOfEmpty x d n hn raw N).comp
    ((LinearMap.proj ∅ : C N →ₗ[ℂ] Cells x d n hn raw N ∅).comp
      (LinearMap.proj N : A →ₗ[ℂ] C N))
@[simp] theorem emptyValue_extend (N : ℕ) (a : OmegaF x d n hn N) :
    emptyValue x d n hn raw N (emptyExtend x d n hn raw N a) = a := by
  change outOfEmpty x d n hn raw N (emptyExtend x d n hn raw N a N ∅) = a
  rw [extend_same,out_into]

theorem emptyValue_D (N : ℕ) (a : A) :
    emptyValue x d n hn raw (N+1) (D x d n hn raw a) =
      -dFilled x d n hn N (emptyValue x d n hn raw N a) := by
  change outOfEmpty x d n hn raw (N+1) (D x d n hn raw a (N+1) ∅) = _
  rw [D_succ]
  change outOfEmpty x d n hn raw (N+1)
    (Delta x d n hn raw a (N+1) ∅ + absV x d n hn raw N (a N) ∅) = _
  rw [Delta_empty,zero_add,absV_apply]
  simp only [Finset.card_empty,verticalSign_empty,neg_one_smul,map_neg,outOfEmpty_chain]
  rfl

theorem emptyValue_closed (N : ℕ) (a : A) (ha : D x d n hn raw a=0) :
    dFilled x d n hn N (emptyValue x d n hn raw N a) = 0 := by
  have h := emptyValue_D x d n hn raw N a
  rw [ha,map_zero] at h
  exact neg_eq_zero.mp h.symm

theorem remove_empty_positive (N : ℕ) (a : A) (ha : Pure x d n hn raw N a) :
    a-emptyExtend x d n hn raw N (emptyValue x d n hn raw N a) ∈
      P029Homogeneous.positive L (Cells x d n hn raw) := by
  intro q
  change a q ∅ - emptyExtend x d n hn raw N (emptyValue x d n hn raw N a) q ∅ = 0
  by_cases hq : q=N
  · subst q
    rw [extend_same]
    change a N ∅ - intoEmpty x d n hn raw N (outOfEmpty x d n hn raw N (a N ∅)) = 0
    rw [into_out,sub_self]
  · rw [ha q ∅ (by simpa using hq),extend_degree_ne x d n hn raw N q hq]
    simp only [Pi.zero_apply,sub_self]

def removeEmpty (N : ℕ) (a : A) (ha : Pure x d n hn raw (N+1) a) : Total x d n hn raw N :=
  ⟨⟨a-emptyExtend x d n hn raw (N+1) (emptyValue x d n hn raw (N+1) a),
    remove_empty_positive x d n hn raw (N+1) a ha⟩,
    pure_sub x d n hn raw ha (extend_pure x d n hn raw (N+1) _)⟩

theorem pure_zero_extend (a : A) (ha : Pure x d n hn raw 0 a) :
    a = emptyExtend x d n hn raw 0 (emptyValue x d n hn raw 0 a) := by
  have hp := remove_empty_positive x d n hn raw 0 a ha
  have hg := pure_sub x d n hn raw ha (extend_pure x d n hn raw 0 (emptyValue x d n hn raw 0 a))
  have h := P029Homogeneous.pure_zero_eq L (Cells x d n hn raw) ⟨_,hp⟩ hg
  exact sub_eq_zero.mp (congrArg Subtype.val h)

/-- The original absolute augmentation is a comparison in every degree,
with displayed representative and primitive witnesses. -/
theorem augmentation_comparison : P029FiniteFiltration.ComparisonWitness
    (fun q => ↥(OmegaF x d n hn q)) (Total x d n hn raw)
    (fun q => (dFilled x d n hn q).toAddMonoidHom)
    (fun q => (differential x d n hn raw q).toAddMonoidHom)
    (fun q => (inclusion x d n hn raw q).toAddMonoidHom) where
  lift_zero b hb := by
    have hc : D x d n hn raw b.val.val=0 := congrArg (fun z => z.val.val) hb
    obtain ⟨a,ha,he⟩ := augmented_primitive x d n hn raw 0 b.val.val b.property hc
    let g := emptyValue x d n hn raw 0 a
    have hg : dFilled x d n hn 0 g=0 := by
      have h := emptyValue_D x d n hn raw 0 a
      rw [he] at h
      have hz : emptyValue x d n hn raw 1 b.val.val = 0 := by
        change outOfEmpty x d n hn raw 1 (b.val.val 1 ∅)=0
        rw [b.val.property,map_zero]
      rw [hz] at h
      exact neg_eq_zero.mp h.symm
    refine ⟨g,hg,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    have h0 := pure_zero_extend x d n hn raw a ha
    rw [h0,D_extend,hg,map_zero,sub_zero] at he
    exact he
  lift_succ q b hb := by
    have hc : D x d n hn raw b.val.val=0 := congrArg (fun z => z.val.val) hb
    obtain ⟨a,ha,he⟩ := augmented_primitive x d n hn raw (q+1) b.val.val b.property hc
    let g := emptyValue x d n hn raw (q+1) a
    have hg : dFilled x d n hn (q+1) g=0 := by
      have h := emptyValue_D x d n hn raw (q+1) a
      rw [he] at h
      have hz : emptyValue x d n hn raw (q+2) b.val.val = 0 := by
        change outOfEmpty x d n hn raw (q+2) (b.val.val (q+2) ∅)=0
        rw [b.val.property,map_zero]
      rw [hz] at h
      exact neg_eq_zero.mp h.symm
    refine ⟨g,removeEmpty x d n hn raw q a ha,hg,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change b.val.val-(inclusion x d n hn raw (q+1) g).val.val =
      D x d n hn raw (a-emptyExtend x d n hn raw (q+1) g)
    rw [map_sub,he,D_extend,hg,map_zero,sub_zero]
  kernel_zero a ha hf := by
    change dFilled x d n hn 0 a=0 at ha
    have he : D x d n hn raw (emptyExtend x d n hn raw 0 a)=0 := by
      rw [D_extend,ha,map_zero,sub_zero]
      exact congrArg (fun z => z.val.val) hf
    have hz := augmented_zero x d n hn raw _ (extend_pure x d n hn raw 0 a) he
    have hh := congrArg (emptyValue x d n hn raw 0) hz
    simpa only [emptyValue_extend,map_zero] using hh
  kernel_succ q a c ha hf := by
    change dFilled x d n hn (q+1) a=0 at ha
    let u : A := emptyExtend x d n hn raw (q+1) a-c.val.val
    have hu : Pure x d n hn raw (q+1) u :=
      pure_sub x d n hn raw (extend_pure x d n hn raw (q+1) a) c.property
    have hc : D x d n hn raw u=0 := by
      change D x d n hn raw (emptyExtend x d n hn raw (q+1) a-c.val.val)=0
      rw [map_sub,D_extend,ha,map_zero,sub_zero]
      exact sub_eq_zero.mpr (congrArg (fun z => z.val.val) hf)
    obtain ⟨w,hw,he⟩ := augmented_primitive x d n hn raw q u hu hc
    refine ⟨-emptyValue x d n hn raw q w,?_⟩
    have h := emptyValue_D x d n hn raw q w
    rw [he] at h
    change emptyValue x d n hn raw (q+1) (emptyExtend x d n hn raw (q+1) a-c.val.val) = _ at h
    rw [map_sub,emptyValue_extend] at h
    have hz : emptyValue x d n hn raw (q+1) c.val.val=0 := by
      change outOfEmpty x d n hn raw (q+1) (c.val.val (q+1) ∅)=0
      rw [c.val.property,map_zero]
    rw [hz,sub_zero] at h
    exact (map_neg (dFilled x d n hn q) _).trans h.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Absolute
