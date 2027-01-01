import DR02ActualFiniteContraction
import DR02ActualEmptyCellReceiver

universe uRaw36

/- Source only. The first parent is pending exact native verification. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Finset
open scoped BigOperators Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualAugmentationReceiver
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier GC01 SC01 DR01
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension DR02RelativeWeightRestriction
open DR02ActualRelativeHorizontal DR02ActualRelativeSignedSquares DR02ActualProductNilpotence
open DR02ActualFiniteContraction DR02ActualEmptyCellReceiver

section SplitAlgebra
variable {X Y Z : Type*} [AddCommGroup X] [Module ℂ X]
   [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable (b : X →ₗ[ℂ] Y) (e : Y →ₗ[ℂ] X) (j : Z →ₗ[ℂ] X) (r : X →ₗ[ℂ] Z)
variable (D J : Module.End ℂ X) (g : Module.End ℂ Y)
variable (d : Module.End ℂ Z) (i : Y →ₗ[ℂ] Z)

private theorem split_D_j
   (ss : ∀ a, j (r a) + e (b a) = a)
   (bj : ∀ z, b (j z) = 0) (bd : ∀ a, b (D a) = -g (b a))
   (hd : ∀ z, d z = r (D (j z))) (a : Z) :
   D (j a) = j (d a) := by
  have h := ss (D (j a))
  rw [bd, bj, map_zero, neg_zero, map_zero, add_zero, ← hd] at h
  exact h.symm

private theorem split_D_e
   (ss : ∀ a, j (r a) + e (b a) = a)
   (be : ∀ z, b (e z) = z) (bd : ∀ a, b (D a) = -g (b a))
   (hi : ∀ z, i z = r (D (e z))) (a : Y) :
   D (e a) = -e (g a) + j (i a) := by
  have h := ss (D (e a))
  rw [bd, be, map_neg, ← hi, add_comm] at h
  exact h.symm

private theorem split_J_i
   (DJ : ∀ a, D (J a) + J (D a) = a)
   (de : ∀ a, D (e a) = -e (g a) + j (i a))
   (je : ∀ a, J (e a) = 0) (a : Y) :
   J (j (i a)) = e a := by
  have hh := DJ (e a)
  rwa [je, map_zero, zero_add, de, map_add, map_neg, je, neg_zero, zero_add] at hh

private theorem split_r_D
   (ss : ∀ a, j (r a) + e (b a) = a)
   (dj : ∀ a, D (j a) = j (d a))
   (de : ∀ a, D (e a) = -e (g a) + j (i a))
   (re : ∀ a, r (e a) = 0) (rj : ∀ a, r (j a) = a) (a : X) :
   r (D a) = d (r a) + i (b a) := by
  have hh := congrArg (fun z : X => r (D z)) (ss a)
  simp only [map_add, map_neg, dj, de, re, neg_zero, zero_add, rj] at hh
  exact hh.symm

private theorem split_P_chain
   (DJ : ∀ a, D (J a) + J (D a) = a)
   (bd : ∀ a, b (D a) = -g (b a)) (bj : ∀ a, b (j a) = 0)
   (dj : ∀ a, D (j a) = j (d a)) (a : Z) :
   g (b (J (j a))) = b (J (j (d a))) := by
  have hh := congrArg (fun z : X => b z) (DJ (j a))
  rw [map_add, bd, dj, bj] at hh
  calc
    _ = g (b (J (j a))) + 0 := (add_zero _).symm
    _ = _ := by rw [← hh]; abel

private theorem split_pos_homotopy
   (DJ : ∀ a, D (J a) + J (D a) = a) (rj : ∀ a, r (j a) = a)
   (dj : ∀ a, D (j a) = j (d a))
   (rd : ∀ a, r (D a) = d (r a) + i (b a)) (a : Z) :
   i (b (J (j a))) + d (r (J (j a))) + r (J (j (d a))) = a := by
  have hh := congrArg (fun z : X => r z) (DJ (j a))
  rwa [map_add, rd, dj, rj, add_comm (d (r (J (j a)))) (i (b (J (j a))))] at hh

private theorem split_d_sq
   (DD : ∀ a, D (D a) = 0) (dj : ∀ a, D (j a) = j (d a))
   (rj : ∀ a, r (j a) = a) (a : Z) : d (d a) = 0 := by
  have hh := DD (j a)
  simp only [dj] at hh
  have hh' := congrArg (fun z : X => r z) hh
  rwa [rj,map_zero] at hh'

private theorem split_i_chain
   (DD : ∀ a, D (D a) = 0) (dj : ∀ a, D (j a) = j (d a))
   (de : ∀ a, D (e a) = -e (g a) + j (i a))
   (re : ∀ a, r (e a) = 0) (rj : ∀ a, r (j a) = a) (a : Y) :
   d (i a) = i (g a) := by
  have hh := congrArg (fun z : X => r z) (DD (e a))
  simp only [de,dj,map_add,map_neg,re,neg_zero,zero_add,rj,map_zero] at hh
  calc
    _ = i (g a) + (-i (g a) + d (i a)) := by abel
    _ = _ := by rw [hh, add_zero]
end SplitAlgebra

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)


attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable
local instance : LinearOrder ↥((rawSelected x d n hn raw).partition.labels) := slotOrder x d n hn raw
@[instance_reducible] local instance : DecidableEq ↥((rawSelected x d n hn raw).partition.labels) :=
  letI : DecidableEq (Double (actualBoundary x d n hn)) := Classical.decEq _
  fun a b => a.instDecidableEq b

abbrev Global := ∀ q : ℕ, Erel x d n hn q
local notation "G" => Global x d n hn
local notation "AugProd" => All x d n hn raw
local notation "D₀" => (D x d n hn raw)
local notation "J₀" => (J x d n hn raw)

@[instance_reducible] private def subAG {M : Type*} [AddCommGroup M] [Module ℂ M]
    (U : Submodule ℂ M) : AddCommGroup U := inferInstance
@[instance_reducible] private def piAG {I : Type*} {C : I → Type*}
    [∀ i, AddCommGroup (C i)] : AddCommGroup (∀ i, C i) := inferInstance

set_option synthInstance.maxHeartbeats 120000 in
@[instance_reducible] private def cellAG (q : ℕ) (s : Finset ↥((rawSelected x d n hn raw).partition.labels)) :
    AddCommGroup ↥(localRelative x d n hn (W x d n hn raw s) q) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let U := W x d n hn raw s
  letI : AddCommGroup ↥(localForms x d n hn U q) := subAG (NativeSmooth (M := U) (𝓡∂ 4) q)
  exact subAG (localRelative x d n hn U q)

@[instance_reducible] local instance : AddCommGroup (All x d n hn raw) :=
  @piAG ℕ _ (fun q => @piAG _ _ (fun s => cellAG x d n hn raw q s))

set_option synthInstance.maxHeartbeats 120000 in
@[instance_reducible] private def globalAG (q : ℕ) : AddCommGroup ↥(Erel x d n hn q) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI : AddCommGroup ↥(OmegaF x d n hn q) := subAG (NativeSmooth (M := SC01.Filled x d n) (𝓡∂ 4) q)
  exact subAG (Erel x d n hn q)

@[instance_reducible] local instance : AddCommGroup G :=
  @piAG ℕ _ (fun q => globalAG x d n hn q)

@[instance_reducible] private def agToGroup {A : Type*} (g : AddCommGroup A) : AddGroup A := by
  letI := g
  infer_instance
@[instance_reducible] private def agToNeg {A : Type*} (g : AddCommGroup A) : Neg A := by
  letI := g
  infer_instance
@[instance_reducible] local instance : AddGroup AugProd :=
  agToGroup (@piAG ℕ _ (fun q => @piAG _ _ (fun s => cellAG x d n hn raw q s)))
@[instance_reducible] local instance : AddGroup G :=
  agToGroup (@piAG ℕ _ (fun q => globalAG x d n hn q))
@[instance_reducible] local instance (q : ℕ) : AddCommGroup ↥(Erel x d n hn q) :=
  globalAG x d n hn q

def gD : Module.End ℂ G :=
  LinearMap.pi (fun q => match q with
    | 0 => 0
    | k+1 => (dRel x d n hn k).comp (LinearMap.proj k))

def b : AugProd →ₗ[ℂ] G where
  toFun a q := fromEmpty x d n hn raw q (a q ∅)
  map_add' a c := by
    funext q
    exact map_add (fromEmpty x d n hn raw q) (a q ∅) (c q ∅)
  map_smul' z a := by
    funext q
    exact map_smul (fromEmpty x d n hn raw q) z (a q ∅)

def e : G →ₗ[ℂ] AugProd :=
  LinearMap.pi (fun q => LinearMap.pi (fun s => if hs : s = ∅ then
    hs.symm ▸ ((toEmpty x d n hn raw q).comp (LinearMap.proj q)) else 0))

local notation "b₀" => (b x d n hn raw)
local notation "e₀" => (e x d n hn raw)
local notation "gD₀" => (gD x d n hn)

theorem b_apply (a : AugProd) (q : ℕ) : b₀ a q = fromEmpty x d n hn raw q (a q ∅) := rfl

theorem e_empty (a : G) (q : ℕ) : e₀ a q ∅ = toEmpty x d n hn raw q (a q) := by
  simp [e]

theorem e_nonempty (a : G) (q : ℕ) (s : Finset ↥((rawSelected x d n hn raw).partition.labels)) (hs : s ≠ ∅) :
    e₀ a q s = 0 := by
  simp [e,hs]

theorem b_e (a : G) : b₀ (e₀ a) = a := by
  funext q
  rw [b_apply,e_empty,fromEmpty_toEmpty]

abbrev Pos := LinearMap.ker b₀
local notation "T" => Pos x d n hn raw

@[instance_reducible] local instance : AddCommGroup T := subAG (Pos x d n hn raw)

def j : T →ₗ[ℂ] AugProd := (LinearMap.ker b₀).subtype

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 500000 in
def r : AugProd →ₗ[ℂ] T :=
  (LinearMap.id - (e₀).comp b₀).codRestrict _ (by
    intro a
    change b₀ (a-e₀ (b₀ a)) = 0
    rw [map_sub,b_e,sub_self])

local notation "j₁" => (j x d n hn raw)
local notation "r₁" => (r x d n hn raw)

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 500000 in
theorem j_r_split (a : AugProd) : j₁ (r₁ a) + e₀ (b₀ a) = a := by
  change a-e₀ (b₀ a)+e₀ (b₀ a) = a
  abel

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 500000 in
theorem r_j (a : T) : r₁ (j₁ a) = a := by
  apply Subtype.ext
  change a.val-e₀ (b₀ a.val) = a.val
  rw [show b₀ a.val = 0 from a.property,map_zero,sub_zero]

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 500000 in
theorem r_e (a : G) : r₁ (e₀ a) = 0 := by
  apply Subtype.ext
  change e₀ a-e₀ (b₀ (e₀ a)) = 0
  rw [b_e,sub_self]

theorem b_j (a : T) : b₀ (j₁ a) = 0 := a.property

private theorem delta_empty (q : ℕ) (a : Family x d n hn raw q) :
    delta x d n hn raw q a ∅ = 0 := by
  simp [delta,upward,LinearMap.sum_apply,Finset.sum_apply]

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 500000 in
theorem b_D (a : AugProd) : b₀ (D₀ a) = -gD₀ (b₀ a) := by
  funext q
  have hh : dHorz x d n hn raw a q ∅ = 0 :=
    (congrFun (dHorz_apply x d n hn raw a q) ∅).trans (delta_empty x d n hn raw q (a q))
  have hD : D₀ a q ∅ = dVert x d n hn raw a q ∅ := by
    change dHorz x d n hn raw a q ∅ + dVert x d n hn raw a q ∅ = _
    exact (congrArg (fun m => m + dVert x d n hn raw a q ∅) hh).trans (zero_add _)
  calc
    b₀ (D₀ a) q = fromEmpty x d n hn raw q (dVert x d n hn raw a q ∅) :=
      congrArg (fromEmpty x d n hn raw q) hD
    _ = (-gD₀ (b₀ a)) q := by
      cases q with
      | zero =>
        change fromEmpty x d n hn raw 0 (dVert x d n hn raw a 0 ∅) = -(0 : ↥(Erel x d n hn 0))
        have he := congrFun (dVert_zero x d n hn raw a) ∅
        exact (congrArg (fromEmpty x d n hn raw 0) he).trans ((map_zero _).trans (neg_zero).symm)
      | succ q =>
        change fromEmpty x d n hn raw (q+1) (dVert x d n hn raw a (q+1) ∅) =
          -(dRel x d n hn q (fromEmpty x d n hn raw q (a q ∅)))
        have he := (congrFun (dVert_succ x d n hn raw a q) ∅).trans
          (vertical_empty_apply x d n hn raw q (a q))
        calc
          _ = (-1 : ℂ) • fromEmpty x d n hn raw (q+1)
            (localRelativeD x d n hn (W x d n hn raw ∅) q (a q ∅)) :=
              (congrArg (fromEmpty x d n hn raw (q+1)) he).trans (map_smul _ _ _)
          _ = _ := (congrArg (fun z => (-1 : ℂ) • z) (fromEmpty_chain x d n hn raw q (a q ∅))).trans
            (neg_one_smul ℂ (dRel x d n hn q (fromEmpty x d n hn raw q (a q ∅))))

def DT : Module.End ℂ T := (r₁).comp ((D₀).comp j₁)
def i : G →ₗ[ℂ] T := (r₁).comp ((D₀).comp e₀)
local notation "D₁" => (DT x d n hn raw)
local notation "i₁" => (i x d n hn raw)

theorem D_j (a : T) : D₀ (j₁ a) = j₁ (D₁ a) :=
  split_D_j b₀ e₀ j₁ r₁ D₀ gD₀ D₁ (j_r_split x d n hn raw) (b_j x d n hn raw) (b_D x d n hn raw) (fun _ => rfl) a

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 500000 in
theorem D_e (a : G) : D₀ (e₀ a) = -e₀ (gD₀ a)+j₁ (i₁ a) :=
  split_D_e b₀ e₀ j₁ r₁ D₀ gD₀ i₁ (j_r_split x d n hn raw) (b_e x d n hn raw) (b_D x d n hn raw) (fun _ => rfl) a

set_option maxHeartbeats 440000 in
private theorem V_e_nonempty (a : G) (q : ℕ) (s : Finset ↥((rawSelected x d n hn raw).partition.labels)) (hs : s ≠ ∅) :
    dVert x d n hn raw (e₀ a) q s = 0 := by
  cases q with
  | zero => exact congrFun (dVert_zero x d n hn raw _) s
  | succ q =>
    have he : dVert x d n hn raw (e₀ a) (q+1) s =
       verticalSign s.card • localRelativeD x d n hn (W x d n hn raw s) q (e₀ a q s) := rfl
    exact he.trans ((congrArg (fun z => verticalSign s.card • localRelativeD x d n hn (W x d n hn raw s) q z)
      (e_nonempty x d n hn raw a q s hs)).trans (by rw [map_zero,smul_zero]))

/-- The positive component at any nonempty cell is exactly horizontal
restriction of the original empty augmentation, not a corrected map. -/
theorem i_nonempty (a : G) (q : ℕ) (s : Finset ↥((rawSelected x d n hn raw).partition.labels)) (hs : s ≠ ∅) :
    (i₁ a).val q s = delta x d n hn raw q (e₀ a q) s := by
  have hh := congrArg (fun z : AugProd => z q s) (j_r_split x d n hn raw (D₀ (e₀ a)))
  change (i₁ a).val q s + e₀ (b₀ (D₀ (e₀ a))) q s =
    dHorz x d n hn raw (e₀ a) q s + dVert x d n hn raw (e₀ a) q s at hh
  simp only [e_nonempty x d n hn raw _ q s hs, V_e_nonempty x d n hn raw a q s hs,
    add_zero, dHorz_apply] at hh
  exact hh


private def singleUp (a : G) (q : ℕ) (l z : ↥((rawSelected x d n hn raw).partition.labels)) :
    localRelative x d n hn (W x d n hn raw {l}) q :=
  upward x d n hn raw q z (e₀ a q) {l}

private theorem delta_single_eq (a : G) (q : ℕ) (l : ↥((rawSelected x d n hn raw).partition.labels)) :
    delta x d n hn raw q (e₀ a q) {l} = singleUp x d n hn raw a q l l := by
  have hz (z : ↥((rawSelected x d n hn raw).partition.labels)) (hnz : z ≠ l) : singleUp x d n hn raw a q l z = 0 := by
    simp [singleUp, upward, Finset.mem_singleton, hnz]
  have hsum : (∑ z, singleUp x d n hn raw a q l z) = singleUp x d n hn raw a q l l :=
    Finset.sum_eq_single l (fun z _ hnz => hz z hnz) (fun h => (h (Finset.mem_univ l)).elim)
  simpa only [delta, LinearMap.sum_apply, Finset.sum_apply, singleUp] using hsum

private theorem restriction_indices (q : ℕ) (c : Family x d n hn raw q)
    {s t u : Finset ↥((rawSelected x d n hn raw).partition.labels)}
    (ht : t ⊆ s) (hu : u ⊆ s) (eq : t = u) :
    relPull x d n hn (actual_W_anti x d n hn raw ht) q (c t) =
    relPull x d n hn (actual_W_anti x d n hn raw hu) q (c u) := by
  subst u
  rfl

set_option maxHeartbeats 460000 in
private theorem singleUp_readback (a : G) (q : ℕ) (l : ↥((rawSelected x d n hn raw).partition.labels)) :
    singleUp x d n hn raw a q l l = restrictRelative x d n hn (W x d n hn raw {l}) q (a q) := by
  have hu : ({l} : Finset ↥((rawSelected x d n hn raw).partition.labels)).erase l = ∅ := Finset.erase_singleton l
  have hle : W x d n hn raw {l} ≤ W x d n hn raw ∅ :=
    actual_W_anti x d n hn raw (Finset.empty_subset _)
  have he : singleUp x d n hn raw a q l l =
      (slotSign (∅ : Finset ↥((rawSelected x d n hn raw).partition.labels)) l : ℂ) • relPull x d n hn hle q (e₀ a q ∅) := by
    simp only [singleUp,upward,LinearMap.pi_apply,Finset.mem_singleton_self,ite_true,
      hu,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    exact congrArg (fun z => ((slotSign (∅ : Finset ↥((rawSelected x d n hn raw).partition.labels)) l : ℂ)) • z)
      (restriction_indices x d n hn raw q (e₀ a q)
        (Finset.erase_subset l {l}) (Finset.empty_subset {l}) hu)
  have hs : (slotSign (∅ : Finset ↥((rawSelected x d n hn raw).partition.labels)) l : ℂ) = 1 := by simp [slotSign]
  exact he.trans ((congrArg (fun t : ℂ => t • relPull x d n hn hle q (e₀ a q ∅)) hs).trans
    ((one_smul _ _).trans ((congrArg (relPull x d n hn hle q) (e_empty x d n hn raw a q)).trans
      (restrict_via_empty x d n hn raw {l} q (a q)))))

theorem i_singleton (a : G) (q : ℕ) (l : ↥((rawSelected x d n hn raw).partition.labels)) :
    (i₁ a).val q {l} = restrictRelative x d n hn (W x d n hn raw {l}) q (a q) :=
  (i_nonempty x d n hn raw a q {l} (Finset.singleton_ne_empty l)).trans
    ((delta_single_eq x d n hn raw a q l).trans (singleUp_readback x d n hn raw a q l))


theorem i_degree_ne_one (a : G) (q : ℕ) (s : Finset ↥((rawSelected x d n hn raw).partition.labels))
    (hs : s ≠ ∅) (hc : s.card ≠ 1) : (i₁ a).val q s = 0 := by
  rw [i_nonempty x d n hn raw a q s hs]
  simp only [delta,LinearMap.sum_apply,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : l ∈ s
  · have he : s.erase l ≠ ∅ := by
      intro h
      have h₁ := Finset.card_erase_of_mem hl
      have hp : 0 < s.card := Finset.card_pos.mpr ⟨l,hl⟩
      rw [h,Finset.card_empty] at h₁
      omega
    simp [upward,hl,e_nonempty x d n hn raw a q (s.erase l) he]
  · simp [upward,hl]

theorem positive_empty (a : T) (q : ℕ) : a.val q (∅ : Finset ↥((rawSelected x d n hn raw).partition.labels)) = 0 := by
  have hh := congrFun (b_j x d n hn raw a) q
  change fromEmpty x d n hn raw q (a.val q ∅) = 0 at hh
  have he := congrArg (toEmpty x d n hn raw q) hh
  rwa [toEmpty_fromEmpty,map_zero] at he

theorem i_card_ne_one (a : G) (q : ℕ) (s : Finset ↥((rawSelected x d n hn raw).partition.labels)) (hc : s.card ≠ 1) :
    (i₁ a).val q s = 0 := by
  by_cases hs : s = ∅
  · subst s
    exact positive_empty x d n hn raw (i₁ a) q
  · exact i_degree_ne_one x d n hn raw a q s hs hc

private theorem H_e (a : G) : homHorz x d n hn raw (e₀ a) = 0 := by
  funext q s
  rw [homHorz_apply,H,LinearMap.sum_apply,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro l _
  have hs : insert l s ≠ ∅ := by simp
  by_cases hl : l ∈ s <;> simp [downward,hl,e_nonempty x d n hn raw a q (insert l s) hs]

private theorem N_e (a : G) : N x d n hn raw (e₀ a) = 0 := by
  change dVert x d n hn raw (homHorz x d n hn raw (e₀ a)) = 0
  rw [H_e,map_zero]

private theorem A_e (a : G) : A x d n hn raw (e₀ a) = e₀ a := by
  change e₀ a + N x d n hn raw (e₀ a) = e₀ a
  rw [N_e,add_zero]

private theorem B_e (a : G) : B x d n hn raw (e₀ a) = e₀ a := by
  have h := LinearMap.congr_fun (actual_finite_inverse_pair x d n hn raw).2 (e₀ a)
  change B x d n hn raw (A x d n hn raw (e₀ a)) = e₀ a at h
  rwa [A_e] at h

theorem J_e (a : G) : J₀ (e₀ a) = 0 := by
  change A x d n hn raw (homHorz x d n hn raw (B x d n hn raw (e₀ a))) = 0
  rw [B_e,H_e,map_zero]

private theorem DJ_JD (a : AugProd) : D₀ (J₀ a) + J₀ (D₀ a) = a :=
  LinearMap.congr_fun (actual_finite_contraction_identity x d n hn raw) a

private theorem DD (a : AugProd) : D₀ (D₀ a) = 0 := by
  have hh := actual_total_square x d n hn raw
  rw [pow_two] at hh
  exact LinearMap.congr_fun hh a

theorem J_i (a : G) : J₀ (j₁ (i₁ a)) = e₀ a :=
  split_J_i e₀ j₁ D₀ J₀ gD₀ i₁ (DJ_JD x d n hn raw) (D_e x d n hn raw) (J_e x d n hn raw) a

def P : T →ₗ[ℂ] G := (b₀).comp ((J₀).comp j₁)
def h : Module.End ℂ T := (r₁).comp ((J₀).comp j₁)

local notation "P₁" => (P x d n hn raw)
local notation "h₁" => (h x d n hn raw)

theorem P_i (a : G) : P₁ (i₁ a) = a := by
  change b₀ (J₀ (j₁ (i₁ a))) = a
  rw [J_i,b_e]

private theorem r_D (a : AugProd) : r₁ (D₀ a) = D₁ (r₁ a) + i₁ (b₀ a) :=
  split_r_D b₀ e₀ j₁ r₁ D₀ gD₀ D₁ i₁ (j_r_split x d n hn raw) (D_j x d n hn raw) (D_e x d n hn raw) (r_e x d n hn raw) (r_j x d n hn raw) a

theorem P_chain (a : T) : gD₀ (P₁ a) = P₁ (D₁ a) :=
  split_P_chain b₀ j₁ D₀ J₀ gD₀ D₁ (DJ_JD x d n hn raw) (b_D x d n hn raw) (b_j x d n hn raw) (D_j x d n hn raw) a

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 500000 in
theorem positive_homotopy (a : T) :
    i₁ (P₁ a) + D₁ (h₁ a) + h₁ (D₁ a) = a :=
  split_pos_homotopy b₀ j₁ r₁ D₀ J₀ D₁ i₁ (DJ_JD x d n hn raw) (r_j x d n hn raw) (D_j x d n hn raw) (r_D x d n hn raw) a

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 500000 in
theorem DT_square (a : T) : D₁ (D₁ a) = 0 :=
  split_d_sq j₁ r₁ D₀ D₁ (DD x d n hn raw) (D_j x d n hn raw) (r_j x d n hn raw) a

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 500000 in
theorem i_chain (a : G) : D₁ (i₁ a) = i₁ (gD₀ a) :=
  split_i_chain e₀ j₁ r₁ D₀ gD₀ D₁ i₁ (DD x d n hn raw) (D_j x d n hn raw) (D_e x d n hn raw) (r_e x d n hn raw) (r_j x d n hn raw) a

#print axioms b_e
#print axioms b_D
#print axioms D_j
#print axioms D_e
#print axioms i_singleton
#print axioms i_card_ne_one
#print axioms J_e
#print axioms P_i
#print axioms P_chain
#print axioms positive_homotopy
#print axioms DT_square
#print axioms i_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualAugmentationReceiver
