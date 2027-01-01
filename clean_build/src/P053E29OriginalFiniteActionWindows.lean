import P053E29OriginalLocalQuotientAtlas
import Mathlib.Topology.Separation.Hausdorff

/-! Genuine local uniformizer windows for the existing cyclic action.
At fixed centers the old chart is restricted to a finite invariant open
intersection. At free centers finite Hausdorff separation gives an actual
order-one sheet. All maps remain the original chart maps. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
open Set Function Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043FiniteActionWindows
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M] {n : ℕ} [NeZero n]
  (g : ZMod n → M ≃ₜ M)
  (g0 : ∀p,g 0 p=p) (gadd : ∀k l p,g (k+l) p=g k (g l p))

include g0 in
theorem free_window (p : M) (hf : Injective (fun k => g k p))
    (U : Set M) (hU : IsOpen U) (hp : p∈U) :
    ∃V : Set M, IsOpen V ∧ p∈V ∧ V⊆U ∧
      ∀q∈V, ∀r∈V, (∃k,g k q=r) → q=r := by
  classical
  have hchoice : ∀k : ZMod n, ∃V : Set M, IsOpen V ∧ p∈V ∧
      (k≠0 → ∀q∈V, ∀r∈V, g k q≠r) := by
    intro k
    by_cases hk : k=0
    · exact ⟨univ,isOpen_univ,mem_univ p,fun h => False.elim (h hk)⟩
    · have hne : p≠g k p := by
        intro he
        apply hk
        apply hf
        change g k p=g 0 p
        rw [g0]
        exact he.symm
      obtain ⟨A,B,hA,hB,hpA,hpB,hab⟩ := t2_separation hne
      refine ⟨A∩g k ⁻¹' B,hA.inter (hB.preimage (g k).continuous),⟨hpA,hpB⟩,?_⟩
      intro _ q hq r hr he
      exact Set.disjoint_left.mp hab hr.1 (he ▸ hq.2)
  choose V hV hpV hsep using hchoice
  refine ⟨U∩⋂k,V k,hU.inter (isOpen_iInter_of_finite hV),
    ⟨hp,mem_iInter.mpr hpV⟩,inter_subset_left,?_⟩
  rintro q hq r hr ⟨k,hk⟩
  by_cases he : k=0
  · rw [he,g0] at hk
    exact hk
  · exact False.elim (hsep k he q (mem_iInter.mp hq.2 k) r (mem_iInter.mp hr.2 k) hk)

def fixedWindow (U : Set M) : Set M := ⋂k : ZMod n,g k ⁻¹' U

theorem fixedWindow_open (U : Set M) (hU : IsOpen U) : IsOpen (fixedWindow g U) :=
  isOpen_iInter_of_finite (fun k => hU.preimage (g k).continuous)

theorem fixedWindow_center (p : M) (hf : ∀k,g k p=p) (U : Set M) (hp : p∈U) :
    p∈fixedWindow g U := by
  apply mem_iInter.mpr
  intro k
  change g k p∈U
  rw [hf]
  exact hp

include g0 in
theorem fixedWindow_subset (U : Set M) : fixedWindow g U⊆U := by
  intro p hp
  have h := mem_iInter.mp hp 0
  simpa only [mem_preimage,g0] using h

include gadd in
theorem fixedWindow_invariant (U : Set M) (k : ZMod n) (p : M)
    (hp : p∈fixedWindow g U) : g k p∈fixedWindow g U := by
  apply mem_iInter.mpr
  intro l
  change g l (g k p)∈U
  rw [←gadd]
  exact mem_iInter.mp hp (l+k)

structure WindowData (p : M) (U : Set M) where
  domain : Set M
  isOpen : IsOpen domain
  center : p∈domain
  subset : domain⊆U
  order : ℕ
  order_pos : 0 < order
  localIndex : ZMod order →+ ZMod n
  invariant : ∀k q,q∈domain → g (localIndex k) q∈domain
  fibres : ∀q r,q∈domain → r∈domain →
    ((∃k : ZMod n,g k q=r) ↔ ∃k : ZMod order,g (localIndex k) q=r)

def regularData (p : M) (hf : Injective (fun k => g k p))
    (U : Set M) (hU : IsOpen U) (hp : p∈U) : WindowData g p U := by
  classical
  let V := (free_window g g0 p hf U hU hp).choose
  have hv := (free_window g g0 p hf U hU hp).choose_spec
  refine ⟨V,hv.1,hv.2.1,hv.2.2.1,1,by omega,0,?_,?_⟩
  · intro k q hq
    change g 0 q∈V
    rwa [g0]
  · intro q r hq hr
    constructor
    · intro h
      refine ⟨0,?_⟩
      change g 0 q=r
      rw [g0]
      exact hv.2.2.2 q hq r hr h
    · rintro ⟨k,hk⟩
      exact ⟨0,hk⟩

def fixedData (p : M) (hf : ∀k,g k p=p)
    (U : Set M) (hU : IsOpen U) (hp : p∈U) : WindowData g p U where
  domain := fixedWindow g U
  isOpen := fixedWindow_open g U hU
  center := fixedWindow_center g p hf U hp
  subset := fixedWindow_subset g g0 U
  order := n
  order_pos := NeZero.pos n
  localIndex := AddMonoidHom.id (ZMod n)
  invariant := fixedWindow_invariant g gadd U
  fibres _ _ _ _ := Iff.rfl

def localData (p : M) (h : (∀k,g k p=p) ∨ Injective (fun k => g k p))
    (U : Set M) (hU : IsOpen U) (hp : p∈U) : WindowData g p U := by
  classical
  exact if hf : ∀k,g k p=p then fixedData g g0 gadd p hf U hU hp
    else regularData g g0 p (h.resolve_left hf) U hU hp

#print axioms free_window
#print axioms localData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043FiniteActionWindows
