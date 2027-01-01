import P029FiniteConeComparison

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace P029Homogeneous
universe u v w
variable (L : Type u) [DecidableEq L]
variable (C : ℕ → Finset L → Type v) (E : ℕ → Finset L → Type w)
variable [∀q s, AddCommGroup (C q s)] [∀q s, Module ℂ (C q s)]
variable [∀q s, AddCommGroup (E q s)] [∀q s, Module ℂ (E q s)]
variable (f : ∀q s, C q s →ₗ[ℂ] E q s)

theorem cellMap_cut (t : ℕ) (a : Pos L C) :
    cellMap L C E f (cut L C t a)=cut L E t (cellMap L C E f a) := by
  apply Subtype.ext
  funext q s
  simp only [cellMap_apply,cut_apply]
  split <;> simp_all only [map_zero]

theorem cellMap_mem (t : ℕ) (a : Pos L C) (ha : a∈pure L C t) :
    cellMap L C E f a∈pure L E t := by
  intro q s h
  change f q s (a.val q s)=0
  rw [ha q s h,map_zero]

def gradedMap (N : ℕ) : Total L C N →ₗ[ℂ] Total L E N where
  toFun a := ⟨cellMap L C E f a.val,cellMap_mem L C E f (N+1) a.val a.property⟩
  map_add' a b := Subtype.ext (map_add _ _ _)
  map_smul' r a := Subtype.ext (map_smul _ _ _)

def CutChain (D : Module.End ℂ (Pos L C)) : Prop :=
  ∀t a,D (cut L C t a)=cut L C (t+1) (D a)

theorem raises_of_cut (D : Module.End ℂ (Pos L C)) (h : CutChain L C D) :
    ∀t a,a∈pure L C t → D a∈pure L C (t+1) := by
  intro t a ha
  rw [←cut_eq L C a ha,h]
  exact cut_mem L C (t+1) _

variable (DA : Module.End ℂ (Pos L C)) (DB : Module.End ℂ (Pos L E))
variable (cutA : CutChain L C DA) (cutB : CutChain L E DB)

/-- Projection of an actual ungraded cone primitive provides every ordinary
cohomology representative and kernel primitive, including degree zero. -/
theorem comparison_of_cone_exact
    (hexact : ∀r : Pos L C × Pos L E,coneD L C E f DA DB r=0 →
      ∃z,coneD L C E f DA DB z=r) :
    P029FiniteFiltration.ComparisonWitness (fun q => ↥(Total L C q)) (fun q => ↥(Total L E q))
      (fun q => (gradedD L C DA (raises_of_cut L C DA cutA) q).toAddMonoidHom)
      (fun q => (gradedD L E DB (raises_of_cut L E DB cutB) q).toAddMonoidHom)
      (fun q => (gradedMap L C E f q).toAddMonoidHom) where
  lift_zero b hb := by
    have hb' : DB b.val=0 := congrArg Subtype.val hb
    have hc : coneD L C E f DA DB (0,b.val)=0 := by
      apply Prod.ext
      · exact map_zero _
      · change cellMap L C E f 0-DB b.val=0
        rw [map_zero,hb',sub_self]
    obtain ⟨⟨u,v⟩,huv⟩ := hexact _ hc
    have hu : DA u=0 := congrArg Prod.fst huv
    have hv : cellMap L C E f u-DB v=b.val := congrArg Prod.snd huv
    refine ⟨⟨cut L C 1 u,cut_mem L C 1 u⟩,?_,?_⟩
    · apply Subtype.ext
      change DA (cut L C 1 u)=0
      rw [cutA,hu,map_zero]
    · apply Subtype.ext
      change cellMap L C E f (cut L C 1 u)=b.val
      have h := congrArg (cut L E 1) hv
      rw [map_sub,←cellMap_cut,←cutB 0,cut_zero,map_zero,sub_zero,cut_eq L E b.val b.property] at h
      exact h
  lift_succ q b hb := by
    have hb' : DB b.val=0 := congrArg Subtype.val hb
    have hc : coneD L C E f DA DB (0,b.val)=0 := by
      apply Prod.ext
      · exact map_zero _
      · change cellMap L C E f 0-DB b.val=0
        rw [map_zero,hb',sub_self]
    obtain ⟨⟨u,v⟩,huv⟩ := hexact _ hc
    have hu : DA u=0 := congrArg Prod.fst huv
    have hv : cellMap L C E f u-DB v=b.val := congrArg Prod.snd huv
    refine ⟨⟨cut L C (q+2) u,cut_mem L C (q+2) u⟩,
      ⟨-cut L E (q+1) v,(pure L E (q+1)).neg_mem (cut_mem L E (q+1) v)⟩,?_,?_⟩
    · apply Subtype.ext
      change DA (cut L C (q+2) u)=0
      rw [cutA,hu,map_zero]
    · apply Subtype.ext
      change b.val-cellMap L C E f (cut L C (q+2) u)=DB (-cut L E (q+1) v)
      have h := congrArg (cut L E (q+2)) hv
      rw [map_sub,←cellMap_cut,←cutB (q+1),cut_eq L E b.val b.property] at h
      rw [←h,map_neg]
      abel
  kernel_zero a ha hf := by
    have ha' : DA a.val=0 := congrArg Subtype.val ha
    have hf' : cellMap L C E f a.val=0 := congrArg Subtype.val hf
    have hc : coneD L C E f DA DB (a.val,0)=0 := by
      apply Prod.ext
      · exact ha'
      · change cellMap L C E f a.val-DB 0=0
        rw [hf',map_zero,sub_self]
    obtain ⟨⟨u,v⟩,huv⟩ := hexact _ hc
    have hu : DA u=a.val := congrArg Prod.fst huv
    have h := congrArg (cut L C 1) hu
    rw [←cutA 0,cut_zero,map_zero,cut_eq L C a.val a.property] at h
    exact Subtype.ext h.symm
  kernel_succ q a c ha hf := by
    have ha' : DA a.val=0 := congrArg Subtype.val ha
    have hf' : cellMap L C E f a.val=DB c.val := congrArg Subtype.val hf
    have hc : coneD L C E f DA DB (a.val,c.val)=0 := by
      apply Prod.ext
      · exact ha'
      · change cellMap L C E f a.val-DB c.val=0
        rw [hf',sub_self]
    obtain ⟨⟨u,v⟩,huv⟩ := hexact _ hc
    have hu : DA u=a.val := congrArg Prod.fst huv
    refine ⟨⟨cut L C (q+1) u,cut_mem L C (q+1) u⟩,?_⟩
    apply Subtype.ext
    change DA (cut L C (q+1) u)=a.val
    rw [cutA,hu,cut_eq L C a.val a.property]

end P029Homogeneous
