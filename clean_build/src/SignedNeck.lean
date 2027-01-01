import LocalRestriction

/-! The signed relative index from actual algebraic core maps.
The defect tested here is entirely determined by the two differentials.
The only analytic estimates have physical order zero. -/
noncomputable section
namespace Knot036.Excision.Piece
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000
variable {ι κ ι' κ' : Type*}
  [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
  [AddCommGroup ι'] [Module ℝ ι'] [AddCommGroup κ'] [Module ℝ κ']
  (A : Piece ι κ) (B : Piece ι' κ') (R : ι →ₗ[ℝ] ι') (F : κ →ₗ[ℝ] κ')

def difference : ι →ₗ[ℝ] κ' := B.d.comp R - F.comp A.d

def comparable {α X Y : Type*} [Norm X] [Norm Y] (f : α → X) (g : α → Y) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ a, ‖g a‖ ≤ c * ‖f a‖ ∧ ‖f a‖ ≤ c * ‖g a‖

theorem comparable_of_sq {α X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (f : α → X) (g : α → Y) (he : ∀ a, ‖f a‖ ^ 2 = ‖g a‖ ^ 2) : comparable f g := by
  refine ⟨1,zero_le_one,?_⟩
  intro a
  have h := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (he a)
  exact ⟨by rw [one_mul,h],by rw [one_mul,h]⟩

def Estimates (L : Restriction A) : Prop :=
  comparable (fun i => A.J (A.src i)) (fun i => B.J (B.src (R i))) ∧
  comparable A.tgt (B.tgt.comp F) ∧
  DenseRange (B.tgt.comp F) ∧
  ∃ m : ℝ, 0 ≤ m ∧ ∀ i, ‖B.tgt (difference A B R F i)‖ ≤ m * ‖L.map (A.src i)‖

private theorem two_linear {I X Y : Type*}
    [AddCommGroup I] [Module ℝ I] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (A : I →ₗ[ℝ] X) (B : I →ₗ[ℝ] Y)
    (i j : I) (r : ℝ) :
    ∃ k, A k = A i + r • A j ∧ B k = B i + r • B j :=
  ⟨i+r • j,by rw [map_add,map_smul],by rw [map_add,map_smul]⟩

theorem excise (L : Restriction A) (hA : A.D.IsFredholm)
    (hsurj : Function.Surjective R) (h : Estimates A B R F L) :
    B.D.IsFredholm ∧ B.D.index = A.D.index := by
  obtain ⟨⟨c,hc,hsrc⟩,⟨b,_,htgt⟩,hfull,m,hm,hlocal⟩ := h
  have hd : DenseRange (B.src.comp R) := by
    intro x
    refine closure_mono ?_ (B.source_dense x)
    rintro _ ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := hsurj y
    exact ⟨z,rfl⟩
  refine rotation_index A.J A.D B.J B.D hA A.src (B.src.comp R) A.source_dense hd
    (two_linear _ _) (fun i => A.control _) (fun i => B.control _) hc hc
    (fun i => (hsrc i).1) (fun i => (hsrc i).2)
    A.tgt (B.tgt.comp F) A.target_dense hfull (two_linear _ _)
    (B := b) (B' := b) (fun i => (htgt i).1) (fun i => (htgt i).2)
    L.map L.compact hm zero_le_one (fun i => by rw [one_mul]; exact L.contract _) ?_
  intro i
  refine ⟨A.d i,A.read i,?_⟩
  change ‖B.D (B.src (R i)) - B.tgt (F (A.d i))‖ ≤ _
  rw [B.read,← map_sub]
  exact hlocal i

variable {I K I' K' : Bool → Type*}
  [∀ s, AddCommGroup (I s)] [∀ s, Module ℝ (I s)]
  [∀ s, AddCommGroup (K s)] [∀ s, Module ℝ (K s)]
  [∀ s, AddCommGroup (I' s)] [∀ s, Module ℝ (I' s)]
  [∀ s, AddCommGroup (K' s)] [∀ s, Module ℝ (K' s)]

theorem neck
    (Cap : ∀ s, Piece (I s) (K s)) (Cyl : ∀ s, Piece (I' s) (K' s))
    (U : (ι × (∀ s, I s)) →ₗ[ℝ] (ι' × (∀ s, I' s)))
    (V : (κ × (∀ s, K s)) →ₗ[ℝ] (κ' × (∀ s, K' s)))
    (f : Restriction A) (g : ∀ s, Restriction (Cap s))
    (ha : A.D.IsFredholm) (hc : ∀ s, (Cap s).D.IsFredholm)
    (hu : Function.Surjective U)
    (h : Estimates (assemble A Cap) (assemble B Cyl) U V (combine A Cap f g)) :
    B.D.IsFredholm ∧ (∀ s, (Cyl s).D.IsFredholm) ∧
      B.D.index + ((Cyl false).D.index + (Cyl true).D.index) =
        A.D.index + ((Cap false).D.index + (Cap true).D.index) := by
  obtain ⟨hl,hil⟩ := assemble_fredholm A Cap ha hc
  obtain ⟨hr,hir⟩ := excise _ _ _ _ _ hl hu h
  obtain ⟨hb,hy,he⟩ := assemble_factors B Cyl hr
  exact ⟨hb,hy,he.symm.trans (hir.trans hil)⟩

#print axioms comparable_of_sq
#print axioms excise
#print axioms neck
end Knot036.Excision.Piece
end
