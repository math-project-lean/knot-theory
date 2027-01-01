import TripleInsertion
import RotationIndex

/-! A core presentation uses the maps into the concrete low graph
and the actual target. All subsequent graph and index comparisons are
deduced from these data. -/
noncomputable section
namespace Knot036.Excision
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6144
set_option linter.unusedSectionVars false

universe u v w u' v' w'
structure Piece (ι κ : Type*) [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ] where
  X : Type u
  H : Type v
  Y : Type w
  [nx : NormedAddCommGroup X]
  [ix : InnerProductSpace ℝ X]
  [cx : CompleteSpace X]
  [nh : NormedAddCommGroup H]
  [ih : InnerProductSpace ℝ H]
  [ch : CompleteSpace H]
  [ny : NormedAddCommGroup Y]
  [iy : InnerProductSpace ℝ Y]
  [cy : CompleteSpace Y]
  src : ι →ₗ[ℝ] X
  tgt : κ →ₗ[ℝ] Y
  J : X →L[ℝ] H
  D : X →L[ℝ] Y
  d : ι →ₗ[ℝ] κ
  source_dense : DenseRange src
  target_dense : DenseRange tgt
  control : ∀ x, ‖x‖ ≤ ‖J x‖ + ‖D x‖
  read : ∀ a, D (src a) = tgt (d a)
attribute [instance] Piece.nx Piece.ix Piece.cx Piece.nh Piece.ih Piece.ch Piece.ny Piece.iy Piece.cy

namespace Piece
variable {ι κ : Type*} [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
  {I K : Bool → Type*} [∀ s, AddCommGroup (I s)] [∀ s, Module ℝ (I s)]
  [∀ s, AddCommGroup (K s)] [∀ s, Module ℝ (K s)]
  (A : Piece.{u,v,w} ι κ) (B : ∀ s, Piece.{u',v',w'} (I s) (K s))

def algebraicSum : (ι × (∀ s, I s)) →ₗ[ℝ] (κ × (∀ s, K s)) where
  toFun x := (A.d x.1,fun s => (B s).d (x.2 s))
  map_add' x y := Prod.ext (map_add A.d _ _) (funext fun s => map_add (B s).d _ _)
  map_smul' c x := Prod.ext (map_smul A.d _ _) (funext fun s => map_smul (B s).d _ _)

def assemble : Piece (ι × (∀ s, I s)) (κ × (∀ s, K s)) where
  X := Triple A.X (fun s => (B s).X)
  H := Triple A.H (fun s => (B s).H)
  Y := Triple A.Y (fun s => (B s).Y)
  src := triple A.src (fun s => (B s).src)
  tgt := triple A.tgt (fun s => (B s).tgt)
  J := block A.J (block (B false).J (B true).J)
  D := block A.D (block (B false).D (B true).D)
  d := algebraicSum A B
  source_dense := triple_dense A.src (fun s => (B s).src)
    A.source_dense (fun s => (B s).source_dense)
  target_dense := triple_dense A.tgt (fun s => (B s).tgt)
    A.target_dense (fun s => (B s).target_dense)
  control x := block_graph _ _ _ _ x (A.control _) (block_graph _ _ _ _ _
    ((B false).control _) ((B true).control _))
  read a := by
    change WithLp.toLp 2 (A.D (A.src a.1),WithLp.toLp 2
      ((B false).D ((B false).src (a.2 false)),(B true).D ((B true).src (a.2 true)))) = _
    rw [A.read, (B false).read, (B true).read]
    rfl

theorem assemble_fredholm (ha : A.D.IsFredholm) (hb : ∀ s, (B s).D.IsFredholm) :
    (assemble A B).D.IsFredholm ∧
    (assemble A B).D.index = A.D.index + ((B false).D.index + (B true).D.index) := by
  obtain ⟨h₁,h₂⟩ := block_fredholm _ _ (hb false) (hb true)
  obtain ⟨h₃,h₄⟩ := block_fredholm _ _ ha h₁
  exact ⟨h₃,h₄.trans (congrArg (A.D.index + ·) h₂)⟩

theorem assemble_factors (hf : (assemble A B).D.IsFredholm) :
    A.D.IsFredholm ∧ (∀ s, (B s).D.IsFredholm) ∧
    (assemble A B).D.index = A.D.index + ((B false).D.index + (B true).D.index) := by
  obtain ⟨ha,hb⟩ := block_left A.D (block (B false).D (B true).D) hf
  obtain ⟨h0,h1⟩ := block_left (B false).D (B true).D hb
  have hall : ∀ s, (B s).D.IsFredholm := by rintro (_|_) <;> assumption
  exact ⟨ha,hall,(assemble_fredholm A B ha hall).2⟩

end Piece

#print axioms Piece.assemble
#print axioms Piece.assemble_fredholm
#print axioms Piece.assemble_factors
end Knot036.Excision
end
