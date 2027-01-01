import FrameGreen
import PlaneAdjoint

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1100000

open Filter Topology Set MeasureTheory
open scoped ContDiff RealInnerProductSpace Classical

namespace Knot036.Chart

abbrev Plane := EuclideanSpace ℝ (Fin 4)
abbrev Fibre := EuclideanSpace ℝ (Fin 12)
abbrev LocalL2 := Lp Fibre 2 (volume : Measure Plane)
abbrev FirstMatrix := Fin 4 → Plane → Fibre →L[ℝ] Fibre
abbrev ZeroMatrix := Plane → Fibre →L[ℝ] Fibre

def bin (f : Plane → Fibre) : LocalL2 :=
  if h : MemLp f 2 volume then h.toLp f else 0

def TestIn (U : Set Plane) (f : Plane → Fibre) :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U

namespace TestIn
variable {U : Set Plane} {f : Plane → Fibre}
theorem mem (h : TestIn U f) : MemLp f 2 volume :=
  h.1.continuous.memLp_of_hasCompactSupport h.2.1

theorem rep (h : TestIn U f) : (bin f : Plane → Fibre) =ᵐ[volume] f := by
  rw [bin, dite_eq_left h.mem]
  exact h.mem.coeFn_toLp

theorem read (h : TestIn U f) : (bin f : Plane → Fibre) =ᵐ[volume.restrict U] f :=
  ae_restrict_of_ae h.rep

theorem forward (h : TestIn U f) (A : FirstMatrix) (B : ZeroMatrix) (hu : IsOpen U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U) :
    TestIn U (operate A B f) := by
  have hS := operate_support A B f
  exact ⟨operate_smooth A B f U hu hA hB h.1 h.2.2,
    h.2.1.of_isClosed_subset (isClosed_tsupport _) hS, hS.trans h.2.2⟩

theorem reverse (h : TestIn U f) (A : FirstMatrix) (B : ZeroMatrix) (hu : IsOpen U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U) :
    TestIn U (reverseOp A B f) := by
  have hS := reverseOp_support A B f
  exact ⟨reverseOp_smooth A B f U hu hA hB h.1 h.2.2,
    h.2.1.of_isClosed_subset (isClosed_tsupport _) hS, hS.trans h.2.2⟩
end TestIn

variable {σ τ : Type*} [AddCommGroup σ] [Module ℝ σ] [AddCommGroup τ] [Module ℝ τ]
  (P : Excision.Piece σ τ)

/-- Compactly supported unaveraged tests and their two actual synthesis maps. -/
structure LocalPair (U : Set Plane) (A : FirstMatrix) (B : ZeroMatrix)
    (S : LocalL2 →L[ℝ] P.H) (T : LocalL2 →L[ℝ] P.Y) : Prop where
  opened : IsOpen U
  smoothA : ∀ j, ContDiffOn ℝ ∞ (A j) U
  smoothB : ContDiffOn ℝ ∞ B U
  boundS : ‖S‖ ≤ 1
  boundT : ‖T‖ ≤ 1
  primal : ∀ f, TestIn U f → ∃ x : P.X,
    P.J x = S (bin f) ∧ P.D x = T (bin (operate A B f))
  dual : ∀ g, TestIn U g → ∀ x,
    inner ℝ (P.D (P.src x)) (T (bin g)) = inner ℝ (P.J (P.src x)) (S (bin (reverseOp A B g)))

#print axioms bin
#print axioms TestIn
#print axioms TestIn.mem
#print axioms TestIn.rep
#print axioms TestIn.read
#print axioms TestIn.forward
#print axioms TestIn.reverse
#print axioms LocalPair
end Knot036.Chart
end
