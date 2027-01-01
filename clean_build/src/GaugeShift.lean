import ReindexJet
import IncomingPoint
import AddedFlat
import PhysicalSeven
import OutgoingCapGap
import SourceDeckObservation
import GaugePanel
import PointCoefficient

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian


variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ}

theorem Window.transformed (d : Window U R b) (A : FirstMatrix) (B : ZeroMatrix)
    (a : FirstMatrix) (C : ZeroMatrix)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) (hC : ContDiffOn ℝ ∞ C U)
    (p : Fin 12 → Plane → WavePoly) (hp : ∀ k, d.Works A B a C k (p k))
    (B' C' : ZeroMatrix) (hB' : ContDiffOn ℝ ∞ B' U) (hC' : ContDiffOn ℝ ∞ C' U)
    (hn : ∀ y ∈ U, NormalAt A a R y) (hSym : SymmetricProduct U A B a C)
    (T : ZeroMatrix) (hT : ContDiffOn ℝ ∞ T U)
    (ho : Conjugates U T A B A B') (hi : Conjugates U T a C a C')
    (y : Plane) (hb : b y ≠ 0) (ht : T y = 1) :
    ∃ W : ℕ → KernelMatrix (Fin 12),
      matrixSolved (affineJet A B' a C' R y).correct ((4 * Real.pi)^2)⁻¹ W ∧
      ∀ m ≤ 4, diagonalCoeff W m = diagonalCoeff (columnsOf p y) m := by
  choose q hq using d.wave_family A B' a C' hA hB' ha hC'
    (fun z hz => hn z (d.inU (d.inV hz)))
  refine ⟨columnsOf q y,columns_solved q y _ (fun k => (hq k).1 y),?_⟩
  intro m hm
  unfold diagonalCoeff
  refine Finset.sum_congr rfl ?_
  intro k _
  exact d.compared_centre d A B a C hA hB ha hC A B' a C' hA hB' ha hC'
    (Subset.refl U) T hT ho hi hSym k k (p k) (q k) (hp k) (hq k) y hb hb ht m hm

namespace GaussianAtlas

variable {A : FirstMatrix} {B : ZeroMatrix} (r : GaussianAtlas U R b A B)

theorem transformed_pair
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    (hn : ∀ z ∈ U, ∀ j v, changeA A (R z) z j 0 v =
      P046.SymbolMatrix.asdEuclidean (Pi.single j (1:ℝ)) v)
    (B' C' : ZeroMatrix) (hB' : ContDiffOn ℝ ∞ B' U) (hC' : ContDiffOn ℝ ∞ C' U)
    (T : ZeroMatrix) (hT : ContDiffOn ℝ ∞ T U)
    (ho : Conjugates U T (oppA A) (oppB A B) (oppA A) C')
    (hi : Conjugates U T A B A B')
    (y : Plane) (hb : b y ≠ 0) (ht : T y = 1) :
    ∃ P Q : ℕ → KernelMatrix (Fin 12),
      matrixSolved (affineJet (oppA A) C' A B' R y).correct ((4 * Real.pi)^2)⁻¹ P ∧
      matrixSolved (affineJet A B' (oppA A) C' R y).correct ((4 * Real.pi)^2)⁻¹ Q ∧
      ∀ m ≤ 4, diagonalCoeff P m - diagonalCoeff Q m = r.pointCoefficient y m := by
  have hu := r.win.domain
  have hD := oppA_smooth A U hu hA
  have hE := oppB_smooth A B U hu hA hB
  have hN := fun z hz => normal_pair A R z (hn z hz)
  obtain ⟨P,hP,eP⟩ := r.win.transformed (oppA A) (oppB A B) A B hD hE hA hB
    r.p (fun k => (r.ok k).1) C' B' hC' hB' (fun z hz => (hN z hz).1)
    (square_primal U hu A B hA hB) T hT ho hi y hb ht
  obtain ⟨Q,hQ,eQ⟩ := r.win.transformed A B (oppA A) (oppB A B) hA hB hD hE
    r.q (fun k => (r.ok k).2) B' C' hB' hC' (fun z hz => (hN z hz).2)
    (square_dual U hu A B hA hB) T hT hi ho y hb ht
  refine ⟨P,Q,hP,hQ,?_⟩
  intro m hm
  exact congrArg₂ Sub.sub (eP m hm) (eQ m hm)

end GaussianAtlas
#print axioms Window.transformed
#print axioms GaussianAtlas.transformed_pair
end Knot036.Chart
end
