import AD021013AffineReceiverV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1014
open SC20Actual AD01Reentry1013
/-- Horizontal vertex list 0,...,i,i,...,k for staircase piece i. -/
def stairVertex {k : ℕ} (i : Fin (k+1)) (j : Fin (k+2)) : Fin (k+1) :=
  ⟨if j.val ≤ i.val then j.val else j.val-1, by split_ifs <;> omega⟩
/-- Time is the sum of weights of the upper (strictly after i) vertices. -/
def stairTime {k : ℕ} (i : Fin (k+1)) : (Fin (k+2) → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin (k+2), if i.val < j.val then
    ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (k+2) => ℝ) j else 0

theorem stairTime_apply {k : ℕ} (i : Fin (k+1)) (x : Fin (k+2) → ℝ) :
    stairTime i x = ∑ j : Fin (k+2), if i.val < j.val then x j else 0 := by
  simp only [stairTime, sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> rfl

theorem stairTime_mem {k : ℕ} (i : Fin (k+1)) (w : StdSimplex ℝ (Fin (k+2))) :
    stairTime i (fun j => w.weights j) ∈ Set.Icc (0:ℝ) 1 := by
  rw [stairTime_apply]
  have ht : ∑ j : Fin (k+2), w.weights j = 1 := by
    have h := w.total
    rw [Finsupp.sum_fintype _ _ (by intro j; rfl)] at h
    exact h
  constructor
  · exact Finset.sum_nonneg (fun j _ => by split_ifs; exact w.weights_nonneg j; exact le_rfl)
  · rw [← ht]
    exact Finset.sum_le_sum (fun j _ => by split_ifs; exact le_rfl; exact w.weights_nonneg j)

def stairAmbient {k : ℕ} (i : Fin (k+1)) :
    (Fin (k+2) → ℝ) →L[ℝ] ((Fin (k+1) → ℝ) × ℝ) :=
  (weightPush (stairVertex i)).prod (stairTime i)

def stairPoint {k : ℕ} (i : Fin (k+1)) (w : StdSimplex ℝ (Fin (k+2))) :
    StdSimplex ℝ (Fin (k+1)) × Set.Icc (0:ℝ) 1 :=
  (StdSimplex.map (stairVertex i) w,⟨stairTime i (fun j => w.weights j),stairTime_mem i w⟩)

theorem stairAmbient_readback {k : ℕ} (i : Fin (k+1))
    (w : StdSimplex ℝ (Fin (k+2))) :
    stairAmbient i (fun j => w.weights j) =
      ((fun j => (stairPoint i w).1.weights j), ((stairPoint i w).2:ℝ)) := by
  apply Prod.ext
  · exact weightPush_onSimplex _ w
  · rfl

theorem stairPoint_continuous {k : ℕ} (i : Fin (k+1)) : Continuous (stairPoint i) := by
  apply Continuous.prodMk
  · exact StdSimplex.continuous_map (R:=ℝ) (stairVertex i)
  · apply Continuous.subtype_mk
    exact (stairTime i).continuous.comp
      (continuous_pi (fun j => StdSimplex.continuous_weights_apply ℝ j))
#print axioms stairTime_mem
#print axioms stairAmbient_readback
#print axioms stairPoint_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1014
