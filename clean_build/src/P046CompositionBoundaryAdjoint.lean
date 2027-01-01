import P046CompositionBoundaryPhysical

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open scoped BigOperators

namespace P046.BoundaryExteriorCoordinates
open P046.ExteriorSymbol
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- All-degree wedge, including its zero degree branch. -/
def gradedWedge (ξ : E →L[ℝ] ℝ) (ω : Graded (E := E) (V := V)) :
    Graded (E := E) (V := V)
  | 0 => 0
  | q+1 => wedge ξ (ω q)

/-- All-degree contraction, including the vanishing top degree branch. -/
def gradedContract (v : E) (ω : Graded (E := E) (V := V)) :
    Graded (E := E) (V := V) := fun q => contract v (ω (q+1))

def wedgeSlots (t : Fin 3 → ℝ) (a : Slots V) : Slots V :=
  ![0, t 0 • a 0, t 1 • a 0, t 2 • a 0,
    t 1 • a 3 - t 2 • a 2, t 2 • a 1 - t 0 • a 3,
    t 0 • a 2 - t 1 • a 1, t 0 • a 4 + t 1 • a 5 + t 2 • a 6]

def contractSlots (t : Fin 3 → ℝ) (a : Slots V) : Slots V :=
  ![t 0 • a 1 + t 1 • a 2 + t 2 • a 3,
    -(t 1 • a 6) + t 2 • a 5, t 0 • a 6 - t 2 • a 4,
    -(t 0 • a 5) + t 1 • a 4, t 0 • a 7, t 1 • a 7, t 2 • a 7, 0]

theorem readout_gradedWedge_encode (b : Module.Basis (Fin 3) ℝ E)
    (ξ : E →L[ℝ] ℝ) (a : Slots V) :
    readout b (gradedWedge ξ (encode b a)) = wedgeSlots (fun j => ξ (b j)) a := by
  funext k
  fin_cases k <;>
    simp [readout, gradedWedge, encode, wedgeSlots, zeroForm, wedge_apply,
      Fin.sum_univ_succ, coord_basis, Fin.removeNth, Fin.tail, Fin.succAbove] <;> module

theorem readout_gradedWedge (b : Module.Basis (Fin 3) ℝ E)
    (ξ : E →L[ℝ] ℝ) (ω : Graded (E := E) (V := V)) :
    readout b (gradedWedge ξ ω) = wedgeSlots (fun j => ξ (b j)) (readout b ω) := by
  have h := readout_gradedWedge_encode b ξ (readout b ω)
  rw [encode_readout] at h
  exact h

theorem clifford_eq_sub (ξ : E →L[ℝ] ℝ) (v : E) (ω : Graded (E := E) (V := V)) :
    clifford ξ v ω = gradedWedge ξ ω - gradedContract v ω := by
  funext q
  cases q <;> simp [clifford, gradedWedge, gradedContract]

theorem cliffordSlots_eq_sub (t : Fin 3 → ℝ) (a : Slots V) :
    cliffordSlots t a = wedgeSlots t a - contractSlots t a := by
  funext j
  fin_cases j <;> simp [cliffordSlots, wedgeSlots, contractSlots] <;> abel

theorem readout_gradedContract (b : Module.Basis (Fin 3) ℝ E)
    (ξ : E →L[ℝ] ℝ) (ω : Graded (E := E) (V := V)) :
    readout b (gradedContract (frameDual b ξ) ω) =
      contractSlots (fun j => ξ (b j)) (readout b ω) := by
  have h := readout_clifford b ξ ω
  rw [clifford_eq_sub] at h
  change readoutLinear b (gradedWedge ξ ω - gradedContract (frameDual b ξ) ω) = _ at h
  rw [map_sub] at h
  change readout b (gradedWedge ξ ω) - readout b (gradedContract (frameDual b ξ) ω) = _ at h
  rw [readout_gradedWedge, cliffordSlots_eq_sub] at h
  exact sub_right_injective h

section Pairing
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Actual physical metric pairing in the eight independent exterior slots. -/
def gradedMetricPairing (b : Module.Basis (Fin 3) ℝ E)
    (ω η : Graded (E := E) (V := W)) : ℝ :=
  ∑ j : Fin 8, inner ℝ (readout b ω j) (readout b η j)

theorem wedgeSlots_contractSlots_pairing (t : Fin 3 → ℝ) (a b : Slots W) :
    (∑ j : Fin 8, inner ℝ (wedgeSlots t a j) (b j)) =
      ∑ j : Fin 8, inner ℝ (a j) (contractSlots t b j) := by
  simp [wedgeSlots, contractSlots, Fin.sum_univ_succ, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left,
    inner_neg_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Wedge and metric contraction are adjoint on the original physical
exterior fibre in every degree, fixing the formal-codifferential sign. -/
theorem gradedWedge_metric_adjoint (b : Module.Basis (Fin 3) ℝ E)
    (ξ : E →L[ℝ] ℝ) (ω η : Graded (E := E) (V := W)) :
    gradedMetricPairing b (gradedWedge ξ ω) η =
      gradedMetricPairing b ω (gradedContract (frameDual b ξ) η) := by
  simp only [gradedMetricPairing, readout_gradedWedge, readout_gradedContract]
  exact wedgeSlots_contractSlots_pairing _ _ _

end Pairing

/-- The principal term of -trace(metric contraction of the covariant
first jet) is exactly -i_(ξ sharp), on the same continuous tensors. -/
theorem codifferential_rank_one_firstJet (b : Module.Basis (Fin 3) ℝ E)
    (ξ : E →L[ℝ] ℝ) {q : ℕ} (η : E [⋀^Fin (q+1)]→L[ℝ] V) :
    -(∑ j : Fin 3, contract (b j) ((ξ (b j)) • η)) =
      -contract (frameDual b ξ) η := by
  congr 1
  unfold frameDual contract
  simp only [ContinuousAlternatingMap.curryLeft_smul, ContinuousLinearMap.smul_apply, map_sum, map_smul]

end P046.BoundaryExteriorCoordinates
