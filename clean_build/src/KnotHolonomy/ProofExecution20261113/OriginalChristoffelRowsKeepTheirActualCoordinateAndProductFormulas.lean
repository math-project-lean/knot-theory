import KnotHolonomy.FullContracts20261013.CovariantSobolev

noncomputable section

open Matrix
open scoped BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalChristoffelRowsKeepTheirActualCoordinateAndProductFormulas

/-- The matrix and first-derivative rows in the explicit CovariantSobolev Christoffel coefficient. -/
def christoffelRows {d : ℕ}
    (g : Matrix (Fin d) (Fin d) ℝ) (dg : Fin d → Matrix (Fin d) (Fin d) ℝ)
    (out i j : Fin d) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin d, g⁻¹ out l * (dg i l j + dg j i l - dg l i j)

def timeSpaceBlock {d : ℕ} (time : ℝ) (h : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d+1)) (Fin (d+1)) ℝ := fun i j =>
  Fin.cases (Fin.cases time (fun _ => 0) j)
    (fun a => Fin.cases 0 (fun b => h a b) j) i

def timeSpaceFirstDerivatives {d : ℕ} (dh : Fin d → Matrix (Fin d) (Fin d) ℝ) :
    Fin (d+1) → Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Fin.cases 0 (fun i => timeSpaceBlock 0 (dh i))

def ExpectedWholeB2339 : Prop :=
  (∀ (d : ℕ) (g h J : Matrix (Fin d) (Fin d) ℝ)
    (dg dh : Fin d → Matrix (Fin d) (Fin d) ℝ)
    (H : Fin d → Fin d → Fin d → ℝ),
    IsUnit g.det → IsUnit h.det → IsUnit J.det →
    (∀ a b, h a b = h b a) →
    (∀ c a b, dh c a b = dh c b a) →
    (∀ a i j, H a i j = H a j i) →
    (∀ i j, g i j = ∑ a : Fin d, ∑ b : Fin d, J a i * h a b * J b j) →
    (∀ k i j, dg k i j =
      (∑ a : Fin d, ∑ b : Fin d,
        (H a k i * h a b * J b j + J a i * h a b * H b k j)) +
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, J a i * J b j * J c k * dh c a b) →
    ∀ out i j,
      (∑ r : Fin d, J out r * christoffelRows g dg r i j) =
        H out i j + ∑ a : Fin d, ∑ b : Fin d, christoffelRows h dh out a b * J a i * J b j) ∧
  ∀ (d : ℕ) (h : Matrix (Fin d) (Fin d) ℝ) (dh : Fin d → Matrix (Fin d) (Fin d) ℝ),
    IsUnit h.det →
    let G := timeSpaceBlock 1 h
    let dG := timeSpaceFirstDerivatives dh
    IsUnit G.det ∧ G⁻¹ = timeSpaceBlock 1 h⁻¹ ∧
    (∀ i j : Fin (d+1), christoffelRows G dG 0 i j = 0) ∧
    (∀ out j : Fin (d+1), christoffelRows G dG out 0 j = 0) ∧
    (∀ out i : Fin (d+1), christoffelRows G dG out i 0 = 0) ∧
    ∀ out i j : Fin d,
      christoffelRows G dG out.succ i.succ j.succ = christoffelRows h dh out i j
private def loweredRows {d : ℕ}
    (dg : Fin d → Matrix (Fin d) (Fin d) ℝ) (k i j : Fin d) : ℝ :=
  dg i k j + dg j i k - dg k i j

private theorem pair_christoffelRows {d : ℕ}
    (g : Matrix (Fin d) (Fin d) ℝ) (dg : Fin d → Matrix (Fin d) (Fin d) ℝ)
    (hg : IsUnit g.det) (k i j : Fin d) :
    (g *ᵥ (fun r => christoffelRows g dg r i j)) k =
      (1 / 2 : ℝ) * loweredRows dg k i j := by
  let w : Fin d → ℝ := fun l => loweredRows dg l i j
  have hv : (fun r => christoffelRows g dg r i j) =
      (1 / 2 : ℝ) • (g⁻¹ *ᵥ w) := rfl
  rw [hv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv g hg,
    Matrix.one_mulVec]
  rfl

private theorem lower_coordinate_change {d : ℕ}
    (dg dh : Fin d → Matrix (Fin d) (Fin d) ℝ)
    (h J : Matrix (Fin d) (Fin d) ℝ)
    (H : Fin d → Fin d → Fin d → ℝ)
    (hs : ∀ a b, h a b = h b a)
    (Hs : ∀ a i j, H a i j = H a j i)
    (hd : ∀ k i j, dg k i j =
      (∑ a : Fin d, ∑ b : Fin d,
        (H a k i * h a b * J b j + J a i * h a b * H b k j)) +
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, J a i * J b j * J c k * dh c a b)
    (k i j : Fin d) :
    loweredRows dg k i j =
      2 * (∑ a : Fin d, ∑ b : Fin d, J a k * h a b * H b i j) +
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        J a k * J b i * J c j * loweredRows dh a b c := by
  have hess :
      (∑ a : Fin d, ∑ b : Fin d, H a j i * h a b * J b k) =
        ∑ a : Fin d, ∑ b : Fin d, J a k * h a b * H b i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Hs b j i, hs b a]
    ring
  have first :
      (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, J a k * J b j * J c i * dh c a b) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, J a k * J b i * J c j * dh b a c := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  have second :
      (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, J a i * J b k * J c j * dh c a b) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, J a k * J b i * J c j * dh c b a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    ring
  have third :
      (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, J a i * J b j * J c k * dh c a b) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, J a k * J b i * J c j * dh a b c := by
    calc
      _ = ∑ a : Fin d, ∑ c : Fin d, ∑ b : Fin d,
          J a i * J b j * J c k * dh c a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d,
          J a i * J b j * J c k * dh c a b := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => ?_
        ring
  unfold loweredRows
  rw [hd i k j, hd j i k, hd k i j, first, second, third]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub,
    Hs _ i k, Hs _ j k, hess]
  ring

private theorem pair_transferred_rows {d : ℕ}
    (h J : Matrix (Fin d) (Fin d) ℝ) (dh : Fin d → Matrix (Fin d) (Fin d) ℝ)
    (hh : IsUnit h.det) (H : Fin d → Fin d → Fin d → ℝ)
    (k i j : Fin d) :
    (Jᵀ *ᵥ (h *ᵥ (fun r => H r i j +
        ∑ b : Fin d, ∑ c : Fin d, christoffelRows h dh r b c * J b i * J c j))) k =
      (∑ a : Fin d, ∑ b : Fin d, J a k * h a b * H b i j) +
      (1 / 2 : ℝ) * (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        J a k * J b i * J c j * loweredRows dh a b c) := by
  have reorder (a : Fin d) :
      (∑ r : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        h a r * (christoffelRows h dh r b c * J b i * J c j)) =
      ∑ b : Fin d, ∑ c : Fin d,
        J b i * J c j * (∑ r : Fin d, h a r * christoffelRows h dh r b c) := by
    calc
      _ = ∑ b : Fin d, ∑ r : Fin d, ∑ c : Fin d,
          h a r * (christoffelRows h dh r b c * J b i * J c j) := Finset.sum_comm
      _ = ∑ b : Fin d, ∑ c : Fin d, ∑ r : Fin d,
          h a r * (christoffelRows h dh r b c * J b i * J c j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
  have pair (a b c : Fin d) :
      (∑ r : Fin d, h a r * christoffelRows h dh r b c) =
        (1 / 2 : ℝ) * loweredRows dh a b c := pair_christoffelRows h dh hh a b c
  let v : Fin d → ℝ := fun r => H r i j +
    ∑ b : Fin d, ∑ c : Fin d, christoffelRows h dh r b c * J b i * J c j
  have inner (a : Fin d) :
      (h *ᵥ v) a =
        (∑ r : Fin d, h a r * H r i j) +
        ∑ b : Fin d, ∑ c : Fin d, J b i * J c j * ((1 / 2 : ℝ) * loweredRows dh a b c) := by
    change (∑ r : Fin d, h a r * (H r i j +
      ∑ b : Fin d, ∑ c : Fin d, christoffelRows h dh r b c * J b i * J c j)) = _
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [reorder a]
    simp only [pair]
  change (∑ a : Fin d, J a k * (h *ᵥ v) a) = _
  simp only [inner, mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The input is the coordinate-change jet law for the two metric rows. -/
theorem christoffelRows_coordinate_change
    (d : ℕ) (g h J : Matrix (Fin d) (Fin d) ℝ)
    (dg dh : Fin d → Matrix (Fin d) (Fin d) ℝ)
    (H : Fin d → Fin d → Fin d → ℝ)
    (hg : IsUnit g.det) (hh : IsUnit h.det) (hJ : IsUnit J.det)
    (hs : ∀ a b, h a b = h b a)
    (_hds : ∀ c a b, dh c a b = dh c b a)
    (Hs : ∀ a i j, H a i j = H a j i)
    (hm : ∀ i j, g i j = ∑ a : Fin d, ∑ b : Fin d, J a i * h a b * J b j)
    (hd : ∀ k i j, dg k i j =
      (∑ a : Fin d, ∑ b : Fin d,
        (H a k i * h a b * J b j + J a i * h a b * H b k j)) +
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, J a i * J b j * J c k * dh c a b)
    (out i j : Fin d) :
    (∑ r : Fin d, J out r * christoffelRows g dg r i j) =
      H out i j + ∑ a : Fin d, ∑ b : Fin d,
        christoffelRows h dh out a b * J a i * J b j := by
  have hmatrix : g = Jᵀ * (h * J) := by
    ext k l
    rw [hm k l]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]
  let x : Fin d → ℝ := fun r => christoffelRows g dg r i j
  let y : Fin d → ℝ := fun r => H r i j +
    ∑ b : Fin d, ∑ c : Fin d, christoffelRows h dh r b c * J b i * J c j
  have hx : (Jᵀ *ᵥ (h *ᵥ (J *ᵥ x))) = g *ᵥ x := by
    rw [Matrix.mulVec_mulVec x h J, Matrix.mulVec_mulVec, ← hmatrix]
  have hpairs : (Jᵀ *ᵥ (h *ᵥ (J *ᵥ x))) = Jᵀ *ᵥ (h *ᵥ y) := by
    funext k
    rw [hx, show (g *ᵥ x) k = _ from pair_christoffelRows g dg hg k i j,
      lower_coordinate_change dg dh h J H hs Hs hd k i j]
    rw [show (Jᵀ *ᵥ (h *ᵥ y)) k = _ from pair_transferred_rows h J dh hh H k i j]
    ring
  have hJinj := Matrix.mulVec_injective_of_det_ne_zero
    (Matrix.isUnit_det_transpose J hJ).ne_zero
  have hhinj := Matrix.mulVec_injective_of_det_ne_zero hh.ne_zero
  exact congrFun (hhinj (hJinj hpairs)) out

private theorem timeSpaceBlock_mul_inverse {d : ℕ}
    (h : Matrix (Fin d) (Fin d) ℝ) (hh : IsUnit h.det) :
    timeSpaceBlock 1 h * timeSpaceBlock 1 h⁻¹ = 1 := by
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, timeSpaceBlock]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, timeSpaceBlock,
      Ne.symm (Fin.succ_ne_zero b)]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, timeSpaceBlock]
  · have e := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M a b)
      (Matrix.mul_nonsing_inv h hh)
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, timeSpaceBlock, Matrix.one_apply] using e

/-- The literal unit time block has zero time and mixed Christoffel rows. -/
theorem christoffelRows_timeSpace_product
    (d : ℕ) (h : Matrix (Fin d) (Fin d) ℝ) (dh : Fin d → Matrix (Fin d) (Fin d) ℝ)
    (hh : IsUnit h.det) :
    let G := timeSpaceBlock 1 h
    let dG := timeSpaceFirstDerivatives dh
    IsUnit G.det ∧ G⁻¹ = timeSpaceBlock 1 h⁻¹ ∧
    (∀ i j : Fin (d+1), christoffelRows G dG 0 i j = 0) ∧
    (∀ out j : Fin (d+1), christoffelRows G dG out 0 j = 0) ∧
    (∀ out i : Fin (d+1), christoffelRows G dG out i 0 = 0) ∧
    ∀ out i j : Fin d,
      christoffelRows G dG out.succ i.succ j.succ = christoffelRows h dh out i j := by
  dsimp only
  have hright := timeSpaceBlock_mul_inverse h hh
  have hG := Matrix.isUnit_det_of_right_inverse hright
  have hinv : (timeSpaceBlock 1 h)⁻¹ = timeSpaceBlock 1 h⁻¹ := by
    calc
      _ = (timeSpaceBlock 1 h)⁻¹ * (timeSpaceBlock 1 h * timeSpaceBlock 1 h⁻¹) := by
        rw [hright, mul_one]
      _ = _ := by rw [← mul_assoc, Matrix.nonsing_inv_mul (timeSpaceBlock 1 h) hG, one_mul]
  refine ⟨hG, hinv, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp [christoffelRows, hinv, Fin.sum_univ_succ, timeSpaceBlock, timeSpaceFirstDerivatives]
  · intro out j
    refine Fin.cases ?_ (fun a => ?_) out <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp [christoffelRows, hinv, Fin.sum_univ_succ, timeSpaceBlock, timeSpaceFirstDerivatives]
  · intro out i
    refine Fin.cases ?_ (fun a => ?_) out <;> refine Fin.cases ?_ (fun b => ?_) i <;>
      simp [christoffelRows, hinv, Fin.sum_univ_succ, timeSpaceBlock, timeSpaceFirstDerivatives]
  · intro out i j
    unfold christoffelRows
    rw [hinv, Fin.sum_univ_succ]
    simp [timeSpaceBlock, timeSpaceFirstDerivatives]

theorem the_original_christoffel_rows_keep_their_coordinate_and_product_formulas :
    ExpectedWholeB2339 :=
  ⟨christoffelRows_coordinate_change, christoffelRows_timeSpace_product⟩

open scoped Manifold ContDiff in
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry in
open KnotHolonomy.FullContracts20261013.CovariantSobolev in
/-- Taking the literal metric coefficients and their coordinate derivatives recovers the original formula. -/
theorem original_christoffel_eq_rows
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : SmoothMetric (n := n) M) (a : M) (z : Model n) (out i j : Fin n) :
    christoffel g a z out i j =
      christoffelRows (chartMetric g a z)
        (fun k p q => fderiv ℝ (fun y => chartMetric g a y p q) z
          (EuclideanSpace.basisFun (Fin n) ℝ k)) out i j := rfl

end KnotHolonomy.ProofExecution20261113.OriginalChristoffelRowsKeepTheirActualCoordinateAndProductFormulas
