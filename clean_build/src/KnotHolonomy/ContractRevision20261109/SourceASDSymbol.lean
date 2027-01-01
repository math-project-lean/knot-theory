import KnotHolonomy.ContractRevision20261109.SourceCliffordTrace
import KnotHolonomy.Dots.Development.SingularAnalysis.CoulombASDSymbol

/-!
The specified Clifford basis and the original native ASD principal symbol.

The E21 operator retains the positive metric trace (-d*) and the literal
projection (B+*B)/2. In a positive orthonormal frame the two-form pairs are
12,13,14,23,24,34. We distinguish the raw pair readout, the cylinder readout
2*i_{e1}, and the orthonormal self-dual readout sqrt(2)*i_{e1}. Thus changing
the actual target by (-1,sqrt(2)) gives the normalized coefficient map below.

The source and target quaternion coordinate maps have proved inverses and
are complex linear equivalences. Their symbol identity uses the actual
restored CoulombASD.symbolMatrix declaration and the same c_i matrices as
SourceCliffordTrace. No covariant derivative transport, bundle descent,
global domain realization, or heat/index comparison is asserted here.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

open scoped BigOperators Matrix
open Finset

namespace KnotHolonomy.ContractRevision20261109.SourceASDSymbol

open SourceCliffordTrace
open KnotHolonomy.Dots.Development.SingularAnalysis

abbrev OneCoordinates := Fin 4 → ℂ
abbrev TwoCoordinates := Fin 6 → ℂ
abbrev SelfDualCoordinates := Fin 3 → ℂ

/-- The exterior symbol is the actual antisymmetrization xi_i*a_j-xi_j*a_i. -/
def exteriorSymbol (xi a : OneCoordinates) : TwoCoordinates :=
  ![xi 0 * a 1 - xi 1 * a 0, xi 0 * a 2 - xi 2 * a 0,
    xi 0 * a 3 - xi 3 * a 0, xi 1 * a 2 - xi 2 * a 1,
    xi 1 * a 3 - xi 3 * a 1, xi 2 * a 3 - xi 3 * a 2]

/-- Positive oriented orthonormal Hodge star on the six actual pair coordinates. -/
def hodgeStarTwo (w : TwoCoordinates) : TwoCoordinates :=
  ![w 5, -w 4, w 3, w 2, -w 1, w 0]

def selfDualProjection (w : TwoCoordinates) : TwoCoordinates :=
  fun p => (w p + hodgeStarTwo w p) / 2

def rawReadout (w : TwoCoordinates) : SelfDualCoordinates := ![w 0, w 1, w 2]
def selfDualEmbed (b : SelfDualCoordinates) : TwoCoordinates :=
  ![b 0, b 1, b 2, b 2, -b 1, b 0]

theorem hodgeStarTwo_involutive (w : TwoCoordinates) : hodgeStarTwo (hodgeStarTwo w) = w := by
  funext p
  fin_cases p <;> simp [hodgeStarTwo]

theorem selfDualProjection_is_selfDual (w : TwoCoordinates) :
    hodgeStarTwo (selfDualProjection w) = selfDualProjection w := by
  funext p
  fin_cases p <;> simp [hodgeStarTwo, selfDualProjection] <;> ring

theorem rawReadout_selfDualEmbed (b : SelfDualCoordinates) :
    rawReadout (selfDualEmbed b) = b := by
  funext p
  fin_cases p <;> rfl

theorem selfDualEmbed_rawReadout {w : TwoCoordinates} (hw : hodgeStarTwo w = w) :
    selfDualEmbed (rawReadout w) = w := by
  have h0 := congrFun hw (0 : Fin 6)
  have h1 := congrFun hw (1 : Fin 6)
  have h2 := congrFun hw (2 : Fin 6)
  simp only [hodgeStarTwo, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h0 h1 h2
  have h4 : -w 1 = w 4 := by
    simpa only [neg_neg] using congrArg (fun z : ℂ => -z) h1.symm
  funext p
  fin_cases p <;> simp [selfDualEmbed, rawReadout] <;>
    first | exact h0.symm | exact h2.symm | exact h4

/-- The cylinder J(h,b)=(h,(dt wedge b+star3 b)/2) uses this pair-coordinate map. -/
def cylinderEmbed (b : SelfDualCoordinates) : TwoCoordinates :=
  selfDualEmbed (fun j => b j / 2)
def cylinderReadout (w : TwoCoordinates) : SelfDualCoordinates := fun j => 2 * rawReadout w j

theorem cylinderReadout_embed (b : SelfDualCoordinates) :
    cylinderReadout (cylinderEmbed b) = b := by
  funext j
  rw [cylinderReadout, cylinderEmbed, rawReadout_selfDualEmbed]
  ring

theorem cylinderEmbed_readout {w : TwoCoordinates} (hw : hodgeStarTwo w = w) :
    cylinderEmbed (cylinderReadout w) = w := by
  unfold cylinderEmbed cylinderReadout
  have h : (fun j => 2 * rawReadout w j / 2) = rawReadout w := by funext j; ring
  rw [h]
  exact selfDualEmbed_rawReadout hw

/-- The sqrt(2) factor belongs to the orthonormal self-dual basis, not to the cylinder readout. -/
def orthonormalReadout (w : TwoCoordinates) : SelfDualCoordinates :=
  fun j => (Real.sqrt 2 : ℂ) * rawReadout w j

def normalizeTwoForm (w : TwoCoordinates) : TwoCoordinates :=
  fun p => (Real.sqrt 2 : ℂ) * w p

theorem sqrtTwo_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem sqrtTwo_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  have h : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact_mod_cast h

theorem normalized_orthonormal_readout (w : TwoCoordinates) :
    orthonormalReadout (normalizeTwoForm w) = cylinderReadout w := by
  funext j
  fin_cases j <;> simp [orthonormalReadout, normalizeTwoForm, rawReadout, cylinderReadout]
  all_goals rw [← mul_assoc, ← pow_two, sqrtTwo_sq]

theorem orthonormalReadout_cylinderEmbed (b : SelfDualCoordinates) :
    orthonormalReadout (cylinderEmbed b) = fun j => b j / (Real.sqrt 2 : ℂ) := by
  funext j
  rw [orthonormalReadout, cylinderEmbed, rawReadout_selfDualEmbed]
  apply (eq_div_iff sqrtTwo_ne_zero).mpr
  calc
    _ = ((Real.sqrt 2 : ℂ) ^ 2) * b j / 2 := by ring
    _ = b j := by rw [sqrtTwo_sq]; ring

/-- Literal native coordinates: positive metric trace and the unrescaled self-dual projection. -/
def nativeCoordinateSymbol (xi a : OneCoordinates) : OneCoordinates :=
  ![∑ i, xi i * a i,
    selfDualProjection (exteriorSymbol xi a) 0,
    selfDualProjection (exteriorSymbol xi a) 1,
    selfDualProjection (exteriorSymbol xi a) 2]

/-- Composite of scalar sign -1, target two-form scaling sqrt(2), and orthonormal readout. -/
def normalizeRawTarget (v : OneCoordinates) : OneCoordinates :=
  ![-v 0, 2 * v 1, 2 * v 2, 2 * v 3]

def denormalizeRawTarget (v : OneCoordinates) : OneCoordinates :=
  ![-v 0, v 1 / 2, v 2 / 2, v 3 / 2]

theorem target_normalization_left_inverse (v : OneCoordinates) :
    denormalizeRawTarget (normalizeRawTarget v) = v := by
  funext j
  fin_cases j <;> simp [denormalizeRawTarget, normalizeRawTarget]

theorem target_normalization_right_inverse (v : OneCoordinates) :
    normalizeRawTarget (denormalizeRawTarget v) = v := by
  funext j
  fin_cases j <;> simp [denormalizeRawTarget, normalizeRawTarget] <;> ring

/-- The normalization is invertible; it does not impose an equation on the source. -/
def targetNormalization : OneCoordinates ≃ₗ[ℂ] OneCoordinates where
  toFun := normalizeRawTarget
  invFun := denormalizeRawTarget
  left_inv := target_normalization_left_inverse
  right_inv := target_normalization_right_inverse
  map_add' a b := by funext j; fin_cases j <;> simp [normalizeRawTarget] <;> ring
  map_smul' c a := by funext j; fin_cases j <;> simp [normalizeRawTarget] <;> ring

/-- The double sqrt(2) is exposed as the actual two successive maps. -/
theorem normalization_factors (f : ℂ) (w : TwoCoordinates) :
    normalizeRawTarget ![f, w 0, w 1, w 2] =
      ![-f, orthonormalReadout (normalizeTwoForm w) 0,
        orthonormalReadout (normalizeTwoForm w) 1,
        orthonormalReadout (normalizeTwoForm w) 2] := by
  rw [normalized_orthonormal_readout]
  rfl

/-- Exact agreement with the existing actual flat normalized Coulomb/ASD declaration. -/
theorem normalized_symbol_eq_native_matrix (xi : CoulombASD.Base) (a : OneCoordinates) :
    normalizeRawTarget (nativeCoordinateSymbol (fun i => (xi i : ℂ)) a) =
      CoulombASD.symbolMatrix xi *ᵥ a := by
  funext j
  fin_cases j <;>
    simp [normalizeRawTarget, nativeCoordinateSymbol, exteriorSymbol, selfDualProjection,
      hodgeStarTwo, CoulombASD.symbolMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

def J1 : PlusMatrix := !![0, Complex.I; Complex.I, 0]
def J2 : PlusMatrix := !![0, 1; -1, 0]
def J3 : PlusMatrix := !![Complex.I, 0; 0, -Complex.I]

/-- Coordinates on S- tensor S+ in the fixed two-by-two matrix realization. -/
def sourceFrame (a : OneCoordinates) : PlusMatrix :=
  a 0 • 1 + a 1 • J1 + a 2 • J2 + a 3 • J3

/-- Coordinates on S+ tensor S+; the three self-dual components carry the minus signs. -/
def targetFrame (b : OneCoordinates) : PlusMatrix :=
  b 0 • 1 - b 1 • J1 - b 2 • J2 - b 3 • J3

def sourceCoordinates (M : PlusMatrix) : OneCoordinates :=
  ![(M 0 0 + M 1 1) / 2, (M 0 1 + M 1 0) / (2 * Complex.I),
    (M 0 1 - M 1 0) / 2, (M 0 0 - M 1 1) / (2 * Complex.I)]

def targetCoordinates (M : PlusMatrix) : OneCoordinates :=
  ![(M 0 0 + M 1 1) / 2, -(M 0 1 + M 1 0) / (2 * Complex.I),
    -(M 0 1 - M 1 0) / 2, -(M 0 0 - M 1 1) / (2 * Complex.I)]

theorem sourceCoordinates_sourceFrame (a : OneCoordinates) :
    sourceCoordinates (sourceFrame a) = a := by
  funext j
  fin_cases j <;> simp [sourceCoordinates, sourceFrame, J1, J2, J3] <;>
    field_simp [Complex.I_ne_zero] <;> ring

theorem sourceFrame_sourceCoordinates (M : PlusMatrix) :
    sourceFrame (sourceCoordinates M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sourceCoordinates, sourceFrame, J1, J2, J3] <;>
    field_simp [Complex.I_ne_zero] <;> ring

theorem targetCoordinates_targetFrame (a : OneCoordinates) :
    targetCoordinates (targetFrame a) = a := by
  funext j
  fin_cases j <;> simp [targetCoordinates, targetFrame, J1, J2, J3] <;>
    field_simp [Complex.I_ne_zero] <;> ring

theorem targetFrame_targetCoordinates (M : PlusMatrix) :
    targetFrame (targetCoordinates M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [targetCoordinates, targetFrame, J1, J2, J3] <;>
    field_simp [Complex.I_ne_zero] <;> ring

def sourceFrameEquiv : OneCoordinates ≃ₗ[ℂ] PlusMatrix where
  toFun := sourceFrame
  invFun := sourceCoordinates
  left_inv := sourceCoordinates_sourceFrame
  right_inv := sourceFrame_sourceCoordinates
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sourceFrame, J1, J2, J3] <;> ring
  map_smul' c a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sourceFrame, J1, J2, J3] <;> ring

def targetFrameEquiv : OneCoordinates ≃ₗ[ℂ] PlusMatrix where
  toFun := targetFrame
  invFun := targetCoordinates
  left_inv := targetCoordinates_targetFrame
  right_inv := targetFrame_targetCoordinates
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [targetFrame, J1, J2, J3] <;> ring
  map_smul' c a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [targetFrame, J1, J2, J3] <;> ring

/-- The same full Clifford matrix's lower-left block maps S- to S+. -/
def lowerLeftBlock (M : SpinMatrix) : PlusMatrix := !![M 2 0, M 2 1; M 3 0, M 3 1]
def cliffordSymbol (xi : OneCoordinates) : PlusMatrix :=
  ∑ i, xi i • lowerLeftBlock (clifford i)

theorem cliffordSymbol_eq (xi : OneCoordinates) :
    cliffordSymbol xi = -(xi 0) • (1 : PlusMatrix) + xi 1 • J1 + xi 2 • J2 + xi 3 • J3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cliffordSymbol, lowerLeftBlock, clifford, c1, c2, c3, c4,
      J1, J2, J3, Fin.sum_univ_succ]

/-- Finite principal-symbol identity in the two proved invertible coordinate frames. -/
theorem cliffordSymbol_sourceFrame (xi a : OneCoordinates) :
    cliffordSymbol xi * sourceFrame a =
      targetFrame (normalizeRawTarget (nativeCoordinateSymbol xi a)) := by
  rw [cliffordSymbol_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sourceFrame, targetFrame, normalizeRawTarget, nativeCoordinateSymbol,
      exteriorSymbol, selfDualProjection, hodgeStarTwo, J1, J2, J3, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq, sub_eq_add_neg] <;> ring

/-- The new Clifford model is linked to the existing project's actual normalized matrix. -/
theorem cliffordSymbol_actual_CoulombASD (xi : CoulombASD.Base) (a : OneCoordinates) :
    cliffordSymbol (fun i => (xi i : ℂ)) * sourceFrame a =
      targetFrame (CoulombASD.symbolMatrix xi *ᵥ a) := by
  rw [cliffordSymbol_sourceFrame, normalized_symbol_eq_native_matrix]

/-- Coordinate inversion retrieves that same matrix action, rather than merely an equality after projection. -/
theorem cliffordSymbol_actual_readout (xi : CoulombASD.Base) (a : OneCoordinates) :
    targetCoordinates (cliffordSymbol (fun i => (xi i : ℂ)) * sourceFrame a) =
      CoulombASD.symbolMatrix xi *ᵥ a := by
  rw [cliffordSymbol_actual_CoulombASD, targetCoordinates_targetFrame]

#print axioms normalized_orthonormal_readout
#print axioms normalized_symbol_eq_native_matrix
#print axioms sourceFrameEquiv
#print axioms targetFrameEquiv
#print axioms cliffordSymbol_actual_CoulombASD
#print axioms cliffordSymbol_actual_readout

end KnotHolonomy.ContractRevision20261109.SourceASDSymbol

end
