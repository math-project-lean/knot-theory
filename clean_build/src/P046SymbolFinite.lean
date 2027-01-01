import P046FiniteSymbol
import P046SymbolReality
import P046SymbolBounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Function
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier

namespace P046.SymbolFinite

open I07FourierCore SymbolOperator SymbolReality SymbolRegularity SymbolBounds CutoffGeometry

theorem finiteOrder_le_infty (N : ℕ) : (N : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (N : ℕ∞) ≤ ⊤ from le_top)

def actionSymbol {d r : ℕ} (a : Point d → Point d → Mat r) : Symbol d r r :=
  fun x η => Composition.action r (a x η)

/-- Passing from the original finite matrix to its action preserves the
literal spatial derivative budget; it costs only the fixed finite action norm. -/
theorem actionSymbol_jet_bound {d r N : ℕ} (a : Point d → Point d → Mat r)
    (ha : ∀ η, ContDiff ℝ N (fun x => a x η)) (η x : Point d) (n : ℕ) (hn : n ≤ N) :
    ‖iteratedFDeriv ℝ n (fun y => actionSymbol a y η) x‖ ≤
      ‖Composition.action r‖ * ‖iteratedFDeriv ℝ n (fun y => a y η) x‖ := by
  have h := ((Composition.action r).restrictScalars ℝ).norm_iteratedFDeriv_comp_left
    (x := x) (ha η).contDiffAt (n := n) (by exact_mod_cast hn)
  simpa only [ContinuousLinearMap.norm_restrictScalars, actionSymbol, Function.comp_def,
    ContinuousLinearMap.coe_restrictScalars'] using h

/-- No new analytic estimate is assumed by the adapter: all spatial estimates
are the matrix estimates proved in E18, through exactly `2M(d,s)`. -/
def ofMatrix {d r : ℕ} (s : ℤ) (a : Point d → Point d → Mat r)
    (K : Set (Point d)) (hK : IsCompact K)
    (ha : Continuous (Function.uncurry a))
    (hs : ∀ η, ContDiff ℝ (2*FourierWeights.jetHalfOrder d s) (fun x => a x η))
    (hsupp : ∀ η, tsupport (fun x => a x η) ⊆ K)
    (B : ℝ) (hB : 0 ≤ B)
    (hjets : ∀ η n, n ≤ 2*FourierWeights.jetHalfOrder d s → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ n (fun y => a y η) x‖ ≤ B * FourierWeights.bracket η ^ (-1 : ℤ))
    (hreal : ∀ x η, a x (-η) = matrixConjugate r (a x η)) :
    FiniteSymbol d r r s where
  value := actionSymbol a
  carrier := K
  compact := hK
  continuous := (Composition.action r).continuous.comp ha
  smooth η := (hs η).continuousLinearMap_comp ((Composition.action r).restrictScalars ℝ)
  support η := (tsupport_comp_subset (map_zero (Composition.action r)) (fun x => a x η)).trans (hsupp η)
  bound := ‖Composition.action r‖ * B
  nonneg := mul_nonneg (Composition.action r).opNorm_nonneg hB
  jets η n hn x hx := by
    calc
      _ ≤ ‖Composition.action r‖ * ‖iteratedFDeriv ℝ n (fun y => a y η) x‖ :=
        actionSymbol_jet_bound a hs η x n hn
      _ ≤ ‖Composition.action r‖ * (B * FourierWeights.bracket η ^ (-1 : ℤ)) :=
        mul_le_mul_of_nonneg_left (hjets η n hn x hx) (Composition.action r).opNorm_nonneg
      _ = _ := by ring
  reality x η v := by
    change Composition.action r (a x (-η)) (coefficientConjugate r v) = _
    rw [hreal, action_conjugate]
    rfl

section OriginalSymbols

variable {d r : ℕ} {U K : Set (Point d)}
  (C : Fin d → Point d → Matrix (Fin r) (Fin r) ℝ)
  (χ : Point d → ℝ)
  (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
  (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
  (hC : ∀ j, ContDiffOn ℝ ∞ (complexifyCoefficients C j) U)
  (hInv : ∀ x ∈ U, ∀ η : Point d, η ≠ 0 →
    IsUnit (p1dag (complexifyCoefficients C) x η).det)

/-- The actual I07 q, with the original high-frequency cutoff and actual
matrix inverse, as the E19--E22 finite symbol. -/
def qFinite (s : ℤ) : FiniteSymbol d r r s := by
  let a := q (complexifyCoefficients C) χ (highFrequency d)
  have ha : ContDiff ℝ ∞ (Function.uncurry a) :=
    q_joint_smooth (complexifyCoefficients C) χ (highFrequency d)
      hU hK hKU hχ hχK (highFrequency_smooth d) (highFrequency_zero_near_zero d) hC hInv
  have hs : ∀ η, ContDiff ℝ (2*FourierWeights.jetHalfOrder d s) (fun x => a x η) := by
    intro η
    have hf : ContDiff ℝ ((2*FourierWeights.jetHalfOrder d s : ℕ) : ℕ∞ω) (fun x => a x η) :=
      (ha.comp (f := fun x : Point d => (x,η)) (contDiff_id.prodMk contDiff_const)).of_le
        (finiteOrder_le_infty _)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hf
  have hbound := q_finite_jet_bound (complexifyCoefficients C) χ hU hK hKU hχ hχK hC hInv
    (2*FourierWeights.jetHalfOrder d s)
  exact ofMatrix s a K hK ha.continuous hs
    (fun η => (q_support (complexifyCoefficients C) χ (highFrequency d) η).trans hχK)
    hbound.choose hbound.choose_spec.1
    (fun η n hn x hx => hbound.choose_spec.2 n hn x hx η)
    (q_reality C χ (highFrequency d) (highFrequency_even d))

theorem qFinite_value (s : ℤ) (x η : Point d) :
    (qFinite C χ hU hK hKU hχ hχK hC hInv s).value x η =
      Composition.action r (q (complexifyCoefficients C) χ (highFrequency d) x η) := rfl

variable (C₀ : Point d → Matrix (Fin r) (Fin r) ℝ)
  (hC₀ : ContDiffOn ℝ ∞ (fun x => complexifyMatrix (C₀ x)) U)

/-- The same actual remainder b, including the differentiated spatial
cutoff and the original zeroth-order coefficient, with the identical budget. -/
def bFinite (s : ℤ) : FiniteSymbol d r r s := by
  let C₀c : Point d → Mat r := fun x => complexifyMatrix (C₀ x)
  let a := b (complexifyCoefficients C) C₀c χ (highFrequency d)
  have hq : ContDiff ℝ ∞ (Function.uncurry (q (complexifyCoefficients C) χ (highFrequency d))) :=
    q_joint_smooth (complexifyCoefficients C) χ (highFrequency d)
      hU hK hKU hχ hχK (highFrequency_smooth d) (highFrequency_zero_near_zero d) hC hInv
  have ha : ContDiff ℝ ∞ (Function.uncurry a) :=
    b_joint_smooth (complexifyCoefficients C) C₀c χ (highFrequency d)
      hU hK hKU hχK hC hC₀ hq
  have hs : ∀ η, ContDiff ℝ (2*FourierWeights.jetHalfOrder d s) (fun x => a x η) := by
    intro η
    have hf : ContDiff ℝ ((2*FourierWeights.jetHalfOrder d s : ℕ) : ℕ∞ω) (fun x => a x η) :=
      (ha.comp (f := fun x : Point d => (x,η)) (contDiff_id.prodMk contDiff_const)).of_le
        (finiteOrder_le_infty _)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hf
  have hbound := b_finite_jet_bound (complexifyCoefficients C) C₀c χ
    hU hK hKU hχ hχK hC hC₀ hInv (2*FourierWeights.jetHalfOrder d s)
  exact ofMatrix s a K hK ha.continuous hs
    (fun η => (b_support (complexifyCoefficients C) C₀c χ (highFrequency d) η).trans hχK)
    hbound.choose hbound.choose_spec.1
    (fun η n hn x hx => hbound.choose_spec.2 n hn x hx η)
    (b_reality C C₀ χ (highFrequency d) (highFrequency_even d))

theorem bFinite_value (s : ℤ) (x η : Point d) :
    (bFinite C χ hU hK hKU hχ hχK hC hInv C₀ hC₀ s).value x η =
      Composition.action r
        (b (complexifyCoefficients C) (fun x => complexifyMatrix (C₀ x)) χ (highFrequency d) x η) := rfl

end OriginalSymbols

end P046.SymbolFinite
