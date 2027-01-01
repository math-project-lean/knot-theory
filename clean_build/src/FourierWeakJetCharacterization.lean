import KnotHolonomy.ContractRevision20261125.P003.P033OriginalRealCoordinateFourierReverse
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E08RealSpectrum

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open scoped Topology ENNReal BigOperators ContDiff InnerProductSpace
open MeasureTheory Filter
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeCompactTestStages NativeMollifiers
open KnotHolonomy.ContractRevision20261125.P003
open P033OriginalRealCoordinateFourierForward P033OriginalRealCoordinateFourierReverse

namespace P038.FourierWeakJetCharacterization

abbrev ScalarSpectrum (d : ℕ) := Lp ℂ 2 (volume : Measure (NativeE d))

def coordinate {r : ℕ} (j : Fin r) : NativeE r →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((EuclideanSpace.basisFun (Fin r) ℝ).toBasis.coord j).toContinuousLinearMap

def coordinateFourier {d r : ℕ} (j : Fin r) (u : ChartL2 d r) : ScalarSpectrum d :=
  (Lp.fourierTransformₗᵢ (NativeE d) ℂ)
    ((coordinate j).compLpL 2 (volume : Measure (NativeE d)) u)

def positiveWeight (d m : ℕ) (ξ : NativeE d) : ℝ := Real.sqrt ((1 + ‖ξ‖^2)^m)

def weightedCoordinate {d r : ℕ} (m : ℕ) (u : ChartL2 d r) (j : Fin r)
    (ξ : NativeE d) : ℂ := (positiveWeight d m ξ : ℂ) * coordinateFourier j u ξ

def HasFourierOrder (d r m : ℕ) (u : ChartL2 d r) : Prop :=
  ∀ j : Fin r, MemLp (weightedCoordinate m u j) 2 (volume : Measure (NativeE d))

abbrev FourierDomain (d r m : ℕ) := {u : ChartL2 d r // HasFourierOrder d r m u}

theorem original_forward {d r m : ℕ} (J : WeakJetData d r m) :
    HasFourierOrder d r m (J.slot (zeroJetIndex d m)) :=
  (originalWeakJetData_realCoordinateFourier_forward d r m J).choose

theorem original_reverse_unique {d r m : ℕ} (u : ChartL2 d r)
    (h : HasFourierOrder d r m u) :
    ∃! J : WeakJetData d r m, J.slot (zeroJetIndex d m) = u := by
  obtain ⟨_,J,hJ,_,hUnique,_⟩ := originalWeakJetData_realCoordinateFourier_reverse d r m u h
  exact ⟨J,hJ,hUnique⟩

/-- Both implications use the original real weak-jet and original Fourier witnesses. -/
theorem original_iff (d r m : ℕ) (u : ChartL2 d r) :
    HasFourierOrder d r m u ↔ ∃! J : WeakJetData d r m, J.slot (zeroJetIndex d m) = u := by
  constructor
  · exact original_reverse_unique u
  · rintro ⟨J,hJ,_⟩
    rw [← hJ]
    exact original_forward J

def toFourier {d r m : ℕ} (J : WeakJetData d r m) : FourierDomain d r m :=
  ⟨J.slot (zeroJetIndex d m),original_forward J⟩

def toWeakJet {d r m : ℕ} (u : FourierDomain d r m) : WeakJetData d r m :=
  (original_reverse_unique u.val u.property).exists.choose

@[simp] theorem toWeakJet_zeroth {d r m : ℕ} (u : FourierDomain d r m) :
    (toWeakJet u).slot (zeroJetIndex d m) = u.val :=
  (original_reverse_unique u.val u.property).exists.choose_spec

@[simp] theorem toWeakJet_toFourier {d r m : ℕ} (J : WeakJetData d r m) :
    toWeakJet (toFourier J) = J := by
  have h := original_reverse_unique (toFourier J).val (toFourier J).property
  exact h.unique (toWeakJet_zeroth (toFourier J)) rfl

@[simp] theorem toFourier_toWeakJet {d r m : ℕ} (u : FourierDomain d r m) :
    toFourier (toWeakJet u) = u := by
  apply Subtype.ext
  exact toWeakJet_zeroth u

/-- The reverse witness has the identical zeroth distribution; no spectral replacement is made. -/
def originalEquiv (d r m : ℕ) : WeakJetData d r m ≃ FourierDomain d r m where
  toFun := toFourier
  invFun := toWeakJet
  left_inv := toWeakJet_toFourier
  right_inv := toFourier_toWeakJet

def fourierEnergy {d r m : ℕ} (u : FourierDomain d r m) : ℝ :=
  ∑ j : Fin r, ‖(u.property j).toLp (weightedCoordinate m u.val j)‖^2

def jetEnergy {d r m : ℕ} (J : WeakJetData d r m) : ℝ :=
  ∑ a : JetIndex d m, ‖J.slot a‖^2

def lowerConstant (m : ℕ) : ℝ := (1/2 : ℝ)^m

def upperConstant (m : ℕ) : ℝ := ((m+1 : ℕ) : ℝ) * (1+4*Real.pi^2)^m

theorem lowerConstant_pos (m : ℕ) : 0 < lowerConstant m := by unfold lowerConstant; positivity

theorem upperConstant_pos (m : ℕ) : 0 < upperConstant m := by unfold upperConstant; positivity

theorem original_energy_bounds {d r m : ℕ} (J : WeakJetData d r m) :
    lowerConstant m * fourierEnergy (toFourier J) ≤ jetEnergy J ∧
      jetEnergy J ≤ upperConstant m * fourierEnergy (toFourier J) := by
  have h := (originalWeakJetData_realCoordinateFourier_forward d r m J).choose_spec
  exact ⟨h.2.2.1,h.2.2.2⟩

theorem inverse_original_energy_bounds {d r m : ℕ} (u : FourierDomain d r m) :
    lowerConstant m * fourierEnergy u ≤ jetEnergy (toWeakJet u) ∧
      jetEnergy (toWeakJet u) ≤ upperConstant m * fourierEnergy u := by
  have h := original_energy_bounds (toWeakJet u)
  simpa only [toFourier_toWeakJet] using h

/-- The same real compact test pairs with the same actual L² coefficient. -/
@[simp] theorem original_pairing_readback {d r m : ℕ} (u : FourierDomain d r m)
    (φ : compactTests d r) :
    weakTestPair d r ((toWeakJet u).slot (zeroJetIndex d m)) φ =
      weakTestPair d r u.val φ := by rw [toWeakJet_zeroth]

/-- Both requested dimensions retain every original finite order and fibre rank. -/
theorem original_dimensions (r m : ℕ) :
    (∀ u : ChartL2 3 r, HasFourierOrder 3 r m u ↔
      ∃! J : WeakJetData 3 r m, J.slot (zeroJetIndex 3 m) = u) ∧
    (∀ u : ChartL2 4 r, HasFourierOrder 4 r m u ↔
      ∃! J : WeakJetData 4 r m, J.slot (zeroJetIndex 4 m) = u) :=
  ⟨original_iff 3 r m,original_iff 4 r m⟩

end P038.FourierWeakJetCharacterization
