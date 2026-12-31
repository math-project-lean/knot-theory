import KnotHolonomy.FullContracts20261013.BoundaryOrbifoldSobolev
import KnotHolonomy.FullContracts20261013.CovariantSobolevZero

/-! Canonical reference origin in the original regular-cover Sobolev carrier.
The cover extension, every derivative norm, and the physical value of zero are
proved directly. This does not assert addition or an affine-space structure. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.FullContracts20261013.BoundaryOrbifoldSobolev
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm CompatibleCover
open KnotHolonomy.Analysis.SU2AngularConnection

variable (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)

@[simp] theorem smoothNativeField_zero : smoothNativeField K (0 : SmoothExtended K) = 0 := by
  funext p
  rfl

@[simp] theorem coveredExtendedCoefficients_zero (x : nativeTubeSourceOpen K) :
    coveredExtendedCoefficients K n 0 x = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [coveredExtendedCoefficients, nativeTubeCoveredPairCoefficients]

@[simp] theorem regularCoverCoefficients_zero (x : nativeTubeSourceOpen K) :
    regularCoverCoefficients K n ell 0 x = 0 := by
  simp [regularCoverCoefficients]

@[simp] theorem OrbifoldSmooth_zero : OrbifoldSmooth K n ell 0 := by
  change RegularCoverSmooth K n ell (smoothNativeField K 0)
  rw [smoothNativeField_zero]
  refine ⟨innerRadius K, innerRadius_pos K, le_rfl, 0, contMDiffOn_const, ?_⟩
  intro x hx
  simp

@[simp] theorem oneTensor_zero : oneTensor K (0 : ConeSmoothOneForm K HilbertSU2) = 0 := by
  funext p
  ext v
  rfl

@[simp] theorem oneJet_zero (j : ℕ) :
    oneJet K n hn A hA (0 : ConeSmoothOneForm K HilbertSU2) j = 0 := by
  simp only [oneJet, oneTensor_zero, CovariantSobolev.weightedJet_zero]

@[simp] theorem oneAsExtended_zero : oneAsExtended K (0 : ConeSmoothOneForm K HilbertSU2) = 0 := rfl

@[simp] theorem fieldCoordinates_zero (nu : ℝ) (z₀ : Circle) :
    fieldCoordinates K nu z₀ 0 = 0 := by
  funext p
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [fieldCoordinates, fiberCoordinates]

@[simp] theorem toH_zero (nu : ℝ) (z₀ : Circle)
    (hu : NativeMemL2 K nu z₀ 0) : toH K nu z₀ 0 hu = 0 := by
  apply Lp.ext
  filter_upwards [toH_ae K nu z₀ 0 hu, (Lp.coeFn_zero (E := RealForm)
    (p := 2) (μ := patchedConeMeasure K nu))] with p hp hz
  rw [hp, hz]
  exact congrFun (fieldCoordinates_zero K nu z₀) p

@[simp] theorem physicalValue_zero (hu : OrbifoldSmooth K n ell 0) :
    physicalValue K n ell hn 0 hu = 0 := by
  exact toH_zero K (n : ℝ) 1 _

/-- The actual zero one-form has the original cover extension and finite jets. -/
def zeroOneFormCore (k : ℕ) : OneFormCore K n ell hn A hA k :=
  ⟨0, by simpa only [oneAsExtended_zero] using OrbifoldSmooth_zero K n ell,
    fun j => by rw [oneJet_zero]; exact MemLp.zero⟩

@[simp] theorem zeroOneFormCore_val (k : ℕ) :
    (zeroOneFormCore K n ell hn A hA k).val = 0 := rfl

@[simp] theorem oneFormJetLpMap_zero (k : ℕ) :
    oneFormJetLpMap K n ell hn A hA k (zeroOneFormCore K n ell hn A hA k) = 0 := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [oneFormJetLpMap, zeroOneFormCore, oneAsExtended_zero, physicalValue_zero]
  · apply WithLp.ofLp_injective 2
    funext j
    simp [oneFormJetLpMap, zeroOneFormCore, oneJet_zero]

/-- The completion image of the actual zero perturbation about the full A. -/
def zeroConnectionPerturbation (k : ℕ) : ConnectionPerturbations K n ell hn A hA k :=
  (zeroOneFormCore K n ell hn A hA k : ConnectionPerturbations K n ell hn A hA k)

@[simp] theorem connectionRealization_zero (k : ℕ) :
    connectionRealization K n ell hn A hA k
      (zeroConnectionPerturbation K n ell hn A hA k) = 0 := by
  rw [zeroConnectionPerturbation, connectionRealization_coe]
  simp only [zeroOneFormCore_val, oneAsExtended_zero, physicalValue_zero]

end KnotHolonomy.FullContracts20261013.BoundaryOrbifoldSobolev