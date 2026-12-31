import KnotHolonomy.Dots.Development.ChernSimonsFunctional.SmoothCarrier

/-! Newly reconstructed actual frame coefficients and native derivatives.
Smoothness and support are proved from original evaluation and locality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.ChernSimonsFunctional
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

def coefficient {K : Representative} (z₀ : Circle) (A : SmoothForm K)
    (i : Fin 3) (p : Complement K) : Matrix2 :=
  A.form p (complementCoordinateFrame K z₀ p (Pi.single i 1))

def coefficientJet {K : Representative} (z₀ : Circle) (A : SmoothForm K)
    (j k : Fin 3) (p : Complement K) : Matrix2 :=
  mvfderiv (𝓡 3) (coefficient z₀ A k) p
    (complementCoordinateFrame K z₀ p (Pi.single j 1))

theorem coefficient_smooth {K : Representative} (z₀ : Circle) (A : SmoothForm K) (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (coefficient z₀ A i) :=
  A.smooth.comp (complementCoordinateFrame_contMDiff K z₀ (Pi.single i 1))

theorem coefficientJet_smooth {K : Representative} (z₀ : Circle)
    (A : SmoothForm K) (j k : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (coefficientJet z₀ A j k) :=
  (mvfderiv_evaluation_contMDiff (𝓡 3) _ (coefficient_smooth z₀ A k)).comp
    (complementCoordinateFrame_contMDiff K z₀ (Pi.single j 1))

theorem coefficient_mem_su2 {K : Representative} (z₀ : Circle) (A : SmoothForm K)
    (i : Fin 3) (p : Complement K) : coefficient z₀ A i p ∈ su2 := A.mem_su2 p _

theorem coefficient_tsupport_subset {K : Representative} (z₀ : Circle)
    (A : SmoothForm K) (i : Fin 3) :
    tsupport (coefficient z₀ A i) ⊆ closure {p | A.form p ≠ 0} := by
  apply closure_mono
  intro p hp hz
  exact hp (by simp [coefficient, hz])

theorem coefficient_hasCompactSupport {K : Representative} (z₀ : Circle)
    (a : CompactForm K) (i : Fin 3) : HasCompactSupport (coefficient z₀ a.toSmoothForm i) :=
  a.compactSupport.of_isClosed_subset (isClosed_tsupport _) (coefficient_tsupport_subset z₀ _ i)

theorem coefficientJet_eq_zero_of_notMem_tsupport {K : Representative} (z₀ : Circle)
    (A : SmoothForm K) (j k : Fin 3) {p : Complement K}
    (hp : p ∉ tsupport (coefficient z₀ A k)) : coefficientJet z₀ A j k p = 0 := by
  have he : coefficient z₀ A k =ᶠ[𝓝 p] (0 : Complement K → Matrix2) :=
    notMem_tsupport_iff_eventuallyEq.mp hp
  unfold coefficientJet mvfderiv
  rw [he.mfderiv_eq]
  simp [Pi.zero_def]

theorem coefficientJet_hasCompactSupport {K : Representative} (z₀ : Circle)
    (a : CompactForm K) (j k : Fin 3) :
    HasCompactSupport (coefficientJet z₀ a.toSmoothForm j k) := by
  apply HasCompactSupport.of_support_subset_isCompact (coefficient_hasCompactSupport z₀ a k)
  intro p hp
  by_contra hn
  exact hp (coefficientJet_eq_zero_of_notMem_tsupport z₀ a.toSmoothForm j k hn)

@[simp] theorem coefficient_add {K : Representative} (z₀ : Circle)
    (A B : SmoothForm K) (i : Fin 3) :
    coefficient z₀ (A.add B) i = coefficient z₀ A i + coefficient z₀ B i := rfl

@[simp] theorem coefficient_smul {K : Representative} (z₀ : Circle)
    (r : ℝ) (A : SmoothForm K) (i : Fin 3) :
    coefficient z₀ (A.smul r) i = r • coefficient z₀ A i := rfl

@[simp] theorem coefficientJet_add {K : Representative} (z₀ : Circle)
    (A B : SmoothForm K) (j k : Fin 3) :
    coefficientJet z₀ (A.add B) j k = coefficientJet z₀ A j k + coefficientJet z₀ B j k := by
  funext p
  unfold coefficientJet
  rw [coefficient_add, mvfderiv_add
    ((coefficient_smooth z₀ A k).mdifferentiable (by simp) p)
    ((coefficient_smooth z₀ B k).mdifferentiable (by simp) p)]
  rfl

/-- Actual smooth zero extension, used for later compact Stokes. -/
def extendedCoefficient {K : Representative} (z₀ : Circle) (a : CompactForm K)
    (i : Fin 3) : R3 → Matrix2 :=
  complementCoordinateExtension K z₀ (coefficient z₀ a.toSmoothForm i)

theorem extendedCoefficient_contDiff {K : Representative} (z₀ : Circle)
    (a : CompactForm K) (i : Fin 3) : ContDiff ℝ ∞ (extendedCoefficient z₀ a i) :=
  complementCoordinateExtension_contDiff K z₀ (coefficient_hasCompactSupport z₀ a i)
    (coefficient_smooth z₀ a.toSmoothForm i)

@[simp] theorem extendedCoefficient_apply {K : Representative} (z₀ : Circle)
    (a : CompactForm K) (i : Fin 3) (p : Complement K) :
    extendedCoefficient z₀ a i (complementCoordinates K z₀ p) = coefficient z₀ a.toSmoothForm i p :=
  complementCoordinateExtension_apply K z₀ _ p

end KnotHolonomy.Dots.Development.ChernSimonsFunctional
