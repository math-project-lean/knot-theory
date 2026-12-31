import KnotHolonomy.ProofExecution20261113.GlobalTrivialTensorReadout
import KnotHolonomy.ProofExecution20261113.SourceSmoothTensorAdmission

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.GlobalTrivialTensorReadout
open KnotHolonomy.ProofExecution20261113.SourceSmoothTensorAdmission
open KnotHolonomy.ProofExecution20261113.TensorHSReadout

run_cmd Lean.logInfo "SOURCE_TENSOR_BOREL:BEGIN_NOT_PASS"
namespace KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout

def sourceSecondCountable (K : Representative) : SecondCountableTopology (Complement K) :=
  (complementCoordinateDiffeomorph K (1 : Circle)).toHomeomorph.isEmbedding.secondCountableTopology

local instance (K : Representative) : SecondCountableTopology (Complement K) := sourceSecondCountable K

/-- The coefficient frame uses the original trace-Hilbert structure. -/
def coefficientONB : OrthonormalBasis (Fin (Module.finrank ℝ HilbertSU2)) ℝ HilbertSU2 :=
  stdOrthonormalBasis ℝ HilbertSU2

theorem coefficientONB_full_value : coefficientONB = stdOrthonormalBasis ℝ HilbertSU2 := rfl

def scalarReadout (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (u : SmoothExtended K) : Complement K →
      EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 0) :=
  globalReadout (BoundaryConeMetric.metric K nu hnu) coefficientONB
    (BoundaryOrbifoldSobolev.scalarTensor K u)

def oneReadout (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (u : SmoothExtended K) : Complement K →
      EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 1) :=
  globalReadout (BoundaryConeMetric.metric K nu hnu) coefficientONB
    (BoundaryOrbifoldSobolev.oneTensor K u.2)

theorem scalarReadout_full_value (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) :
    scalarReadout K nu hnu = fun u =>
      globalReadout (BoundaryConeMetric.metric K nu hnu) coefficientONB
        (BoundaryOrbifoldSobolev.scalarTensor K u) := rfl

theorem oneReadout_full_value (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) :
    oneReadout K nu hnu = fun u =>
      globalReadout (BoundaryConeMetric.metric K nu hnu) coefficientONB
        (BoundaryOrbifoldSobolev.oneTensor K u.2) := rfl

run_cmd Lean.logInfo "SOURCE_TENSOR_BOREL:DATA_NOT_PASS"

theorem scalarReadout_measurable (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (u : SmoothExtended K) :
    letI : MeasurableSpace (Complement K) := borel (Complement K)
    Measurable (scalarReadout K nu hnu u) := by
  letI : MeasurableSpace (Complement K) := borel (Complement K)
  letI : BorelSpace (Complement K) := ⟨rfl⟩
  exact globalReadout_measurable _ _ _ (scalarTensor_smooth K u)

theorem oneReadout_measurable (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (u : SmoothExtended K) :
    letI : MeasurableSpace (Complement K) := borel (Complement K)
    Measurable (oneReadout K nu hnu u) := by
  letI : MeasurableSpace (Complement K) := borel (Complement K)
  letI : BorelSpace (Complement K) := ⟨rfl⟩
  exact globalReadout_measurable _ _ _ (oneTensor_smooth K u)

theorem scalarReadout_stronglyMeasurable (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (u : SmoothExtended K) :
    letI : MeasurableSpace (Complement K) := borel (Complement K)
    StronglyMeasurable (scalarReadout K nu hnu u) := by
  letI : MeasurableSpace (Complement K) := borel (Complement K)
  letI : BorelSpace (Complement K) := ⟨rfl⟩
  exact globalReadout_stronglyMeasurable _ _ _ (scalarTensor_smooth K u)

theorem oneReadout_stronglyMeasurable (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (u : SmoothExtended K) :
    letI : MeasurableSpace (Complement K) := borel (Complement K)
    StronglyMeasurable (oneReadout K nu hnu u) := by
  letI : MeasurableSpace (Complement K) := borel (Complement K)
  letI : BorelSpace (Complement K) := ⟨rfl⟩
  exact globalReadout_stronglyMeasurable _ _ _ (oneTensor_smooth K u)

run_cmd Lean.logInfo "SOURCE_TENSOR_BOREL:MEASURABLE_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout
run_cmd Lean.logInfo "SOURCE_TENSOR_BOREL:SOURCE_EOF_NOT_PASS"


