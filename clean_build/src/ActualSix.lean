import IdentityJet
import PhysicalIndexBalance

/-! Read the six coefficients in the order used by the actual PH01.
The arbitrary basis need not diagonalize any of the colour matrices. -/
noncomputable section
namespace Knot036.Gaussian
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry
open EndpointIndexContracts ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P030Original P026OriginalContext
open scoped Matrix BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1350000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
universe u

variable {I : Type*} [Fintype I] [DecidableEq I]

def firstBlock (F : Fin 6 → Matrix I I ℝ) : Fin 3 → Matrix I I ℝ := ![F 0,F 1,F 2]
def lastBlock (F : Fin 6 → Matrix I I ℝ) : Fin 3 → Matrix I I ℝ := ![F 3,F 4,F 5]

theorem quarterPair_sum (F : Fin 6 → Matrix I I ℝ) :
    (∑ i : Fin 6, (1/4 : ℝ) * Matrix.trace (F i * F (complementaryPair i))) =
      (1/2 : ℝ) * ∑ j, Matrix.trace (firstBlock F j * lastBlock F j) := by
  simp [Fin.sum_univ_succ,firstBlock,lastBlock,complementaryPair]
  rw [Matrix.trace_mul_comm (F 3) (F 0),Matrix.trace_mul_comm (F 4) (F 1),
    Matrix.trace_mul_comm (F 5) (F 2)]
  ring

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
  (hn : 0 < n)
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (i : Q.D7.native.Chart)
  (z : E4) (w : Fin 4 → E4)

variable (b : Module.Basis I ℝ (GG28Construction.selectedFibre x d n S hS hAb anchor hn Q.D7 i))

def actualSix (j : Fin 6) : Matrix I I ℝ :=
  LinearMap.toMatrix b b ((selectedAdjoint x d n S hS hAb pos anchor hn Q hR i) (((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hR).D32.curvature i z) ![w (pairFirst j),w (pairSecond j)]))


#check @actualSix
theorem quarter_six :
    (quarterCurvatureSix x d n S hS hAb pos anchor hn Q hR i z w) = (1/2 : ℝ) * ∑ j, Matrix.trace (firstBlock (actualSix x d n S hS hAb pos anchor hn Q hR i z w b) j * lastBlock (actualSix x d n S hS hAb pos anchor hn Q hR i z w b) j) := by
  rw [← quarterPair_sum]
  unfold quarterCurvatureSix
  refine Finset.sum_congr rfl ?_
  intro j hj
  unfold quarterAdjointPair
  rw [LinearMap.trace_eq_matrix_trace ℝ b,LinearMap.toMatrix_comp b b b]
  rfl

theorem actual_eight :
    (1/(2 * Real.pi^2)) * (∑ j, Matrix.trace (firstBlock (actualSix x d n S hS hAb pos anchor hn Q hR i z w b) j * lastBlock (actualSix x d n S hS hAb pos anchor hn Q hR i z w b) j)) =
      8 * ((1/(8 * Real.pi^2)) * (quarterCurvatureSix x d n S hS hAb pos anchor hn Q hR i z w)) := by
  rw [quarter_six x d n S hS hAb pos anchor hn Q hR i z w b]
  field_simp [Real.pi_ne_zero]
  <;> ring

#print axioms quarterPair_sum
#print axioms actualSix
#print axioms quarter_six
#print axioms actual_eight
end Knot036.Gaussian
end
