import KnotHolonomy.ContractRevision20261020.NativeReferenceCoverCurvature
import P026RetainedCurvatureAlgebra

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG32Original
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeCoverCoefficientCurvature NativeCoverCartanCalculus NativeReferenceCoverCurvature
open GG33AxisAlgebra

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The actual Cartan operator of precisely the original reference coefficients.
Its choice is already fixed by the original coverConnection witness. -/
def retainedOperator (p : Completion.Surface d) (z : Model 4) :=
  coverOperatorCurvature (referenceCoverCoefficients S hS p) z

/-- The same physical adjoint-model curvature recovered from that operator. -/
def retainedBilinear (p : Completion.Surface d) (z : Model 4) :=
  recoveredCoverBilinear (referenceCoverCoefficients S hS p) z

/-- Auxiliary lexicographic enumeration of the six alternating slots.
The canonical GG32 readout uses the inherited pairFirst/pairSecond order,
which is (01,02,03,23,31,12), and evaluates the actual tensor directly. -/
def alternatingSlot : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def retainedSix (p : Completion.Surface d) (z : Model 4) (j : Fin 6) : AdjointModel :=
  retainedBilinear S hS p z
    (EuclideanSpace.basisFun (Fin 4) ℝ (alternatingSlot j).1)
    (EuclideanSpace.basisFun (Fin 4) ℝ (alternatingSlot j).2)

theorem retainedBilinear_self (p : Completion.Surface d) (z v : Model 4) :
    retainedBilinear S hS p z v v = 0 :=
  actual_recovered_curvature_self (referenceCoverCoefficients S hS p) z v

theorem retainedBilinear_swap (p : Completion.Surface d) (z v w : Model 4) :
    retainedBilinear S hS p z w v = -retainedBilinear S hS p z v w :=
  actual_recovered_curvature_swap (referenceCoverCoefficients S hS p) z v w

theorem retainedOperator_smooth (p : Completion.Surface d) :
    ContDiffOn ℝ ∞ (retainedOperator S hS p)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart) :=
  coverOperatorCurvature_contDiffOn (referenceCoverCoefficients S hS p)
    (S.atlas.charts p).uniformizing_open (referenceCoverCoefficients_condition S hS p).1

/-- Full-source Cartan identification, including axis points. Smooth local
fields are tests of the already defined operator, not input geometric data. -/
theorem retained_commutator (p : Completion.Surface d)
    (f : Model 4 → AdjointModel)
    (hf : ContDiffOn ℝ ∞ f
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart))
    (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (v w : Model 4) :
    coverDirection (referenceCoverCoefficients S hS p)
        (coverDirection (referenceCoverCoefficients S hS p) f w) v z -
      coverDirection (referenceCoverCoefficients S hS p)
        (coverDirection (referenceCoverCoefficients S hS p) f v) w z =
      retainedOperator S hS p z v w (f z) :=
  coverDirection_Cartan_on (referenceCoverCoefficients S hS p) f
    (S.atlas.charts p).uniformizing_open hf
    (referenceCoverCoefficients_condition S hS p).1 z hz v w

/-- Characterization by the SAME original reference curvature whenever it is
read by a consumer. This theorem does not choose a solution or another Fref;
the construction of retainedOperator and retainedBilinear is independent of F. -/
theorem retained_same_physical_curvature
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (p : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (v w : Model 4) :
    retainedBilinear S hS p z.val v w =
      (S.atlas.charts p).fiberIsometry z
        (Fref (coverPoint nu (S.atlas.charts p).chart z)
          ![coverTangent nu (S.atlas.charts p).chart z v,
            coverTangent nu (S.atlas.charts p).chart z w]) := by
  have h := recoveredReferenceCoverTensor_eq S.bundle (S.atlas.charts p)
    S.adjoint S.reference S.nativeAdjoint (referenceCoverCoefficients S hS p)
    (referenceCoverCoefficients_condition S hS p) Fref hFref z ![v,w]
  convert h using 1
  · rfl
  · congr 2
    funext i
    fin_cases i <;> rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG32Original
