import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveLinearTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.AdjointBundle
import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelPathLift

/-!
# Actual linear-cover transport equals the adjoint of full SU2 transport

A curve in the discrete linear bundle is constructed from the already proved
principal SU2 lift. Its actual local coordinates are locally constant, giving
continuity in the discrete bundle topology. Native covering uniqueness then
identifies its monodromy with the adjoint of the original full-group transport.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup X b →* SU2)

/-- The actual linear transitions are locally constant on their actual overlaps. -/
theorem adjointBundleCore_locallyConstant (i j : ι) :
    IsLocallyConstant (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩
      (adjointBundleCore C p ρ).baseSet j) => (adjointBundleCore C p ρ).coordChange i j x.val) :=
  (representationTransition_locallyConstant C p ρ i j).comp
    (fun U : SU2 => (adjointLinear U).toContinuousLinearMap)

/-- A native discrete linear bundle with the actual adjoint transition maps. -/
def adjointDiscreteBundleCore : FiberBundleCore ι X (DiscretePrimitiveFiber su2) :=
  linearDiscreteBundleCore (adjointBundleCore C p ρ) (adjointBundleCore_locallyConstant C p ρ)

/-- An actual discrete-bundle curve induced from full principal SU2 transport. -/
def adjointDiscretePathCurve {a z : X} (γ : Path a z) (v : su2) (t : I) :
    (adjointDiscreteBundleCore C p ρ).TotalSpace :=
  ⟨γ t, ⟨adjointLinear (show SU2 from (bundlePathLift C p ρ γ (1 : SU2) t).snd) v⟩⟩

/-- Its actual local coordinate is the adjoint of the full principal local coordinate. -/
theorem adjointDiscretePathCurve_chart {a z : X} (γ : Path a z) (v : su2) (i : ι) (t : I) :
    (((adjointDiscreteBundleCore C p ρ).localTriv i
      (adjointDiscretePathCurve C p ρ γ v t)).2).value =
      adjointLinear (((representationBundleCore C p ρ).localTriv i
        (bundlePathLift C p ρ γ (1 : SU2) t)).2) v := by
  change adjointLinear (representationTransition C p ρ (C.indexAt (γ t)) i (γ t))
      (adjointLinear (show SU2 from (bundlePathLift C p ρ γ (1 : SU2) t).snd) v) -
      (0 - adjointLinear (representationTransition C p ρ (C.indexAt (γ t)) i (γ t)) 0) = _
  rw [map_zero, sub_self, sub_zero]
  change adjointLinear (representationTransition C p ρ (C.indexAt (γ t)) i (γ t))
    (adjointLinear (show SU2 from (bundlePathLift C p ρ γ (1 : SU2) t).snd) v) =
    adjointLinear (representationTransition C p ρ (C.indexAt (γ t)) i (γ t) *
      (show SU2 from (bundlePathLift C p ρ γ (1 : SU2) t).snd)) v
  rw [adjointLinear_mul]
  rfl

/-- Actual continuity follows from principal local constancy, without any
continuity claim for the distinguished global path frame. -/
theorem adjointDiscretePathCurve_continuous {a z : X} (γ : Path a z) (v : su2) :
    Continuous (adjointDiscretePathCurve C p ρ γ v) := by
  apply continuous_discreteCurve_of_local_germs (adjointDiscreteBundleCore C p ρ)
    (adjointDiscretePathCurve C p ρ γ v)
  · exact γ.continuous
  · intro t i ht
    filter_upwards [bundlePathLift_locally_parallel C p ρ γ (1 : SU2) t i ht] with s hs
    apply DiscretePrimitiveFiber.ext
    rw [adjointDiscretePathCurve_chart, adjointDiscretePathCurve_chart, hs]

/-- Native uniqueness identifies the curve with the genuine discrete covering lift. -/
theorem adjointDiscretePathCurve_eq_lift {a z : X} (γ : Path a z) (v : su2) :
    adjointDiscretePathCurve C p ρ γ v = discretePathLift (adjointDiscreteBundleCore C p ρ) γ v := by
  apply discretePathLift_unique (adjointDiscreteBundleCore C p ρ) γ v
  · exact adjointDiscretePathCurve_continuous C p ρ γ v
  · intro t; rfl
  · have h0 : (show SU2 from (bundlePathLift C p ρ γ (1 : SU2) 0).snd) = 1 :=
      congrArg (fun e : (representationBundleCore C p ρ).TotalSpace => (show SU2 from e.snd))
        (bundlePathLift_zero C p ρ γ (1 : SU2))
    change (⟨γ 0, ⟨adjointLinear (show SU2 from (bundlePathLift C p ρ γ (1 : SU2) 0).snd) v⟩⟩ :
      (adjointDiscreteBundleCore C p ρ).TotalSpace) = ⟨a, ⟨v⟩⟩
    rw [h0, adjointLinear_one]
    exact TotalSpace.ext γ.source (heq_of_eq rfl)

/-- Endpoint transport is insensitive to native endpoint casts, with the same
actual distinguished path frame. -/
theorem representationTransport_cast {a z a' z' : X} (γ : Path.Homotopic.Quotient a z)
    (ha : a' = a) (hz : z' = z) :
    representationTransport ρ (bundlePathFrame C p) (γ.cast ha hz) =
      representationTransport ρ (bundlePathFrame C p) γ := by
  subst a'; subst z'
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- The linear-cover monodromy is derived from actual full SU2 path-class transport. -/
theorem adjointDiscreteMonodromy {a z : X} (γ : Path.Homotopic.Quotient a z) (v : su2) :
    discreteMonodromyValue (adjointDiscreteBundleCore C p ρ) γ v =
      adjointLinear (representationTransport ρ (bundlePathFrame C p) γ) v := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  rw [discreteMonodromyValue_path, ← adjointDiscretePathCurve_eq_lift]
  change adjointLinear (representationTransport ρ (bundlePathFrame C p)
    (Path.Homotopic.Quotient.mk (γ.subpath 0 1)) * 1) v = _
  rw [mul_one, Path.subpath_zero_one, Path.Homotopic.Quotient.mk_cast,
    representationTransport_cast]

end KnotHolonomy.Dots.Development.FlatCorrespondence
