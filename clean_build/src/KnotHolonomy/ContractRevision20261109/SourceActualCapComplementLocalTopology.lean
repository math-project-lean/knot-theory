import KnotHolonomy.ContractRevision20261109.SourceActualSeifertCap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
The SAME actual closed-ball cap complement has arbitrarily small convex
model neighborhoods, including boundary points. Their contractibility and
simple connectivity are supplied directly. No global path connectedness,
character, or covering construction is an input or conclusion here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Function Filter Topology Metric
open scoped Topology

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapComplementLocalTopology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap
open SeifertRadialPushIn (ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capComplementBallModel (q : SourceCapComplement x d) (r : ℝ) : Set E4 :=
  closedBall 0 1 ∩ ball (q.val:E4) r

theorem capComplementBallModel_convex (q : SourceCapComplement x d) (r : ℝ) :
    Convex ℝ (capComplementBallModel x d q r) :=
  (convex_closedBall 0 1).inter (convex_ball (q.val:E4) r)

def capComplementBallHomeomorph (q : SourceCapComplement x d) (r : ℝ)
    (havoid : ball (q.val:E4) r ⊆ (sourceCapDivisor x d)ᶜ) :
    (ball q r) ≃ₜ (capComplementBallModel x d q r) where
  toFun z := ⟨(z.val.val:E4),⟨z.val.val.property,z.property⟩⟩
  invFun z := ⟨⟨⟨z.val,z.property.1⟩,havoid z.property.2⟩,z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _

theorem capComplementBall_contractible (q : SourceCapComplement x d) (r : ℝ) (hr : 0<r)
    (havoid : ball (q.val:E4) r ⊆ (sourceCapDivisor x d)ᶜ) :
    ContractibleSpace (ball q r) := by
  have hne : (capComplementBallModel x d q r).Nonempty :=
    ⟨(q.val:E4),q.val.property,by simpa only [mem_ball,dist_self] using hr⟩
  letI : ContractibleSpace (capComplementBallModel x d q r) :=
    (capComplementBallModel_convex x d q r).contractibleSpace hne
  exact (capComplementBallHomeomorph x d q r havoid).contractibleSpace_iff.mpr inferInstance

theorem capComplementBall_simplyConnected (q : SourceCapComplement x d) (r : ℝ) (hr : 0<r)
    (havoid : ball (q.val:E4) r ⊆ (sourceCapDivisor x d)ᶜ) :
    SimplyConnectedSpace (ball q r) := by
  letI := capComplementBall_contractible x d q r hr havoid
  infer_instance

/-- Every prescribed neighborhood receives an internally chosen smaller
actual metric ball whose full ambient ball avoids the WHOLE cap divisor. -/
theorem exists_capComplement_contractible_ball (q : SourceCapComplement x d)
    (U : Set (SourceCapComplement x d)) (hU : U∈𝓝 q) :
    ∃ r : ℝ, 0<r ∧ ball (q.val:E4) r ⊆ (sourceCapDivisor x d)ᶜ ∧
      ball q r⊆U ∧ ContractibleSpace (ball q r) ∧ SimplyConnectedSpace (ball q r) := by
  have hcap : (sourceCapDivisor x d)ᶜ∈𝓝 (q.val:E4) :=
    (sourceCapDivisor_closed x d).isOpen_compl.mem_nhds q.property
  obtain ⟨a,ha,hacap⟩ := Metric.mem_nhds_iff.mp hcap
  obtain ⟨b,hb,hbU⟩ := Metric.mem_nhds_iff.mp hU
  let r := min a b
  have hr : 0<r := lt_min ha hb
  have havoid : ball (q.val:E4) r⊆(sourceCapDivisor x d)ᶜ :=
    (ball_subset_ball (min_le_left a b)).trans hacap
  exact ⟨r,hr,havoid,(ball_subset_ball (min_le_right a b)).trans hbU,
    capComplementBall_contractible x d q r hr havoid,
    capComplementBall_simplyConnected x d q r hr havoid⟩

theorem sourceCapComplement_locallyPathConnected :
    LocallyPathConnectedSpace (SourceCapComplement x d) := by
  constructor
  intro q
  rw [Filter.hasBasis_self]
  intro U hU
  obtain ⟨r,hr,havoid,hrU,hct,hsc⟩ := exists_capComplement_contractible_ball x d q U hU
  have hpc : IsPathConnected (ball q r) :=
    (show IsSimplyConnected (ball q r) from hsc).isPathConnected
  exact ⟨ball q r,ball_mem_nhds q hr,hpc,hrU⟩

/-- Concrete semilocal simple connectivity: even an arbitrary requested
neighborhood contains an OPEN, simply connected actual neighborhood. -/
theorem sourceCapComplement_simplyConnected_neighborhood (q : SourceCapComplement x d)
    (U : Set (SourceCapComplement x d)) (hU : U∈𝓝 q) :
    ∃ V : Set (SourceCapComplement x d), IsOpen V ∧ q∈V ∧ V⊆U ∧ SimplyConnectedSpace V := by
  obtain ⟨r,hr,-,hrU,-,hsc⟩ := exists_capComplement_contractible_ball x d q U hU
  exact ⟨ball q r,isOpen_ball,mem_ball_self hr,hrU,hsc⟩

#print axioms capComplementBall_contractible
#print axioms sourceCapComplement_locallyPathConnected
#print axioms sourceCapComplement_simplyConnected_neighborhood
end KnotHolonomy.ContractRevision20261109.SourceActualCapComplementLocalTopology
