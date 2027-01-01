import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetEnergy
import KnotHolonomy.ContractRevision20261125.P003.BoundaryPhysicalProjection
import KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalBounds

/-! All original ordered derivative energies are globally bounded as a
consequence of smooth extension on the actual full-axis atlas and compactness
of the original coarse sphere. No estimate is part of the core definition.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetBounds
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open BoundaryI01Atlas BoundaryActualAtlas BoundaryActualCore BoundaryActualChartSelection
open BoundaryActualMixedColour BoundaryActualJetFamilies BoundaryActualJetEnergy
open BoundaryPhysicalProjection BoundaryLocalBounds
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

theorem scalarEnergy_readback (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ)
    (i : (atlas S hS side).Chart) (x : E3) (hx : x ∈ (atlas S hS side).domain i)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (hproj : (atlas S hS side).projection i x = q.val) :
    scalarJetEnergy S hS side u k i x = scalarEnergy S hS side circle0 u k q := by
  cases i with
  | inl c =>
    have hr := full_preimage_regular S hS side c x hx q hproj
    have he := full_preimage_point S hS side c x hx q hproj
    exact (full_scalarEnergy S hS side circle0 u c k x hr).symm.trans
      (congrArg (scalarEnergy S hS side circle0 u k) he)
  | inr p =>
    have he := regular_preimage_point _ p q x hproj
    exact (regular_scalarEnergy S hS side circle0 u p k x hx).symm.trans
      (congrArg (scalarEnergy S hS side circle0 u k) he)

theorem covectorEnergy_readback (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ)
    (i : (atlas S hS side).Chart) (x : E3) (hx : x ∈ (atlas S hS side).domain i)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (hproj : (atlas S hS side).projection i x = q.val) :
    covectorJetEnergy S hS side u k i x = covectorEnergy S hS side circle0 u k q := by
  cases i with
  | inl c =>
    have hr := full_preimage_regular S hS side c x hx q hproj
    have he := full_preimage_point S hS side c x hx q hproj
    exact (full_covectorEnergy S hS side circle0 u c k x hr).symm.trans
      (congrArg (covectorEnergy S hS side circle0 u k) he)
  | inr p =>
    have he := regular_preimage_point _ p q x hproj
    exact (regular_covectorEnergy S hS side circle0 u p k x hx).symm.trans
      (congrArg (covectorEnergy S hS side circle0 u k) he)

theorem scalarEnergy_bounded (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ) :
    ∃ C : ℝ, ∀ q, ‖scalarEnergy S hS side circle0 u k q‖ ≤ C := by
  apply bounded_of_chart_readback (atlas S hS side) Subtype.val
    (scalarEnergy S hS side circle0 u k) (scalarJetEnergy S hS side u k)
  · intro i
    exact (scalarJetEnergy_smooth S hS side u k i).continuousOn
  · intro i x hx q he
    exact congrArg norm (scalarEnergy_readback S hS side circle0 u k i x hx q he)

theorem covectorEnergy_bounded (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ) :
    ∃ C : ℝ, ∀ q, ‖covectorEnergy S hS side circle0 u k q‖ ≤ C := by
  apply bounded_of_chart_readback (atlas S hS side) Subtype.val
    (covectorEnergy S hS side circle0 u k) (covectorJetEnergy S hS side u k)
  · intro i
    exact (covectorJetEnergy_smooth S hS side u k i).continuousOn
  · intro i x hx q he
    exact congrArg norm (covectorEnergy_readback S hS side circle0 u k i x hx q he)

/-- Elementary final conversion of an already proved bounded squared norm.
The concrete actual-core applications discharge both hypotheses below. -/
theorem memLp_of_bounded_energy {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → F) (E : X → ℝ) (hmeas : AEStronglyMeasurable f μ)
    (hread : ∀ q, ‖f q‖ ^ 2 = E q) (hbound : ∃ C : ℝ, ∀ q, ‖E q‖ ≤ C) :
    MemLp f 2 μ := by
  obtain ⟨C,hC⟩ := hbound
  apply MemLp.of_bound hmeas (max C 0 + 1)
  apply Eventually.of_forall
  intro q
  have he : ‖f q‖ ^ 2 ≤ C := (hread q).le.trans ((le_abs_self (E q)).trans (hC q))
  have hc : C ≤ max C 0 := le_max_left _ _
  have hz : 0 ≤ max C 0 := le_max_right _ _
  nlinarith [norm_nonneg (f q),sq_nonneg (‖f q‖-1)]

#print axioms scalarEnergy_bounded
#print axioms covectorEnergy_bounded
#print axioms memLp_of_bounded_energy
end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetBounds
