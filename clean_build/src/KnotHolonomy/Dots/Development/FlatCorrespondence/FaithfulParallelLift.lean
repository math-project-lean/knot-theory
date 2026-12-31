import KnotHolonomy.Dots.Development.FlatCorrespondence.FundamentalBundle
import KnotHolonomy.Dots.Development.FlatCorrespondence.LocalParallelSections
import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelPathLift

/-!
# Constructed full-SU2 path transport has actual native parallel local extensions

The faithful associated lift is constructed from the full principal path lift.
Near every path time it is the restriction of an explicit smooth section whose
actual native covariant derivative vanishes on the actual open chart. This is a
proved local analytic compatibility result, not an assumed holonomy certificate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter unitInterval
open KnotHolonomy.Analysis.SU2BoundaryPlane
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup X b →* SU2) {a z : X}

/-- Lift an actual native path to the faithful associated native vector bundle. -/
def fundamentalPathLift (γ : Path a z)
    (u : (representationBundleCore C p ρ).Fiber (γ 0)) (v : FundamentalFiber) (t : I) :
    (fundamentalBundleCore C p ρ).TotalSpace :=
  ⟨γ t, fundamentalAction (show SU2 from (bundlePathLift C p ρ γ u t).snd) v⟩

/-- The actual local coordinate of the associated lift is the faithful action
of the full-group local coordinate of its principal lift. -/
theorem fundamentalPathLift_local_coordinate (γ : Path a z)
    (u : (representationBundleCore C p ρ).Fiber (γ 0)) (v : FundamentalFiber) (i : ι) (t : I) :
    ((fundamentalBundleCore C p ρ).localTriv i (fundamentalPathLift C p ρ γ u v t)).2 =
      fundamentalAction (((representationBundleCore C p ρ).localTriv i
        (bundlePathLift C p ρ γ u t)).2) v := by
  exact (fundamentalAction_mul _ _ _).symm

/-- The faithful associated lift has genuine local constant coordinates. -/
theorem fundamentalPathLift_locally_parallel (γ : Path a z)
    (u : (representationBundleCore C p ρ).Fiber (γ 0)) (v : FundamentalFiber) (t : I) (i : ι)
    (ht : γ t ∈ C.baseSet i) :
    ∀ᶠ s in 𝓝 t,
      ((fundamentalBundleCore C p ρ).localTriv i (fundamentalPathLift C p ρ γ u v s)).2 =
      ((fundamentalBundleCore C p ρ).localTriv i (fundamentalPathLift C p ρ γ u v t)).2 := by
  filter_upwards [bundlePathLift_locally_parallel C p ρ γ u t i ht] with s hs
  simp only [fundamentalPathLift_local_coordinate, hs]

/-- The faithful associated lift is continuous in its native nontrivial-bundle topology. -/
theorem fundamentalPathLift_continuous (γ : Path a z)
    (u : (representationBundleCore C p ρ).Fiber (γ 0)) (v : FundamentalFiber) :
    Continuous (fundamentalPathLift C p ρ γ u v) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [FiberBundle.continuousAt_totalSpace FundamentalFiber]
  constructor
  · exact γ.continuous.continuousAt
  · change ContinuousAt (fun s => ((fundamentalBundleCore C p ρ).localTriv
      (C.indexAt (γ t)) (fundamentalPathLift C p ρ γ u v s)).2) t
    exact continuousAt_const.congr_of_eventuallyEq
      (fundamentalPathLift_locally_parallel C p ρ γ u v t (C.indexAt (γ t))
        (C.mem_baseSet_at (γ t)))

section NativeCompatibility
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H X]
  (J : ModelWithCorners ℝ E H) [IsManifold J ∞ X]

attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- Near every time, the actual lift is the restriction of an actual smooth
local section, parallel for the constructed native connection. -/
theorem fundamentalPathLift_native_parallel_extension (γ : Path a z)
    (u : (representationBundleCore C p ρ).Fiber (γ 0)) (v : FundamentalFiber) (t : I) (i : ι)
    (ht : γ t ∈ C.baseSet i) :
    ∃ sectionField : (x : X) → (fundamentalBundleCore C p ρ).Fiber x,
      (∀ x ∈ C.baseSet i,
        ContMDiffAt J (J.prod 𝓘(ℝ, FundamentalFiber)) ∞
          (fun y => (⟨y, sectionField y⟩ : (fundamentalBundleCore C p ρ).TotalSpace)) x ∧
        fundamentalBundleConnection C p ρ J sectionField x = 0) ∧
      ∀ᶠ s in 𝓝 t, fundamentalPathLift C p ρ γ u v s =
        (⟨γ s, sectionField (γ s)⟩ : (fundamentalBundleCore C p ρ).TotalSpace) := by
  let Z := fundamentalBundleCore C p ρ
  let w : FundamentalFiber := (Z.localTriv i (fundamentalPathLift C p ρ γ u v t)).2
  refine ⟨localParallelSection Z i w, ?_, ?_⟩
  · intro x hx
    exact ⟨localParallelSection_contMDiffAt J Z i w hx,
      coreChartConnection_localParallelSection J Z
        (fun k l _ hkl => fundamentalBundleCore_eventually_eq C p ρ k l hkl) i w hx⟩
  · filter_upwards [fundamentalPathLift_locally_parallel C p ρ γ u v t i ht,
      γ.continuous.continuousAt.preimage_mem_nhds ((C.isOpen_baseSet i).mem_nhds ht)] with s hs hsU
    apply (Z.localTriv i).toOpenPartialHomeomorph.injOn
      (by exact hsU) (by exact hsU)
    apply Prod.ext
    · rfl
    · exact hs.trans (sectionCoordinate_localParallelSection Z i w hsU).symm

end NativeCompatibility
end KnotHolonomy.Dots.Development.FlatCorrespondence
