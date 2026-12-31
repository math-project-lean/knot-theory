import KnotHolonomy.Dots.Development.FlatCorrespondence.LocalFrames
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# A genuine topological principal-fiber bundle from a representation

The atlas is constructed from actual path frames on simply connected open sets.
The native FiberBundleCore supplies its topology and local trivializations.
Its total-space topology is not declared to be the product topology.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology Bundle Filter
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- Geometric input only: actual simply connected open sets covering the base.
No transport, transition functions, connection, or flatness is an input field. -/
structure SimplyConnectedOpenCover (X : Type*) [TopologicalSpace X] (ι : Type*) where
  baseSet : ι → Set X
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  simplyConnected : ∀ i, IsSimplyConnected (baseSet i)
  indexAt : X → ι
  mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x)

variable {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  {G : Type*} [Group G] (ρ : FundamentalGroup X b →* G)

/-- Representation-valued transitions, constructed from actual local path frames. -/
def representationTransition (i j : ι) (x : X) : G :=
  ρ (frameChangeLoop (localFrameAt p (C.simplyConnected i) x)
    (localFrameAt p (C.simplyConnected j) x))

@[simp] theorem representationTransition_self (i : ι) (x : X) :
    representationTransition C p ρ i i x = 1 := by
  unfold representationTransition
  rw [frameChangeLoop_self, map_one]

theorem representationTransition_comp (i j k : ι) (x : X) :
    representationTransition C p ρ j k x * representationTransition C p ρ i j x =
      representationTransition C p ρ i k x := by
  simp only [representationTransition, ← map_mul, frameChangeLoop_comp]

/-- The full G-valued transition is locally constant on the actual overlap. -/
theorem representationTransition_locallyConstant [LocallyPathConnectedSpace X] (i j : ι) :
    IsLocallyConstant (fun x : ↥(C.baseSet i ∩ C.baseSet j) =>
      representationTransition C p ρ i j x.val) :=
  (frameChangeLoop_locallyConstant p (C.simplyConnected i) (C.simplyConnected j)
    (C.isOpen_baseSet i) (C.isOpen_baseSet j)).comp ρ

/-- The full representation-valued transition has a constant germ in the actual base. -/
theorem representationTransition_eventually_eq [LocallyPathConnectedSpace X]
    (i j : ι) {x : X} (hx : x ∈ C.baseSet i ∩ C.baseSet j) :
    ∀ᶠ y in 𝓝 x, representationTransition C p ρ i j y =
      representationTransition C p ρ i j x :=
  (frameChangeLoop_eventually_eq p (C.simplyConnected i) (C.simplyConnected j)
    (C.isOpen_baseSet i) (C.isOpen_baseSet j) hx).mono (fun _ h => congrArg ρ h)

/-- Actual topological bundle, with transition functions acting by left multiplication.
The right principal G-action therefore survives unchanged in every local chart. -/
def representationBundleCore [LocallyPathConnectedSpace X]
    [TopologicalSpace G] [ContinuousMul G] : FiberBundleCore ι X G where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coordChange i j x u := representationTransition C p ρ i j x * u
  coordChange_self i x _ u := by rw [representationTransition_self, one_mul]
  continuousOn_coordChange i j := by
    have hc : ContinuousOn (representationTransition C p ρ i j)
        (C.baseSet i ∩ C.baseSet j) :=
      continuousOn_iff_continuous_domRestrict.mpr
        (representationTransition_locallyConstant C p ρ i j).continuous
    exact (hc.comp continuous_fst.continuousOn (fun _ h => h.1)).mul
      continuous_snd.continuousOn
  coordChange_comp i j k x _ u := by
    rw [← mul_assoc, representationTransition_comp]

/-- The full principal right action on the constructed native total-space carrier. -/
def bundleRight [LocallyPathConnectedSpace X] [TopologicalSpace G] [ContinuousMul G]
    (e : (representationBundleCore C p ρ).TotalSpace) (g : G) :
    (representationBundleCore C p ρ).TotalSpace := ⟨e.proj, (show G from e.snd) * g⟩

@[simp] theorem bundleRight_one [LocallyPathConnectedSpace X]
    [TopologicalSpace G] [ContinuousMul G]
    (e : (representationBundleCore C p ρ).TotalSpace) : bundleRight C p ρ e 1 = e := by
  cases e
  simp [bundleRight]

theorem bundleRight_mul [LocallyPathConnectedSpace X]
    [TopologicalSpace G] [ContinuousMul G]
    (e : (representationBundleCore C p ρ).TotalSpace) (g h : G) :
    bundleRight C p ρ (bundleRight C p ρ e g) h = bundleRight C p ρ e (g * h) := by
  simp [bundleRight, mul_assoc]

/-- The native chart of the constructed bundle intertwines the actual right action. -/
theorem representationBundle_localTriv_right [LocallyPathConnectedSpace X]
    [TopologicalSpace G] [ContinuousMul G] (i : ι)
    (e : (representationBundleCore C p ρ).TotalSpace) (g : G) :
    ((representationBundleCore C p ρ).localTriv i (bundleRight C p ρ e g)).2 =
      ((representationBundleCore C p ρ).localTriv i e).2 * g := by
  change representationTransition C p ρ (C.indexAt e.proj) i e.proj * ((show G from e.snd) * g) =
    (representationTransition C p ρ (C.indexAt e.proj) i e.proj * (show G from e.snd)) * g
  exact (mul_assoc _ _ _).symm

end KnotHolonomy.Dots.Development.FlatCorrespondence
