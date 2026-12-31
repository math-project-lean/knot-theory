import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveTorsor
import Mathlib.Topology.Homotopy.Lifting

/-!
# Actual monodromy coordinates for native discrete-fiber bundles

These are native covering lifts and native path-class monodromy, not transition
products chosen from a subdivision. The tagged fiber is kept separate from its
ordinary normed realization.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology Bundle Filter unitInterval Function
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {X F ι : Type*} [TopologicalSpace X]
  (A : FiberBundleCore ι X (DiscretePrimitiveFiber F))

/-- The actual covering structure supplied by the native discrete-fiber theorem. -/
def discreteBundleCovering : IsCoveringMap A.proj := FiberBundle.isCoveringMap

/-- Read the distinguished coordinate of an actual total-space point. -/
def discreteBundleValue (e : A.TotalSpace) : F :=
  (show DiscretePrimitiveFiber F from e.snd).value

/-- The actual point of a fiber with the specified distinguished coordinate. -/
def discreteFiberPoint (x : X) (v : F) : A.proj ⁻¹' {x} :=
  ⟨⟨x, ⟨v⟩⟩, rfl⟩

@[simp] theorem discreteBundleValue_fiberPoint (x : X) (v : F) :
    discreteBundleValue A (discreteFiberPoint A x v).val = v := rfl

/-- Every actual fiber point is recovered with its actual basepoint proof. -/
theorem discreteFiberPoint_value {x : X} (e : A.proj ⁻¹' {x}) :
    discreteFiberPoint A x (discreteBundleValue A e.val) = e := by
  rcases e with ⟨⟨y, v⟩, hy⟩
  change y = x at hy
  subst x
  cases v
  rfl

/-- Genuine native covering lift of an actual continuous path. -/
def discretePathLift {a z : X} (γ : Path a z) (v : F) : C(I, A.TotalSpace) :=
  (discreteBundleCovering A).liftPath γ (discreteFiberPoint A a v).val γ.source

@[simp] theorem discretePathLift_zero {a z : X} (γ : Path a z) (v : F) :
    discretePathLift A γ v 0 = (discreteFiberPoint A a v).val :=
  (discreteBundleCovering A).liftPath_zero γ _ γ.source

@[simp] theorem discretePathLift_projection {a z : X} (γ : Path a z) (v : F) (t : I) :
    (discretePathLift A γ v t).proj = γ t :=
  congrFun ((discreteBundleCovering A).liftPath_lifts γ _ γ.source) t

/-- Every continuous curve in an actual discrete-fiber bundle has locally constant
fiber coordinates in any actual chart containing its current basepoint. -/
theorem discreteCurve_local_germ {Y : Type*} [TopologicalSpace Y] (f : Y → A.TotalSpace)
    (hf : Continuous f) (y : Y) (i : ι) (hy : (f y).proj ∈ A.baseSet i) :
    ∀ᶠ z in 𝓝 y, (A.localTriv i (f z)).2 = (A.localTriv i (f y)).2 := by
  have he : ContinuousAt (A.localTriv i) (f y) :=
    (A.localTriv i).continuousOn.continuousAt ((A.localTriv i).open_source.mem_nhds hy)
  have hcomp : ContinuousAt (fun z : Y => A.localTriv i (f z)) y :=
    he.comp (f := f) hf.continuousAt
  exact hcomp.snd.preimage_mem_nhds
    ((isOpen_discrete {(A.localTriv i (f y)).2}).mem_nhds rfl)

/-- The converse continuity criterion uses actual base continuity and actual
locally constant chart coordinates. -/
theorem continuous_discreteCurve_of_local_germs {Y : Type*} [TopologicalSpace Y]
    (f : Y → A.TotalSpace) (hbase : Continuous (fun y => (f y).proj))
    (hlocal : ∀ y i, (f y).proj ∈ A.baseSet i →
      ∀ᶠ z in 𝓝 y, (A.localTriv i (f z)).2 = (A.localTriv i (f y)).2) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro y
  rw [FiberBundle.continuousAt_totalSpace (DiscretePrimitiveFiber F)]
  exact ⟨hbase.continuousAt,
    continuousAt_const.congr_of_eventuallyEq
      (hlocal y (A.indexAt (f y).proj) (A.mem_baseSet_at (f y).proj))⟩

/-- A genuine continuous lift with the given actual initial point equals the
native lift, by the native covering uniqueness theorem. -/
theorem discretePathLift_unique {a z : X} (γ : Path a z) (v : F) (s : I → A.TotalSpace)
    (hs : Continuous s) (hproj : ∀ t, (s t).proj = γ t)
    (hzero : s 0 = (discreteFiberPoint A a v).val) : s = discretePathLift A γ v :=
  ((discreteBundleCovering A).eq_liftPath_iff γ.source).mpr ⟨hs, funext hproj, hzero⟩

/-- Actual native path-class monodromy read in the actual distinguished fiber coordinates. -/
def discreteMonodromyValue {a z : X} (γ : Path.Homotopic.Quotient a z) (v : F) : F :=
  discreteBundleValue A ((discreteBundleCovering A).monodromy γ (discreteFiberPoint A a v)).val

@[simp] theorem discreteMonodromyValue_path {a z : X} (γ : Path a z) (v : F) :
    discreteMonodromyValue A (Path.Homotopic.Quotient.mk γ) v =
      discreteBundleValue A (discretePathLift A γ v 1) := rfl

@[simp] theorem discreteMonodromyValue_refl (x : X) (v : F) :
    discreteMonodromyValue A (Path.Homotopic.Quotient.refl x) v = v := by
  simp only [discreteMonodromyValue, IsCoveringMap.monodromy_refl, id_eq,
    discreteBundleValue_fiberPoint]

/-- Exact chronological composition of actual covering monodromy values. -/
theorem discreteMonodromyValue_trans {a y z : X}
    (γ : Path.Homotopic.Quotient a y) (η : Path.Homotopic.Quotient y z) (v : F) :
    discreteMonodromyValue A (γ.trans η) v =
      discreteMonodromyValue A η (discreteMonodromyValue A γ v) := by
  unfold discreteMonodromyValue
  rw [IsCoveringMap.monodromy_trans_apply]
  exact congrArg
    (fun e : A.proj ⁻¹' {y} => discreteBundleValue A ((discreteBundleCovering A).monodromy η e).val)
    (discreteFiberPoint_value A ((discreteBundleCovering A).monodromy γ (discreteFiberPoint A a v))).symm

end KnotHolonomy.Dots.Development.FlatCorrespondence
