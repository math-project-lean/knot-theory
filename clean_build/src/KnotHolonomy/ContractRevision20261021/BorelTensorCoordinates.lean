import KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
import KnotHolonomy.ContractRevision20261020.NativeSmoothWeakTests
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
E21: countably selected coordinates for the SAME actual tangent and coefficient
bundle.  Both local trivializations are covered together before choosing the
least covering index.  The Borel membership partition is proved, not assumed.

This module does not identify the old bad-selector Lp carrier with the new one,
and does not assert a Fredholm or index theorem.  No Raw object is restricted.
The only smoothness premise below is the existing actual SmoothTensor property.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.BorelTensorCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- Every patch is the actual intersection of a tangent chart and the actual
coefficient-bundle trivialization. No independently assigned coordinate array. -/
structure CountableJointCover where
  anchor : ℕ → M
  covers : ∀ x : M, ∃ k, x ∈ nativeTensorChartBase (n := n) F (V := V) (anchor k)

/-- Supply a joint cover from the existing smooth bundle on a second-countable
base. Nonemptiness is needed only for an ℕ-indexed family of anchor points. -/
theorem countableJointCover_exists [SecondCountableTopology M] [Nonempty M] :
    Nonempty (CountableJointCover (n := n) F (V := V)) := by
  classical
  obtain ⟨a, ha⟩ := isLindelof_univ.indexed_countable_subcover
    (fun q : M => nativeTensorChartBase (n := n) F (V := V) q)
    (fun q => nativeTensorChartBase_isOpen (n := n) F q)
    (by
      intro q _
      exact mem_iUnion.mpr ⟨q, nativeTensorChartBase_self (n := n) F q⟩)
  exact ⟨⟨a, fun x => mem_iUnion.mp (ha (mem_univ x))⟩⟩

def selectedIndex (C : CountableJointCover (n := n) F (V := V)) (x : M) : ℕ := by
  classical
  exact Nat.find (C.covers x)

def selectedAnchor (C : CountableJointCover (n := n) F (V := V)) (x : M) : M :=
  C.anchor (selectedIndex F C x)

theorem selectedAnchor_mem (C : CountableJointCover (n := n) F (V := V)) (x : M) :
    x ∈ nativeTensorChartBase (n := n) F (V := V) (selectedAnchor F C x) := by
  classical
  exact Nat.find_spec (C.covers x)

section Measurable
variable [MeasurableSpace M] [OpensMeasurableSpace M]

theorem selectedIndex_measurable (C : CountableJointCover (n := n) F (V := V)) :
    Measurable (selectedIndex F C) := by
  classical
  exact measurable_find C.covers
    (fun k => (nativeTensorChartBase_isOpen (n := n) F (C.anchor k)).measurableSet)

/-- The actual membership partition, stronger than merely a countable atlas
or measurable orientation sign. -/
theorem selectedIndex_fiber_measurable
    (C : CountableJointCover (n := n) F (V := V)) (k : ℕ) :
    MeasurableSet {x | selectedIndex F C x = k} :=
  (selectedIndex_measurable F C) (measurableSet_singleton k)

/-- Glue fixed-patch continuous quantities using the proved Borel selection. -/
theorem selectedLocal_measurable
    (C : CountableJointCover (n := n) F (V := V))
    (f : ℕ → M → ℝ)
    (hf : ∀ k, ContinuousOn (f k)
      (nativeTensorChartBase (n := n) F (V := V) (C.anchor k))) :
    Measurable (fun x => f (selectedIndex F C x) x) := by
  classical
  let g : ℕ → M → ℝ := fun k =>
    (nativeTensorChartBase (n := n) F (V := V) (C.anchor k)).piecewise
      (f k) (fun _ => 0)
  have hg : ∀ k, Measurable (g k) := by
    intro k
    exact (hf k).measurable_piecewise continuousOn_const
      (nativeTensorChartBase_isOpen (n := n) F (C.anchor k)).measurableSet
  have h := Measurable.find hg
    (fun k => (nativeTensorChartBase_isOpen (n := n) F (C.anchor k)).measurableSet)
    C.covers
  have he : (fun x => f (selectedIndex F C x) x) =
      (fun x => g (Nat.find (C.covers x)) x) := by
    funext x
    exact (Set.piecewise_eq_of_mem _ _ _ (Nat.find_spec (C.covers x))).symm
  rwa [he]

variable {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- The coordinates are computed from the original tensor and the original
fixed tangent/fiber chart at the selected anchor. -/
def selectedCoefficient {p : ℕ}
    (C : CountableJointCover (n := n) F (V := V))
    (T : Tensor (n := n) (V := V) p) (index : Fin p → Fin n) (out : Fin r)
    (x : M) : ℝ :=
  tensorCoefficient F b T (selectedAnchor F C x) index out
    (extChartAt (𝓡 n) (selectedAnchor F C x) x)

/-- Coefficient measurability follows from the existing geometric smoothness
condition. It is not introduced as an admission hypothesis. -/
theorem selectedCoefficient_measurable {p : ℕ}
    (C : CountableJointCover (n := n) F (V := V))
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (index : Fin p → Fin n) (out : Fin r) :
    Measurable (selectedCoefficient F b C T index out) := by
  refine selectedLocal_measurable F C
    (fun k x => tensorCoefficient F b T (C.anchor k) index out
      (extChartAt (𝓡 n) (C.anchor k) x)) ?_
  intro k
  exact (nativeSmoothTensorCoefficient_contDiffOn F b T hT (C.anchor k) index out).continuousOn.comp
    ((continuousOn_extChartAt (C.anchor k)).mono (fun x hx => hx.1))
    (fun x hx => nativeTensorChartBase_chart_mem (n := n) F (C.anchor k) x hx)

/-- Exact agreement with the coordinate map on the original dependent fibers;
this prevents replacing a physical tensor by a free coefficient field. -/
theorem selectedCoefficient_eq_actual {p : ℕ}
    (C : CountableJointCover (n := n) F (V := V))
    (T : Tensor (n := n) (V := V) p) (index : Fin p → Fin n) (out : Fin r)
    (x : M) :
    selectedCoefficient F b C T index out x =
      b.repr (nativeFixedChartModelTensor F (selectedAnchor F C x) T x
        (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j))) out := by
  have hx := selectedAnchor_mem F C x
  have h := nativeFixedChartModelTensor_scalarCoefficient F b (selectedAnchor F C x) T
    (extChartAt (𝓡 n) (selectedAnchor F C x) x)
    (nativeTensorChartBase_chart_mem (n := n) F (selectedAnchor F C x) x hx) index out
  rw [(extChartAt (𝓡 n) (selectedAnchor F C x)).left_inv hx.1] at h
  exact h.symm

end Measurable

section Canonical
variable [SecondCountableTopology M]

/-- A fixed joint cover, chosen only from the proved geometric existence.
This carries no analytic hypothesis and introduces no extra Raw field. -/
def canonicalCover [Nonempty M] : CountableJointCover (n := n) F (V := V) :=
  Classical.choice (countableJointCover_exists (n := n) F (V := V))

/-- At a physical point the base is automatically nonempty. Proof irrelevance
ensures this uses the same cover at every point, rather than an arbitrary new
cover depending on the point. The empty-base case needs no added assumption. -/
def canonicalAnchor (x : M) : M := by
  letI : Nonempty M := ⟨x⟩
  exact selectedAnchor F (canonicalCover (n := n) F (V := V)) x

theorem canonicalAnchor_mem (x : M) :
    x ∈ nativeTensorChartBase (n := n) F (V := V)
      (canonicalAnchor (n := n) F (V := V) x) := by
  letI : Nonempty M := ⟨x⟩
  exact selectedAnchor_mem F (canonicalCover (n := n) F (V := V)) x

variable [MeasurableSpace M] [OpensMeasurableSpace M]

/-- Canonical gluing for all bases, including the empty base. Only continuity
on each actual fixed joint patch is required. -/
theorem canonicalLocal_measurable (f : M → M → ℝ)
    (hf : ∀ a, ContinuousOn (f a)
      (nativeTensorChartBase (n := n) F (V := V) a)) :
    Measurable (fun x => f (canonicalAnchor (n := n) F (V := V) x) x) := by
  classical
  by_cases hM : Nonempty M
  · letI : Nonempty M := hM
    simpa only [canonicalAnchor, selectedAnchor] using
      (selectedLocal_measurable F (canonicalCover (n := n) F (V := V))
        (fun k => f ((canonicalCover (n := n) F (V := V)).anchor k))
        (fun k => hf ((canonicalCover (n := n) F (V := V)).anchor k)))
  · intro s hs
    have he : (fun x => f (canonicalAnchor (n := n) F (V := V) x) x) ⁻¹' s = ∅ := by
      ext x
      exact (hM ⟨x⟩).elim
    rw [he]
    exact MeasurableSet.empty

variable {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

def canonicalCoefficient {p : ℕ} (T : Tensor (n := n) (V := V) p)
    (index : Fin p → Fin n) (out : Fin r) (x : M) : ℝ :=
  tensorCoefficient F b T (canonicalAnchor (n := n) F (V := V) x) index out
    (extChartAt (𝓡 n) (canonicalAnchor (n := n) F (V := V) x) x)

theorem canonicalCoefficient_measurable {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (hT : SmoothTensor F T)
    (index : Fin p → Fin n) (out : Fin r) :
    Measurable (canonicalCoefficient F b T index out) := by
  refine canonicalLocal_measurable (n := n) F (V := V)
    (fun a x => tensorCoefficient F b T a index out (extChartAt (𝓡 n) a x)) ?_
  intro a
  exact (nativeSmoothTensorCoefficient_contDiffOn F b T hT a index out).continuousOn.comp
    ((continuousOn_extChartAt a).mono (fun x hx => hx.1))
    (fun x hx => nativeTensorChartBase_chart_mem (n := n) F a x hx)

end Canonical

#print axioms countableJointCover_exists
#print axioms selectedIndex_measurable
#print axioms selectedIndex_fiber_measurable
#print axioms selectedCoefficient_measurable
#print axioms selectedCoefficient_eq_actual
#print axioms canonicalAnchor_mem
#print axioms canonicalCoefficient_measurable

end KnotHolonomy.ContractRevision20261021.BorelTensorCoordinates
