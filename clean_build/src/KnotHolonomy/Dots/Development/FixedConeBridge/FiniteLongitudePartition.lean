import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthSpatialChart
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.LocallyFinite

/-! A genuine finite smooth longitude partition and its actual source radial
products. Compactness of the original circle makes the active family finite.
The finite source scalar derivatives add to the derivative of the radial
factor, so the operator commutator is retained in the later graph assembly. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 300000
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open SphereIntegration

/-- The genuine open longitude arcs cover the actual smooth circle. -/
theorem nativeLongitudePartition_exists :
    ∃ rho : SmoothPartitionOfUnity Circle (𝓡 1) Circle,
      rho.IsSubordinate tubeLongitudeArc := by
  apply SmoothPartitionOfUnity.exists_isSubordinate (𝓡 1) isClosed_univ
    tubeLongitudeArc tubeLongitudeArc_isOpen
  intro s _
  exact mem_iUnion.mpr ⟨s,tubeLongitudeArc_self s⟩

/-- A partition chosen from the proved actual circle construction. -/
def nativeLongitudePartition : SmoothPartitionOfUnity Circle (𝓡 1) Circle :=
  nativeLongitudePartition_exists.choose

theorem nativeLongitudePartition_tsupport (c : Circle) :
    tsupport (nativeLongitudePartition c) ⊆ tubeLongitudeArc c :=
  nativeLongitudePartition_exists.choose_spec c

/-- Compactness converts the locally finite family into a genuine finite
set of nonempty topological supports. -/
def nativeLongitudePartitionIndices : Finset Circle :=
  nativeLongitudePartition.toPartitionOfUnity.locallyFinite_tsupport.finite_nonempty_of_compact.toFinset

theorem nativeLongitudePartitionIndices_mem (c : Circle) :
    c ∈ nativeLongitudePartitionIndices ↔ (tsupport (nativeLongitudePartition c)).Nonempty := by
  simp only [nativeLongitudePartitionIndices, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rfl

/-- A literal finite sum of the actual smooth functions is one everywhere. -/
theorem nativeLongitudePartition_sum (s : Circle) :
    ∑ c ∈ nativeLongitudePartitionIndices, nativeLongitudePartition c s = 1 := by
  classical
  have hs : support (fun c => nativeLongitudePartition c s) ⊆ nativeLongitudePartitionIndices := by
    intro c hc
    exact (nativeLongitudePartitionIndices_mem c).mpr ⟨s,subset_tsupport _ hc⟩
  calc
    _ = ∑ᶠ c, nativeLongitudePartition c s := (finsum_eq_sum_of_support_subset _ hs).symm
    _ = 1 := nativeLongitudePartition.sum_eq_one (mem_univ s)

theorem nativeLongitudePartition_nonneg (c s : Circle) :
    0 ≤ nativeLongitudePartition c s := nativeLongitudePartition.nonneg c s

theorem nativeLongitudePartition_le_one (c s : Circle) :
    nativeLongitudePartition c s ≤ 1 := nativeLongitudePartition.le_one c s

/-- Literal product of one longitude partition function and a normal scalar. -/
def nativeLongitudeRadialScalar (sigma : E2 → ℝ) (c : Circle) (x : Source) : ℝ :=
  nativeLongitudePartition c x.1 * sigma x.2

theorem nativeLongitudeRadialScalar_contMDiff (sigma : E2 → ℝ)
    (hsigma : ContDiff ℝ ∞ sigma) (c : Circle) :
    ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ (nativeLongitudeRadialScalar sigma c) :=
  ((nativeLongitudePartition c).contMDiff.comp contMDiff_fst).mul
    (hsigma.contMDiff.comp contMDiff_snd)

/-- Both true topological supports control the actual product support. -/
theorem nativeLongitudeRadialScalar_tsupport (sigma : E2 → ℝ) (c : Circle) :
    tsupport (nativeLongitudeRadialScalar sigma c) ⊆
      tsupport (nativeLongitudePartition c) ×ˢ tsupport sigma := by
  apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro x hx
  have h : nativeLongitudePartition c x.1 * sigma x.2 ≠ 0 := hx
  exact ⟨subset_tsupport _ (mul_ne_zero_iff.mp h).1,
    subset_tsupport _ (mul_ne_zero_iff.mp h).2⟩

theorem nativeLongitudeRadialScalar_hasCompactSupport (sigma : E2 → ℝ)
    (hc : HasCompactSupport sigma) (c : Circle) :
    HasCompactSupport (nativeLongitudeRadialScalar sigma c) :=
  HasCompactSupport.of_support_subset_isCompact ((isClosed_tsupport _).isCompact.prod hc)
    ((subset_tsupport _).trans (nativeLongitudeRadialScalar_tsupport sigma c))

/-- Each source product lies in its actual arclength chart source. -/
theorem nativeLongitudeRadialScalar_tsupport_source (K : Representative) (sigma : E2 → ℝ)
    (c : Circle) :
    tsupport (nativeLongitudeRadialScalar sigma c) ⊆ (tubeArclengthSpatialChart K c).source := by
  rw [tubeArclengthSpatialChart_source]
  intro x hx
  exact nativeLongitudePartition_tsupport c (nativeLongitudeRadialScalar_tsupport sigma c hx).1

theorem nativeLongitudeRadialScalar_tsupport_radius (sigma : E2 → ℝ) (c : Circle) {R : ℝ}
    (hr : ∀ z ∈ tsupport sigma, ‖z‖ < R) :
    ∀ x ∈ tsupport (nativeLongitudeRadialScalar sigma c), ‖x.2‖ < R :=
  fun x hx => hr x.2 (nativeLongitudeRadialScalar_tsupport sigma c hx).2

/-- The exact finite source partition sums to the prescribed radial scalar. -/
theorem nativeLongitudeRadialScalar_sum (sigma : E2 → ℝ) (x : Source) :
    ∑ c ∈ nativeLongitudePartitionIndices, nativeLongitudeRadialScalar sigma c x = sigma x.2 := by
  simp only [nativeLongitudeRadialScalar, ← Finset.sum_mul, nativeLongitudePartition_sum, one_mul]

private theorem source_mvfderiv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Source → ℝ)
    (hf : ∀ i, ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ (f i))
    (x : Source) (v : TangentSpace sourceModel x) :
    mvfderiv sourceModel (∑ i ∈ s, f i) x v = ∑ i ∈ s, mvfderiv sourceModel (f i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mvfderiv_zero, zero_apply]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [mvfderiv_add ((hf i).mdifferentiable (by simp) x)
      ((contMDiff_finsetSum' (fun j _ => hf j)).mdifferentiable (by simp) x), add_apply, ih]

/-- Actual source-frame derivatives of the finite partition sum to d sigma.
This supplies the exact operator commutator sum, not only a value identity. -/
theorem nativeLongitudeRadialScalar_derivative_sum (K : Representative) (sigma : E2 → ℝ)
    (hsigma : ContDiff ℝ ∞ sigma) (x : Source) (i : Fin 3) :
    ∑ c ∈ nativeLongitudePartitionIndices,
      mvfderiv sourceModel (nativeLongitudeRadialScalar sigma c) x (tubeCartesianSourceFrame K x i) =
      mvfderiv sourceModel (fun y : Source => sigma y.2) x (tubeCartesianSourceFrame K x i) := by
  have he : (∑ c ∈ nativeLongitudePartitionIndices, nativeLongitudeRadialScalar sigma c) =
      (fun y : Source => sigma y.2) := by
    funext y
    simp only [Finset.sum_apply, nativeLongitudeRadialScalar_sum]
  rw [← source_mvfderiv_finset_sum nativeLongitudePartitionIndices
    (nativeLongitudeRadialScalar sigma) (nativeLongitudeRadialScalar_contMDiff sigma hsigma), he]

end KnotHolonomy.Dots.Development.FixedConeBridge
