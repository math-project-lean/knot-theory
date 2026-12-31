import KnotHolonomy.Dots.Development.FlatCorrespondence.BundleTransport
import Mathlib.Topology.Subpath
import Mathlib.Topology.Compactness.Compact

/-!
# Genuine continuous parallel path lifts of the full group bundle

Native subpaths define the transport to each time. Compactness of the parameter
interval and actual local frame constancy prove continuity in the constructed
bundle topology. No continuity of arbitrary global reference paths is used.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology Bundle Filter unitInterval
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {X : Type*} [TopologicalSpace X] {a z : X}

/-- Subpaths from a fixed time stay in any prescribed open neighborhood for all nearby endpoint times. -/
theorem eventually_subpath_mem (γ : Path a z) {U : Set X} (hU : IsOpen U)
    (t : I) (ht : γ t ∈ U) : ∀ᶠ s in 𝓝 t, ∀ r, γ.subpath t s r ∈ U := by
  have hc : Continuous (fun q : I × I => γ.subpath t q.1 q.2) :=
    γ.subpath_continuous_family.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  obtain ⟨V, W, hV, _, htV, hW, hVW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := t)) (isCompact_univ : IsCompact (univ : Set I))
    (hU.preimage hc) (by
      rintro ⟨s, r⟩ ⟨hs, _⟩
      rcases mem_singleton_iff.mp hs with rfl
      simpa using ht)
  filter_upwards [hV.mem_nhds (htV (mem_singleton t))] with s hs
  intro r
  exact hVW (a := (s, r)) ⟨hs, hW (mem_univ r)⟩

variable [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  (ρ : FundamentalGroup X b →* G)

/-- The actual transported point over every time of a native continuous path. -/
def bundlePathLift (γ : Path a z) (u : (representationBundleCore C p ρ).Fiber (γ 0)) (t : I) :
    (representationBundleCore C p ρ).TotalSpace :=
  ⟨γ t, bundleCarry C p ρ (Path.Homotopic.Quotient.mk (γ.subpath 0 t)) u⟩

@[simp] theorem bundlePathLift_proj (γ : Path a z)
    (u : (representationBundleCore C p ρ).Fiber (γ 0)) (t : I) :
    (bundlePathLift C p ρ γ u t).proj = γ t := rfl

@[simp] theorem bundlePathLift_zero (γ : Path a z)
    (u : (representationBundleCore C p ρ).Fiber (γ 0)) :
    bundlePathLift C p ρ γ u 0 = (⟨γ 0, u⟩ : (representationBundleCore C p ρ).TotalSpace) := by
  simp [bundlePathLift]

/-- In every actual chart containing the path point, the lift has a locally constant fiber coordinate. -/
theorem bundlePathLift_locally_parallel (γ : Path a z)
    (u : (representationBundleCore C p ρ).Fiber (γ 0)) (t : I) (i : ι)
    (ht : γ t ∈ C.baseSet i) :
    ∀ᶠ s in 𝓝 t,
      ((representationBundleCore C p ρ).localTriv i (bundlePathLift C p ρ γ u s)).2 =
      ((representationBundleCore C p ρ).localTriv i (bundlePathLift C p ρ γ u t)).2 := by
  filter_upwards [eventually_subpath_mem γ (C.isOpen_baseSet i) t ht] with s hs
  have hgs : γ s ∈ C.baseSet i := by simpa using hs 1
  have hh := bundleCarry_localTriv C p ρ i ht hgs (γ.subpath t s) hs
    (bundleCarry C p ρ (Path.Homotopic.Quotient.mk (γ.subpath 0 t)) u)
  rw [bundleCarry_trans] at hh
  have hq : (Path.Homotopic.Quotient.mk (γ.subpath 0 t)).trans ⟦γ.subpath t s⟧ =
      Path.Homotopic.Quotient.mk (γ.subpath 0 s) :=
    Path.Homotopic.mk_subpath_trans_mk_subpath γ 0 t s
  rw [hq] at hh
  exact hh

/-- Genuine continuity in the constructed native total-space topology. -/
theorem bundlePathLift_continuous (γ : Path a z)
    (u : (representationBundleCore C p ρ).Fiber (γ 0)) :
    Continuous (bundlePathLift C p ρ γ u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [FiberBundle.continuousAt_totalSpace G]
  constructor
  · exact γ.continuous.continuousAt
  · change ContinuousAt (fun s => ((representationBundleCore C p ρ).localTriv
      (C.indexAt (γ t)) (bundlePathLift C p ρ γ u s)).2) t
    exact continuousAt_const.congr_of_eventuallyEq
      (bundlePathLift_locally_parallel C p ρ γ u t (C.indexAt (γ t)) (C.mem_baseSet_at (γ t)))

end KnotHolonomy.Dots.Development.FlatCorrespondence
