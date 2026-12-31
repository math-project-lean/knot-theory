import KnotHolonomy.Dots.Development.FixedConeBridge.NativeRationalInnerGraph
import KnotHolonomy.Dots.Development.SphereIntegration.CompactExtension
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementDensityCoordinates

/-! Actual compact exterior representatives in the one genuine global
complement chart. A native L2 class which vanishes near the knot is first
replaced by its literal exterior indicator representative. This representative
has actual compact support; no topological support statement about an arbitrary
representative is inferred from an almost-everywhere hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace SchwartzMap

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm
open SphereIntegration ReferenceConnection

/-- The entire compact exterior in the actual global complement coordinates. -/
def nativeExteriorCoordinateSet (K : Representative) (z₀ : Circle) (R : ℝ) : Set R3 :=
  complementCoordinates K z₀ '' (complementTubeBall K R)ᶜ

theorem nativeExteriorCoordinateSet_isCompact (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) : IsCompact (nativeExteriorCoordinateSet K z₀ R) :=
  complementCoordinates_image_compact K z₀ (complementTubeBall_compl_isCompact K hR hRt)

theorem nativeExteriorCoordinateSet_subset (K : Representative) (z₀ : Circle) (R : ℝ) :
    nativeExteriorCoordinateSet K z₀ R ⊆ complementCoordinateOpen K z₀ := by
  rintro x ⟨p,_,rfl⟩
  exact complementCoordinates_mem K z₀ p

/-- A genuine compact coordinate plateau covers the full exterior in one
chart, with a true zero collar before the coordinate-domain boundary. -/
theorem nativeExteriorCoordinateCutoff_exists (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    ∃ chi : 𝓢(R3,ℝ), HasCompactSupport (chi : R3 → ℝ) ∧
      tsupport chi ⊆ complementCoordinateOpen K z₀ ∧
      (∀ x ∈ nativeExteriorCoordinateSet K z₀ R, (chi : R3 → ℝ) =ᶠ[𝓝 x] (fun _ => 1)) ∧
      (∀ x, 0 ≤ chi x ∧ chi x ≤ 1) := by
  have hs := nativeExteriorCoordinateSet_isCompact K z₀ hR hRt
  obtain ⟨L,hL,hsL,hLΩ⟩ := exists_compact_between hs
    (complementCoordinateOpen K z₀).isOpen (nativeExteriorCoordinateSet_subset K z₀ R)
  obtain ⟨f,hf1,hf0,hfb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,R3) hs.isClosed hsL (n := (⊤ : ℕ∞))
  have hfs : support (f : R3 → ℝ) ⊆ L := by
    intro x hx
    by_contra hn
    exact hx (hf0 x hn)
  have hfc : HasCompactSupport (f : R3 → ℝ) := HasCompactSupport.of_support_subset_isCompact hL hfs
  refine ⟨hfc.toSchwartzMap f.contMDiff.contDiff,hfc,?_,?_,hfb⟩
  · exact (closure_minimal hfs hL.isClosed).trans hLΩ
  · intro x hx
    exact hf1.filter_mono (nhds_le_nhdsSet hx)

def nativeExteriorCoordinateCutoff (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) : 𝓢(R3,ℝ) :=
  (nativeExteriorCoordinateCutoff_exists K z₀ hR hRt).choose

theorem nativeExteriorCoordinateCutoff_hasCompactSupport (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    HasCompactSupport (nativeExteriorCoordinateCutoff K z₀ hR hRt : R3 → ℝ) :=
  (nativeExteriorCoordinateCutoff_exists K z₀ hR hRt).choose_spec.1

theorem nativeExteriorCoordinateCutoff_tsupport (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    tsupport (nativeExteriorCoordinateCutoff K z₀ hR hRt) ⊆ complementCoordinateOpen K z₀ :=
  (nativeExteriorCoordinateCutoff_exists K z₀ hR hRt).choose_spec.2.1

theorem nativeExteriorCoordinateCutoff_one_germ (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (x : R3) (hx : x ∈ nativeExteriorCoordinateSet K z₀ R) :
    (nativeExteriorCoordinateCutoff K z₀ hR hRt : R3 → ℝ) =ᶠ[𝓝 x] (fun _ => 1) :=
  (nativeExteriorCoordinateCutoff_exists K z₀ hR hRt).choose_spec.2.2.1 x hx

theorem nativeExteriorCoordinateCutoff_bounds (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (x : R3) :
    0 ≤ nativeExteriorCoordinateCutoff K z₀ hR hRt x ∧ nativeExteriorCoordinateCutoff K z₀ hR hRt x ≤ 1 :=
  (nativeExteriorCoordinateCutoff_exists K z₀ hR hRt).choose_spec.2.2.2 x

/-- Literal exterior indicator representative of the native class. -/
def nativeExteriorRepresentative (K : Representative) (nu R : ℝ) (u : H K nu) : Complement K → RealForm :=
  (complementTubeBall K R)ᶜ.indicator u

theorem nativeExteriorRepresentative_ae (K : Representative) (nu R : ℝ) (u : H K nu)
    (hu : ∀ᵐ p ∂patchedConeMeasure K nu, p ∈ complementTubeBall K R → u p = 0) :
    nativeExteriorRepresentative K nu R u =ᵐ[patchedConeMeasure K nu] u := by
  filter_upwards [hu] with p hp
  by_cases ht : p ∈ complementTubeBall K R
  · rw [nativeExteriorRepresentative,indicator_of_notMem (notMem_compl_iff.mpr ht),hp ht]
  · exact indicator_of_mem ht u

theorem nativeExteriorRepresentative_support (K : Representative) (nu R : ℝ) (u : H K nu) :
    support (nativeExteriorRepresentative K nu R u) ⊆ (complementTubeBall K R)ᶜ :=
  support_indicator_subset

theorem nativeExteriorRepresentative_hasCompactSupport (K : Representative) (nu : ℝ) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (u : H K nu) :
    HasCompactSupport (nativeExteriorRepresentative K nu R u) :=
  HasCompactSupport.of_support_subset_isCompact (complementTubeBall_compl_isCompact K hR hRt)
    (nativeExteriorRepresentative_support K nu R u)

/-- Genuine coordinate zero extension of the actual compact native representative. -/
def nativeExteriorCoordinateRepresentative (K : Representative) (nu : ℝ) (z₀ : Circle) (R : ℝ)
    (u : H K nu) : R3 → RealForm :=
  complementCoordinateExtension K z₀ (nativeExteriorRepresentative K nu R u)

theorem nativeExteriorCoordinateRepresentative_apply (K : Representative) (nu : ℝ) (z₀ : Circle)
    (R : ℝ) (u : H K nu) (p : Complement K) :
    nativeExteriorCoordinateRepresentative K nu z₀ R u (complementCoordinates K z₀ p) =
      nativeExteriorRepresentative K nu R u p :=
  complementCoordinateExtension_apply K z₀ _ p

/-- The entire topological support, including its closure, lies in the
proved compact image of the exterior. -/
theorem nativeExteriorCoordinateRepresentative_tsupport (K : Representative) (nu : ℝ) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (u : H K nu) :
    tsupport (nativeExteriorCoordinateRepresentative K nu z₀ R u) ⊆ nativeExteriorCoordinateSet K z₀ R := by
  apply closure_minimal _ (nativeExteriorCoordinateSet_isCompact K z₀ hR hRt).isClosed
  intro x hx
  by_cases hm : x ∈ complementCoordinateOpen K z₀
  · let p := (complementCoordinateDiffeomorph K z₀).symm ⟨x,hm⟩
    have hp : complementCoordinates K z₀ p = x := complementCoordinates_parametrization K z₀ ⟨x,hm⟩
    have he : nativeExteriorRepresentative K nu R u p ≠ 0 := by
      rw [← nativeExteriorCoordinateRepresentative_apply K nu z₀ R u p,hp]
      exact hx
    exact ⟨p,nativeExteriorRepresentative_support K nu R u he,hp⟩
  · exact False.elim (hx (complementCoordinateExtension_zero K z₀ _ hm))

theorem nativeExteriorCoordinateRepresentative_hasCompactSupport (K : Representative) (nu : ℝ)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (u : H K nu) :
    HasCompactSupport (nativeExteriorCoordinateRepresentative K nu z₀ R u) :=
  complementCoordinateExtension_hasCompactSupport K z₀
    (nativeExteriorRepresentative_hasCompactSupport K nu hR hRt u)

/-- The coordinate cutoff fixes the literal extended input pointwise. -/
theorem nativeExteriorCoordinateCutoff_fix (K : Representative) (nu : ℝ) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (u : H K nu) (x : R3) :
    nativeExteriorCoordinateCutoff K z₀ hR hRt x • nativeExteriorCoordinateRepresentative K nu z₀ R u x =
      nativeExteriorCoordinateRepresentative K nu z₀ R u x := by
  by_cases hx : x ∈ tsupport (nativeExteriorCoordinateRepresentative K nu z₀ R u)
  · rw [(nativeExteriorCoordinateCutoff_one_germ K z₀ hR hRt x
      (nativeExteriorCoordinateRepresentative_tsupport K nu z₀ hR hRt u hx)).self_of_nhds,one_smul]
  · have hz := notMem_support.mp (fun h => hx (subset_tsupport _ h))
    rw [hz,smul_zero]

/-- The chosen coordinate plateau pulled back to the actual complement. -/
def nativeExteriorPlateau (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (p : Complement K) : ℝ :=
  nativeExteriorCoordinateCutoff K z₀ hR hRt (complementCoordinates K z₀ p)

theorem nativeExteriorPlateau_contMDiff (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (nativeExteriorPlateau K z₀ hR hRt) :=
  (nativeExteriorCoordinateCutoff K z₀ hR hRt).smooth'.contMDiff.comp
    (complementCoordinates_contMDiff K z₀)

theorem nativeExteriorPlateau_hasCompactSupport (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    HasCompactSupport (nativeExteriorPlateau K z₀ hR hRt) := by
  have he : Topology.IsEmbedding (complementCoordinates K z₀) :=
    Topology.IsEmbedding.subtypeVal.comp (complementCoordinateDiffeomorph K z₀).toHomeomorph.isEmbedding
  have hs : tsupport (nativeExteriorCoordinateCutoff K z₀ hR hRt) ⊆ range (complementCoordinates K z₀) := by
    intro x hx
    have ht := nativeExteriorCoordinateCutoff_tsupport K z₀ hR hRt hx
    exact ⟨(complementCoordinateDiffeomorph K z₀).symm ⟨x,ht⟩,
      complementCoordinates_parametrization K z₀ ⟨x,ht⟩⟩
  have hc := (he.isInducing.isCompact_preimage_iff hs).mpr
    (nativeExteriorCoordinateCutoff_hasCompactSupport K z₀ hR hRt)
  exact HasCompactSupport.of_support_subset_isCompact hc (fun p hp => subset_tsupport _ hp)

theorem nativeExteriorPlateau_one_germ (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (p : Complement K) (hp : p ∉ complementTubeBall K R) :
    nativeExteriorPlateau K z₀ hR hRt =ᶠ[𝓝 p] (fun _ => 1) :=
  (nativeExteriorCoordinateCutoff_one_germ K z₀ hR hRt (complementCoordinates K z₀ p)
    ⟨p,hp,rfl⟩).comp_tendsto (complementCoordinates_contMDiff K z₀).continuous.continuousAt

end KnotHolonomy.Dots.Development.FixedConeBridge
