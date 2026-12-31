import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorCoordinateCutoff
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCutoffLimits

/-! Actual nested exterior plateaux. A compact native set is separated from
a genuine smaller tube by the already constructed smooth native cutoff family.
The resulting outer plateau is one near the entire support of the inner
coordinate cutoff, not merely near the original input support. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff SchwartzMap

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SingularAnalysis.DiagonalCutoff
open SphereIntegration ReferenceConnection

/-- Every actual compact native set stays outside some positive smaller tube.
The radius is derived from a finite subcover by genuine native cutoff plateaux. -/
theorem nativeCompact_separated_from_tube (K : Representative) {S : Set (Complement K)}
    (hS : IsCompact S) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ S ⊆ (complementTubeBall K r)ᶜ := by
  classical
  let U : ℕ → Set (Complement K) := fun n => {p | nativeCutoff K (nativeCutoffWidth K n) p ≠ 0}
  have ho (n : ℕ) : IsOpen (U n) :=
    isOpen_ne.preimage (nativeCutoff_contMDiff K (nativeCutoffWidth_pos K n)
      ((nativeCutoffWidth_small K n).trans (innerRadius_lt_outerRadius K)).le).continuous
  have hc : S ⊆ ⋃ n, U n := by
    intro p _
    obtain ⟨n,hn⟩ := ((nativeCutoffWidth_tendsto K).eventually (nativeCutoff_eventually_one K p)).exists
    exact mem_iUnion.mpr ⟨n,by change nativeCutoff K (nativeCutoffWidth K n) p ≠ 0; rw [hn]; exact one_ne_zero⟩
  obtain ⟨t,ht⟩ := hS.elim_finite_subcover U ho hc
  let N : ℕ := t.sup id
  have hsmall (n : ℕ) : Real.exp (-2 * nativeCutoffWidth K n) ≤ tubeRadius K := by
    have hh : Real.exp (-2 * nativeCutoffWidth K n) ≤ Real.exp (-nativeCutoffWidth K n) :=
      Real.exp_le_exp.mpr (by linarith [nativeCutoffWidth_pos K n])
    exact hh.trans (((nativeCutoffWidth_small K n).trans
      ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K))).le)
  refine ⟨min (Real.exp (-2 * nativeCutoffWidth K N)) R,
    lt_min (Real.exp_pos _) hR,min_le_right _ _,?_⟩
  intro p hp hpTube
  obtain ⟨n,hn,hpn⟩ := mem_iUnion₂.mp (ht hp)
  have hnN : n ≤ N := Finset.le_sup (f := id) hn
  have hwidth : nativeCutoffWidth K n ≤ nativeCutoffWidth K N := by
    have hnNreal : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
    dsimp [nativeCutoffWidth]
    linarith
  have hrad : min (Real.exp (-2 * nativeCutoffWidth K N)) R ≤
      Real.exp (-2 * nativeCutoffWidth K n) :=
    (min_le_left _ _).trans (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨hpT,hpr⟩ := (mem_complementTubeBall_iff K
    ((min_le_right _ _).trans hRt) p).mp hpTube
  have hin : p ∈ complementTubeBall K (Real.exp (-2 * nativeCutoffWidth K n)) :=
    (mem_complementTubeBall_iff K (hsmall n) p).mpr ⟨hpT,hpr.trans_le hrad⟩
  exact hpn (nativeCutoff_eq_zero_inner K (nativeCutoffWidth_pos K n) (hsmall n) hin)

/-- Any genuine compact coordinate set in the actual chart lies in the
coordinate image of a smaller full native exterior. -/
theorem nativeCoordinateCompact_separated_from_tube (K : Representative) (z₀ : Circle)
    {S : Set R3} (hS : IsCompact S) (hSo : S ⊆ complementCoordinateOpen K z₀)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ S ⊆ nativeExteriorCoordinateSet K z₀ r := by
  have he : Topology.IsEmbedding (complementCoordinates K z₀) :=
    Topology.IsEmbedding.subtypeVal.comp (complementCoordinateDiffeomorph K z₀).toHomeomorph.isEmbedding
  have hSr : S ⊆ range (complementCoordinates K z₀) := by
    intro x hx
    exact ⟨(complementCoordinateDiffeomorph K z₀).symm ⟨x,hSo hx⟩,
      complementCoordinates_parametrization K z₀ ⟨x,hSo hx⟩⟩
  have hc := (he.isInducing.isCompact_preimage_iff hSr).mpr hS
  obtain ⟨r,hr,hrR,hcover⟩ := nativeCompact_separated_from_tube K hc hR hRt
  refine ⟨r,hr,hrR,?_⟩
  intro x hx
  obtain ⟨p,hp⟩ := hSr hx
  exact ⟨p,hcover (show p ∈ (complementCoordinates K z₀) ⁻¹' S by simpa only [mem_preimage,hp] using hx),hp⟩

/-- One fixed smaller radius covering the entire support of the original
inner coordinate cutoff. -/
def nativeExteriorOuterRadius (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) : ℝ :=
  (nativeCoordinateCompact_separated_from_tube K z₀
    (nativeExteriorCoordinateCutoff_hasCompactSupport K z₀ hR hRt)
    (nativeExteriorCoordinateCutoff_tsupport K z₀ hR hRt) hR hRt).choose

theorem nativeExteriorOuterRadius_pos (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) : 0 < nativeExteriorOuterRadius K z₀ hR hRt :=
  (nativeCoordinateCompact_separated_from_tube K z₀
    (nativeExteriorCoordinateCutoff_hasCompactSupport K z₀ hR hRt)
    (nativeExteriorCoordinateCutoff_tsupport K z₀ hR hRt) hR hRt).choose_spec.1

theorem nativeExteriorOuterRadius_le (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) : nativeExteriorOuterRadius K z₀ hR hRt ≤ R :=
  (nativeCoordinateCompact_separated_from_tube K z₀
    (nativeExteriorCoordinateCutoff_hasCompactSupport K z₀ hR hRt)
    (nativeExteriorCoordinateCutoff_tsupport K z₀ hR hRt) hR hRt).choose_spec.2.1

theorem nativeExteriorOuterRadius_le_tube (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) : nativeExteriorOuterRadius K z₀ hR hRt ≤ tubeRadius K :=
  (nativeExteriorOuterRadius_le K z₀ hR hRt).trans hRt

theorem nativeExteriorOuterRadius_covers_cutoff (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    tsupport (nativeExteriorCoordinateCutoff K z₀ hR hRt) ⊆
      nativeExteriorCoordinateSet K z₀ (nativeExteriorOuterRadius K z₀ hR hRt) :=
  (nativeCoordinateCompact_separated_from_tube K z₀
    (nativeExteriorCoordinateCutoff_hasCompactSupport K z₀ hR hRt)
    (nativeExteriorCoordinateCutoff_tsupport K z₀ hR hRt) hR hRt).choose_spec.2.2

/-- The outer coordinate plateau is one as a genuine germ on the entire
topological support of the inner cutoff. -/
theorem nativeExteriorOuterCutoff_one_germ (K : Representative) (z₀ : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (x : R3)
    (hx : x ∈ tsupport (nativeExteriorCoordinateCutoff K z₀ hR hRt)) :
    (nativeExteriorCoordinateCutoff K z₀ (nativeExteriorOuterRadius_pos K z₀ hR hRt)
      (nativeExteriorOuterRadius_le_tube K z₀ hR hRt) : R3 → ℝ) =ᶠ[𝓝 x] (fun _ => 1) :=
  nativeExteriorCoordinateCutoff_one_germ K z₀ (nativeExteriorOuterRadius_pos K z₀ hR hRt)
    (nativeExteriorOuterRadius_le_tube K z₀ hR hRt) x
    (nativeExteriorOuterRadius_covers_cutoff K z₀ hR hRt hx)

end KnotHolonomy.Dots.Development.FixedConeBridge
