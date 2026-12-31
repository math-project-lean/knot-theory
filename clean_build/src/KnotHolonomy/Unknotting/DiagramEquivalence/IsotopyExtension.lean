import KnotHolonomy.Unknotting.DiagramEquivalence.LocalVelocityExtension
import KnotHolonomy.Unknotting.DiagramEquivalence.TrackEmbedding
import KnotHolonomy.Unknotting.DiagramEquivalence.NormedTimeDependentFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Ambient extension of a prescribed smooth velocity

Local extensions constructed from genuine smooth-embedding charts are glued by a smooth
partition of unity. A compactly supported source velocity on a closed embedded image then
has a genuinely constructed compactly supported ambient extension.

The final theorem starts from a jointly smooth circle family with genuine embedding slices
on the unit interval. It constructs the stationary closed smooth track and its actual time
derivative, then produces an ambient field followed by all prescribed trajectories. The
actual normed-space flow and its uniqueness theorem construct a compactly supported ambient
diffeotopy following the stationary family and carrying the original endpoints to each other.
-/

noncomputable section

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence

variable {A E V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ A H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth velocities on a closed embedded image extend to a globally smooth ambient map.
The extension is constructed from local immersion charts and a smooth partition of unity. -/
theorem exists_velocity_extension_of_closed_range
    (f : TauCeti.SmoothEmbedding I 𝓘(ℝ, E) ∞ M E) (hclosed : IsClosed (range f))
    (u : M → V) (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) :
    ∃ Z : E → V, ContDiff ℝ ∞ Z ∧ ∀ x, Z (f x) = u x := by
  let T : E → Set V := fun y ↦ {z | ∀ x, f x = y → z = u x}
  have hconv : ∀ y, Convex ℝ (T y) := by
    intro y z hz w hw a b ha hb hab x hx
    rw [hz x hx, hw x hx, ← add_smul, hab, one_smul]
  have hlocal : ∀ y : E, ∃ U ∈ 𝓝 y, ∃ Z : E → V,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Z U ∧ ∀ z ∈ U, Z z ∈ T z := by
    intro y
    by_cases hy : y ∈ range f
    · obtain ⟨a, rfl⟩ := hy
      obtain ⟨U, hU, haU, Z, hZ, hZu⟩ := exists_local_velocity_extension f u hu a
      refine ⟨U, hU.mem_nhds haU, Z, hZ.contMDiffOn, ?_⟩
      intro z hz x hfx
      rw [← hfx]
      exact hZu x (hfx.symm ▸ hz)
    · refine ⟨(range f)ᶜ, hclosed.isOpen_compl.mem_nhds hy, (fun _ ↦ 0), contMDiffOn_const, ?_⟩
      intro z hz x hfx
      exact False.elim (hz ⟨x, hfx⟩)
  obtain ⟨Z, hZ⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (I := 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) hconv hlocal
  exact ⟨Z, Z.contMDiff.contDiff, fun x ↦ hZ (f x) x rfl⟩

/-- Compactly supported smooth velocities on a closed embedded image have a compactly
supported globally smooth ambient extension. No ambient extension is assumed as input. -/
theorem exists_compactlySupported_velocity_extension
    (f : TauCeti.SmoothEmbedding I 𝓘(ℝ, E) ∞ M E) (hclosed : IsClosed (range f))
    (u : M → V) (hu : ContMDiff I 𝓘(ℝ, V) ∞ u)
    (K : Set M) (hK : IsCompact K) (hzero : ∀ x ∉ K, u x = 0) :
    ∃ Z : E → V, ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧ ∀ x, Z (f x) = u x := by
  obtain ⟨Y, hY, hYu⟩ := exists_velocity_extension_of_closed_range f hclosed u hu
  have hC : IsCompact (f '' K) := hK.image f.contMDiff.continuous
  obtain ⟨L, hL, hLclosed, hCL, _⟩ :=
    exists_compact_closed_between hC isOpen_univ (subset_univ (f '' K))
  obtain ⟨ψ, hψone, hψzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, E))
      hC.isClosed hCL (n := (⊤ : ℕ∞))
  let Z : E → V := fun y ↦ ψ y • Y y
  have hZ : ContDiff ℝ ∞ Z := ψ.contMDiff.contDiff.smul hY
  have hsupp : support Z ⊆ L := by
    intro y hy
    by_contra hyL
    apply hy
    change ψ y • Y y = 0
    rw [hψzero y hyL, zero_smul]
  refine ⟨Z, hZ, HasCompactSupport.of_support_subset_isCompact hL hsupp, ?_⟩
  intro x
  change ψ (f x) • Y (f x) = u x
  rw [hYu x]
  by_cases hx : x ∈ K
  · have hψ : ψ (f x) = 1 := hψone.self_of_nhdsSet _ (mem_image_of_mem f hx)
    rw [hψ, one_smul]
  · rw [hzero x hx, smul_zero]

section CircleVelocity

/-- A smooth stationary time reparameterization of a circle family. -/
def stationaryCircleFamily (F : ℝ × Circle → E) (p : ℝ × Circle) : E :=
  F (Real.smoothTransition p.1, p.2)

omit [FiniteDimensional ℝ E] in
theorem contMDiff_stationaryCircleFamily {F : ℝ × Circle → E}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ (stationaryCircleFamily F) :=
  hF.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp]
theorem stationaryCircleFamily_zero (F : ℝ × Circle → E) (x : Circle) :
    stationaryCircleFamily F (0, x) = F (0, x) := by
  simp [stationaryCircleFamily, Real.smoothTransition.zero]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp]
theorem stationaryCircleFamily_one (F : ℝ × Circle → E) (x : Circle) :
    stationaryCircleFamily F (1, x) = F (1, x) := by
  simp [stationaryCircleFamily, Real.smoothTransition.one]

private def circleTimeVector (p : ℝ × Circle) :
    TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) p := (1, 0)

private theorem contMDiff_circleTimeVector :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)).tangent ∞
      (fun p ↦ (⟨p, circleTimeVector p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 1)) (ℝ × Circle))) := by
  have htime : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ)).tangent ∞
      (fun p : ℝ × Circle ↦ (⟨p.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (show ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent ∞
      (fun t : ℝ ↦ (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) from
        contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const).comp contMDiff_fst
  have hzero : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (fun x : Circle ↦ (⟨x, 0⟩ : TangentBundle (𝓡 1) Circle)) :=
    Bundle.contMDiff_zeroSection (E := TangentSpace (𝓡 1)) (𝕜 := ℝ)
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1)).comp
    (htime.prodMk (hzero.comp contMDiff_snd))

/-- The actual time-direction differential of a smooth circle family. -/
def circleFamilyVelocity (F : ℝ × Circle → E) (p : ℝ × Circle) : E :=
  mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) F p (circleTimeVector p)

omit [FiniteDimensional ℝ E] in
theorem contMDiff_circleFamilyVelocity {F : ℝ × Circle → E}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ (circleFamilyVelocity F) := by
  have hmap := (hF.contMDiff_tangentMap (m := ∞) (by simp)).comp contMDiff_circleTimeVector
  exact (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp hmap

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
theorem hasDerivAt_circleFamilyVelocity {F : ℝ × Circle → E}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F) (t : ℝ) (x : Circle) :
    HasDerivAt (fun s ↦ F (s, x)) (circleFamilyVelocity F (t, x)) t := by
  have hinc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1))
      (fun s : ℝ ↦ (s, x)) t
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] TangentSpace (𝓡 1) x)) :=
    (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const x t)
  have hγ : DifferentiableAt ℝ (fun s : ℝ ↦ F (s, x)) t :=
    ((hF.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)) t
  have hchain := ((hF.mdifferentiable (by simp) (t, x)).hasMFDerivAt.comp t hinc).mfderiv
  rw [mfderiv_eq_fderiv] at hchain
  have he := congrArg
    (fun L ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) (F (t, x))
      (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))) hchain
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at he
  change fderiv ℝ (fun s : ℝ ↦ F (s, x)) t 1 = circleFamilyVelocity F (t, x) at he
  rw [← he]
  exact hγ.hasFDerivAt.hasDerivAt

omit [FiniteDimensional ℝ E] in
theorem stationaryCircleVelocity_eq_zero {F : ℝ × Circle → E}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) (x : Circle) :
    circleFamilyVelocity (stationaryCircleFamily F) (t, x) = 0 := by
  have hactual := hasDerivAt_circleFamilyVelocity (contMDiff_stationaryCircleFamily hF) t x
  rcases lt_or_gt_of_ne (show t ≠ 0 from fun h ↦ ht (by simp [h])) with hneg | hpos
  · have heq : (fun s ↦ stationaryCircleFamily F (s, x)) =ᶠ[𝓝 t] (fun _ ↦ F (0, x)) := by
      filter_upwards [Iio_mem_nhds hneg] with s hs
      simp [stationaryCircleFamily, Real.smoothTransition.zero_of_nonpos (le_of_lt hs)]
    exact hactual.unique ((hasDerivAt_const t (F (0, x))).congr_of_eventuallyEq heq)
  · have hone : 1 < t := by
      by_contra hn
      exact ht ⟨hpos.le, le_of_not_gt hn⟩
    have heq : (fun s ↦ stationaryCircleFamily F (s, x)) =ᶠ[𝓝 t] (fun _ ↦ F (1, x)) := by
      filter_upwards [Ioi_mem_nhds hone] with s hs
      simp [stationaryCircleFamily, Real.smoothTransition.one_of_one_le (le_of_lt hs)]
    exact hactual.unique ((hasDerivAt_const t (F (1, x))).congr_of_eventuallyEq heq)

/-- From an actual smooth isotopy of circle embeddings on `[0,1]`, construct a jointly
smooth compactly supported Euclidean ambient velocity field. After the fixed smooth
stationary reparameterization, every prescribed circle trajectory solves that field
for all real times. Neither a track embedding nor an extension field is assumed. -/
theorem exists_compactlySupported_isotopy_velocity
    (F : ℝ × Circle → E)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x ↦ F (t, x))) :
    ∃ Z : ℝ × E → E, ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧
      ∀ (t : ℝ) (x : Circle),
        HasDerivAt (fun s ↦ stationaryCircleFamily F (s, x))
          (Z (t, stationaryCircleFamily F (t, x))) t := by
  have hFs := contMDiff_stationaryCircleFamily hF
  have hembs : ∀ t, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞
      (fun x ↦ stationaryCircleFamily F (t, x)) := by
    intro t
    exact hemb (Real.smoothTransition t)
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let f := circleParameterTrackEmbedding (stationaryCircleFamily F) hFs hembs
  have hfclosed : IsClosed (range f) :=
    isClosed_range_circleParameterTrackEmbedding (stationaryCircleFamily F) hFs hembs
  let u := circleFamilyVelocity (stationaryCircleFamily F)
  have hu : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ u := contMDiff_circleFamilyVelocity hFs
  let K : Set (ℝ × Circle) := Icc (0 : ℝ) 1 ×ˢ univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hzero : ∀ p ∉ K, u p = 0 := by
    rintro ⟨t, x⟩ hp
    apply stationaryCircleVelocity_eq_zero hF (x := x)
    simpa [K] using hp
  obtain ⟨Z, hZ, hZcompact, hZu⟩ :=
    exists_compactlySupported_velocity_extension f hfclosed u hu K hK hzero
  refine ⟨Z, hZ, hZcompact, ?_⟩
  intro t x
  have hd := hasDerivAt_circleFamilyVelocity hFs t x
  have heq : Z (t, stationaryCircleFamily F (t, x)) = u (t, x) := hZu (t, x)
  rw [heq]
  exact hd

/-- A genuine ambient diffeotopy follows the stationary reparameterization of a smooth
circle isotopy. One compact spatial set contains the support of the whole ambient motion. -/
theorem exists_stationary_circleIsotopyExtension
    (F : ℝ × Circle → E)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x ↦ F (t, x))) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, E) ∞ E, ∃ K : Set E,
      IsCompact K ∧ (∀ (t : unitInterval) (y : E), y ∉ K → Φ (t, y) = y) ∧
        ∀ (t : unitInterval) (x : Circle),
          Φ (t, F (0, x)) = stationaryCircleFamily F ((t : ℝ), x) := by
  obtain ⟨Z, hZ, hcompact, htrajectory⟩ :=
    exists_compactlySupported_isotopy_velocity F hF hemb
  refine ⟨normedTimeDependentFlowDiffeotopy Z hZ hcompact, normedTimeFlowSupport Z,
    normedTimeFlowSupport_isCompact Z hcompact, ?_, ?_⟩
  · intro t y hy
    exact normedTimeDependentFlow_eq_self Z hZ hcompact hy (t : ℝ)
  · intro t x
    exact normedTimeDependentFlow_eq_solution Z hZ hcompact
      (fun s ↦ htrajectory s x) (stationaryCircleFamily_zero F x) (t : ℝ)

/-- The endpoints of an actual smooth circle isotopy are related by an actual compactly
supported ambient diffeotopy. The stationary reparameterization preserves both endpoints. -/
theorem exists_circle_endpoint_diffeotopy
    (F : ℝ × Circle → E)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x ↦ F (t, x))) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, E) ∞ E, ∃ K : Set E,
      IsCompact K ∧ (∀ (t : unitInterval) (y : E), y ∉ K → Φ (t, y) = y) ∧
        ∀ x : Circle, Φ.final (F (0, x)) = F (1, x) := by
  obtain ⟨Φ, K, hK, hfix, hmove⟩ := exists_stationary_circleIsotopyExtension F hF hemb
  refine ⟨Φ, K, hK, hfix, ?_⟩
  intro x
  simpa [TauCeti.Diffeotopy.final_apply] using hmove 1 x

end CircleVelocity

end KnotHolonomy.Unknotting.DiagramEquivalence






