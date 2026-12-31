import KnotHolonomy.Unknotting.DiagramEquivalence.ExteriorFreezingAssembly

/-!
# Relative exterior motion with a genuinely stationary overlap

The selected compact source track may meet the protected closed plane set.
A specified open spacetime neighborhood of that overlap must have zero ACTUAL
selected velocity. A local zero field is then compatible with both tracking
and protection. Elsewhere the genuine one/two-branch velocity extension and
compact time-dependent flow construct the ambient motion.

These theorems construct the extension from geometric/velocity hypotheses.
They do not construct a normalized event, its fibre isolation, exterior node
tracking, coherent height, or a fixed Reidemeister attachment.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.RelativeStationaryFreezing

open PlaneGraphIsotopy RelativeTangleStability ExteriorFreezingAssembly

/-- Actual compact ambient velocity, allowing selected/protected overlap only
where a genuine open neighborhood has zero selected velocity. -/
theorem exists_stationary_relative_compact_velocity
    (F : ℝ × Circle → Plane)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (C : Set Circle) (hC : IsCompact C) (B : Set Plane) (hB : IsClosed B)
    (hgeom : ∀ t x, x ∈ C → RegularFibreGeometry F t x)
    (W : Set (ℝ × Plane)) (hW : IsOpen W)
    (hWcover : ∀ t x, x ∈ C → F (t, x) ∈ B → circleTrack F (t, x) ∈ W)
    (hzeroW : ∀ t x, x ∈ C → circleTrack F (t, x) ∈ W →
      circleFamilyVelocity F (t, x) = 0)
    (hleft : ∀ t, t ≤ 0 → ∀ x, F (t, x) = F (0, x))
    (hright : ∀ t, 1 ≤ t → ∀ x, F (t, x) = F (1, x)) :
    ∃ Z : ℝ × Plane → Plane, ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧
      (∀ t y, y ∈ B → Z (t, y) = 0) ∧
      ∀ t x, x ∈ C → HasDerivAt (fun s => F (s, x)) (Z (t, F (t, x))) t := by
  let G := circleTrack F
  let u := circleFamilyVelocity F
  let S : Set (ℝ × Plane) := G '' ((univ : Set ℝ) ×ˢ C)
  have hS : IsClosed S := relative_track_isClosed hF.continuous hC
  let T : (ℝ × Plane) → Set Plane := fun y =>
    {z | (∀ p, p.2 ∈ C → G p = y → z = u p) ∧ (y.2 ∈ B → z = 0)}
  have hconv : ∀ y, Convex ℝ (T y) := by
    intro y z hz w hw a b ha hb hab
    constructor
    · intro p hp he
      rw [hz.1 p hp he, hw.1 p hp he, ← add_smul, hab, one_smul]
    · intro hy
      simp only [hz.2 hy, hw.2 hy, smul_zero, add_zero]
  have hlocal : ∀ y : ℝ × Plane, ∃ U ∈ 𝓝 y, ∃ Z : ℝ × Plane → Plane,
      ContMDiffOn 𝓘(ℝ, ℝ × Plane) 𝓘(ℝ, Plane) ∞ Z U ∧ ∀ z ∈ U, Z z ∈ T z := by
    intro y
    by_cases hyW : y ∈ W
    · refine ⟨W, hW.mem_nhds hyW, (fun _ => 0), contMDiffOn_const, ?_⟩
      intro z hz
      constructor
      · intro p hp hpz
        exact (hzeroW p.1 p.2 hp (by change G p ∈ W; rw [hpz]; exact hz)).symm
      · intro _
        rfl
    · by_cases hy : y ∈ S
      · obtain ⟨p, hp, rfl⟩ := hy
        have hpB : F p ∉ B := fun hpB => hyW (hWcover p.1 p.2 hp.2 hpB)
        obtain ⟨U, hU, hpU, Z, hZ, hZu⟩ :=
          exists_local_velocity_of_regular_fibre hF p.1 p.2 (hgeom p.1 p.2 hp.2)
        let V : Set (ℝ × Plane) := U ∩ Prod.snd ⁻¹' Bᶜ
        have hV : IsOpen V := hU.inter (hB.isOpen_compl.preimage continuous_snd)
        have hpV : G p ∈ V := ⟨hpU, hpB⟩
        refine ⟨V, hV.mem_nhds hpV, Z, (hZ.mono inter_subset_left).contMDiffOn, ?_⟩
        intro z hz
        constructor
        · intro q hq hqz
          rw [← hqz]
          exact hZu q (by change G q ∈ U; rw [hqz]; exact hz.1)
        · intro hzB
          exact False.elim (hz.2 hzB)
      · refine ⟨Sᶜ, hS.isOpen_compl.mem_nhds hy, (fun _ => 0), contMDiffOn_const, ?_⟩
        intro z hz
        constructor
        · intro p hp hpz
          exact False.elim (hz ⟨p, ⟨mem_univ _, hp⟩, hpz⟩)
        · intro _
          rfl
  obtain ⟨Y, hYu⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (I := 𝓘(ℝ, ℝ × Plane)) (n := (⊤ : ℕ∞)) hconv hlocal
  have hY : ContDiff ℝ ∞ (Y : (ℝ × Plane) → Plane) := Y.contMDiff.contDiff
  have hmatch : ∀ p, p.2 ∈ C → Y (G p) = u p :=
    fun p hp => (hYu (G p)).1 p hp rfl
  have hcore : ∀ t y, y ∈ B → Y (t, y) = 0 := fun t y hy => (hYu (t, y)).2 hy
  let K : Set (ℝ × Circle) := Icc (0 : ℝ) 1 ×ˢ C
  have hK : IsCompact K := isCompact_Icc.prod hC
  have hG : Continuous G := continuous_fst.prodMk hF.continuous
  have htrack : IsCompact (G '' K) := hK.image hG
  obtain ⟨L, hL, hLclosed, hCL, _⟩ :=
    exists_compact_closed_between htrack isOpen_univ (subset_univ (G '' K))
  obtain ⟨ψ, hψone, hψzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ × Plane)
      htrack.isClosed hCL (n := (⊤ : ℕ∞))
  let Z : ℝ × Plane → Plane := fun y => ψ y • Y y
  have hZ : ContDiff ℝ ∞ Z := ψ.contMDiff.contDiff.smul hY
  have hsupp : support Z ⊆ L := by
    intro y hy
    by_contra hyL
    apply hy
    change ψ y • Y y = 0
    rw [hψzero y hyL, zero_smul]
  have hZu : ∀ p, p.2 ∈ C → Z (G p) = u p := by
    intro p hp
    change ψ (G p) • Y (G p) = u p
    rw [hmatch p hp]
    by_cases ht : p.1 ∈ Icc (0 : ℝ) 1
    · have hψ : ψ (G p) = 1 :=
        hψone.self_of_nhdsSet _ (mem_image_of_mem G ⟨ht, hp⟩)
      rw [hψ, one_smul]
    · have hz : u p = 0 := circleVelocity_eq_zero_of_stationary hF hleft hright ht p.2
      rw [hz, smul_zero]
  refine ⟨Z, hZ, HasCompactSupport.of_support_subset_isCompact hL hsupp, ?_, ?_⟩
  · intro t y hy
    change ψ (t, y) • Y (t, y) = 0
    rw [hcore t y hy, smul_zero]
  · intro t x hx
    rw [show Z (t, F (t, x)) = u (t, x) from hZu (t, x) hx]
    exact hasDerivAt_circleFamilyVelocity hF t x

/-- The actual compactly supported flow follows the selected source and fixes
the protected closed plane set, including a genuinely stationary overlap. -/
theorem exists_stationary_relative_planeDiffeotopy
    (F : ℝ × Circle → Plane)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (C : Set Circle) (hC : IsCompact C) (B : Set Plane) (hB : IsClosed B)
    (hgeom : ∀ t x, x ∈ C → RegularFibreGeometry F t x)
    (W : Set (ℝ × Plane)) (hW : IsOpen W)
    (hWcover : ∀ t x, x ∈ C → F (t, x) ∈ B → circleTrack F (t, x) ∈ W)
    (hzeroW : ∀ t x, x ∈ C → circleTrack F (t, x) ∈ W →
      circleFamilyVelocity F (t, x) = 0)
    (hleft : ∀ t, t ≤ 0 → ∀ x, F (t, x) = F (0, x))
    (hright : ∀ t, 1 ≤ t → ∀ x, F (t, x) = F (1, x)) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane, ∃ K : Set Plane,
      IsCompact K ∧
      (∀ t : unitInterval, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t : unitInterval, ∀ y ∈ B, Φ (t, y) = y) ∧
      ∀ t : unitInterval, ∀ x ∈ C, Φ (t, F (0, x)) = F ((t : ℝ), x) := by
  obtain ⟨Z, hZ, hcompact, hcore, htraj⟩ :=
    exists_stationary_relative_compact_velocity F hF C hC B hB hgeom W hW hWcover hzeroW hleft hright
  refine ⟨normedTimeDependentFlowDiffeotopy Z hZ hcompact, normedTimeFlowSupport Z,
    normedTimeFlowSupport_isCompact Z hcompact, ?_, ?_, ?_⟩
  · intro t y hy
    exact normedTimeDependentFlow_eq_self Z hZ hcompact hy (t : ℝ)
  · intro t y hy
    apply normedTimeDependentFlow_eq_solution Z hZ hcompact (γ := fun _ => y)
    · intro s
      rw [hcore s y hy]
      exact hasDerivAt_const s y
    · rfl
  · intro t x hx
    exact normedTimeDependentFlow_eq_solution Z hZ hcompact (fun s => htraj s x hx) rfl (t : ℝ)

/-- Pullback by the actual flow freezes every selected point and retains every
actual curve point in the protected plane set. -/
theorem exists_stationary_exterior_freezing
    (F : ℝ × Circle → Plane)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (C : Set Circle) (hC : IsCompact C) (B : Set Plane) (hB : IsClosed B)
    (hgeom : ∀ t x, x ∈ C → RegularFibreGeometry F t x)
    (W : Set (ℝ × Plane)) (hW : IsOpen W)
    (hWcover : ∀ t x, x ∈ C → F (t, x) ∈ B → circleTrack F (t, x) ∈ W)
    (hzeroW : ∀ t x, x ∈ C → circleTrack F (t, x) ∈ W →
      circleFamilyVelocity F (t, x) = 0)
    (hleft : ∀ t, t ≤ 0 → ∀ x, F (t, x) = F (0, x))
    (hright : ∀ t, 1 ≤ t → ∀ x, F (t, x) = F (1, x)) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane,
      (∀ t : unitInterval, ∀ x ∈ C,
        (Φ.timeSlice t).symm (F ((t : ℝ), x)) = F (0, x)) ∧
      (∀ t : unitInterval, ∀ x, F ((t : ℝ), x) ∈ B →
        (Φ.timeSlice t).symm (F ((t : ℝ), x)) = F ((t : ℝ), x)) := by
  obtain ⟨Φ, K, hK, hfixed, hcore, hfollow⟩ :=
    exists_stationary_relative_planeDiffeotopy F hF C hC B hB hgeom W hW hWcover hzeroW hleft hright
  refine ⟨Φ, ?_, ?_⟩
  · intro t x hx
    rw [← hfollow t x hx, ← TauCeti.Diffeotopy.timeSlice_apply]
    exact (Φ.timeSlice t).symm_apply_apply _
  · intro t x hx
    apply (Φ.timeSlice t).injective
    change Φ.timeSlice t ((Φ.timeSlice t).symm (F ((t : ℝ), x))) =
      Φ.timeSlice t (F ((t : ℝ), x))
    rw [(Φ.timeSlice t).apply_symm_apply]
    exact (hcore t (F ((t : ℝ), x)) hx).symm

/-- Actual node tracking supplies the selected fibre geometry. The zero-overlap
hypothesis concerns the actual source-reparametrized family, including its
source-motion velocity. -/
theorem exists_stationary_tracked_exterior_freezing
    {ι : Type*} (F : ℝ × Circle → Plane) (ρ : ℝ → CircleDiffeomorphism)
    (p : ℝ → ι → Circle) (partner : ι → ι)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun q : ℝ × Circle => ρ q.1 q.2))
    (hpinj : ∀ t, Injective (p t))
    (hpair : ∀ t i, F (t, p t i) = F (t, p t (partner i)))
    (htrans : ∀ t i, LinearIndependent ℝ
      ![angularTangent (fun x => F (t, x)) (p t i),
        angularTangent (fun x => F (t, x)) (p t (partner i))])
    (htrack : ∀ t i, ρ t (p 0 i) = p t i)
    (C : Set Circle) (hC : IsCompact C)
    (hreg : ∀ t x, x ∈ C →
      IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (t, y)) (ρ t x))
    (hcomplete : ∀ t x y, x ∈ C → ρ t x ≠ y →
      F (t, ρ t x) = F (t, y) →
      ∃ i, ρ t x = p t i ∧ y = p t (partner i))
    (B : Set Plane) (hB : IsClosed B)
    (W : Set (ℝ × Plane)) (hW : IsOpen W)
    (hWcover : ∀ t x, x ∈ C → F (t, ρ t x) ∈ B →
      circleTrack (sourceFamily F ρ) (t, x) ∈ W)
    (hzeroW : ∀ t x, x ∈ C → circleTrack (sourceFamily F ρ) (t, x) ∈ W →
      circleFamilyVelocity (sourceFamily F ρ) (t, x) = 0)
    (A : Set Circle) (hprotect : ∀ t x, x ∈ A → ρ t x = x)
    (hzero : ∀ x, ρ 0 x = x)
    (hFleft : ∀ t, t ≤ 0 → ∀ x, F (t, x) = F (0, x))
    (hFright : ∀ t, 1 ≤ t → ∀ x, F (t, x) = F (1, x))
    (hρleft : ∀ t, t ≤ 0 → ρ t = ρ 0)
    (hρright : ∀ t, 1 ≤ t → ρ t = ρ 1) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane, ∃ K : Set Plane,
      IsCompact K ∧
      (∀ t : unitInterval, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t : unitInterval, ∀ y ∈ B, Φ (t, y) = y) ∧
      (∀ t : unitInterval, ∀ x ∈ C,
        (Φ.timeSlice t).symm (F ((t : ℝ), ρ (t : ℝ) x)) = F (0, x)) ∧
      ∀ t : unitInterval, ∀ x ∈ A, F ((t : ℝ), x) ∈ B →
        (Φ.timeSlice t).symm (F ((t : ℝ), ρ (t : ℝ) x)) = F ((t : ℝ), x) := by
  have hG := sourceFamily_contMDiff hF hρ
  have hgeom := regularFibreGeometry_of_tracking F ρ p partner hF hpinj hpair
    htrans htrack C hreg hcomplete
  obtain ⟨Φ, K, hK, hfixed, hcore, hfollow⟩ :=
    exists_stationary_relative_planeDiffeotopy (sourceFamily F ρ) hG C hC B hB hgeom W hW
      hWcover hzeroW (sourceFamily_left F ρ hFleft hρleft) (sourceFamily_right F ρ hFright hρright)
  refine ⟨Φ, K, hK, hfixed, hcore, ?_, ?_⟩
  · intro t x hx
    change (Φ.timeSlice t).symm (sourceFamily F ρ ((t : ℝ), x)) = F (0, x)
    rw [← hfollow t x hx, ← TauCeti.Diffeotopy.timeSlice_apply,
      (Φ.timeSlice t).symm_apply_apply]
    simp only [sourceFamily, hzero]
  · intro t x hx hxB
    rw [hprotect (t : ℝ) x hx]
    apply (Φ.timeSlice t).injective
    change Φ.timeSlice t ((Φ.timeSlice t).symm (F ((t : ℝ), x))) =
      Φ.timeSlice t (F ((t : ℝ), x))
    rw [(Φ.timeSlice t).apply_symm_apply]
    exact (hcore t (F ((t : ℝ), x)) hxB).symm

end KnotHolonomy.Unknotting.DiagramEquivalence.RelativeStationaryFreezing

