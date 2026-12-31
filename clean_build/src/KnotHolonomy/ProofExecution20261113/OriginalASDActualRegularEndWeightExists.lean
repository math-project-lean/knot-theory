import KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports
import KnotHolonomy.ProofExecution20261113.OriginalASDSourceRegularProfileHasNormalizedWeight

noncomputable section
open Set Manifold Bundle KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff Manifold

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192

open Filter Function ContinuousLinearMap
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SingularAnalysis

private abbrev V4 := Model 4

private theorem actual_open_ends_disjoint {K : Representative} (disk : ImmersedDisk K) :
    Disjoint (Set.range (ASDGeometry.openEndMap (d := disk) false))
      (Set.range (ASDGeometry.openEndMap (d := disk) true)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, rfl⟩ ⟨b, h⟩
  rw [actual_openEnd_eq_attached_boundary, actual_openEnd_eq_attached_boundary] at h
  have ht : (0 : ℝ) < b.2.val := b.2.property
  have he := positive_attachment_representative_is_unique (Completion.AmbientBoundary disk)
    (Quotient.exact h) ht
  have hb : Completion.outerBoundary disk b.1 = Completion.innerBoundary disk a.1 :=
    congrArg Prod.fst (Sum.inr.inj he)
  exact (Set.disjoint_left.mp (global_collar_ranges_disjoint disk))
    ⟨(b.1, globalCollarTimeZero disk), rfl⟩
    ⟨(a.1, globalCollarTimeZero disk), (congrArg Subtype.val hb).symm⟩

private theorem openEnd_isOpenEmbedding {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (e : Bool) :
    Topology.IsOpenEmbedding (ASDGeometry.openEndMap (d := d) e) := by
  cases e
  · exact G.innerOpenEnd_openEmbedding
  · exact G.outerOpenEnd_openEmbedding

private theorem completed_height_smooth_on_open_end {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (e : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (actualCompletedHeight d)
      (Set.range (ASDGeometry.openEndMap (d := d) e)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro x hx
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨ch, hch, hsrc, _, hinv⟩ := original_actual_open_end_has_smooth_inverse_coordinates G e p
  have hpS : p ∈ ch.source := by rw [hsrc]; exact mem_univ p
  have hxT : ASDGeometry.openEndMap (d := d) e p ∈ ch.target := by
    rw [← hch p]
    exact ch.map_source hpS
  have htime : ContMDiff Completion.ambientEndModel 𝓘(ℝ, ℝ) ∞
      (fun w : UnitS3 × Completion.PositiveTime => w.2.val) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := Completion.positiveTimeOpen)).comp contMDiff_snd
  have hm : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun y => (ch.symm y).2.val)
      (ASDGeometry.openEndMap (d := d) e p) :=
    htime.contMDiffAt.comp _ (hinv _ hxT)
  refine (hm.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [ch.open_target.mem_nhds hxT] with y hy
  have hval : ASDGeometry.openEndMap (d := d) e (ch.symm y) = y :=
    (hch (ch.symm y)).symm.trans (ch.right_inv hy)
  conv_lhs => rw [← hval]
  exact actualCompletedHeight_openEnd d e (ch.symm y)

private def extendEnd {M : Type*} (R : Set M) (h : M → ℝ) (v : ℝ → ℝ) (off : ℝ) (x : M) : ℝ :=
  @ite ℝ (x ∈ R) (Classical.propDecidable _) (v (h x)) off

private theorem extendEnd_mem {M : Type*} {R : Set M} {h : M → ℝ}
    {v : ℝ → ℝ} {off : ℝ} {x : M} (hx : x ∈ R) :
    extendEnd R h v off x = v (h x) := by
  rw [extendEnd, ite_eq_left hx]

private theorem extendEnd_notMem {M : Type*} {R : Set M} {h : M → ℝ}
    {v : ℝ → ℝ} {off : ℝ} {x : M} (hx : x ∉ R) :
    extendEnd R h v off x = off := by
  rw [extendEnd, ite_eq_right hx]

private theorem extendEnd_smooth {M : Type*} [TopologicalSpace M] [ChartedSpace V4 M]
    {R Far : Set M} (hR : IsOpen R) (hFar : IsClosed Far) (hSub : Far ⊆ R)
    {height : M → ℝ} (hHeight : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ height R)
    {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (off : ℝ)
    (hDef : ∀ x ∈ R, x ∉ Far → v (height x) = off) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (extendEnd R height v off) := by
  intro x
  by_cases hx : x ∈ R
  · have hg : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (v ∘ height) x :=
      ((contMDiff_iff_contDiff.mpr hv) (height x)).comp x
        ((hHeight x hx).contMDiffAt (hR.mem_nhds hx))
    apply hg.congr_of_eventuallyEq
    filter_upwards [hR.mem_nhds hx] with y hy
    exact extendEnd_mem hy
  · have hxFar : x ∈ Farᶜ := fun h => hx (hSub h)
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hFar.isOpen_compl.mem_nhds hxFar] with y hy
    by_cases h : y ∈ R
    · exact (extendEnd_mem h).trans (hDef y h hy)
    · exact extendEnd_notMem h

private theorem tangential_apply (z : V4) :
    ASDGeometry.tangentialProjection z 0 = z 0 ∧
    ASDGeometry.tangentialProjection z 1 = z 1 ∧
    ASDGeometry.tangentialProjection z 2 = 0 ∧
    ASDGeometry.tangentialProjection z 3 = 0 := by
  simp [ASDGeometry.tangentialProjection, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

private theorem normalInclusion_apply (v : Model 2) :
    ASDGeometry.normalInclusion v 0 = 0 ∧
    ASDGeometry.normalInclusion v 1 = 0 ∧
    ASDGeometry.normalInclusion v 2 = v 0 ∧
    ASDGeometry.normalInclusion v 3 = v 1 := by
  simp [ASDGeometry.normalInclusion, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

private theorem normalProjection_apply (z : V4) :
    ASDGeometry.normalProjection z 0 = z 2 ∧
    ASDGeometry.normalProjection z 1 = z 3 := by
  simp [ASDGeometry.normalProjection, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

private theorem tangential_add_normal (z : V4) :
    ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion (ASDGeometry.normalProjection z) = z := by
  ext i
  fin_cases i <;>
    simp [tangential_apply, normalInclusion_apply, normalProjection_apply]

private theorem normalUniformizingCoordinates_apply (ν : ℕ) (z : V4) :
    ASDGeometry.normalUniformizingCoordinates ν z 0 = z 0 ∧
    ASDGeometry.normalUniformizingCoordinates ν z 1 = z 1 ∧
    ASDGeometry.normalUniformizingCoordinates ν z 2 =
      NormalCone.coverMap ν (ASDGeometry.normalProjection z) 0 ∧
    ASDGeometry.normalUniformizingCoordinates ν z 3 =
      NormalCone.coverMap ν (ASDGeometry.normalProjection z) 1 := by
  simp [ASDGeometry.normalUniformizingCoordinates, tangential_apply, normalInclusion_apply]

private theorem tangential_comp_normalUniformizing (ν : ℕ) (z : V4) :
    ASDGeometry.tangentialProjection (ASDGeometry.normalUniformizingCoordinates ν z) =
      ASDGeometry.tangentialProjection z := by
  ext i
  fin_cases i <;>
    simp [tangential_apply, normalUniformizingCoordinates_apply]

private theorem tangential_comp_deck (ν : ℕ) (k : ℤ) (z : V4) :
    ASDGeometry.tangentialProjection (ASDAdjoint.deckCoordinates ν k z) =
      ASDGeometry.tangentialProjection z := by
  ext i
  fin_cases i <;>
    simp [ASDAdjoint.deckCoordinates, tangential_apply, normalInclusion_apply]

private theorem normalCone_coverMap_one (v : E2) : NormalCone.coverMap 1 v = v := by
  by_cases hv : v = 0
  · simp [hv, NormalCone.coverMap]
  · have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    conv_lhs => rw [← NormalCone.polarPoint_norm_arg v]
    rw [NormalCone.coverMap_polarPoint 1 hp]
    simp [NormalCone.coveredPolar, NormalCone.angleCover_apply, NormalCone.polarPoint_norm_arg]

private theorem normalUniformizingCoordinates_one (z : V4) :
    ASDGeometry.normalUniformizingCoordinates 1 z = z := by
  simp [ASDGeometry.normalUniformizingCoordinates, normalCone_coverMap_one, tangential_add_normal]

private theorem normalUniformizingCoordinates_dist_axis (ν : ℕ) {p₀ : V4}
    (hp₀ : p₀ 2 = 0 ∧ p₀ 3 = 0) (z : V4) :
    ‖ASDGeometry.normalUniformizingCoordinates ν z - p₀‖ = ‖z - p₀‖ := by
  have hsq : ‖ASDGeometry.normalUniformizingCoordinates ν z - p₀‖ ^ 2 = ‖z - p₀‖ ^ 2 := by
    have hcov : ‖NormalCone.coverMap ν (ASDGeometry.normalProjection z)‖ ^ 2 =
        ‖ASDGeometry.normalProjection z‖ ^ 2 := by
      rw [NormalCone.coverMap_norm]
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four,
      Fin.sum_univ_two, PiLp.sub_apply, normalUniformizingCoordinates_apply,
      normalProjection_apply, hp₀.1, hp₀.2, sub_zero] at hcov ⊢
    linarith
  nlinarith [norm_nonneg (ASDGeometry.normalUniformizingCoordinates ν z - p₀),
    norm_nonneg (z - p₀)]

private theorem tangential_dist_le_axis {p₀ : V4} (hp₀ : p₀ 2 = 0 ∧ p₀ 3 = 0) (z : V4) :
    ‖ASDGeometry.tangentialProjection z - p₀‖ ≤ ‖z - p₀‖ := by
  have hsq : ‖ASDGeometry.tangentialProjection z - p₀‖ ^ 2 ≤ ‖z - p₀‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four,
      PiLp.sub_apply, tangential_apply, hp₀.1, hp₀.2, sub_zero]
    nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
  nlinarith [norm_nonneg (ASDGeometry.tangentialProjection z - p₀), norm_nonneg (z - p₀)]

private theorem normalUniformizingCoordinates_ray_surj {ν : ℕ} (hν : ν ≠ 0)
    {y w : V4} (hy : y 2 = 0 ∧ y 3 = 0) (hw : w 0 = 0 ∧ w 1 = 0) :
    ∃ u : V4, u 0 = 0 ∧ u 1 = 0 ∧ ‖u‖ = ‖w‖ ∧
      ∀ s : ℝ, 0 ≤ s → ASDGeometry.normalUniformizingCoordinates ν (y + s • u) = y + s • w := by
  by_cases hwn : w = 0
  · subst hwn
    refine ⟨0, by simp, by simp, by simp, fun s _ => ?_⟩
    ext i
    fin_cases i <;>
      simp [normalUniformizingCoordinates_apply, hy.1, hy.2, NormalCone.coverMap,
        show ASDGeometry.normalProjection y = 0 by ext j; fin_cases j <;> simp [normalProjection_apply, hy.1, hy.2]]
  · let v : E2 := ASDGeometry.normalProjection w
    have hvne : v ≠ 0 := by
      intro hv0
      apply hwn
      ext i
      fin_cases i
      · exact hw.1
      · exact hw.2
      · simpa [v, normalProjection_apply] using congrFun (congrArg WithLp.ofLp hv0) 0
      · simpa [v, normalProjection_apply] using congrFun (congrArg WithLp.ofLp hv0) 1
    let θ : ℝ := (KnotHolonomy.Dots.Development.ReferenceConnection.normalComplexCLM v).arg / (ν : ℝ)
    let u2 : E2 := NormalCone.polarPoint (‖v‖, θ)
    let u : V4 := ASDGeometry.normalInclusion u2
    have hnu : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
    have hu01 : u 0 = 0 ∧ u 1 = 0 := ⟨(normalInclusion_apply u2).1, (normalInclusion_apply u2).2.1⟩
    have hunorm : ‖u‖ = ‖w‖ := by
      have hsq : ‖u‖ ^ 2 = ‖w‖ ^ 2 := by
        have hvsq : ‖u2‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [NormalCone.polarPoint_norm, abs_of_nonneg (norm_nonneg _)]
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four,
          Fin.sum_univ_two, u, normalInclusion_apply, hw.1, hw.2, v, normalProjection_apply] at hvsq ⊢
        linarith
      nlinarith [norm_nonneg u, norm_nonneg w]
    refine ⟨u, hu01.1, hu01.2, hunorm, fun s hs => ?_⟩
    rcases hs.eq_or_lt with rfl | hspos
    · ext i
      fin_cases i <;>
        simp [normalUniformizingCoordinates_apply, hy.1, hy.2, NormalCone.coverMap,
          show ASDGeometry.normalProjection y = 0 by ext j; fin_cases j <;> simp [normalProjection_apply, hy.1, hy.2]]
    · have hproj : ASDGeometry.normalProjection (y + s • u) = NormalCone.polarPoint (s * ‖v‖, θ) := by
        ext j
        have hnp : ASDGeometry.normalProjection y = 0 := by
          ext k; fin_cases k <;> simp [normalProjection_apply, hy.1, hy.2]
        have hnu2 : ASDGeometry.normalProjection u = u2 := by
          ext k; fin_cases k <;> simp [u, normalProjection_apply, normalInclusion_apply]
        rw [map_add, map_smul, hnp, zero_add, hnu2]
        simp [u2, NormalCone.polarPoint, mul_smul]
      have hpos : 0 < s * ‖v‖ := mul_pos hspos (norm_pos_iff.mpr hvne)
      have hcov : NormalCone.coverMap ν (ASDGeometry.normalProjection (y + s • u)) = s • v := by
        rw [hproj, NormalCone.coverMap_polarPoint ν hpos]
        have hang : (ν : ℝ) * θ = (KnotHolonomy.Dots.Development.ReferenceConnection.normalComplexCLM v).arg := by
          dsimp [θ]; field_simp
        change NormalCone.polarPoint (s * ‖v‖, (ν : ℝ) * θ) = s • v
        rw [hang]
        have hmul : NormalCone.polarPoint (s * ‖v‖, (KnotHolonomy.Dots.Development.ReferenceConnection.normalComplexCLM v).arg) =
            s • NormalCone.polarPoint (‖v‖, (KnotHolonomy.Dots.Development.ReferenceConnection.normalComplexCLM v).arg) := by
          simp [NormalCone.polarPoint, mul_smul]
        rw [hmul, NormalCone.polarPoint_norm_arg]
      ext i
      fin_cases i
      · simp [normalUniformizingCoordinates_apply, hu01.1, hw.1]
      · simp [normalUniformizingCoordinates_apply, hu01.2, hw.2]
      · change (ASDGeometry.normalUniformizingCoordinates ν (y + s • u)) 2 = (y + s • w) 2
        rw [(normalUniformizingCoordinates_apply _ _).2.2.1, hcov]
        simp [hy.1, v, normalProjection_apply]
      · change (ASDGeometry.normalUniformizingCoordinates ν (y + s • u)) 3 = (y + s • w) 3
        rw [(normalUniformizingCoordinates_apply _ _).2.2.2, hcov]
        simp [hy.2, v, normalProjection_apply]

private theorem deckCircle_one_ne_one {ν : ℕ} (hν : 2 ≤ ν) :
    (ASDAdjoint.deckCircle ν 1 : ℂ) ≠ 1 := by
  intro h
  have hcoe : Complex.exp (↑(2 * Real.pi * (1 : ℤ) / (ν : ℝ)) * Complex.I) = 1 := by
    simpa [ASDAdjoint.deckCircle, Circle.coe_exp] using h
  rw [Complex.exp_eq_one_iff] at hcoe
  obtain ⟨m, hm⟩ := hcoe
  have hre : 2 * Real.pi * (1 : ℤ) / (ν : ℝ) = (m : ℝ) * (2 * Real.pi) := by
    have hIm := congrArg Complex.im hm
    simpa [mul_assoc] using hIm
  have hpi : 2 * Real.pi ≠ 0 := by positivity [Real.pi_pos]
  have hnu : (ν : ℝ) ≠ 0 := by positivity
  have h1 : (1 : ℝ) = (m : ℝ) * (ν : ℝ) := by
    have : 2 * Real.pi / (ν : ℝ) = (m : ℝ) * (2 * Real.pi) := by simpa using hre
    have h2 : (2 * Real.pi) * (1 / (ν : ℝ)) = (2 * Real.pi) * (m : ℝ) := by
      calc (2 * Real.pi) * (1 / (ν : ℝ)) = 2 * Real.pi / (ν : ℝ) := by ring
        _ = (m : ℝ) * (2 * Real.pi) := this
        _ = (2 * Real.pi) * (m : ℝ) := by ring
    have h3 : 1 / (ν : ℝ) = (m : ℝ) := mul_left_cancel₀ hpi h2
    field_simp [hnu] at h3
    linarith
  have hm_int : (1 : ℤ) = m * (ν : ℤ) := by exact_mod_cast h1
  have hlt : (m : ℤ).natAbs * ν = 1 := by
    have := congrArg Int.natAbs hm_int
    simpa [Int.natAbs_mul] using this.symm
  have hle : ν ≤ 1 := by
    have hpos : 0 < (m : ℤ).natAbs := by
      by_contra h0
      have : (m : ℤ).natAbs = 0 := by omega
      rw [this, zero_mul] at hlt
      omega
    nlinarith
  omega

private theorem normal_fderiv_zero_of_deck_invariant {ν : ℕ} (hν : 2 ≤ ν)
    {O : Set V4} (hO : IsOpen O) {time : V4 → ℝ} (hTime : ContDiffOn ℝ ∞ time O)
    (hDeck : MapsTo (ASDAdjoint.deckCoordinates ν 1) O O ∧
      EqOn (time ∘ ASDAdjoint.deckCoordinates ν 1) time O)
    {y : V4} (hyO : y ∈ O) (hy : y 2 = 0 ∧ y 3 = 0)
    {u : V4} (hu : u 0 = 0 ∧ u 1 = 0) :
    fderiv ℝ time y u = 0 := by
  let D : V4 →L[ℝ] V4 :=
    ASDGeometry.tangentialProjection +
      ASDGeometry.normalInclusion.comp
        ((CompatibleCover.normalRotation (ASDAdjoint.deckCircle ν 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ASDGeometry.normalProjection)
  have hDeq : (D : V4 → V4) = ASDAdjoint.deckCoordinates ν 1 := by
    funext z; rfl
  have hDy : D y = y := by
    have hnp : ASDGeometry.normalProjection y = 0 := by
      ext j; fin_cases j <;> simp [normalProjection_apply, hy.1, hy.2]
    have ht : ASDGeometry.tangentialProjection y = y := by
      ext i; fin_cases i <;> simp [tangential_apply, hy.1, hy.2]
    simp [D, hnp, ht]
  have hdt : HasFDerivAt time (fderiv ℝ time y) y :=
    ((hTime y hyO).contDiffAt (hO.mem_nhds hyO)).differentiableAt (by simp) |>.hasFDerivAt
  have hcomp : HasFDerivAt (time ∘ D) ((fderiv ℝ time y).comp D) y := by
    have hdt' : HasFDerivAt time (fderiv ℝ time y) (D y) := by rwa [hDy]
    exact hdt'.comp y D.hasFDerivAt
  have hEqGerm : (time ∘ D) =ᶠ[𝓝 y] time := by
    filter_upwards [hO.mem_nhds hyO] with z hz
    rw [Function.comp_apply, hDeq]
    exact hDeck.2 hz
  have hfEq : (fderiv ℝ time y).comp D = fderiv ℝ time y :=
    (hcomp.congr_of_eventuallyEq hEqGerm.symm).unique hdt
  let L : E2 →L[ℝ] ℝ := (fderiv ℝ time y).comp ASDGeometry.normalInclusion
  have hLrot (v : E2) : L (CompatibleCover.normalRotation (ASDAdjoint.deckCircle ν 1) v) = L v := by
    have hDv : D (ASDGeometry.normalInclusion v) =
        ASDGeometry.normalInclusion (CompatibleCover.normalRotation (ASDAdjoint.deckCircle ν 1) v) := by
      have ht : ASDGeometry.tangentialProjection (ASDGeometry.normalInclusion v) = 0 := by
        ext i; fin_cases i <;> simp [tangential_apply, normalInclusion_apply]
      have hnp : ASDGeometry.normalProjection (ASDGeometry.normalInclusion v) = v := by
        ext j; fin_cases j <;> simp [normalProjection_apply, normalInclusion_apply]
      simp [D, ht, hnp]
    have := DFunLike.congr_fun hfEq (ASDGeometry.normalInclusion v)
    simpa [L, hDv] using this
  let Lc : ℂ →ₗ[ℝ] ℝ := L.toLinearMap.comp Complex.orthonormalBasisOneI.repr.toLinearEquiv.toLinearMap
  have hLc (z : ℂ) : Lc ((ASDAdjoint.deckCircle ν 1 : ℂ) * z) = Lc z := by
    have hrot : Complex.orthonormalBasisOneI.repr ((ASDAdjoint.deckCircle ν 1 : ℂ) * z) =
        CompatibleCover.normalRotation (ASDAdjoint.deckCircle ν 1) (Complex.orthonormalBasisOneI.repr z) := by
      apply CompatibleCover.normalComplexCLM_injective
      rw [CompatibleCover.normalRotation_complex]
      change Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr _) =
        (ASDAdjoint.deckCircle ν 1 : ℂ) *
          Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr z)
      simp
    change L (Complex.orthonormalBasisOneI.repr ((ASDAdjoint.deckCircle ν 1 : ℂ) * z)) =
      L (Complex.orthonormalBasisOneI.repr z)
    rw [hrot]
    exact hLrot _
  have hne : (ASDAdjoint.deckCircle ν 1 : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (deckCircle_one_ne_one hν)
  have hLc0 (w : ℂ) : Lc w = 0 := by
    let z : ℂ := ((ASDAdjoint.deckCircle ν 1 : ℂ) - 1)⁻¹ * w
    have hw : w = (ASDAdjoint.deckCircle ν 1 : ℂ) * z - z := by
      dsimp [z]
      calc w = ((ASDAdjoint.deckCircle ν 1 : ℂ) - 1) * (((ASDAdjoint.deckCircle ν 1 : ℂ) - 1)⁻¹ * w) := by
            rw [mul_inv_cancel_left₀ hne]
        _ = (ASDAdjoint.deckCircle ν 1 : ℂ) * (((ASDAdjoint.deckCircle ν 1 : ℂ) - 1)⁻¹ * w) -
            (((ASDAdjoint.deckCircle ν 1 : ℂ) - 1)⁻¹ * w) := by ring
    rw [hw, map_sub, hLc z, sub_self]
  have huEq : u = ASDGeometry.normalInclusion (ASDGeometry.normalProjection u) := by
    ext i
    fin_cases i <;> simp [normalInclusion_apply, normalProjection_apply, hu.1, hu.2]
  rw [huEq]
  change L (ASDGeometry.normalProjection u) = 0
  have hback : ASDGeometry.normalProjection u =
      Complex.orthonormalBasisOneI.repr
        (Complex.orthonormalBasisOneI.repr.symm (ASDGeometry.normalProjection u)) :=
    (Complex.orthonormalBasisOneI.repr.apply_symm_apply _).symm
  rw [hback]
  exact hLc0 _

private theorem actualTangential_normal_zero {u : V4} (hu : u 0 = 0 ∧ u 1 = 0) :
    actualTangentialCoordinateProjection u = 0 := by
  ext j
  fin_cases j <;>
    simp [actualTangentialCoordinateProjection, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, hu.1, hu.2]

private theorem actualNormalQuarterTurn_inner_self (v : E2) :
    inner ℝ (actualNormalQuarterTurn v) v = 0 := by
  simp [actualNormalQuarterTurn, PiLp.inner_apply, Fin.sum_univ_two,
    EuclideanSpace.basisFun_apply]
  ring

private theorem actualCoverMetricValue_normal_const (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) {u : V4} (hu : u 0 = 0 ∧ u 1 = 0) (z : V4) :
    actualCoverMetricValue ν b a z u u =
      inner ℝ (ASDGeometry.normalProjection u) (ASDGeometry.normalProjection u) := by
  have ht : actualTangentialCoordinateProjection u = 0 := actualTangential_normal_zero hu
  have hsh : actualNormalConnectionShear ν a z u = 0 := by
    simp [actualNormalConnectionShear, ht]
  have hcf : actualNormalCoverCoframe ν a z u = u := by
    change u + actualNormalConnectionShear ν a z u = u
    rw [hsh, add_zero]
  simp [actualCoverMetricValue, ht, hcf]

private theorem actualCoverMetricValue_ray_const (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) {y u : V4} (hy : y 2 = 0 ∧ y 3 = 0)
    (hu : u 0 = 0 ∧ u 1 = 0) (v : V4) (s : ℝ) :
    actualCoverMetricValue ν b a (y + s • u) v u =
      inner ℝ (ASDGeometry.normalProjection v) (ASDGeometry.normalProjection u) := by
  have ht : actualTangentialCoordinateProjection u = 0 := actualTangential_normal_zero hu
  have hshU : actualNormalConnectionShear ν a (y + s • u) u = 0 := by
    simp [actualNormalConnectionShear, ht]
  have hcfU : actualNormalCoverCoframe ν a (y + s • u) u = u := by
    change u + actualNormalConnectionShear ν a (y + s • u) u = u
    rw [hshU, add_zero]
  have hnpY : ASDGeometry.normalProjection y = 0 := by
    ext j; fin_cases j <;> simp [normalProjection_apply, hy.1, hy.2]
  have hnpZ : ASDGeometry.normalProjection (y + s • u) = s • ASDGeometry.normalProjection u := by
    rw [map_add, map_smul, hnpY, zero_add]
  have hnpInc (w : E2) : ASDGeometry.normalProjection (ASDGeometry.normalInclusion w) = w := by
    ext j; fin_cases j <;> simp [normalProjection_apply, normalInclusion_apply]
  have hcfV : ASDGeometry.normalProjection (actualNormalCoverCoframe ν a (y + s • u) v) =
      ASDGeometry.normalProjection v +
        (((1 / (ν : ℝ)) • a (actualTangentialCoordinateProjection (y + s • u))
          (actualTangentialCoordinateProjection v)) * s) •
          actualNormalQuarterTurn (ASDGeometry.normalProjection u) := by
    change ASDGeometry.normalProjection (v + actualNormalConnectionShear ν a (y + s • u) v) = _
    rw [map_add]
    congr 1
    simp only [actualNormalConnectionShear, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      hnpZ, map_smul, hnpInc, smul_smul]
  rw [actualCoverMetricValue, ht, hcfU, hcfV]
  simp only [map_zero, zero_add, inner_add_left,
    inner_smul_left, RCLike.conj_to_real, actualNormalQuarterTurn_inner_self, mul_zero, add_zero]

private theorem chartMetric_eq_originalCoverMetricLinear (g : SmoothMetric (n := 4) V4)
    (z : V4) (i j : Fin 4) :
    CovariantSobolev.chartMetric g 0 z i j =
      originalCoverMetricLinear g z (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j) := by
  simp only [CovariantSobolev.chartMetric, original_cover_metric_linear_value, chartFrame]
  change (g.tensor z)
    ((mfderiv 𝓘(ℝ, V4) 𝓘(ℝ, V4) id z) ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))
    ((mfderiv 𝓘(ℝ, V4) 𝓘(ℝ, V4) id z) ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.basisFun (Fin 4) ℝ j))) = _
  simp only [mfderiv_id]
  rfl

private theorem cover_christoffel_radial_zero
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (gc : SmoothMetric (n := 4) V4)
    (hMetric : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
      ∀ u v : V4,
        originalCoverMetricLinear gc z.val u v =
          S.metricData.metric.tensor (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
            (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z u)
            (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z v))
    {y u : V4} (hy : y 2 = 0 ∧ y 3 = 0) (hu : u 0 = 0 ∧ u 1 = 0) {t : ℝ}
    (hxU : y + t • u ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) :
    originalCoverChristoffelLinear gc (y + t • u) u u = 0 := by
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource S.completion ν C.chart
  let b := S.metricData.surfaceMetrics s
  let a := S.metricData.normalConnections s
  have ha : ContDiff ℝ ∞ a := hGeom.metric.2.1.2.1 s
  let gcov := actualCoverSmoothMetric ν b a ha
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion ν C.chart
  have hEqOff (v w : V4) :
      EqOn (fun z => originalCoverMetricLinear gc z v w)
        (fun z => actualCoverMetricValue ν b a z v w)
        (ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart) := by
    intro z hz
    dsimp only
    let Z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart := ⟨z, hz⟩
    change originalCoverMetricLinear gc Z.val v w = actualCoverMetricValue ν b a Z.val v w
    rw [hMetric Z v w, actual_raw_original_metric_is_same_bundled_cover_pullback S hGeom s Z v w]
    rfl
  have hEqU (v w : V4) :
      EqOn (fun z => originalCoverMetricLinear gc z v w)
        (fun z => actualCoverMetricValue ν b a z v w) U := by
    have hcont1 : ContinuousOn (fun z => originalCoverMetricLinear gc z v w) U :=
      (original_cover_metric_pairing_smooth gc v w).continuous.continuousOn
    have hcont2 : ContinuousOn (fun z => actualCoverMetricValue ν b a z v w) U :=
      (original_cover_metric_pairing_smooth gcov v w).continuous.continuousOn
    exact (hEqOff v w).of_subset_closure hcont1 hcont2 (fun _ hz => hz.1)
      (actual_full_source_subset_closure_off_axis ν C.chart)
  let x := y + t • u
  have hxGerm (v w : V4) :
      (fun z => originalCoverMetricLinear gc z v w) =ᶠ[𝓝 x]
        (fun z => actualCoverMetricValue ν b a z v w) := by
    filter_upwards [hU.mem_nhds hxU] with z hz using hEqU v w hz
  have hduu (w : V4) : fderiv ℝ (fun z => originalCoverMetricLinear gc z u u) x w = 0 := by
    have hconst : (fun z => originalCoverMetricLinear gc z u u) =ᶠ[𝓝 x]
        fun _ => inner ℝ (ASDGeometry.normalProjection u) (ASDGeometry.normalProjection u) :=
      (hxGerm u u).mono fun z hz => hz.trans (actualCoverMetricValue_normal_const ν b a hu z)
    rw [hconst.fderiv_eq (𝕜 := ℝ)]
    simp
  have hdvu (v : V4) : fderiv ℝ (fun z => originalCoverMetricLinear gc z v u) x u = 0 := by
    have hdiff : HasFDerivAt (fun z => originalCoverMetricLinear gc z v u)
        (fderiv ℝ (fun z => originalCoverMetricLinear gc z v u) x) (x + (0 : ℝ) • u) := by
      simpa using ((original_cover_metric_pairing_smooth gc v u).differentiable (by simp) x).hasFDerivAt
    have hline : HasDerivAt (fun r : ℝ => x + r • u) u 0 := by
      have h1 : HasDerivAt (fun r : ℝ => x + r • u) (0 + (1 : ℝ) • u) 0 :=
        (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const u)
      simpa using h1
    have hcomp : HasDerivAt (fun r : ℝ => originalCoverMetricLinear gc (x + r • u) v u)
        (fderiv ℝ (fun z => originalCoverMetricLinear gc z v u) x u) 0 := by
      simpa [Function.comp_def] using hdiff.comp_hasDerivAt 0 hline
    have hline_cont : Continuous (fun r : ℝ => x + r • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hconst : (fun r : ℝ => originalCoverMetricLinear gc (x + r • u) v u) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => inner ℝ (ASDGeometry.normalProjection v) (ASDGeometry.normalProjection u) := by
      have h0 : x + (0 : ℝ) • u ∈ U := by simpa [x] using hxU
      filter_upwards [(hU.preimage hline_cont).mem_nhds h0] with r hr
      have hxr : x + r • u = y + (t + r) • u := by
        dsimp [x]; rw [add_smul, add_assoc]
      have heq1 : originalCoverMetricLinear gc (x + r • u) v u =
          actualCoverMetricValue ν b a (x + r • u) v u := hEqU v u hr
      rw [heq1, hxr]
      exact actualCoverMetricValue_ray_const ν b a hy hu v (t + r)
    have hzero : HasDerivAt (fun r : ℝ => originalCoverMetricLinear gc (x + r • u) v u) 0 0 :=
      (hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hconst
    exact hcomp.unique hzero
  have hsymm (v w : V4) : (fun z => originalCoverMetricLinear gc z v w) =
      (fun z => originalCoverMetricLinear gc z w v) :=
    funext fun z => gc.symmetric z _ _
  have hu_expand : u = ∑ i : Fin 4, u i • EuclideanSpace.basisFun (Fin 4) ℝ i := by
    simpa [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr u).symm
  have hdiff_ij (i j : Fin 4) :
      HasFDerivAt (fun z => originalCoverMetricLinear gc z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j))
        (fderiv ℝ (fun z => originalCoverMetricLinear gc z
          (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)) x) x :=
    ((original_cover_metric_pairing_smooth gc _ _).differentiable (by simp) x).hasFDerivAt
  have hscale_fderiv : ∀ {f : V4 → ℝ} {L : V4 →L[ℝ] ℝ} (c : ℝ),
      HasFDerivAt f L x → HasFDerivAt (fun z => c * f z) (c • L) x := fun c hf => by
    simpa [Pi.smul_def, smul_eq_mul] using hf.const_smul c
  have hfderiv_bilin_l (l : Fin 4) :
      ∑ i : Fin 4, ∑ j : Fin 4, u i * u j *
        (fderiv ℝ (fun z => CovariantSobolev.chartMetric gc 0 z l j) x (EuclideanSpace.basisFun (Fin 4) ℝ i) +
         fderiv ℝ (fun z => CovariantSobolev.chartMetric gc 0 z i l) x (EuclideanSpace.basisFun (Fin 4) ℝ j) -
         fderiv ℝ (fun z => CovariantSobolev.chartMetric gc 0 z i j) x (EuclideanSpace.basisFun (Fin 4) ℝ l)) = 0 := by
    have h1 : (∑ i : Fin 4, ∑ j : Fin 4, u i * u j *
        fderiv ℝ (fun z => originalCoverMetricLinear gc z (EuclideanSpace.basisFun (Fin 4) ℝ l)
          (EuclideanSpace.basisFun (Fin 4) ℝ j)) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
        fderiv ℝ (fun z => originalCoverMetricLinear gc z (EuclideanSpace.basisFun (Fin 4) ℝ l) u) x u := by
      have hfun : (fun z => originalCoverMetricLinear gc z (EuclideanSpace.basisFun (Fin 4) ℝ l) u) =
          fun z => ∑ j : Fin 4, u j * originalCoverMetricLinear gc z
            (EuclideanSpace.basisFun (Fin 4) ℝ l) (EuclideanSpace.basisFun (Fin 4) ℝ j) := by
        funext z
        conv_lhs => rw [hu_expand]
        simp [map_sum, map_smul, smul_eq_mul]
      have hfd : HasFDerivAt
          (fun z => ∑ j : Fin 4, u j * originalCoverMetricLinear gc z
            (EuclideanSpace.basisFun (Fin 4) ℝ l) (EuclideanSpace.basisFun (Fin 4) ℝ j))
          (∑ j : Fin 4, u j • fderiv ℝ (fun z => originalCoverMetricLinear gc z
            (EuclideanSpace.basisFun (Fin 4) ℝ l) (EuclideanSpace.basisFun (Fin 4) ℝ j)) x) x :=
        HasFDerivAt.fun_sum fun j _ => hscale_fderiv (u j) (hdiff_ij l j)
      rw [hfun, hfd.fderiv]
      simp only [sum_apply, smul_apply, smul_eq_mul]
      conv_rhs =>
        arg 2; ext j; arg 2; rw [hu_expand]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have h2 : (∑ i : Fin 4, ∑ j : Fin 4, u i * u j *
        fderiv ℝ (fun z => originalCoverMetricLinear gc z (EuclideanSpace.basisFun (Fin 4) ℝ i)
          (EuclideanSpace.basisFun (Fin 4) ℝ l)) x (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
        fderiv ℝ (fun z => originalCoverMetricLinear gc z (EuclideanSpace.basisFun (Fin 4) ℝ l) u) x u := by
      have hswap : ∀ i : Fin 4,
          (fun z => originalCoverMetricLinear gc z (EuclideanSpace.basisFun (Fin 4) ℝ i)
            (EuclideanSpace.basisFun (Fin 4) ℝ l)) =
          (fun z => originalCoverMetricLinear gc z (EuclideanSpace.basisFun (Fin 4) ℝ l)
            (EuclideanSpace.basisFun (Fin 4) ℝ i)) := fun i => hsymm _ _
      simp_rw [hswap]
      rw [Finset.sum_comm]
      rw [show (∑ j : Fin 4, ∑ i : Fin 4, u i * u j *
          fderiv ℝ (fun z => originalCoverMetricLinear gc z (EuclideanSpace.basisFun (Fin 4) ℝ l)
            (EuclideanSpace.basisFun (Fin 4) ℝ i)) x (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
          (∑ i : Fin 4, ∑ j : Fin 4, u i * u j *
          fderiv ℝ (fun z => originalCoverMetricLinear gc z (EuclideanSpace.basisFun (Fin 4) ℝ l)
            (EuclideanSpace.basisFun (Fin 4) ℝ j)) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) from
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring]
      exact h1
    have h3 : (∑ i : Fin 4, ∑ j : Fin 4, u i * u j *
        fderiv ℝ (fun z => originalCoverMetricLinear gc z (EuclideanSpace.basisFun (Fin 4) ℝ i)
          (EuclideanSpace.basisFun (Fin 4) ℝ j)) x (EuclideanSpace.basisFun (Fin 4) ℝ l)) =
        fderiv ℝ (fun z => originalCoverMetricLinear gc z u u) x (EuclideanSpace.basisFun (Fin 4) ℝ l) := by
      have hfun : (fun z => originalCoverMetricLinear gc z u u) =
          fun z => ∑ i : Fin 4, ∑ j : Fin 4, (u i * u j) *
            originalCoverMetricLinear gc z (EuclideanSpace.basisFun (Fin 4) ℝ i)
              (EuclideanSpace.basisFun (Fin 4) ℝ j) := by
        funext z
        conv_lhs => rw [hu_expand]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hji := congrFun (hsymm (EuclideanSpace.basisFun (Fin 4) ℝ j)
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) z
        rw [hji]
        ring
      have hfd : HasFDerivAt
          (fun z => ∑ i : Fin 4, ∑ j : Fin 4, (u i * u j) *
            originalCoverMetricLinear gc z (EuclideanSpace.basisFun (Fin 4) ℝ i)
              (EuclideanSpace.basisFun (Fin 4) ℝ j))
          (∑ i : Fin 4, ∑ j : Fin 4, (u i * u j) •
            fderiv ℝ (fun z => originalCoverMetricLinear gc z (EuclideanSpace.basisFun (Fin 4) ℝ i)
              (EuclideanSpace.basisFun (Fin 4) ℝ j)) x) x :=
        HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
          hscale_fderiv (u i * u j) (hdiff_ij i j)
      rw [hfun, hfd.fderiv]
      simp only [sum_apply, smul_apply, smul_eq_mul]
    simp_rw [chartMetric_eq_originalCoverMetricLinear]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, h2, h3, hdvu, hduu]
    ring
  ext out
  change (originalCoverChristoffelLinear gc x u u) out = 0
  unfold originalCoverChristoffelLinear
  simp only [sum_apply]
  have hcoord :
      (∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        ((innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i)).smulRight
          ((innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ j)).smulRight
            (CovariantSobolev.christoffel gc 0 x k i j • EuclideanSpace.basisFun (Fin 4) ℝ k))) u u).ofLp out =
      ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        if out = k then u i * u j * CovariantSobolev.christoffel gc 0 x k i j else 0 := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, innerSL_apply_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.single_apply]
    by_cases hk : out = k
    · simp only [hk, ↓reduceIte, mul_one]; ring
    · simp [hk]
  rw [hcoord]
  have hsingle (k : Fin 4) :
      (∑ i : Fin 4, ∑ j : Fin 4,
        if out = k then u i * u j * CovariantSobolev.christoffel gc 0 x k i j else 0) =
      if out = k then ∑ i : Fin 4, ∑ j : Fin 4, u i * u j * CovariantSobolev.christoffel gc 0 x k i j else 0 := by
    by_cases hk : out = k <;> simp [hk]
  simp only [hsingle, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [CovariantSobolev.christoffel]
  have hstep :
      (∑ i : Fin 4, ∑ j : Fin 4,
        u i * u j * ((1 / 2 : ℝ) * ∑ l : Fin 4, (CovariantSobolev.chartMetric gc 0 x)⁻¹ out l *
          (fderiv ℝ (fun y => CovariantSobolev.chartMetric gc 0 y l j) x (EuclideanSpace.basisFun (Fin 4) ℝ i) +
           fderiv ℝ (fun y => CovariantSobolev.chartMetric gc 0 y i l) x (EuclideanSpace.basisFun (Fin 4) ℝ j) -
           fderiv ℝ (fun y => CovariantSobolev.chartMetric gc 0 y i j) x (EuclideanSpace.basisFun (Fin 4) ℝ l)))) =
      ∑ l : Fin 4, (1 / 2 : ℝ) * (CovariantSobolev.chartMetric gc 0 x)⁻¹ out l *
        (∑ i : Fin 4, ∑ j : Fin 4, u i * u j *
          (fderiv ℝ (fun y => CovariantSobolev.chartMetric gc 0 y l j) x (EuclideanSpace.basisFun (Fin 4) ℝ i) +
           fderiv ℝ (fun y => CovariantSobolev.chartMetric gc 0 y i l) x (EuclideanSpace.basisFun (Fin 4) ℝ j) -
           fderiv ℝ (fun y => CovariantSobolev.chartMetric gc 0 y i j) x (EuclideanSpace.basisFun (Fin 4) ℝ l))) := by
    simp only [Finset.mul_sum]
    trans ∑ i : Fin 4, ∑ l : Fin 4, ∑ j : Fin 4,
      u i * u j * ((1 / 2 : ℝ) * ((CovariantSobolev.chartMetric gc 0 x)⁻¹ out l *
        (fderiv ℝ (fun y => CovariantSobolev.chartMetric gc 0 y l j) x (EuclideanSpace.basisFun (Fin 4) ℝ i) +
         fderiv ℝ (fun y => CovariantSobolev.chartMetric gc 0 y i l) x (EuclideanSpace.basisFun (Fin 4) ℝ j) -
         fderiv ℝ (fun y => CovariantSobolev.chartMetric gc 0 y i j) x (EuclideanSpace.basisFun (Fin 4) ℝ l))))
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
  rw [hstep]
  simp only [hfderiv_bilin_l, mul_zero, Finset.sum_const_zero]

private theorem parallel_radial_constant
    {O : Set V4} (hO : IsOpen O) {time : V4 → ℝ} (hTime : ContDiffOn ℝ ∞ time O)
    (Γ : V4 → V4 →L[ℝ] V4 →L[ℝ] V4)
    (hPar : ∀ x ∈ O, ∀ a b : V4, (fderiv ℝ (fderiv ℝ time) x) a b = fderiv ℝ time x (Γ x a b))
    {y u : V4} (hyO : y ∈ O) (hyDeriv : fderiv ℝ time y u = 0)
    (hΓ : ∀ t ∈ Icc (0 : ℝ) 1, Γ (y + t • u) u u = 0)
    (hCont : ContinuousOn (fun t : ℝ => time (y + t • u)) (Icc (0 : ℝ) 1))
    (hMemO : ∀ t ∈ Icc (0 : ℝ) 1, y + t • u ∈ O ↔ 1 < time (y + t • u)) :
    time (y + u) = time y := by
  let g : ℝ → ℝ := fun t => time (y + t • u)
  let dg : ℝ → ℝ := fun t => fderiv ℝ time (y + t • u) u
  have hgt : g 0 = time y := by simp [g]
  have h1lt : 1 < g 0 := (hMemO 0 (left_mem_Icc.mpr zero_le_one)).mp (by simpa using hyO)
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => y + s • u) u t := by
    have h1 : HasDerivAt (fun s : ℝ => y + s • u) (0 + (1 : ℝ) • u) t :=
      (hasDerivAt_const t y).add ((hasDerivAt_id t).smul_const u)
    simpa using h1
  have hconst_on : ∀ c ∈ Icc (0 : ℝ) 1,
      (∀ t ∈ Icc (0 : ℝ) c, y + t • u ∈ O) → ∀ t ∈ Icc (0 : ℝ) c, g t = g 0 := by
    intro c hc hOsub
    have hdg0 : ∀ t ∈ Icc (0 : ℝ) c, HasDerivWithinAt dg 0 (Icc (0 : ℝ) c) t := by
      intro t ht
      have htO : y + t • u ∈ O := hOsub t ht
      have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hc.2⟩
      have hdtSmooth : ContDiffOn ℝ ∞ (fderiv ℝ time) O := hTime.fderiv_of_isOpen hO (by simp)
      have hdtDiff : HasFDerivAt (fderiv ℝ time) (fderiv ℝ (fderiv ℝ time) (y + t • u)) (y + t • u) :=
        ((hdtSmooth _ htO).contDiffAt (hO.mem_nhds htO)).differentiableAt (by simp) |>.hasFDerivAt
      have hclm : HasFDerivAt (fun z => fderiv ℝ time z u)
          ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ time) (y + t • u))) (y + t • u) :=
        (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp (y + t • u) hdtDiff
      have hd : HasDerivAt dg ((fderiv ℝ (fderiv ℝ time) (y + t • u)) u u) t := by
        simpa [Function.comp_def, dg] using hclm.comp_hasDerivAt t (hline t)
      rw [hPar _ htO u u, hΓ t ht1, map_zero] at hd
      exact hd.hasDerivWithinAt
    have hdg_eq : ∀ t ∈ Icc (0 : ℝ) c, dg t = 0 := by
      intro t ht
      have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdg0
        (fun _ _ => (norm_zero : ‖(0 : ℝ)‖ = 0).le) (convex_Icc 0 c)
        (left_mem_Icc.mpr hc.1) ht
      have heq : dg t = dg 0 := by
        simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hbound
      simpa [dg, hyDeriv] using heq
    have hg0 : ∀ t ∈ Icc (0 : ℝ) c, HasDerivWithinAt g 0 (Icc (0 : ℝ) c) t := by
      intro t ht
      have htO : y + t • u ∈ O := hOsub t ht
      have hdt : HasFDerivAt time (fderiv ℝ time (y + t • u)) (y + t • u) :=
        ((hTime _ htO).contDiffAt (hO.mem_nhds htO)).differentiableAt (by simp) |>.hasFDerivAt
      have hd : HasDerivAt g (dg t) t := by
        simpa [Function.comp_def, g, dg] using hdt.comp_hasDerivAt t (hline t)
      rw [hdg_eq t ht] at hd
      exact hd.hasDerivWithinAt
    intro t ht
    have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg0
      (fun _ _ => (norm_zero : ‖(0 : ℝ)‖ = 0).le) (convex_Icc 0 c)
      (left_mem_Icc.mpr hc.1) ht
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hbound
  let S : Set ℝ := {c ∈ Icc (0 : ℝ) 1 | ∀ t ∈ Icc (0 : ℝ) c, g t = g 0}
  have hS0 : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr zero_le_one, fun t ht => by
    have : t = 0 := le_antisymm ht.2 ht.1
    rw [this]⟩
  have hSbdd : BddAbove S := ⟨1, fun _ hc => hc.1.2⟩
  let b := sSup S
  have hb0 : 0 ≤ b := le_csSup hSbdd hS0
  have hb1 : b ≤ 1 := csSup_le ⟨0, hS0⟩ (fun _ hc => hc.1.2)
  have hgb_eq : ∀ t ∈ Icc (0 : ℝ) b, g t = g 0 := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | hlt
    · by_cases hbz : b = 0
      · rw [hbz]
      · have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbz)
        have hcont_b : ContinuousWithinAt g (Icc (0 : ℝ) 1) b := hCont b ⟨hb0, hb1⟩
        have hlim : Tendsto g (𝓝[Iio b] b) (𝓝 (g b)) := by
          refine hcont_b.tendsto.mono_left ?_
          rw [nhdsWithin_le_iff]
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hbpos)] with s hs1 hs2
          exact ⟨hs2.le, hs1.le.trans hb1⟩
        have hlim0 : Tendsto g (𝓝[Iio b] b) (𝓝 (g 0)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hbpos)] with s hs1 hs2
          obtain ⟨c, hcS, hsc⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ hs1
          exact (hcS.2 s ⟨hs2.le, hsc.le⟩).symm
        haveI : (𝓝[Iio b] b).NeBot := nhdsWithin_Iio_neBot (le_refl b)
        exact tendsto_nhds_unique hlim hlim0
    · obtain ⟨c, hcS, htc⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ hlt
      exact hcS.2 t ⟨ht.1, htc.le⟩
  have hbO : ∀ t ∈ Icc (0 : ℝ) b, y + t • u ∈ O := fun t ht =>
    (hMemO t ⟨ht.1, ht.2.trans hb1⟩).mpr (show 1 < g t by rw [hgb_eq t ht]; exact h1lt)
  have hbeq1 : b = 1 := by
    by_contra hne
    have hblt : b < 1 := lt_of_le_of_ne hb1 hne
    have hcont_line : Continuous (fun s : ℝ => y + s • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hpre : IsOpen ((fun s : ℝ => y + s • u) ⁻¹' O) := hO.preimage hcont_line
    obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hpre b (hbO b (right_mem_Icc.mpr hb0))
    let c := min 1 (b + δ / 2)
    have hbc : b < c := lt_min hblt (by linarith)
    have hcIcc : c ∈ Icc (0 : ℝ) 1 := ⟨hb0.trans hbc.le, min_le_left _ _⟩
    have hcO : ∀ t ∈ Icc (0 : ℝ) c, y + t • u ∈ O := by
      intro t ht
      by_cases htb : t ≤ b
      · exact hbO t ⟨ht.1, htb⟩
      · have hdist : dist t b < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_of_not_ge htb))]
          have : t ≤ b + δ / 2 := ht.2.trans (min_le_right _ _)
          linarith
        exact hδball hdist
    have hcS : c ∈ S := ⟨hcIcc, hconst_on c hcIcc hcO⟩
    exact (not_le_of_gt hbc) (le_csSup hSbdd hcS)
  have h1 : g 1 = g 0 := hgb_eq 1 ⟨zero_le_one, hbeq1.ge⟩
  simpa [g] using h1

private def posTimeOne : Completion.PositiveTime :=
  ⟨1, show (0 : ℝ) < 1 by norm_num⟩

private theorem exact_separation_at_one_singular
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hν : 2 ≤ ν) (hGeom : S.GeometryConditions)
    (e : Bool) (s : Completion.Surface d) (p₁ : UnitS3)
    (hp₁ : ASDGeometry.openEndMap (d := d) e (p₁, posTimeOne) = Completion.surfaceMap d s) :
    let G := S.completion
    let C := S.atlas.charts s
    let p₀ := C.chart.chart.symm (Completion.surfaceMap d s)
    let F := ASDGeometry.uniformizingMap G ν C.chart
    ∃ r : ℝ, 0 < r ∧
      Metric.closedBall p₀ r ⊆ C.chart.chart.source ∧
      C.chart.chart '' Metric.closedBall p₀ r ⊆
        ASDGeometry.openEndMap (d := d) e '' {p : UnitS3 × Completion.PositiveTime |
          (1 / 2 : ℝ) < p.2.val ∧ p.2.val < (3 / 2 : ℝ)} ∧
      ∀ z ∈ Metric.closedBall p₀ r,
        1 < actualCompletedHeight d (F z) →
          actualCompletedHeight d (C.chart.chart (ASDGeometry.tangentialProjection z)) =
            actualCompletedHeight d (F z) := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let F := ASDGeometry.uniformizingMap G ν C.chart
  let em := ASDGeometry.openEndMap (d := d) e
  let p₀ := C.chart.chart.symm (Completion.surfaceMap d s)
  have hp₀T : Completion.surfaceMap d s ∈ C.chart.chart.target := S.atlas.covers_surface s
  have hp₀S : p₀ ∈ C.chart.chart.source := C.chart.chart.map_target hp₀T
  have hCp₀ : C.chart.chart p₀ = Completion.surfaceMap d s := C.chart.chart.right_inv hp₀T
  have hp₀_axis : p₀ 2 = 0 ∧ p₀ 3 = 0 := (C.chart.surface_iff p₀ hp₀S).mp ⟨s, hCp₀.symm⟩
  let BandSet : Set (Completion.Ambient d) :=
    em '' {p : UnitS3 × Completion.PositiveTime | (1 / 2 : ℝ) < p.2.val ∧ p.2.val < (3 / 2 : ℝ)}
  have hBandOpen : IsOpen BandSet :=
    (openEnd_isOpenEmbedding G e).isOpenMap _
      ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
  have hp₀Band : Completion.surfaceMap d s ∈ BandSet :=
    ⟨(p₁, posTimeOne), ⟨show (1 / 2 : ℝ) < 1 by norm_num, show (1 : ℝ) < 3 / 2 by norm_num⟩, hp₁⟩
  have hPreOpen : IsOpen (C.chart.chart.source ∩ C.chart.chart ⁻¹' BandSet) :=
    C.chart.chart.continuousOn.isOpen_inter_preimage C.chart.chart.open_source hBandOpen
  obtain ⟨r₀', hr₀'pos, hr₀'sub⟩ :=
    Metric.isOpen_iff.mp hPreOpen p₀ ⟨hp₀S, by simpa [hCp₀] using hp₀Band⟩
  let r₀ := r₀' / 2
  have hr₀pos : 0 < r₀ := half_pos hr₀'pos
  have hr₀sub : Metric.closedBall p₀ r₀ ⊆ C.chart.chart.source ∩ C.chart.chart ⁻¹' BandSet :=
    (Metric.closedBall_subset_ball (show r₀ < r₀' by dsimp [r₀]; linarith)).trans hr₀'sub
  have hr₀S : Metric.closedBall p₀ r₀ ⊆ C.chart.chart.source :=
    hr₀sub.trans inter_subset_left
  have hr₀Band : C.chart.chart '' Metric.closedBall p₀ r₀ ⊆ BandSet := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hr₀sub hw).2
  have hr₀U : Metric.closedBall p₀ r₀ ⊆ U := by
    intro z hz
    change ASDGeometry.normalUniformizingCoordinates ν z ∈ C.chart.chart.source
    apply hr₀S
    simpa [Metric.mem_closedBall, dist_eq_norm, normalUniformizingCoordinates_dist_axis ν hp₀_axis z]
      using hz
  let h : V4 → ℝ := actualCompletedHeight d ∘ C.chart.chart
  have hhSmooth : ContDiffOn ℝ ∞ h (Metric.ball p₀ r₀) := by
    have hballS : Metric.ball p₀ r₀ ⊆ C.chart.chart.source := Metric.ball_subset_closedBall.trans hr₀S
    have hmaps : MapsTo C.chart.chart (Metric.ball p₀ r₀) (Set.range em) := by
      intro w hw
      obtain ⟨q, _, hq⟩ := hr₀Band ⟨w, Metric.ball_subset_closedBall hw, rfl⟩
      exact ⟨q, hq⟩
    exact ((completed_height_smooth_on_open_end G e).comp (C.chart.smooth.mono hballS) hmaps).contDiffOn
  have hhp₀ : h p₀ = 1 := by
    change actualCompletedHeight d (C.chart.chart p₀) = 1
    rw [hCp₀, ← hp₁]
    exact actualCompletedHeight_openEnd d e (p₁, posTimeOne)
  have hp₁Surf : ∀ t : Completion.PositiveTime, em (p₁, t) ∈ Set.range (Completion.surfaceMap d) := by
    intro t
    have h1 : (p₁, posTimeOne) ∈ em ⁻¹' Set.range (Completion.surfaceMap d) := ⟨s, hp₁.symm⟩
    cases e
    · change (p₁, t) ∈ Completion.innerOpenEnd d ⁻¹' Set.range (Completion.surfaceMap d)
      rw [G.innerOpenEnd_surface_preimage]
      change (p₁, posTimeOne) ∈ Completion.innerOpenEnd d ⁻¹' Set.range (Completion.surfaceMap d) at h1
      rw [G.innerOpenEnd_surface_preimage] at h1
      exact h1
    · change (p₁, t) ∈ Completion.outerOpenEnd d ⁻¹' Set.range (Completion.surfaceMap d)
      rw [G.outerOpenEnd_surface_preimage]
      change (p₁, posTimeOne) ∈ Completion.outerOpenEnd d ⁻¹' Set.range (Completion.surfaceMap d) at h1
      rw [G.outerOpenEnd_surface_preimage] at h1
      exact h1
  obtain ⟨ch, hch, _, hchSmooth, _⟩ :=
    original_actual_open_end_has_smooth_inverse_coordinates G e (p₁, posTimeOne)
  let tChart := extChartAt 𝓘(ℝ, ℝ) posTimeOne
  let tPos : ℝ → Completion.PositiveTime := tChart.symm
  have htChart1 : tChart posTimeOne = (1 : ℝ) := rfl
  have h1MemT : (1 : ℝ) ∈ tChart.target := by
    rw [← htChart1]
    exact mem_extChartAt_target posTimeOne
  have htPos1 : tPos 1 = posTimeOne := by
    dsimp [tPos]
    rw [← htChart1]
    exact tChart.left_inv (mem_extChartAt_source posTimeOne)
  have htPos_val : ∀ t ∈ tChart.target, (tPos t).val = t := fun t ht => tChart.right_inv ht
  let γ : ℝ → V4 := fun t => C.chart.chart.symm (em (p₁, tPos t))
  have htPos_smooth : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ tPos 1 :=
    (contMDiffOn_extChartAt_symm posTimeOne 1 h1MemT).contMDiffAt
      ((isOpen_extChartAt_target posTimeOne).mem_nhds h1MemT)
  have hγ_smooth : ContDiffAt ℝ ∞ γ 1 := by
    have hpair : ContMDiffAt 𝓘(ℝ, ℝ) Completion.ambientEndModel ∞ (fun t => (p₁, tPos t)) 1 :=
      contMDiffAt_const.prodMk htPos_smooth
    have hem_sm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 4) ∞ (fun t => em (p₁, tPos t)) 1 := by
      have : (fun t => em (p₁, tPos t)) = fun t => ch (p₁, tPos t) := funext fun t => (hch _).symm
      rw [this]
      exact (hchSmooth _).comp 1 hpair
    have h1T : em (p₁, tPos 1) ∈ C.chart.chart.target := by
      dsimp [em]
      rw [htPos1, hp₁]
      exact hp₀T
    exact ((C.chart.smooth_inverse.contMDiffAt (C.chart.chart.open_target.mem_nhds h1T)).comp 1 hem_sm).contDiffAt
  have hγ1 : γ 1 = p₀ := by
    dsimp [γ, em, p₀]
    rw [htPos1, hp₁]
  have hγ_near : ∀ᶠ t in 𝓝 (1 : ℝ),
      γ t ∈ Metric.ball p₀ r₀ ∧ em (p₁, tPos t) ∈ C.chart.chart.target ∧ t ∈ tChart.target := by
    have h1T : em (p₁, tPos 1) ∈ C.chart.chart.target := by dsimp [em]; rw [htPos1, hp₁]; exact hp₀T
    have hcont_em : ContinuousAt (fun t => em (p₁, tPos t)) 1 :=
      ((openEnd_isOpenEmbedding G e).continuous.continuousAt.comp
        (continuousAt_const.prodMk htPos_smooth.continuousAt))
    filter_upwards [hγ_smooth.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by rw [hγ1]; exact Metric.mem_ball_self hr₀pos)),
      hcont_em.eventually (C.chart.chart.open_target.mem_nhds h1T),
      (isOpen_extChartAt_target posTimeOne).mem_nhds h1MemT] with t ht1 ht2 ht3
    exact ⟨ht1, ht2, ht3⟩
  let v : V4 := deriv γ 1
  have hv_axis : v 2 = 0 ∧ v 3 = 0 := by
    have hzero (j : Fin 4) (hj : j = 2 ∨ j = 3) : deriv (fun t => γ t j) 1 = 0 := by
      have hgerm : (fun t => γ t j) =ᶠ[𝓝 (1 : ℝ)] fun _ => (0 : ℝ) := by
        filter_upwards [hγ_near] with t ht
        have hS : γ t ∈ C.chart.chart.source := hr₀S (Metric.ball_subset_closedBall ht.1)
        have hSurf : C.chart.chart (γ t) ∈ Set.range (Completion.surfaceMap d) := by
          rw [C.chart.chart.right_inv ht.2.1]
          exact hp₁Surf (tPos t)
        have hax := (C.chart.surface_iff (γ t) hS).mp hSurf
        rcases hj with rfl | rfl
        · exact hax.1
        · exact hax.2
      exact hgerm.deriv_eq.trans (deriv_const 1 0)
    have hcoord (j : Fin 4) : v j = deriv (fun t => γ t j) 1 := by
      let pj : V4 →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ j)
      have hpj (z : V4) : pj z = z j := by
        simp [pj, innerSL_apply_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
      have hγd : HasDerivAt γ v 1 := (hγ_smooth.differentiableAt (by simp)).hasDerivAt
      have hcomp : HasDerivAt (pj ∘ γ) (pj v) 1 := pj.hasFDerivAt.comp_hasDerivAt 1 hγd
      have hfun : (pj ∘ γ) = fun t => γ t j := funext fun t => hpj (γ t)
      rw [hfun, hpj] at hcomp
      exact hcomp.deriv.symm
    exact ⟨(hcoord 2).trans (hzero 2 (Or.inl rfl)), (hcoord 3).trans (hzero 3 (Or.inr rfl))⟩
  have hhv : fderiv ℝ h p₀ v = 1 := by
    have hhd : HasFDerivAt h (fderiv ℝ h p₀) (γ 1) := by
      rw [hγ1]
      exact ((hhSmooth p₀ (Metric.mem_ball_self hr₀pos)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀pos))).differentiableAt (by simp) |>.hasFDerivAt
    have hγd : HasDerivAt γ v 1 := (hγ_smooth.differentiableAt (by simp)).hasDerivAt
    have hcomp : HasDerivAt (h ∘ γ) (fderiv ℝ h p₀ v) 1 := hhd.comp_hasDerivAt 1 hγd
    have hid : (h ∘ γ) =ᶠ[𝓝 (1 : ℝ)] id := by
      filter_upwards [hγ_near] with t ht
      change actualCompletedHeight d (C.chart.chart (γ t)) = t
      rw [C.chart.chart.right_inv ht.2.1, actualCompletedHeight_openEnd]
      exact htPos_val t ht.2.2
    have hidD : HasDerivAt (h ∘ γ) 1 1 := (hasDerivAt_id (1 : ℝ)).congr_of_eventuallyEq hid
    exact hcomp.unique hidD
  obtain ⟨gc, hMetric, hOpenO, hTimeSmooth, hDeckO, hParO⟩ :=
    OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential.the_same_original_outward_end_time_is_parallel_and_smooth_across_its_axis
      S hGeom s e
  let O := U ∩ F ⁻¹' (em '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val})
  let time := actualCompletedHeight d ∘ F
  have hMemO_ball (z : V4) (hz : z ∈ Metric.closedBall p₀ r₀) :
      z ∈ O ↔ 1 < time z := by
    constructor
    · rintro ⟨_, p, hp, hFp⟩
      change 1 < actualCompletedHeight d (F z)
      rw [← hFp, actualCompletedHeight_openEnd]
      exact hp
    · intro hgt
      refine ⟨hr₀U hz, ?_⟩
      have hFz : F z ∈ BandSet := hr₀Band ⟨ASDGeometry.normalUniformizingCoordinates ν z,
        by simpa [Metric.mem_closedBall, dist_eq_norm, normalUniformizingCoordinates_dist_axis ν hp₀_axis z] using hz, rfl⟩
      obtain ⟨p, _, hp⟩ := hFz
      refine ⟨p, ?_, hp⟩
      change 1 < actualCompletedHeight d (F z) at hgt
      rwa [← hp, actualCompletedHeight_openEnd] at hgt
  have hConst_gt : ∀ y ∈ Metric.ball p₀ r₀, y 2 = 0 ∧ y 3 = 0 → 1 < h y →
      ∀ w : V4, w 0 = 0 ∧ w 1 = 0 → y + w ∈ Metric.ball p₀ r₀ → h (y + w) = h y := by
    intro y hy hy_ax hygt w hw hyw
    obtain ⟨u, hu0, hu1, _, hray⟩ := normalUniformizingCoordinates_ray_surj (by omega : ν ≠ 0) hy_ax hw
    have hyray (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : y + t • u ∈ Metric.closedBall p₀ r₀ := by
      have hdist : ‖(y + t • u) - p₀‖ = ‖(y + t • w) - p₀‖ := by
        rw [← normalUniformizingCoordinates_dist_axis ν hp₀_axis (y + t • u), hray t ht.1]
      have hconv : y + t • w ∈ Metric.ball p₀ r₀ := by
        have hlin : y + t • w = (1 - t) • y + t • (y + w) := by module
        rw [hlin]
        exact (convex_ball p₀ r₀) hy hyw (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hcb := Metric.ball_subset_closedBall hconv
      rw [Metric.mem_closedBall, dist_eq_norm] at hcb ⊢
      rwa [hdist]
    have htime_ray (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : time (y + t • u) = h (y + t • w) := by
      change actualCompletedHeight d (C.chart.chart (ASDGeometry.normalUniformizingCoordinates ν (y + t • u))) =
        actualCompletedHeight d (C.chart.chart (y + t • w))
      rw [hray t ht.1]
    have hyO : y ∈ O := by
      apply (hMemO_ball y (Metric.ball_subset_closedBall hy)).mpr
      have h0 := htime_ray 0 (left_mem_Icc.mpr zero_le_one)
      simp only [zero_smul, add_zero] at h0
      rw [h0]
      exact hygt
    have hyDeriv : fderiv ℝ time y u = 0 :=
      normal_fderiv_zero_of_deck_invariant hν hOpenO hTimeSmooth (hDeckO 1) hyO hy_ax ⟨hu0, hu1⟩
    have hCont : ContinuousOn (fun t : ℝ => time (y + t • u)) (Icc (0 : ℝ) 1) := by
      refine (ContinuousOn.congr (f := fun t => h (y + t • w)) ?_ (fun t ht => htime_ray t ht))
      refine hhSmooth.continuousOn.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn ?_
      intro t ht
      change y + t • w ∈ Metric.ball p₀ r₀
      have hlin : y + t • w = (1 - t) • y + t • (y + w) := by module
      rw [hlin]
      exact (convex_ball p₀ r₀) hy hyw (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hres := parallel_radial_constant hOpenO hTimeSmooth (originalCoverChristoffelLinear gc)
      (fun x hx a b => (hParO x hx a b).1) hyO hyDeriv
      (fun t ht => cover_christoffel_radial_zero S hGeom s gc hMetric hy_ax ⟨hu0, hu1⟩ (hr₀U (hyray t ht)))
      hCont (fun t ht => hMemO_ball _ (hyray t ht))
    have h1 := htime_ray 1 (right_mem_Icc.mpr zero_le_one)
    have h0 := htime_ray 0 (left_mem_Icc.mpr zero_le_one)
    simp only [one_smul, zero_smul, add_zero] at h1 h0
    rw [← h1, ← h0]
    exact hres
  have hfdCont : ContinuousOn (fun y => fderiv ℝ h y v) (Metric.ball p₀ r₀) :=
    (hhSmooth.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply continuousOn_const
  have hfdAt : ContinuousAt (fun y => fderiv ℝ h y v) p₀ :=
    hfdCont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀pos))
  obtain ⟨r₁', hr₁'pos, hr₁'⟩ := Metric.continuousAt_iff.mp hfdAt (1 / 8) (by norm_num)
  let r₁ := min r₀ r₁'
  have hr₁pos : 0 < r₁ := lt_min hr₀pos hr₁'pos
  have hr₁_le : r₁ ≤ r₀ := min_le_left _ _
  have hderiv_near : ∀ y ∈ Metric.ball p₀ r₁, |fderiv ℝ h y v - 1| < 1 / 8 := by
    intro y hy
    have := hr₁' (lt_of_lt_of_le hy (min_le_right _ _))
    simpa [Real.dist_eq, hhv] using this
  have hConst_ge : ∀ y ∈ Metric.ball p₀ r₁, y 2 = 0 ∧ y 3 = 0 → 1 ≤ h y →
      ∀ w : V4, w 0 = 0 ∧ w 1 = 0 → y + w ∈ Metric.ball p₀ r₁ → h (y + w) = h y := by
    intro y hy hy_ax hyge w hw hyw
    rcases hyge.eq_or_lt with hy1 | hygt
    · have hline1 : Continuous (fun ε : ℝ => y + ε • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hline2 : Continuous (fun ε : ℝ => (y + ε • v) + w) :=
        hline1.add continuous_const
      have hEv1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), y + ε • v ∈ Metric.ball p₀ r₁ :=
        nhdsWithin_le_nhds (hline1.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by simpa using hy)))
      have hEv2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (y + ε • v) + w ∈ Metric.ball p₀ r₁ :=
        nhdsWithin_le_nhds (hline2.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by simpa using hyw)))
      have hEvPos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 < h (y + ε • v) := by
        have hhd : HasFDerivAt h (fderiv ℝ h y) (y + (0 : ℝ) • v) := by
          simpa using ((hhSmooth y (Metric.ball_subset_ball hr₁_le hy)).contDiffAt
            (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hr₁_le hy))).differentiableAt (by simp) |>.hasFDerivAt
        have hlv : HasDerivAt (fun ε : ℝ => y + ε • v) v (0 : ℝ) := by
          have : HasDerivAt (fun ε : ℝ => y + ε • v) (0 + (1 : ℝ) • v) (0 : ℝ) :=
            (hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
          simpa using this
        have hcomp : HasDerivAt (fun ε : ℝ => h (y + ε • v)) (fderiv ℝ h y v) (0 : ℝ) := by
          simpa [Function.comp_def] using hhd.comp_hasDerivAt (0 : ℝ) hlv
        have hposD : 0 < fderiv ℝ h y v := by
          have := (abs_lt.mp (hderiv_near y hy)).1
          linarith
        have hslope : Tendsto (fun ε : ℝ => (h (y + ε • v) - h y) / ε) (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ h y v)) := by
          have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
            (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) from fun _ hx => ne_of_gt hx))
          simpa [smul_eq_mul, inv_mul_eq_div] using h1
        filter_upwards [self_mem_nhdsWithin, hslope.eventually (Ioi_mem_nhds hposD)] with ε hεpos hq
        have hdiff : 0 < h (y + ε • v) - h y := by
          have := mul_pos hq hεpos
          rwa [div_mul_cancel₀ _ (ne_of_gt hεpos)] at this
        linarith [hy1]
      have hEqEv : (fun ε => h ((y + ε • v) + w)) =ᶠ[𝓝[>] (0 : ℝ)] fun ε => h (y + ε • v) := by
        filter_upwards [hEv1, hEv2, hEvPos] with ε h1 h2 h3
        exact hConst_gt (y + ε • v) (Metric.ball_subset_ball hr₁_le h1)
          ⟨by simp [hy_ax.1, hv_axis.1], by simp [hy_ax.2, hv_axis.2]⟩ h3 w hw
          (Metric.ball_subset_ball hr₁_le h2)
      have hlimL : Tendsto (fun ε : ℝ => h ((y + ε • v) + w)) (𝓝[>] (0 : ℝ)) (𝓝 (h (y + w))) := by
        have hca : ContinuousAt h ((y + (0 : ℝ) • v) + w) := by
          simpa using hhSmooth.continuousOn.continuousAt
            (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hr₁_le hyw))
        have hc : ContinuousAt (h ∘ fun ε : ℝ => (y + ε • v) + w) (0 : ℝ) :=
          ContinuousAt.comp (g := h) (f := fun ε : ℝ => (y + ε • v) + w) hca (hline2.continuousAt (x := (0 : ℝ)))
        simpa [Function.comp_def] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hlimR : Tendsto (fun ε : ℝ => h (y + ε • v)) (𝓝[>] (0 : ℝ)) (𝓝 (h y)) := by
        have hca : ContinuousAt h (y + (0 : ℝ) • v) := by
          simpa using hhSmooth.continuousOn.continuousAt
            (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hr₁_le hy))
        have hc : ContinuousAt (h ∘ fun ε : ℝ => y + ε • v) (0 : ℝ) :=
          ContinuousAt.comp (g := h) (f := fun ε : ℝ => y + ε • v) hca (hline1.continuousAt (x := (0 : ℝ)))
        simpa [Function.comp_def] using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique hlimL (hlimR.congr' hEqEv.symm)
    · exact hConst_gt y (Metric.ball_subset_ball hr₁_le hy) hy_ax hygt w hw
        (Metric.ball_subset_ball hr₁_le hyw)
  have hhContAt : ContinuousAt h p₀ :=
    hhSmooth.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀pos))
  let δh := r₁ / (8 * (‖v‖ + 1))
  have hδhpos : 0 < δh := by positivity
  obtain ⟨r₂', hr₂'pos, hr₂'⟩ := Metric.continuousAt_iff.mp hhContAt δh hδhpos
  let r₂ := min (r₁ / 4) r₂'
  have hr₂pos : 0 < r₂ := lt_min (by positivity) hr₂'pos
  let r := r₂ / 2
  have hrpos : 0 < r := half_pos hr₂pos
  have hr_sub_r₂ : Metric.closedBall p₀ r ⊆ Metric.ball p₀ r₂ :=
    Metric.closedBall_subset_ball (show r < r₂ by dsimp [r]; linarith)
  have hr₂_le_r₁ : r₂ ≤ r₁ / 4 := min_le_left _ _
  have hr_le_r₀ : r ≤ r₀ := by dsimp [r]; linarith [hr₁_le, hr₂_le_r₁]
  refine ⟨r, hrpos, (Metric.closedBall_subset_closedBall hr_le_r₀).trans hr₀S,
    (Set.image_mono (Metric.closedBall_subset_closedBall hr_le_r₀)).trans hr₀Band, ?_⟩
  intro z hz hFzgt
  have hzr₂ : z ∈ Metric.ball p₀ r₂ := hr_sub_r₂ hz
  let x := ASDGeometry.tangentialProjection z
  let w' := ASDGeometry.normalInclusion (NormalCone.coverMap ν (ASDGeometry.normalProjection z))
  have hFz_eq : ASDGeometry.normalUniformizingCoordinates ν z = x + w' := rfl
  have hx_ax : x 2 = 0 ∧ x 3 = 0 := ⟨(tangential_apply z).2.2.1, (tangential_apply z).2.2.2⟩
  have hw'_ax : w' 0 = 0 ∧ w' 1 = 0 := ⟨(normalInclusion_apply _).1, (normalInclusion_apply _).2.1⟩
  have hxr₂ : x ∈ Metric.ball p₀ r₂ := by
    rw [Metric.mem_ball, dist_eq_norm] at hzr₂ ⊢
    exact (tangential_dist_le_axis hp₀_axis z).trans_lt hzr₂
  have hxw'r₂ : x + w' ∈ Metric.ball p₀ r₂ := by
    rw [Metric.mem_ball, dist_eq_norm] at hzr₂ ⊢
    rw [← hFz_eq, normalUniformizingCoordinates_dist_axis ν hp₀_axis z]
    exact hzr₂
  have hxr₁ : x ∈ Metric.ball p₀ r₁ := Metric.ball_subset_ball (by linarith) hxr₂
  have hxw'r₁ : x + w' ∈ Metric.ball p₀ r₁ := Metric.ball_subset_ball (by linarith) hxw'r₂
  change actualCompletedHeight d (C.chart.chart x) = actualCompletedHeight d (C.chart.chart (x + w'))
  change 1 < h (x + w') at hFzgt
  by_cases hhx : 1 ≤ h x
  · exact (hConst_ge x hxr₁ hx_ax hhx w' hw'_ax hxw'r₁).symm
  · exfalso
    have hhx_lt : h x < 1 := lt_of_not_ge hhx
    have hhx_diff : 1 - h x < δh := by
      have := hr₂' (lt_of_lt_of_le hxr₂ (min_le_right _ _))
      rw [Real.dist_eq, hhp₀] at this
      linarith [(abs_lt.mp this).1]
    let a := 2 * (1 - h x)
    have hapos : 0 < a := by dsimp [a]; linarith
    have hav : a * ‖v‖ ≤ r₁ / 4 := by
      have h1 : a * ‖v‖ ≤ 2 * δh * ‖v‖ := by
        dsimp [a]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
      have h2 : 2 * δh * ‖v‖ ≤ r₁ / 4 := by
        dsimp [δh]
        have hpos : 0 < ‖v‖ + 1 := by positivity
        rw [show 2 * (r₁ / (8 * (‖v‖ + 1))) * ‖v‖ = (r₁ / 4) * (‖v‖ / (‖v‖ + 1)) by
          field_simp [hpos.ne']; ring]
        have hfrac : ‖v‖ / (‖v‖ + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        nlinarith [hr₁pos]
      exact h1.trans h2
    have hball_t (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) :
        x + t • v ∈ Metric.ball p₀ r₁ ∧ (x + t • v) + w' ∈ Metric.ball p₀ r₁ := by
      have htv : ‖t • v‖ ≤ r₁ / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans hav
      have hxnorm : ‖x - p₀‖ < r₁ / 4 := by
        rw [Metric.mem_ball, dist_eq_norm] at hxr₂; linarith
      have hw'norm : ‖w'‖ < r₁ / 2 := by
        have h1 : ‖(x + w') - p₀‖ < r₁ / 4 := by
          rw [Metric.mem_ball, dist_eq_norm] at hxw'r₂; linarith
        calc ‖w'‖ = ‖((x + w') - p₀) - (x - p₀)‖ := by congr 1; abel
          _ ≤ ‖(x + w') - p₀‖ + ‖x - p₀‖ := norm_sub_le _ _
          _ < r₁ / 4 + r₁ / 4 := add_lt_add h1 hxnorm
          _ = r₁ / 2 := by ring
      constructor
      · rw [Metric.mem_ball, dist_eq_norm]
        calc ‖(x + t • v) - p₀‖ = ‖(x - p₀) + t • v‖ := by congr 1; abel
          _ ≤ ‖x - p₀‖ + ‖t • v‖ := norm_add_le _ _
          _ < r₁ / 4 + r₁ / 4 := add_lt_add_of_lt_of_le hxnorm htv
          _ < r₁ := by linarith
      · rw [Metric.mem_ball, dist_eq_norm]
        have htri1 : ‖((x + t • v) + w') - p₀‖ ≤ ‖(x - p₀) + t • v‖ + ‖w'‖ := by
          rw [show ((x + t • v) + w') - p₀ = ((x - p₀) + t • v) + w' by abel]
          exact norm_add_le _ _
        have htri2 : ‖(x - p₀) + t • v‖ ≤ ‖x - p₀‖ + ‖t • v‖ := norm_add_le _ _
        linarith
    let α : ℝ → ℝ := fun t => h (x + t • v)
    have hα_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) :
        HasDerivAt α (fderiv ℝ h (x + t • v) v) t := by
      have hmem := Metric.ball_subset_ball hr₁_le (hball_t t ht).1
      have hhd : HasFDerivAt h (fderiv ℝ h (x + t • v)) (x + t • v) :=
        ((hhSmooth _ hmem).contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt (by simp) |>.hasFDerivAt
      have hlv : HasDerivAt (fun s : ℝ => x + s • v) v t := by
        have : HasDerivAt (fun s : ℝ => x + s • v) (0 + (1 : ℝ) • v) t :=
          (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)
        simpa using this
      simpa [Function.comp_def, α] using hhd.comp_hasDerivAt t hlv
    have hα_slope : ∀ c ∈ Icc (0 : ℝ) a, 0 < c → (1 / 2 : ℝ) * c ≤ α c - α 0 := by
      intro c hc hcpos
      have hcont : ContinuousOn α (Icc (0 : ℝ) c) := fun t ht =>
        (hα_deriv t ⟨ht.1, ht.2.trans hc.2⟩).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Ioo (0 : ℝ) c, HasDerivAt α (fderiv ℝ h (x + t • v) v) t :=
        fun t ht => hα_deriv t ⟨ht.1.le, ht.2.le.trans hc.2⟩
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope α (fun t => fderiv ℝ h (x + t • v) v)
        hcpos hcont hdiff
      have hge : (1 / 2 : ℝ) ≤ fderiv ℝ h (x + ξ • v) v := by
        have := (abs_lt.mp (hderiv_near _ (hball_t ξ ⟨hξ.1.le, hξ.2.le.trans hc.2⟩).1)).1
        linarith
      rw [hξeq, sub_zero, le_div_iff₀ hcpos] at hge
      linarith
    have hαa : 1 ≤ α a := by
      have h1 := hα_slope a (right_mem_Icc.mpr hapos.le) hapos
      have h0 : α 0 = h x := by simp [α]
      dsimp [a] at h1
      linarith
    have hαCont : ContinuousOn α (Icc (0 : ℝ) a) := fun t ht =>
      (hα_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨tstar, htstar_mem, htstar_eq⟩ :=
      intermediate_value_Icc hapos.le hαCont ⟨by simpa [α] using hhx_lt.le, hαa⟩
    have htstar_le : tstar ≤ 2 * (1 - h x) := htstar_mem.2
    let β : ℝ → ℝ := fun t => h ((x + t • v) + w') - h (x + t • v)
    have hβ_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) tstar) :
        HasDerivWithinAt β (fderiv ℝ h ((x + t • v) + w') v - fderiv ℝ h (x + t • v) v) (Icc (0 : ℝ) tstar) t := by
      have ht_a : t ∈ Icc (0 : ℝ) a := ⟨ht.1, ht.2.trans htstar_mem.2⟩
      have hmem2 := Metric.ball_subset_ball hr₁_le (hball_t t ht_a).2
      have hhd2 : HasFDerivAt h (fderiv ℝ h ((x + t • v) + w')) ((x + t • v) + w') :=
        ((hhSmooth _ hmem2).contDiffAt (Metric.isOpen_ball.mem_nhds hmem2)).differentiableAt (by simp) |>.hasFDerivAt
      have hlv2 : HasDerivAt (fun s : ℝ => (x + s • v) + w') v t := by
        have : HasDerivAt (fun s : ℝ => (x + s • v) + w') ((0 + (1 : ℝ) • v) + 0) t :=
          ((hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)).add (hasDerivAt_const t w')
        simpa using this
      have h2 : HasDerivAt (fun s : ℝ => h ((x + s • v) + w')) (fderiv ℝ h ((x + t • v) + w') v) t := by
        simpa [Function.comp_def] using hhd2.comp_hasDerivAt t hlv2
      exact (h2.sub (hα_deriv t ht_a)).hasDerivWithinAt
    have hβ_bound : ∀ t ∈ Icc (0 : ℝ) tstar,
        ‖fderiv ℝ h ((x + t • v) + w') v - fderiv ℝ h (x + t • v) v‖ ≤ 1 / 4 := by
      intro t ht
      have ht_a : t ∈ Icc (0 : ℝ) a := ⟨ht.1, ht.2.trans htstar_mem.2⟩
      have h1 := hderiv_near _ (hball_t t ht_a).1
      have h2 := hderiv_near _ (hball_t t ht_a).2
      rw [Real.norm_eq_abs]
      have htri : |fderiv ℝ h ((x + t • v) + w') v - fderiv ℝ h (x + t • v) v| ≤
          |fderiv ℝ h ((x + t • v) + w') v - 1| + |fderiv ℝ h (x + t • v) v - 1| := by
        calc _ = |(fderiv ℝ h ((x + t • v) + w') v - 1) - (fderiv ℝ h (x + t • v) v - 1)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      linarith
    have hβ_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hβ_deriv hβ_bound
      (convex_Icc 0 tstar) (right_mem_Icc.mpr htstar_mem.1) (left_mem_Icc.mpr htstar_mem.1)
    have hβ_end : β tstar = 0 := by
      dsimp [β]
      have h1 := hConst_ge (x + tstar • v) (hball_t tstar htstar_mem).1
        ⟨by simp [hx_ax.1, hv_axis.1], by simp [hx_ax.2, hv_axis.2]⟩
        (by simpa [α] using htstar_eq.ge) w' hw'_ax (hball_t tstar htstar_mem).2
      linarith
    have hβ0 : |β 0| ≤ (1 / 4 : ℝ) * tstar := by
      have hnorm : ‖β 0 - β tstar‖ ≤ (1 / 4 : ℝ) * ‖(0 : ℝ) - tstar‖ := hβ_mvt
      rw [hβ_end, sub_zero, Real.norm_eq_abs, zero_sub, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg htstar_mem.1] at hnorm
      exact hnorm
    have hβ0_eq : β 0 = h (x + w') - h x := by simp [β]
    have hle : h (x + w') - h x ≤ (1 / 2 : ℝ) * (1 - h x) := by
      have := (abs_le.mp hβ0).2
      rw [hβ0_eq] at this
      linarith
    linarith

/-! ## Section 3: Ambient orbifold-smooth bumps, global end time, and regular weight -/

private def AmbientOrbifoldScalar {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (f : Completion.Ambient d → ℝ) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f ∧
  ∀ s : Completion.Surface d,
    ContDiffOn ℝ ∞ (f ∘ ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts s).chart)
      (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart)

private theorem ambientOrbifoldScalar_add {K : Representative} {d : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d ν omega)
    {f g : Completion.Ambient d → ℝ}
    (hf : AmbientOrbifoldScalar S f) (hg : AmbientOrbifoldScalar S g) :
    AmbientOrbifoldScalar S (fun x => f x + g x) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact ⟨hf.1.add hg.1, fun s => (hf.2 s).add (hg.2 s)⟩

private theorem ambientOrbifoldScalar_finsetSum {K : Representative} {d : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d ν omega)
    {ι : Type*} (I : Finset ι) (f : ι → Completion.Ambient d → ℝ)
    (hf : ∀ i ∈ I, AmbientOrbifoldScalar S (f i)) :
    AmbientOrbifoldScalar S (fun x => ∑ i ∈ I, f i x) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  refine ⟨contMDiff_finsetSum (fun i hi => (hf i hi).1), fun s => ?_⟩
  simpa only [Function.comp_def] using ContDiffOn.sum (fun i hi => (hf i hi).2 s)

private theorem ambientOrbifoldScalar_div {K : Representative} {d : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d ν omega)
    {f g : Completion.Ambient d → ℝ}
    (hf : AmbientOrbifoldScalar S f) (hg : AmbientOrbifoldScalar S g)
    (hgne : ∀ x, g x ≠ 0) :
    AmbientOrbifoldScalar S (fun x => f x / g x) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hmul : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => f x * (g x)⁻¹) := fun x =>
    (hf.1 x).mul ((contDiffAt_id.inv (hgne x)).contMDiffAt.comp x (hg.1 x))
  have hdiv : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => f x / g x) := by
    have heq : (fun x => f x / g x) = fun x => f x * (g x)⁻¹ := funext fun x => div_eq_mul_inv _ _
    rw [heq]
    exact hmul
  exact ⟨hdiv, fun s => (hf.2 s).div (hg.2 s) (fun z _ => hgne _)⟩

private def radialBump (p₀ : V4) (r : ℝ) (w : V4) : ℝ :=
  Real.smoothTransition (2 - 8 * ‖w - p₀‖ ^ 2 / r ^ 2)

private theorem radialBump_smooth (p₀ : V4) (r : ℝ) : ContDiff ℝ ∞ (radialBump p₀ r) := by
  unfold radialBump
  have hsq : ContDiff ℝ ∞ (fun w : V4 => ‖w - p₀‖ ^ 2) := by
    have heq : (fun w : V4 => ‖w - p₀‖ ^ 2) = fun w => inner ℝ (w - p₀) (w - p₀) :=
      funext fun w => (real_inner_self_eq_norm_sq (w - p₀)).symm
    rw [heq]
    exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_const.mul hsq).div_const _))

private theorem radialBump_nonneg (p₀ : V4) (r : ℝ) (w : V4) : 0 ≤ radialBump p₀ r w :=
  Real.smoothTransition.nonneg _

private theorem radialBump_center (p₀ : V4) (r : ℝ) : radialBump p₀ r p₀ = 1 := by
  simp [radialBump, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]

private theorem radialBump_zero_of_notMem {p₀ : V4} {r : ℝ} (hr : 0 < r)
    {w : V4} (hw : w ∉ Metric.closedBall p₀ (r / 2)) :
    radialBump p₀ r w = 0 := by
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hw
  have hsq : (r / 2) ^ 2 < ‖w - p₀‖ ^ 2 := by nlinarith [norm_nonneg (w - p₀)]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hle : 2 - 8 * ‖w - p₀‖ ^ 2 / r ^ 2 ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hr2]
    nlinarith
  exact Real.smoothTransition.zero_of_nonpos hle

private theorem regular_ambient_bump
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    {x : Completion.Ambient d} (hxSurf : x ∉ Set.range (Completion.surfaceMap d))
    {W : Set (Completion.Ambient d)} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (β : Completion.Ambient d → ℝ) (Kc : Set (Completion.Ambient d)),
      AmbientOrbifoldScalar S β ∧
      IsClosed Kc ∧ Kc ⊆ W ∧ Disjoint Kc (Set.range (Completion.surfaceMap d)) ∧
      (∀ q, 0 ≤ β q) ∧ 0 < β x ∧ (∀ q, q ∉ Kc → β q = 0) := by
  let G := S.completion
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  let W' := W ∩ (Set.range (Completion.surfaceMap d))ᶜ
  have hW' : IsOpen W' := hW.inter G.surfaceClosed.isOpen_compl
  have hxW' : x ∈ W' := ⟨hxW, hxSurf⟩
  let c := extChartAt (𝓡 4) x
  have hOpenT : IsOpen (c.target ∩ c.symm ⁻¹' W') :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hW'
  have hxT : c x ∈ c.target ∩ c.symm ⁻¹' W' :=
    ⟨mem_extChartAt_target x, by simpa [c.left_inv (mem_extChartAt_source x)] using hxW'⟩
  obtain ⟨r', hr'pos, hr'sub⟩ := Metric.isOpen_iff.mp hOpenT (c x) hxT
  let r := r' / 2
  have hrpos : 0 < r := half_pos hr'pos
  have hrsub : Metric.closedBall (c x) r ⊆ c.target ∩ c.symm ⁻¹' W' :=
    (Metric.closedBall_subset_ball (show r < r' by dsimp [r]; linarith)).trans hr'sub
  let η : V4 → ℝ := radialBump (c x) r
  let Kc : Set (Completion.Ambient d) := c.symm '' Metric.closedBall (c x) (r / 2)
  have hKc_compact : IsCompact Kc :=
    (isCompact_closedBall (c x) (r / 2)).image_of_continuousOn
      ((continuousOn_extChartAt_symm x).mono
        ((Metric.closedBall_subset_closedBall (by linarith)).trans (hrsub.trans inter_subset_left)))
  have hKc_closed : IsClosed Kc := hKc_compact.isClosed
  have hKc_W' : Kc ⊆ W' := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hrsub (Metric.closedBall_subset_closedBall (by linarith) hw)).2
  classical
  let β : Completion.Ambient d → ℝ := fun q => if q ∈ c.source then η (c q) else 0
  have hβ_zero : ∀ q, q ∉ Kc → β q = 0 := by
    intro q hq
    by_cases hqs : q ∈ c.source
    · rw [show β q = η (c q) from ite_eq_left hqs]
      apply radialBump_zero_of_notMem hrpos
      intro hmem
      exact hq ⟨c q, hmem, c.left_inv hqs⟩
    · exact ite_eq_right hqs
  have hβ_smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β := by
    intro q
    by_cases hqs : q ∈ c.source
    · have hqs' : q ∈ (chartAt (Model 4) x).source := by
        simpa [c, extChartAt_source] using hqs
      have hcAt : ContMDiffAt (𝓡 4) 𝓘(ℝ, V4) ∞ c q :=
        (contMDiffOn_extChartAt (I := 𝓡 4) (x := x) q hqs').contMDiffAt
          ((chartAt (Model 4) x).open_source.mem_nhds hqs')
      have hcomp : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (η ∘ c) q :=
        (radialBump_smooth (c x) r).contMDiff.contMDiffAt.comp q hcAt
      apply hcomp.congr_of_eventuallyEq
      filter_upwards [(isOpen_extChartAt_source x).mem_nhds hqs] with y hy
      exact ite_eq_left hy
    · have hqK : q ∉ Kc := by
        rintro ⟨w, hw, rfl⟩
        exact hqs (c.map_target (hrsub (Metric.closedBall_subset_closedBall (by linarith) hw)).1)
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hKc_closed.isOpen_compl.mem_nhds hqK] with y hy
      exact hβ_zero y hy
  have hβ_orb : ∀ s : Completion.Surface d,
      ContDiffOn ℝ ∞ (β ∘ ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart)
        (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart) := by
    intro s z hz
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let F := ASDGeometry.uniformizingMap G ν C.chart
    have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
    by_cases hzK : F z ∈ Kc
    · have hOff : F z ∉ Set.range (Completion.surfaceMap d) := (hKc_W' hzK).2
      have hnp : ASDGeometry.normalProjection z ≠ 0 := by
        intro h0
        apply hOff
        refine (C.chart.surface_iff (ASDGeometry.normalUniformizingCoordinates ν z) hz).mpr ?_
        have hcov0 : NormalCone.coverMap ν (ASDGeometry.normalProjection z) = 0 := by
          simp [h0, NormalCone.coverMap]
        exact ⟨by rw [(normalUniformizingCoordinates_apply _ _).2.2.1, hcov0]; rfl,
               by rw [(normalUniformizingCoordinates_apply _ _).2.2.2, hcov0]; rfl⟩
      have hFsm : ContMDiffAt 𝓘(ℝ, V4) (𝓡 4) ∞ F z :=
        ASDGeometry.uniformizingMap_contMDiffAt G ν C.chart hz hnp
      exact ((hβ_smooth (F z)).comp z hFsm).contDiffAt.contDiffWithinAt
    · have hFcont : ContinuousAt F z := actual_original_uniformizing_map_continuousAt G ν C.chart z hz
      have hEv : ∀ᶠ y in 𝓝 z, F y ∉ Kc := hFcont.eventually (hKc_closed.isOpen_compl.mem_nhds hzK)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (hEv.mono fun y hy => hβ_zero (F y) hy) |>.contDiffWithinAt
  refine ⟨β, Kc, ⟨hβ_smooth, hβ_orb⟩, hKc_closed, hKc_W'.trans inter_subset_left,
    Set.disjoint_left.mpr (fun q hq => (hKc_W' hq).2), ?_, ?_, hβ_zero⟩
  · intro q
    by_cases hqs : q ∈ c.source
    · rw [show β q = η (c q) from ite_eq_left hqs]; exact radialBump_nonneg _ _ _
    · rw [show β q = 0 from ite_eq_right hqs]
  · rw [show β x = radialBump (c x) r (c x) from ite_eq_left (mem_extChartAt_source x),
      radialBump_center]
    norm_num

private theorem regular_bump_mul_height_orbifold
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (e : Bool)
    {β : Completion.Ambient d → ℝ} {Kc : Set (Completion.Ambient d)}
    (hβ : AmbientOrbifoldScalar S β) (hKcCl : IsClosed Kc)
    (hKcEnd : Kc ⊆ Set.range (ASDGeometry.openEndMap (d := d) e))
    (hKcDisj : Disjoint Kc (Set.range (Completion.surfaceMap d)))
    (hβZero : ∀ q, q ∉ Kc → β q = 0) :
    AmbientOrbifoldScalar S (fun q => β q * actualCompletedHeight d q) := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  let R := Set.range (ASDGeometry.openEndMap (d := d) e)
  have hR : IsOpen R := (openEnd_isOpenEmbedding G e).isOpen_range
  have hSmooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => β q * actualCompletedHeight d q) := by
    intro q
    by_cases hqK : q ∈ Kc
    · have hhAt : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (actualCompletedHeight d) q :=
        (completed_height_smooth_on_open_end G e q (hKcEnd hqK)).contMDiffAt (hR.mem_nhds (hKcEnd hqK))
      exact (hβ.1 q).mul hhAt
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hKcCl.isOpen_compl.mem_nhds hqK] with y hy
      simp [hβZero y hy]
  refine ⟨hSmooth, fun s z hz => ?_⟩
  let C := S.atlas.charts s
  let F := ASDGeometry.uniformizingMap G ν C.chart
  by_cases hzK : F z ∈ Kc
  · have hOff : F z ∉ Set.range (Completion.surfaceMap d) := Set.disjoint_left.mp hKcDisj hzK
    have hnp : ASDGeometry.normalProjection z ≠ 0 := by
      intro h0
      apply hOff
      refine (C.chart.surface_iff (ASDGeometry.normalUniformizingCoordinates ν z) hz).mpr ?_
      have hcov0 : NormalCone.coverMap ν (ASDGeometry.normalProjection z) = 0 := by
        simp [h0, NormalCone.coverMap]
      exact ⟨by rw [(normalUniformizingCoordinates_apply _ _).2.2.1, hcov0]; rfl,
             by rw [(normalUniformizingCoordinates_apply _ _).2.2.2, hcov0]; rfl⟩
    have hFsm : ContMDiffAt 𝓘(ℝ, V4) (𝓡 4) ∞ F z :=
      ASDGeometry.uniformizingMap_contMDiffAt G ν C.chart hz hnp
    exact ((hSmooth (F z)).comp z hFsm).contDiffAt.contDiffWithinAt
  · have hFcont : ContinuousAt F z := actual_original_uniformizing_map_continuousAt G ν C.chart z hz
    have hEv : ∀ᶠ y in 𝓝 z, F y ∉ Kc := hFcont.eventually (hKcCl.isOpen_compl.mem_nhds hzK)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (hEv.mono fun y hy => show β (F y) * actualCompletedHeight d (F y) = 0 by
        rw [hβZero (F y) hy, zero_mul]) |>.contDiffWithinAt

private theorem singular_ambient_bump
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hν : 0 < ν) (s : Completion.Surface d)
    {r : ℝ} (hr : 0 < r)
    (hSub : Metric.closedBall ((S.atlas.charts s).chart.chart.symm (Completion.surfaceMap d s)) r ⊆
      (S.atlas.charts s).chart.chart.source)
    (g : V4 → ℝ)
    (hgSmooth : ContDiffOn ℝ ∞ g
      (Metric.ball ((S.atlas.charts s).chart.chart.symm (Completion.surfaceMap d s)) r))
    (hgInv : ∀ z ∈ Metric.ball ((S.atlas.charts s).chart.chart.symm (Completion.surfaceMap d s)) r,
      g (ASDGeometry.normalUniformizingCoordinates ν z) = g z)
    (hgNonneg : ∀ w ∈ Metric.closedBall ((S.atlas.charts s).chart.chart.symm (Completion.surfaceMap d s)) (r / 2),
      0 ≤ g w) :
    let C := S.atlas.charts s
    let p₀ := C.chart.chart.symm (Completion.surfaceMap d s)
    ∃ ψ : Completion.Ambient d → ℝ,
      AmbientOrbifoldScalar S ψ ∧
      (∀ q, 0 ≤ ψ q) ∧
      (∀ q, q ∉ C.chart.chart '' Metric.closedBall p₀ (r / 2) → ψ q = 0) ∧
      ψ (Completion.surfaceMap d s) = g p₀ ∧
      (∀ w ∈ Metric.closedBall p₀ (r / 2), ψ (C.chart.chart w) = radialBump p₀ r w * g w) := by
  let G := S.completion
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let F := ASDGeometry.uniformizingMap G ν C.chart
  let p₀ := C.chart.chart.symm (Completion.surfaceMap d s)
  have hp₀T : Completion.surfaceMap d s ∈ C.chart.chart.target := S.atlas.covers_surface s
  have hp₀S : p₀ ∈ C.chart.chart.source := C.chart.chart.map_target hp₀T
  have hCp₀ : C.chart.chart p₀ = Completion.surfaceMap d s := C.chart.chart.right_inv hp₀T
  have hp₀_axis : p₀ 2 = 0 ∧ p₀ 3 = 0 := (C.chart.surface_iff p₀ hp₀S).mp ⟨s, hCp₀.symm⟩
  let Kc : Set (Completion.Ambient d) := C.chart.chart '' Metric.closedBall p₀ (r / 2)
  have hhalf_sub : Metric.closedBall p₀ (r / 2) ⊆ Metric.ball p₀ r :=
    Metric.closedBall_subset_ball (by linarith)
  have hKc_compact : IsCompact Kc :=
    (isCompact_closedBall p₀ (r / 2)).image_of_continuousOn
      (C.chart.chart.continuousOn.mono (hhalf_sub.trans (Metric.ball_subset_closedBall.trans hSub)))
  have hKc_closed : IsClosed Kc := hKc_compact.isClosed
  let ψ : Completion.Ambient d → ℝ := fun q =>
    @ite ℝ (q ∈ C.chart.chart.target) (Classical.propDecidable _)
      (radialBump p₀ r (C.chart.chart.symm q) * g (C.chart.chart.symm q)) 0
  have hψ_zero : ∀ q, q ∉ Kc → ψ q = 0 := by
    intro q hq
    by_cases hqt : q ∈ C.chart.chart.target
    · rw [show ψ q = radialBump p₀ r (C.chart.chart.symm q) * g (C.chart.chart.symm q) from ite_eq_left hqt]
      have hnot : C.chart.chart.symm q ∉ Metric.closedBall p₀ (r / 2) := fun hmem =>
        hq ⟨C.chart.chart.symm q, hmem, C.chart.chart.right_inv hqt⟩
      rw [radialBump_zero_of_notMem hr hnot, zero_mul]
    · exact ite_eq_right hqt
  have hψ_nonneg : ∀ q, 0 ≤ ψ q := by
    intro q
    by_cases hqK : q ∈ Kc
    · obtain ⟨w, hw, rfl⟩ := hqK
      have hwS : w ∈ C.chart.chart.source := hSub (Metric.ball_subset_closedBall (hhalf_sub hw))
      have hwT : C.chart.chart w ∈ C.chart.chart.target := C.chart.chart.map_source hwS
      rw [show ψ (C.chart.chart w) = radialBump p₀ r (C.chart.chart.symm (C.chart.chart w)) *
          g (C.chart.chart.symm (C.chart.chart w)) from ite_eq_left hwT,
        C.chart.chart.left_inv hwS]
      exact mul_nonneg (radialBump_nonneg _ _ _) (hgNonneg w hw)
    · rw [hψ_zero q hqK]
  have hψ_smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ := by
    intro q
    by_cases hqK : q ∈ Kc
    · obtain ⟨w, hw, rfl⟩ := hqK
      have hwS : w ∈ C.chart.chart.source := hSub (Metric.ball_subset_closedBall (hhalf_sub hw))
      have hwT : C.chart.chart w ∈ C.chart.chart.target := C.chart.chart.map_source hwS
      have hinvAt : ContMDiffAt (𝓡 4) 𝓘(ℝ, V4) ∞ C.chart.chart.symm (C.chart.chart w) :=
        C.chart.smooth_inverse.contMDiffAt (C.chart.chart.open_target.mem_nhds hwT)
      have hgAt : ContDiffAt ℝ ∞ g (C.chart.chart.symm (C.chart.chart w)) := by
        rw [C.chart.chart.left_inv hwS]
        exact (hgSmooth w (hhalf_sub hw)).contDiffAt (Metric.isOpen_ball.mem_nhds (hhalf_sub hw))
      have hprod : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞
          (fun y => radialBump p₀ r (C.chart.chart.symm y) * g (C.chart.chart.symm y))
          (C.chart.chart w) :=
        ((radialBump_smooth p₀ r).contMDiff.contMDiffAt.comp _ hinvAt).mul
          (hgAt.contMDiffAt.comp _ hinvAt)
      apply hprod.congr_of_eventuallyEq
      filter_upwards [C.chart.chart.open_target.mem_nhds hwT] with y hy
      exact ite_eq_left hy
    · apply contMDiffAt_const.congr_of_eventuallyEq
      filter_upwards [hKc_closed.isOpen_compl.mem_nhds hqK] with y hy
      exact hψ_zero y hy
  have hψ_self : ContDiffOn ℝ ∞ (ψ ∘ F) U := by
    intro z hz
    have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
    by_cases hzb : z ∈ Metric.ball p₀ r
    · have hprod : ContDiffAt ℝ ∞ (fun y => radialBump p₀ r y * g y) z :=
        (radialBump_smooth p₀ r).contDiffAt.mul ((hgSmooth z hzb).contDiffAt (Metric.isOpen_ball.mem_nhds hzb))
      apply (hprod.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(hU.inter Metric.isOpen_ball).mem_nhds ⟨hz, hzb⟩] with y hy
      have hyT : F y ∈ C.chart.chart.target := C.chart.chart.map_source hy.1
      have hyInv : C.chart.chart.symm (F y) = ASDGeometry.normalUniformizingCoordinates ν y :=
        C.chart.chart.left_inv hy.1
      change ψ (F y) = radialBump p₀ r y * g y
      rw [show ψ (F y) = radialBump p₀ r (C.chart.chart.symm (F y)) * g (C.chart.chart.symm (F y))
          from ite_eq_left hyT, hyInv, hgInv y hy.2]
      congr 1
      simp only [radialBump, normalUniformizingCoordinates_dist_axis ν hp₀_axis y]
    · have hzNotHalf : z ∉ Metric.closedBall p₀ (r / 2) := fun h => hzb (hhalf_sub h)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
      filter_upwards [(hU.inter Metric.isClosed_closedBall.isOpen_compl).mem_nhds ⟨hz, hzNotHalf⟩] with y hy
      have hyT : F y ∈ C.chart.chart.target := C.chart.chart.map_source hy.1
      have hyInv : C.chart.chart.symm (F y) = ASDGeometry.normalUniformizingCoordinates ν y :=
        C.chart.chart.left_inv hy.1
      change ψ (F y) = 0
      rw [show ψ (F y) = radialBump p₀ r (C.chart.chart.symm (F y)) * g (C.chart.chart.symm (F y))
          from ite_eq_left hyT, hyInv]
      have hnot2 : ASDGeometry.normalUniformizingCoordinates ν y ∉ Metric.closedBall p₀ (r / 2) := by
        simpa [Metric.mem_closedBall, dist_eq_norm, normalUniformizingCoordinates_dist_axis ν hp₀_axis y]
          using hy.2
      rw [radialBump_zero_of_notMem hr hnot2, zero_mul]
  have hψ_orb : ∀ s' : Completion.Surface d,
      ContDiffOn ℝ ∞ (ψ ∘ ASDGeometry.uniformizingMap G ν (S.atlas.charts s').chart)
        (ASDGeometry.uniformizingSource G ν (S.atlas.charts s').chart) := by
    intro s' w hw
    let C' := S.atlas.charts s'
    let U' := ASDGeometry.uniformizingSource G ν C'.chart
    let F' := ASDGeometry.uniformizingMap G ν C'.chart
    by_cases hwK : F' w ∈ Kc
    · obtain ⟨y, hy, hyEq⟩ := hwK
      obtain ⟨v2, hv2⟩ := NormalCone.coverMap_surjective (by omega : ν ≠ 0) (ASDGeometry.normalProjection y)
      let z : V4 := ASDGeometry.tangentialProjection y + ASDGeometry.normalInclusion v2
      have hcovz : ASDGeometry.normalUniformizingCoordinates ν z = y := by
        have hnp : ASDGeometry.normalProjection z = v2 := by
          ext j; fin_cases j <;> simp [z, normalProjection_apply, tangential_apply, normalInclusion_apply]
        have htp : ASDGeometry.tangentialProjection z = ASDGeometry.tangentialProjection y := by
          ext i; fin_cases i <;> simp [z, tangential_apply, normalInclusion_apply]
        rw [ASDGeometry.normalUniformizingCoordinates, htp, hnp, hv2, tangential_add_normal]
      have hzU : z ∈ U := by
        change ASDGeometry.normalUniformizingCoordinates ν z ∈ C.chart.chart.source
        rw [hcovz]
        exact hSub (Metric.ball_subset_closedBall (hhalf_sub hy))
      have hFeq : F' w = F z := by
        change F' w = C.chart.chart (ASDGeometry.normalUniformizingCoordinates ν z)
        rw [hcovz, hyEq]
      obtain ⟨T, hwT, hTw⟩ := S.atlas.overlap s' s w z hw hzU hFeq
      have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
      have hcomp : ContDiffAt ℝ ∞ ((ψ ∘ F) ∘ T.change) w :=
        ((hψ_self (T.change w) (T.target_subset (T.change.map_source hwT))).contDiffAt
          (hU.mem_nhds (T.target_subset (T.change.map_source hwT)))).comp w
          ((T.smooth w hwT).contDiffAt (T.change.open_source.mem_nhds hwT))
      apply (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [T.change.open_source.mem_nhds hwT] with x hx
      exact congrArg ψ (T.base_agreement x hx).symm
    · have hF'cont : ContinuousAt F' w := actual_original_uniformizing_map_continuousAt G ν C'.chart w hw
      have hEv : ∀ᶠ x in 𝓝 w, F' x ∉ Kc := hF'cont.eventually (hKc_closed.isOpen_compl.mem_nhds hwK)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (hEv.mono fun x hx => hψ_zero (F' x) hx) |>.contDiffWithinAt
  have hψ_at : ∀ w ∈ Metric.closedBall p₀ (r / 2), ψ (C.chart.chart w) = radialBump p₀ r w * g w := by
    intro w hw
    have hwS : w ∈ C.chart.chart.source := hSub (Metric.ball_subset_closedBall (hhalf_sub hw))
    have hwT : C.chart.chart w ∈ C.chart.chart.target := C.chart.chart.map_source hwS
    rw [show ψ (C.chart.chart w) = radialBump p₀ r (C.chart.chart.symm (C.chart.chart w)) *
        g (C.chart.chart.symm (C.chart.chart w)) from ite_eq_left hwT,
      C.chart.chart.left_inv hwS]
  refine ⟨ψ, ⟨hψ_smooth, hψ_orb⟩, hψ_nonneg, hψ_zero, ?_, hψ_at⟩
  change ψ (Completion.surfaceMap d s) = g p₀
  rw [← hCp₀, hψ_at p₀ (Metric.mem_closedBall_self (by linarith)), radialBump_center, one_mul]

private theorem high_end_cutoff
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hGeom : S.GeometryConditions)
    (e : Bool) {ε : ℝ} (hεpos : 0 < ε) :
    ∃ β ψ : Completion.Ambient d → ℝ,
      AmbientOrbifoldScalar S β ∧ AmbientOrbifoldScalar S ψ ∧
      (∀ x, 0 ≤ β x) ∧ (∀ x, 0 ≤ ψ x) ∧
      (∀ p : UnitS3 × Completion.PositiveTime, 1 < p.2.val →
        ψ (ASDGeometry.openEndMap (d := d) e p) =
          β (ASDGeometry.openEndMap (d := d) e p) * p.2.val) ∧
      (∀ p : UnitS3 × Completion.PositiveTime, 1 + ε ≤ p.2.val →
        β (ASDGeometry.openEndMap (d := d) e p) = 1) ∧
      (∀ p : UnitS3 × Completion.PositiveTime,
        β (ASDGeometry.openEndMap (d := d) (!e) p) = 0 ∧
        ψ (ASDGeometry.openEndMap (d := d) (!e) p) = 0) := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  let em := ASDGeometry.openEndMap (d := d) e
  let R := Set.range em
  let Far := actualFarAmbient d e (1 + ε / 2)
  have hR : IsOpen R := (openEnd_isOpenEmbedding G e).isOpen_range
  have hFarPos : 0 < 1 + ε / 2 := by linarith
  have hFarCl : IsClosed Far := actualFarAmbient_isClosed d e (1 + ε / 2) hFarPos
  have hFarIff := actualFarAmbient_iff_end_coordinates d e (1 + ε / 2) hFarPos
  have hFarSub : Far ⊆ R := fun x hx => by
    obtain ⟨p, _, hp⟩ := (hFarIff x).mp hx
    exact ⟨p, hp⟩
  let σ : ℝ → ℝ := fun t => Real.smoothTransition ((t - (1 + ε / 2)) / (ε / 2))
  let σt : ℝ → ℝ := fun t => σ t * t
  have hσSm : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hσtSm : ContDiff ℝ ∞ σt := hσSm.mul contDiff_id
  have hσZero : ∀ t, t ≤ 1 + ε / 2 → σ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hσOne : ∀ t, 1 + ε ≤ t → σ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hSmall (x : Completion.Ambient d) (hx : x ∈ R) (hxf : x ∉ Far) :
      actualCompletedHeight d x ≤ 1 + ε / 2 := by
    obtain ⟨p, rfl⟩ := hx
    rw [actualCompletedHeight_openEnd]
    exact le_of_lt (lt_of_not_ge fun h => hxf ((hFarIff _).mpr ⟨p, h, rfl⟩))
  let β := extendEnd R (actualCompletedHeight d) σ 0
  let ψ := extendEnd R (actualCompletedHeight d) σt 0
  have hβSm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β :=
    extendEnd_smooth hR hFarCl hFarSub (completed_height_smooth_on_open_end G e) hσSm 0
      (fun x hx hxf => hσZero _ (hSmall x hx hxf))
  have hψSm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ :=
    extendEnd_smooth hR hFarCl hFarSub (completed_height_smooth_on_open_end G e) hσtSm 0
      (fun x hx hxf => by simp [σt, hσZero _ (hSmall x hx hxf)])
  have hOrb (v : ℝ → ℝ) (hvSm : ContDiff ℝ ∞ v) (hvZero : ∀ t, t ≤ 1 + ε / 2 → v t = 0) :
      ∀ s : Completion.Surface d,
        ContDiffOn ℝ ∞ (extendEnd R (actualCompletedHeight d) v 0 ∘
          ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart)
          (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart) := by
    intro s z hz
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let F := ASDGeometry.uniformizingMap G ν C.chart
    let O := U ∩ F ⁻¹' (em '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val})
    obtain ⟨_, _, hOpenO, hTimeO, _, _⟩ :=
      OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential.the_same_original_outward_end_time_is_parallel_and_smooth_across_its_axis
        S hGeom s e
    by_cases hzF : F z ∈ Far
    · obtain ⟨p, hp, hpEq⟩ := (hFarIff (F z)).mp hzF
      have hzO : z ∈ O := ⟨hz, ⟨p, show 1 < p.2.val by linarith, hpEq⟩⟩
      have hcomp : ContDiffAt ℝ ∞ (v ∘ (actualCompletedHeight d ∘ F)) z :=
        hvSm.contDiffAt.comp z ((hTimeO z hzO).contDiffAt (hOpenO.mem_nhds hzO))
      apply (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hOpenO.mem_nhds hzO] with y hy
      obtain ⟨q, _, hqEq⟩ := hy.2
      exact extendEnd_mem ⟨q, hqEq⟩
    · have hFcont : ContinuousAt F z := actual_original_uniformizing_map_continuousAt G ν C.chart z hz
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
      filter_upwards [hFcont.eventually (hFarCl.isOpen_compl.mem_nhds hzF)] with y hy
      by_cases hyR : F y ∈ R
      · exact (extendEnd_mem hyR).trans (hvZero _ (hSmall (F y) hyR hy))
      · exact extendEnd_notMem hyR
  have hOther (p : UnitS3 × Completion.PositiveTime) : ASDGeometry.openEndMap (d := d) (!e) p ∉ R := by
    cases e
    · exact fun h => Set.disjoint_left.mp (actual_open_ends_disjoint d) h (mem_range_self p)
    · exact fun h => Set.disjoint_left.mp (actual_open_ends_disjoint d) (mem_range_self p) h
  refine ⟨β, ψ, ⟨hβSm, hOrb σ hσSm hσZero⟩, ⟨hψSm, hOrb σt hσtSm (fun t ht => by simp [σt, hσZero t ht])⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [β]
    by_cases hx : x ∈ R
    · rw [extendEnd_mem hx]; exact Real.smoothTransition.nonneg _
    · rw [extendEnd_notMem hx]
  · intro x
    dsimp only [ψ]
    by_cases hx : x ∈ R
    · rw [extendEnd_mem hx]
      obtain ⟨p, rfl⟩ := hx
      rw [actualCompletedHeight_openEnd]
      exact mul_nonneg (Real.smoothTransition.nonneg _) (le_of_lt p.2.property)
    · rw [extendEnd_notMem hx]
  · intro p _
    dsimp only [β, ψ, σt]
    rw [extendEnd_mem (mem_range_self p : em p ∈ R), extendEnd_mem (mem_range_self p : em p ∈ R),
      actualCompletedHeight_openEnd]
  · intro p hp
    dsimp only [β]
    rw [extendEnd_mem (mem_range_self p : em p ∈ R), actualCompletedHeight_openEnd]
    exact hσOne _ hp
  · intro p
    exact ⟨extendEnd_notMem (hOther p), extendEnd_notMem (hOther p)⟩

private theorem low_end_cutoff
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hν : 0 < ν) (hGeom : S.GeometryConditions)
    (e : Bool) {ε : ℝ} (hεpos : 0 < ε) (hεlt : ε < 1 / 4) :
    ∃ β : Completion.Ambient d → ℝ,
      AmbientOrbifoldScalar S β ∧
      (∀ x, 0 ≤ β x) ∧
      (∀ p : UnitS3 × Completion.PositiveTime, 1 < p.2.val →
        β (ASDGeometry.openEndMap (d := d) e p) = 0) ∧
      (∀ x : Completion.Ambient d,
        x ∉ ASDGeometry.openEndMap (d := d) e '' {p : UnitS3 × Completion.PositiveTime | 1 - ε < p.2.val} →
          0 < β x) := by
  let G := S.completion
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  let em := ASDGeometry.openEndMap (d := d) e
  obtain ⟨_, _, _, _, _, hHigh, _, _, _, endWeight, _, hEndSm, _, _, hEndRng, _, hAtEnd, _, _, _, _, hLifts⟩ :=
    OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets.the_same_original_end_and_body_cutoffs_have_actual_full_axis_covariant_jets
      S hGeom
  let wOpp : Completion.Ambient d → ℝ := endWeight (!e)
  have hwOpp_orb : AmbientOrbifoldScalar S wOpp := ⟨hEndSm (!e), fun s => (hLifts s).2.1 (!e)⟩
  let OpenBand : Set (Completion.Ambient d) :=
    em '' {p : UnitS3 × Completion.PositiveTime | 1 - ε < p.2.val}
  have hOpenBand : IsOpen OpenBand :=
    (openEnd_isOpenEmbedding G e).isOpenMap _
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
  let Kbody : Set (Completion.Ambient d) :=
    {x : Completion.Ambient d | actualCompletedHeight d x ≤ 3} ∩ OpenBandᶜ
  have hKbody_compact : IsCompact Kbody :=
    (actualCompletedHeight_sublevel_isCompact d 3 (by norm_num)).inter_right hOpenBand.isClosed_compl
  let FarHalf := actualFarAmbient d e (1 - ε / 2)
  have hFarHalfPos : 0 < 1 - ε / 2 := by linarith
  have hFarHalfCl : IsClosed FarHalf := actualFarAmbient_isClosed d e (1 - ε / 2) hFarHalfPos
  have hFarHalfIff := actualFarAmbient_iff_end_coordinates d e (1 - ε / 2) hFarHalfPos
  have hLocal : ∀ x : Kbody, ∃ βx : Completion.Ambient d → ℝ,
      AmbientOrbifoldScalar S βx ∧ (∀ q, 0 ≤ βx q) ∧ 0 < βx x.val ∧
      (∀ q ∈ FarHalf, βx q = 0) := by
    intro x
    have hxNotFar : x.val ∉ FarHalf := by
      intro hmem
      obtain ⟨p, hp, hpEq⟩ := (hFarHalfIff x.val).mp hmem
      exact x.property.2 ⟨p, show 1 - ε < p.2.val by linarith, hpEq⟩
    by_cases hxSurf : x.val ∈ Set.range (Completion.surfaceMap d)
    · obtain ⟨s, hs⟩ := hxSurf
      let C := S.atlas.charts s
      let p₀ := C.chart.chart.symm (Completion.surfaceMap d s)
      have hp₀T : Completion.surfaceMap d s ∈ C.chart.chart.target := S.atlas.covers_surface s
      have hp₀S : p₀ ∈ C.chart.chart.source := C.chart.chart.map_target hp₀T
      have hCp₀ : C.chart.chart p₀ = Completion.surfaceMap d s := C.chart.chart.right_inv hp₀T
      have hOpenPre : IsOpen (C.chart.chart.source ∩ C.chart.chart ⁻¹' FarHalfᶜ) :=
        C.chart.chart.continuousOn.isOpen_inter_preimage C.chart.chart.open_source hFarHalfCl.isOpen_compl
      have hp₀In : p₀ ∈ C.chart.chart.source ∩ C.chart.chart ⁻¹' FarHalfᶜ :=
        ⟨hp₀S, by rw [mem_preimage, hCp₀, hs]; exact hxNotFar⟩
      obtain ⟨r', hr'pos, hr'sub⟩ := Metric.isOpen_iff.mp hOpenPre p₀ hp₀In
      let r := r' / 2
      have hrpos : 0 < r := half_pos hr'pos
      have hrsub : Metric.closedBall p₀ r ⊆ C.chart.chart.source ∩ C.chart.chart ⁻¹' FarHalfᶜ :=
        (Metric.closedBall_subset_ball (show r < r' by dsimp [r]; linarith)).trans hr'sub
      obtain ⟨βx, hBOrb, hBNN, hBZero, hBCenter, _⟩ :=
        singular_ambient_bump S hν s hrpos (hrsub.trans inter_subset_left)
          (fun _ => (1 : ℝ)) contDiffOn_const (fun _ _ => rfl) (fun _ _ => zero_le_one)
      refine ⟨βx, hBOrb, hBNN, ?_, ?_⟩
      · rw [← hs, hBCenter]; norm_num
      · intro q hq
        apply hBZero q
        rintro ⟨w, hw, rfl⟩
        exact (hrsub (Metric.closedBall_subset_closedBall (by linarith) hw)).2 hq
    · obtain ⟨βx, Kc, hOrb, _, hKcSub, _, hNonneg, hPos, hZero⟩ :=
        regular_ambient_bump S hxSurf hFarHalfCl.isOpen_compl hxNotFar
      exact ⟨βx, hOrb, hNonneg, hPos, fun q hq => hZero q (fun h => hKcSub h hq)⟩
  choose βx hβxOrb hβxNonneg hβxPos hβxFar using hLocal
  have hCover : Kbody ⊆ ⋃ x : Kbody, {q | 0 < βx x q} := fun q hq =>
    mem_iUnion.mpr ⟨⟨q, hq⟩, hβxPos ⟨q, hq⟩⟩
  have hOpenU (x : Kbody) : IsOpen {q | 0 < βx x q} :=
    isOpen_lt continuous_const (hβxOrb x).1.continuous
  obtain ⟨F, hFsub⟩ := hKbody_compact.elim_finite_subcover _ hOpenU hCover
  let β : Completion.Ambient d → ℝ := fun q => wOpp q + ∑ x ∈ F, βx x q
  refine ⟨β, ambientOrbifoldScalar_add S hwOpp_orb
      (ambientOrbifoldScalar_finsetSum S F βx (fun x _ => hβxOrb x)), ?_, ?_, ?_⟩
  · intro q
    exact add_nonneg (hEndRng (!e) q).1 (Finset.sum_nonneg fun x _ => hβxNonneg x q)
  · intro p hp
    have h1 : wOpp (em p) = 0 := (hAtEnd e p).2.1
    have hFarMem : em p ∈ FarHalf := (hFarHalfIff (em p)).mpr ⟨p, by linarith, rfl⟩
    have h2 : ∑ x ∈ F, βx x (em p) = 0 := Finset.sum_eq_zero fun x _ => hβxFar x _ hFarMem
    change wOpp (em p) + ∑ x ∈ F, βx x (em p) = 0
    rw [h1, h2, add_zero]
  · intro q hq
    by_cases hle : actualCompletedHeight d q ≤ 3
    · have hqK : q ∈ Kbody := ⟨hle, hq⟩
      obtain ⟨x, hxF, hxPos⟩ := mem_iUnion₂.mp (hFsub hqK)
      have hsumPos : 0 < ∑ y ∈ F, βx y q :=
        lt_of_lt_of_le hxPos (Finset.single_le_sum (fun y _ => hβxNonneg y q) hxF)
      linarith [(hEndRng (!e) q).1]
    · have hgt : 3 < actualCompletedHeight d q := lt_of_not_ge hle
      obtain ⟨side, p, hp, hpEq⟩ := actual_completed_height_above_core_is_on_an_original_end d 3 (by norm_num) q hgt
      have hside : side = !e := by
        by_contra hne
        have hEqe : side = e := by
          cases side <;> cases e <;> first | rfl | exact (hne rfl).elim
        subst hEqe
        exact hq ⟨p, show 1 - ε < p.2.val by linarith, hpEq⟩
      subst hside
      have hw1 : wOpp q = 1 := by
        rw [← hpEq]
        exact (hAtEnd (!e) p).1.trans (hHigh p.2.val hp.le).1
      have hsumNN : 0 ≤ ∑ y ∈ F, βx y q := Finset.sum_nonneg fun y _ => hβxNonneg y q
      dsimp [β]
      linarith

private theorem construct_end_time
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hν : 0 < ν) (hGeom : S.GeometryConditions) (e : Bool) :
    ∃ τ : Completion.Ambient d → ℝ,
      AmbientOrbifoldScalar S τ ∧
      (∀ x, 0 ≤ τ x) ∧
      (∀ p : UnitS3 × Completion.PositiveTime, 1 < p.2.val →
        τ (ASDGeometry.openEndMap (d := d) e p) = p.2.val) ∧
      (∀ p : UnitS3 × Completion.PositiveTime, 1 < p.2.val →
        τ (ASDGeometry.openEndMap (d := d) (!e) p) = 0) := by
  let G := S.completion
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  let em := ASDGeometry.openEndMap (d := d) e
  have hOther (p : UnitS3 × Completion.PositiveTime) :
      ASDGeometry.openEndMap (d := d) (!e) p ∉ Set.range em := by
    cases e
    · exact fun h => Set.disjoint_left.mp (actual_open_ends_disjoint d) h (mem_range_self p)
    · exact fun h => Set.disjoint_left.mp (actual_open_ends_disjoint d) (mem_range_self p) h
  by_cases hν1 : ν = 1
  · subst hν1
    let ρ : ℝ → ℝ := fun t => t * Real.smoothTransition (2 * (t - 1 / 2))
    have hρSm : ContDiff ℝ ∞ ρ :=
      contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    have hρZero (t : ℝ) (ht : t ≤ 1 / 2) : ρ t = 0 := by
      dsimp only [ρ]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    have hρOne (t : ℝ) (ht : 1 ≤ t) : ρ t = t := by
      dsimp only [ρ]
      rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    let R := Set.range em
    let Far := actualFarAmbient d e (1 / 2)
    have hR : IsOpen R := (openEnd_isOpenEmbedding G e).isOpen_range
    have hFarCl : IsClosed Far := actualFarAmbient_isClosed d e (1 / 2) (by norm_num)
    have hFarIff := actualFarAmbient_iff_end_coordinates d e (1 / 2) (by norm_num)
    have hFarSub : Far ⊆ R := fun x hx => by obtain ⟨p, _, hp⟩ := (hFarIff x).mp hx; exact ⟨p, hp⟩
    let τ := extendEnd R (actualCompletedHeight d) ρ 0
    have hτSm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ τ :=
      extendEnd_smooth hR hFarCl hFarSub (completed_height_smooth_on_open_end G e) hρSm 0
        (fun x hx hxf => by
          obtain ⟨p, rfl⟩ := hx
          rw [actualCompletedHeight_openEnd]
          exact hρZero _ (le_of_lt (lt_of_not_ge fun h => hxf ((hFarIff _).mpr ⟨p, h, rfl⟩))))
    have hτOrb : AmbientOrbifoldScalar S τ := by
      refine ⟨hτSm, fun s => ?_⟩
      let C := S.atlas.charts s
      have hUeq : ASDGeometry.uniformizingSource G 1 C.chart = C.chart.chart.source := by
        ext z; simp [ASDGeometry.uniformizingSource, normalUniformizingCoordinates_one]
      have hFeq : ASDGeometry.uniformizingMap G 1 C.chart = C.chart.chart := by
        funext z; simp [ASDGeometry.uniformizingMap, normalUniformizingCoordinates_one]
      rw [hUeq, hFeq]
      exact (hτSm.comp_contMDiffOn C.chart.smooth).contDiffOn
    refine ⟨τ, hτOrb, ?_, ?_, ?_⟩
    · intro x
      dsimp only [τ]
      by_cases hx : x ∈ R
      · obtain ⟨p, rfl⟩ := hx
        rw [extendEnd_mem (mem_range_self p : em p ∈ R), actualCompletedHeight_openEnd]
        exact mul_nonneg (le_of_lt p.2.property) (Real.smoothTransition.nonneg _)
      · rw [extendEnd_notMem hx]
    · intro p hp
      dsimp only [τ]
      rw [extendEnd_mem (mem_range_self p : em p ∈ R), actualCompletedHeight_openEnd]
      exact hρOne _ hp.le
    · intro p _
      exact extendEnd_notMem (hOther p)
  · have hν2 : 2 ≤ ν := by omega
    let BandSet : Set (Completion.Ambient d) :=
      em '' {p : UnitS3 × Completion.PositiveTime | (1 / 2 : ℝ) < p.2.val ∧ p.2.val < (3 / 2 : ℝ)}
    have hBandOpen : IsOpen BandSet :=
      (openEnd_isOpenEmbedding G e).isOpenMap _
        ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
          (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
    have hMidLocal : ∀ u : UnitS3, ∃ βu ψu : Completion.Ambient d → ℝ,
        AmbientOrbifoldScalar S βu ∧ AmbientOrbifoldScalar S ψu ∧
        (∀ x, 0 ≤ βu x) ∧ (∀ x, 0 ≤ ψu x) ∧
        0 < βu (em (u, posTimeOne)) ∧
        (∀ p : UnitS3 × Completion.PositiveTime, 1 < p.2.val →
          ψu (em p) = βu (em p) * p.2.val) ∧
        (∀ p : UnitS3 × Completion.PositiveTime,
          βu (ASDGeometry.openEndMap (d := d) (!e) p) = 0 ∧
          ψu (ASDGeometry.openEndMap (d := d) (!e) p) = 0) := by
      intro u
      let x := em (u, posTimeOne)
      by_cases hxSurf : x ∈ Set.range (Completion.surfaceMap d)
      · obtain ⟨s, hs⟩ := hxSurf
        obtain ⟨r, hrpos, hrS, hrBand, hrSep⟩ :=
          exact_separation_at_one_singular S hν2 hGeom e s u hs.symm
        let C := S.atlas.charts s
        let p₀ := C.chart.chart.symm (Completion.surfaceMap d s)
        have hp₀T : Completion.surfaceMap d s ∈ C.chart.chart.target := S.atlas.covers_surface s
        have hp₀S : p₀ ∈ C.chart.chart.source := C.chart.chart.map_target hp₀T
        have hCp₀ : C.chart.chart p₀ = Completion.surfaceMap d s := C.chart.chart.right_inv hp₀T
        have hp₀_axis : p₀ 2 = 0 ∧ p₀ 3 = 0 := (C.chart.surface_iff p₀ hp₀S).mp ⟨s, hCp₀.symm⟩
        let g : V4 → ℝ := fun w => actualCompletedHeight d (C.chart.chart (ASDGeometry.tangentialProjection w))
        have hgSmooth : ContDiffOn ℝ ∞ g (Metric.ball p₀ r) := by
          have hmaps1 : MapsTo ASDGeometry.tangentialProjection (Metric.ball p₀ r) (Metric.ball p₀ r) := by
            intro w hw
            rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
            exact (tangential_dist_le_axis hp₀_axis w).trans_lt hw
          have hmaps2 : MapsTo (C.chart.chart ∘ ASDGeometry.tangentialProjection) (Metric.ball p₀ r) (Set.range em) := by
            intro w hw
            obtain ⟨q, _, hq⟩ := hrBand ⟨ASDGeometry.tangentialProjection w,
              Metric.ball_subset_closedBall (hmaps1 hw), rfl⟩
            exact ⟨q, hq⟩
          have hcomp : ContMDiffOn 𝓘(ℝ, V4) (𝓡 4) ∞ (C.chart.chart ∘ ASDGeometry.tangentialProjection) (Metric.ball p₀ r) :=
            (C.chart.smooth.mono (Metric.ball_subset_closedBall.trans hrS)).comp
              ASDGeometry.tangentialProjection.contDiff.contMDiff.contMDiffOn hmaps1
          exact ((completed_height_smooth_on_open_end G e).comp hcomp hmaps2).contDiffOn
        have hgInv : ∀ z ∈ Metric.ball p₀ r, g (ASDGeometry.normalUniformizingCoordinates ν z) = g z := by
          intro z _
          dsimp [g]
          rw [tangential_comp_normalUniformizing]
        have hgNonneg : ∀ w ∈ Metric.closedBall p₀ (r / 2), 0 ≤ g w := by
          intro w hw
          have hw' : ASDGeometry.tangentialProjection w ∈ Metric.closedBall p₀ r := by
            rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
            exact (tangential_dist_le_axis hp₀_axis w).trans (by linarith)
          obtain ⟨q, hq, hqEq⟩ := hrBand ⟨ASDGeometry.tangentialProjection w, hw', rfl⟩
          dsimp [g]
          rw [← hqEq, actualCompletedHeight_openEnd]
          linarith [hq.1]
        obtain ⟨βu, hβOrb, hβNN, hβZero, hβCenter, hβAt⟩ :=
          singular_ambient_bump S hν s hrpos hrS (fun _ => (1 : ℝ))
            contDiffOn_const (fun _ _ => rfl) (fun _ _ => zero_le_one)
        obtain ⟨ψu, hψOrb, hψNN, hψZero, _, hψAt⟩ :=
          singular_ambient_bump S hν s hrpos hrS g hgSmooth hgInv hgNonneg
        refine ⟨βu, ψu, hβOrb, hψOrb, hβNN, hψNN, ?_, ?_, ?_⟩
        · rw [show em (u, posTimeOne) = Completion.surfaceMap d s from hs.symm, hβCenter]
          norm_num
        · intro p hp
          by_cases hpK : em p ∈ C.chart.chart '' Metric.closedBall p₀ (r / 2)
          · obtain ⟨w, hw, hwEq⟩ := hpK
            obtain ⟨v2, hv2⟩ := NormalCone.coverMap_surjective (by omega : ν ≠ 0) (ASDGeometry.normalProjection w)
            let z : V4 := ASDGeometry.tangentialProjection w + ASDGeometry.normalInclusion v2
            have hcovz : ASDGeometry.normalUniformizingCoordinates ν z = w := by
              have hnp : ASDGeometry.normalProjection z = v2 := by
                ext j; fin_cases j <;> simp [z, normalProjection_apply, tangential_apply, normalInclusion_apply]
              have htp : ASDGeometry.tangentialProjection z = ASDGeometry.tangentialProjection w := by
                ext i; fin_cases i <;> simp [z, tangential_apply, normalInclusion_apply]
              rw [ASDGeometry.normalUniformizingCoordinates, htp, hnp, hv2, tangential_add_normal]
            have hzBall : z ∈ Metric.closedBall p₀ r := by
              have hdist : ‖z - p₀‖ = ‖w - p₀‖ := by
                rw [← normalUniformizingCoordinates_dist_axis ν hp₀_axis z, hcovz]
              rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
              linarith
            have hFz : ASDGeometry.uniformizingMap G ν C.chart z = em p := by
              change C.chart.chart (ASDGeometry.normalUniformizingCoordinates ν z) = em p
              rw [hcovz, hwEq]
            have hgt : 1 < actualCompletedHeight d (ASDGeometry.uniformizingMap G ν C.chart z) := by
              rw [hFz, actualCompletedHeight_openEnd]; exact hp
            have hsep := hrSep z hzBall hgt
            have hgw : g w = p.2.val := by
              dsimp [g]
              have htz : ASDGeometry.tangentialProjection z = ASDGeometry.tangentialProjection w := by
                ext i; fin_cases i <;> simp [z, tangential_apply, normalInclusion_apply]
              rw [← htz, hsep, hFz, actualCompletedHeight_openEnd]
            rw [← hwEq, hψAt w hw, hβAt w hw, hgw, mul_one]
          · rw [hψZero _ hpK, hβZero _ hpK, zero_mul]
        · intro p
          have hnotK : ASDGeometry.openEndMap (d := d) (!e) p ∉ C.chart.chart '' Metric.closedBall p₀ (r / 2) := by
            rintro ⟨w, hw, hwEq⟩
            obtain ⟨q, _, hqEq⟩ := hrBand ⟨w, Metric.closedBall_subset_closedBall (by linarith) hw, rfl⟩
            exact hOther p ⟨q, hqEq.trans hwEq⟩
          exact ⟨hβZero _ hnotK, hψZero _ hnotK⟩
      · have hxBand : x ∈ BandSet :=
          ⟨(u, posTimeOne), ⟨by change (1 / 2 : ℝ) < 1; norm_num, by change (1 : ℝ) < 3 / 2; norm_num⟩, rfl⟩
        obtain ⟨βu, Kc, hβOrb, hKcCl, hKcBand, hKcDisj, hβNN, hβPos, hβZero⟩ :=
          regular_ambient_bump S hxSurf hBandOpen hxBand
        have hKcEnd : Kc ⊆ Set.range em := fun q hq => by
          obtain ⟨p, _, hp⟩ := hKcBand hq; exact ⟨p, hp⟩
        let ψu : Completion.Ambient d → ℝ := fun q => βu q * actualCompletedHeight d q
        have hψOrb : AmbientOrbifoldScalar S ψu :=
          regular_bump_mul_height_orbifold S e hβOrb hKcCl hKcEnd hKcDisj hβZero
        refine ⟨βu, ψu, hβOrb, hψOrb, hβNN, ?_, hβPos, ?_, ?_⟩
        · intro q
          by_cases hqK : q ∈ Kc
          · obtain ⟨p, _, rfl⟩ := hKcEnd hqK
            dsimp [ψu]
            rw [actualCompletedHeight_openEnd]
            exact mul_nonneg (hβNN _) (le_of_lt p.2.property)
          · simp [ψu, hβZero q hqK]
        · intro p _
          dsimp [ψu]
          rw [actualCompletedHeight_openEnd]
        · intro p
          have hnotK : ASDGeometry.openEndMap (d := d) (!e) p ∉ Kc := fun h => hOther p (hKcEnd h)
          exact ⟨hβZero _ hnotK, by simp [ψu, hβZero _ hnotK]⟩
    choose βu ψu hβuOrb hψuOrb hβuNN hψuNN hβuPos hψuEq hβuOpp using hMidLocal
    have hCoverS3 : (Set.univ : Set UnitS3) ⊆ ⋃ u : UnitS3, {v : UnitS3 | 0 < βu u (em (v, posTimeOne))} :=
      fun u _ => mem_iUnion.mpr ⟨u, hβuPos u⟩
    have hOpenS3 (u : UnitS3) : IsOpen {v : UnitS3 | 0 < βu u (em (v, posTimeOne))} :=
      isOpen_lt continuous_const
        ((hβuOrb u).1.continuous.comp ((openEnd_isOpenEmbedding G e).continuous.comp
          (continuous_id.prodMk continuous_const)))
    obtain ⟨Fmid, hFmid⟩ := isCompact_univ.elim_finite_subcover _ hOpenS3 hCoverS3
    let Bmid : Completion.Ambient d → ℝ := fun q => ∑ u ∈ Fmid, βu u q
    let Ψmid : Completion.Ambient d → ℝ := fun q => ∑ u ∈ Fmid, ψu u q
    have hBmidOrb : AmbientOrbifoldScalar S Bmid :=
      ambientOrbifoldScalar_finsetSum S Fmid βu (fun u _ => hβuOrb u)
    have hΨmidOrb : AmbientOrbifoldScalar S Ψmid :=
      ambientOrbifoldScalar_finsetSum S Fmid ψu (fun u _ => hψuOrb u)
    have hBmidPos_at_one (v : UnitS3) : 0 < Bmid (em (v, posTimeOne)) := by
      obtain ⟨u, huF, huPos⟩ := mem_iUnion₂.mp (hFmid (mem_univ v))
      exact lt_of_lt_of_le huPos (Finset.single_le_sum (fun w _ => hβuNN w _) huF)
    -- Tube lemma on UnitS3 × {1} to get ε ∈ (0, 1/4) where Bmid > 0
    have hTubeLocal : ∀ v : UnitS3, ∃ (Uv : Set UnitS3) (δv : ℝ),
        IsOpen Uv ∧ v ∈ Uv ∧ 0 < δv ∧ δv < 1 / 4 ∧
        ∀ w ∈ Uv, ∀ t : Completion.PositiveTime, |t.val - 1| < δv → 0 < Bmid (em (w, t)) := by
      intro v
      have hOpenProd : IsOpen {p : UnitS3 × Completion.PositiveTime | 0 < Bmid (em p)} :=
        isOpen_lt continuous_const (hBmidOrb.1.continuous.comp (openEnd_isOpenEmbedding G e).continuous)
      have hmem : (v, posTimeOne) ∈ {p : UnitS3 × Completion.PositiveTime | 0 < Bmid (em p)} :=
        hBmidPos_at_one v
      obtain ⟨Uv, Vt, hUvOpen, hVtOpen, hvU, h1V, hProdSub⟩ :=
        isOpen_prod_iff.mp hOpenProd v posTimeOne hmem
      obtain ⟨δ', hδ'pos, hδ'ball⟩ := Metric.isOpen_iff.mp hVtOpen posTimeOne h1V
      let δv := min (1 / 8) δ'
      refine ⟨Uv, δv, hUvOpen, hvU, lt_min (by norm_num) hδ'pos,
        lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
      intro w hw t ht
      have htV : t ∈ Vt := hδ'ball (by
        change dist t.val (1 : ℝ) < δ'
        rw [Real.dist_eq]
        exact lt_of_lt_of_le ht (min_le_right _ _))
      exact hProdSub ⟨hw, htV⟩
    choose Uv δv hUvOpen hvU hδvPos hδvLt hTube using hTubeLocal
    obtain ⟨Ftube, hFtube⟩ := isCompact_univ.elim_finite_subcover Uv hUvOpen
      (fun v _ => mem_iUnion.mpr ⟨v, hvU v⟩)
    have hEpsEx : ∀ s : Finset UnitS3, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧ ∀ v ∈ s, ε ≤ δv v := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1 / 8, by norm_num, by norm_num, fun _ h => (Finset.notMem_empty _ h).elim⟩
      | insert a s _ ih =>
        obtain ⟨ε', hε'pos, hε'lt, hε'le⟩ := ih
        refine ⟨min ε' (δv a), lt_min hε'pos (hδvPos a), lt_of_le_of_lt (min_le_left _ _) hε'lt, ?_⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hε'le v hvs)
    obtain ⟨ε, hεpos, hεlt, hεle⟩ := hEpsEx Ftube
    have hBmidBand : ∀ p : UnitS3 × Completion.PositiveTime,
        1 - ε < p.2.val → p.2.val < 1 + ε → 0 < Bmid (em p) := by
      intro p hp1 hp2
      obtain ⟨v, hvF, hpv⟩ := mem_iUnion₂.mp (hFtube (mem_univ p.1))
      have habs : |p.2.val - 1| < δv v := by
        rw [abs_lt]
        have := hεle v hvF
        constructor <;> linarith
      exact hTube v p.1 hpv p.2 habs
    obtain ⟨βhigh, ψhigh, hβhOrb, hψhOrb, hβhNN, hψhNN, hψhEq, hβhOne, hβhOpp⟩ :=
      high_end_cutoff S hGeom e hεpos
    obtain ⟨βlow, hβlOrb, hβlNN, hβlZero, hβlPos⟩ :=
      low_end_cutoff S hν hGeom e hεpos hεlt
    let Den : Completion.Ambient d → ℝ := fun q => βlow q + (Bmid q + βhigh q)
    let Num : Completion.Ambient d → ℝ := fun q => Ψmid q + ψhigh q
    have hDenOrb : AmbientOrbifoldScalar S Den :=
      ambientOrbifoldScalar_add S hβlOrb (ambientOrbifoldScalar_add S hBmidOrb hβhOrb)
    have hNumOrb : AmbientOrbifoldScalar S Num :=
      ambientOrbifoldScalar_add S hΨmidOrb hψhOrb
    have hBmidNN (q : Completion.Ambient d) : 0 ≤ Bmid q := Finset.sum_nonneg fun u _ => hβuNN u q
    have hΨmidNN (q : Completion.Ambient d) : 0 ≤ Ψmid q := Finset.sum_nonneg fun u _ => hψuNN u q
    have hDenPos (q : Completion.Ambient d) : 0 < Den q := by
      by_cases hq1 : q ∈ em '' {p : UnitS3 × Completion.PositiveTime | 1 - ε < p.2.val}
      · obtain ⟨p, hp1, rfl⟩ := hq1
        by_cases hp2 : p.2.val < 1 + ε
        · have hb := hBmidBand p hp1 hp2
          dsimp [Den]
          linarith [hβlNN (em p), hβhNN (em p)]
        · have hh : βhigh (em p) = 1 := hβhOne p (le_of_not_gt hp2)
          dsimp [Den]
          linarith [hβlNN (em p), hBmidNN (em p)]
      · have hl := hβlPos q hq1
        dsimp [Den]
        linarith [hBmidNN q, hβhNN q]
    let τ : Completion.Ambient d → ℝ := fun q => Num q / Den q
    refine ⟨τ, ambientOrbifoldScalar_div S hNumOrb hDenOrb (fun q => (hDenPos q).ne'), ?_, ?_, ?_⟩
    · intro q
      exact div_nonneg (add_nonneg (hΨmidNN q) (hψhNN q)) (hDenPos q).le
    · intro p hp
      have hl0 : βlow (em p) = 0 := hβlZero p hp
      have hnum : Num (em p) = (Bmid (em p) + βhigh (em p)) * p.2.val := by
        dsimp [Num, Ψmid, Bmid]
        rw [hψhEq p hp, add_mul, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun u _ => hψuEq u p hp
      have hden : Den (em p) = Bmid (em p) + βhigh (em p) := by
        dsimp [Den]; rw [hl0, zero_add]
      have hdenNe : Den (em p) ≠ 0 := (hDenPos (em p)).ne'
      dsimp [τ]
      rw [hnum, ← hden, mul_div_cancel_left₀ _ hdenNe]
    · intro p _
      have h1 : Ψmid (ASDGeometry.openEndMap (d := d) (!e) p) = 0 :=
        Finset.sum_eq_zero fun u _ => (hβuOpp u p).2
      have h2 : ψhigh (ASDGeometry.openEndMap (d := d) (!e) p) = 0 := (hβhOpp p).2
      simp [τ, Num, h1, h2]

/-- The same fixed original raw ASD setup admits a positive regular end weight
matching the prescribed decay rates and reducible ends at both cylindrical ends. -/
theorem the_same_original_raw_admits_positive_regular_weights_at_both_ends :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let M := ASDGeometry.Complement S.completion;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
  0 < ν → S.GeometryConditions →
  ∀ (reducibleEnds : Bool → Prop) (δ : Bool → ℝ),
    (∀ side, reducibleEnds side → 0 < δ side) →
    ∃ φ : M → ℝ,
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
        (EndpointIndexContracts.withWeight S δ φ) reducibleEnds ∧
      (EndpointIndexContracts.withWeight S δ φ).EndWeightConditions reducibleEnds ∧
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q : M => (φ q)⁻¹) := by
  classical
  intro K d ν omega S M
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hν hGeom reducibleEnds δ hδ
  obtain ⟨τF, hτFOrb, hτFNN, hτF_own, hτF_opp⟩ := construct_end_time S hν hGeom false
  obtain ⟨τT, hτTOrb, hτTNN, hτT_own, hτT_opp⟩ := construct_end_time S hν hGeom true
  let κ : Bool → ℝ := fun side => if reducibleEnds side then δ side else 0
  have hκNN (side : Bool) : 0 ≤ κ side := by
    dsimp [κ]
    split_ifs with h
    · exact (hδ side h).le
    · exact le_rfl
  let Φ : Completion.Ambient d → ℝ := fun x => Real.exp (-(κ false * τF x + κ true * τT x))
  let φ : M → ℝ := fun q => Φ q.val
  have hΦSm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ Φ :=
    Real.contDiff_exp.contMDiff.comp
      (((contMDiff_const.mul hτFOrb.1).add (contMDiff_const.mul hτTOrb.1)).neg)
  have hφSm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ :=
    hΦSm.comp (contMDiff_subtype_val (I := 𝓡 4) (U := S.completion.complementOpen))
  have hφBounds (q : M) : 0 < φ q ∧ φ q ≤ 1 := by
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
    exact add_nonneg (mul_nonneg (hκNN false) (hτFNN q.val)) (mul_nonneg (hκNN true) (hτTNN q.val))
  have hEndResc : ASDDomains.EndRescalingCondition (G := S.completion) reducibleEnds δ φ := by
    refine ⟨hφSm, hφBounds, hδ, ?_⟩
    intro side p ht hp
    change Real.exp (-(κ false * τF (ASDGeometry.openEndMap (d := d) side p) +
        κ true * τT (ASDGeometry.openEndMap (d := d) side p))) = _
    cases side
    · have hT0 : τT (ASDGeometry.openEndMap (d := d) false p) = 0 := hτT_opp p ht
      rw [hτF_own p ht, hT0, mul_zero, add_zero]
      dsimp [κ]
      split_ifs with h
      · congr 1; ring
      · simp
    · have hF0 : τF (ASDGeometry.openEndMap (d := d) true p) = 0 := hτF_opp p ht
      rw [hF0, hτT_own p ht, mul_zero, zero_add]
      dsimp [κ]
      split_ifs with h
      · congr 1; ring
      · simp
  have hPosOrb : KnotHolonomy.ContractRevision20261020.ASDDomains.PositiveOrbifoldScalar
      S.bundle S.atlas φ := by
    intro s
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion ν C.chart
    let F := ASDGeometry.uniformizingMap S.completion ν C.chart
    refine ⟨Φ ∘ F, ?_, fun z => rfl, ?_, fun z _ => Real.exp_pos _⟩
    · have hcomb : ContDiffOn ℝ ∞ (fun z => -(κ false * (τF ∘ F) z + κ true * (τT ∘ F) z)) U :=
        ((contDiffOn_const.mul (hτFOrb.2 s)).add (contDiffOn_const.mul (hτTOrb.2 s))).neg
      exact Real.contDiff_exp.comp_contDiffOn hcomb
    · intro k z hz
      exact congrArg Φ (C.deck_base k z hz)
  have hReg : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
      (EndpointIndexContracts.withWeight S δ φ) reducibleEnds :=
    ⟨hEndResc, hPosOrb⟩
  have hOrig : (EndpointIndexContracts.withWeight S δ φ).EndWeightConditions reducibleEnds :=
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.regularEndWeightConditions_to_original
      (EndpointIndexContracts.withWeight S δ φ) hReg
  have hInvSm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q : M => (φ q)⁻¹) := fun q =>
    (contDiffAt_id.inv (hφBounds q).1.ne').contMDiffAt.comp q (hφSm q)
  exact ⟨φ, hReg, hOrig, hInvSm⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
