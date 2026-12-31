import KnotHolonomy.ProofExecution20261113.OriginalPositiveFrameCutoffSmoothlyCancelsTheSimplePole
import KnotHolonomy.ProofExecution20261113.OriginalActualSmallCirclesRetainTheirPositiveQuotientOrientation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Manifold Topology MeasureTheory
open scoped Topology ContDiff Manifold ComplexConjugate unitInterval
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalHasItsFilledPositiveFrameTransition
open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalCircleReadsItsActualSignedPeriods
open KnotHolonomy.ProofExecution20261113.OriginalUniqueGlobalRegularNormalHasItsActualTwoBranchWinding
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame

open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod
open KnotHolonomy.ProofExecution20261113.OriginalActualBranchCorrectionHasItsSignedSmallCircleLimit (the_actual_inverse_normal_correction_has_its_signed_small_circle_limit)

open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalInverseHasItsActualPositiveQuotientDeterminant
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCorrectionPullsBackToTheActualSmallCircles

open KnotHolonomy.ProofExecution20261113.OriginalPositiveFrameCutoffSmoothlyCancelsTheSimplePole
open KnotHolonomy.ProofExecution20261113.OriginalActualSmallCirclesRetainTheirPositiveQuotientOrientation
open KnotHolonomy.ProofExecution20261113.OriginalSmallCircleFrameChangesHaveTheirActualSignedPeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalActualBranchPoleCancelsInAPositiveCutoffFrame

open private source_quotient from KnotHolonomy.ProofExecution20261113.OriginalActualSmallCirclesRetainTheirPositiveQuotientOrientation
open private numerator_smooth zero_rate_integral_of_right_halfplane from
  KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod

private theorem inverse_recovers (T : ℂ →L[ℝ] ℂ) (u z W : ℂ) (hu : u ≠ 0)
    (ht : T.IsInvertible) (he : W = u * T z) :
    T.inverse (u⁻¹ * W) = z :=
  ht.inverse_apply_eq.mpr (by rw [he,inv_mul_cancel_left₀ hu])

private theorem small_periods (f W : ℂ → ℂ) (C : ℂ → ℂ →L[ℝ] ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hs : ∀ u : ℂ, ‖u‖ < ρ → ContDiffAt ℝ ∞ C u ∧ 0 < (C u).det ∧
      ContDiffAt ℝ ∞ W u ∧ W u ≠ 0)
    (hW : ∀ u : ℂ, u ≠ 0 → W u = u * C u (u⁻¹ * f u))
    (hbase : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      let v := fun θ => (branchClock t θ)⁻¹ * f (branchClock t θ)
      ContDiff ℝ ∞ v ∧ (∀ θ, v θ ≠ 0) ∧
      (∫ θ in (0:ℝ)..(2 * Real.pi), angularRate v θ) = -(2 * Real.pi)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ ∧ ∀ t : ℝ, 0 < t → t < ε →
      let v := fun θ => (branchClock t θ)⁻¹ * W (branchClock t θ)
      ContDiff ℝ ∞ v ∧ (∀ θ, v θ ≠ 0) ∧
      (∫ θ in (0:ℝ)..(2 * Real.pi), angularRate v θ) = -(2 * Real.pi) ∧
      (∫ θ in (0:ℝ)..(2 * Real.pi), angularRate (W ∘ branchClock t) θ) = 0 := by
  obtain ⟨δ,hδ,hb⟩ := hbase
  have hm : (0 : ℂ) ∈ Metric.ball 0 ρ := Metric.mem_ball_self hρ
  obtain ⟨_,hd,hsW,hN⟩ := hs 0 (by simpa using hρ)
  have hC : ∀ᶠ u in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ C u := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hm] with u hu
    exact (hs u (by simpa [Metric.mem_ball] using hu)).1
  obtain ⟨κ,hκ,hfr⟩ := the_same_small_circle_frame_change_has_its_actual_signed_period C hC hd.ne'
  have hc : ContinuousAt (fun u : ℂ => ((W 0)⁻¹ * W u).re) 0 :=
    Complex.continuous_re.continuousAt.comp (hsW.continuousAt.const_mul _)
  have hp : 0 < ((W 0)⁻¹ * W 0).re := by rw [inv_mul_cancel₀ hN,Complex.one_re]; exact zero_lt_one
  have he : ∀ᶠ u in 𝓝 (0 : ℂ), 0 < ((W 0)⁻¹ * W u).re := hc.preimage_mem_nhds (Ioi_mem_nhds hp)
  obtain ⟨η,hη,hnear⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min ρ (min δ (min κ η)),lt_min hρ (lt_min hδ (lt_min hκ hη)),min_le_left _ _,?_⟩
  intro t ht hsmall v
  rcases lt_min_iff.mp hsmall with ⟨htρ,hrest⟩
  rcases lt_min_iff.mp hrest with ⟨htδ,hrest'⟩
  rcases lt_min_iff.mp hrest' with ⟨htκ,htη⟩
  let w := fun θ => (branchClock t θ)⁻¹ * f (branchClock t θ)
  obtain ⟨hw,hwn,hwi⟩ := hb t ht htδ
  have heq : w (2 * Real.pi) = w 0 := by simp [w,branchClock]
  obtain ⟨hsm,hn,_,hi⟩ := hfr t ht htκ w hw hwn heq
  have ev : v = fun θ => C (branchClock t θ) (w θ) := by
    funext θ
    have hne : branchClock t θ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') (Circle.coe_ne_zero _)
    dsimp only [v,w]
    rw [hW _ hne,inv_mul_cancel_left₀ hne]
  rw [ev]
  refine ⟨hsm,hn,?_,?_⟩
  · rw [hi,ite_eq_left hd]
    exact hwi
  have hnorm (θ : ℝ) : ‖branchClock t θ‖ = t := by
    simp [branchClock,abs_of_pos ht]
  have hclock : ContDiff ℝ ∞ (branchClock t) := by
    have hi' : ContDiff ℝ ∞ (fun θ : ℝ => (θ : ℂ) * Complex.I) :=
      Complex.ofRealCLM.contDiff.mul contDiff_const
    exact (contDiff_const.mul hi'.cexp :
      ContDiff ℝ ∞ (fun θ : ℝ => (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
  have hreg (θ : ℝ) := (hs (branchClock t θ) ((hnorm θ).trans_lt htρ)).2.2
  apply zero_rate_integral_of_right_halfplane _ (W 0) hN
  · exact contDiff_iff_contDiffAt.mpr fun θ => (hreg θ).1.comp θ hclock.contDiffAt
  · exact fun θ => (hreg θ).2
  · intro θ
    exact hnear (Metric.mem_ball.mpr (by rw [dist_zero_right,hnorm]; exact htη))
  · simp [branchClock]

private theorem actual_period_input {K : Representative} (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      let v := fun θ => (branchClock t θ)⁻¹ * actualNumerator d y b (branchClock t θ)
      ContDiff ℝ ∞ v ∧ (∀ θ, v θ ≠ 0) ∧
      (∫ θ in (0:ℝ)..(2 * Real.pi), angularRate v θ) = -(2 * Real.pi) := by
  let A := fun p : PuncturedSource d => (0 : TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ)
  have hA : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 2) (PuncturedSource d) => A z.proj z.2) :=
    contMDiff_const (c := (0 : ℝ))
  obtain ⟨_,_,δ,_,hδ,_,_,_,_,hsmall⟩ :=
    the_same_actual_small_circles_retain_positive_quotient_orientation d y b 0 A A hA hA
  refine ⟨δ,hδ,?_⟩
  intro t ht hδt v
  obtain ⟨_,_,hv,hn,_,_,hp,_⟩ := hsmall t ht hδt
  exact ⟨hv,hn,hp⟩

private theorem actual_quotient {K : Representative} (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) (u : ℂ)
    (hu : u ∈ (sourceSheetComplexChart d y b).target) (hne : u ≠ 0) :
    let p := (sourceSheetComplexChart d y b).symm u
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let PT := LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
    let IT := LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (orderedBranchInverse d y b) (u, 0)
    let w := u⁻¹ * actualNumerator d y b u
    ∃ hp : d.map (p : E2) ∉ doubleImages d.map,
      orderedBranchInverse d y b (u,0) = globalProperTransform d p ∧
      (∀ v : ℂ, PT.mkQ (E (0,v)) = actualPositiveNormal d p hp ↔ v = w) ∧
      normalBlowdown d p hp (PT.mkQ (E (0,w))) = IT.mkQ (F (p : E2) (basis2 0)) ∧
      (∀ z v : ℂ, normalBlowdown d p hp (PT.mkQ (E (0,v))) =
        IT.mkQ (F (p : E2) (Complex.orthonormalBasisOneI.repr z)) ↔
        v = u⁻¹ * filledTransition d y b u z) := by
  intro p F PT IT E w
  obtain ⟨_,S,hreg,hcanonical,hbranch⟩ :=
    the_unique_actual_global_regular_normal_has_negative_winding_on_both_punctured_branches d
  obtain ⟨_,_,hp,_,_,hg,_,_,_,hiff,_,_⟩ := (hbranch y b).2.1 u hu hne
  have he : PT.mkQ (E (0,w)) = S p hp := (hiff w).mpr rfl
  refine ⟨hp,hg,?_,?_,?_⟩
  · intro v
    have hS : S p hp = actualPositiveNormal d p hp := (hcanonical p hp).2.symm
    rw [← hS]
    exact hiff v
  · rw [(hcanonical p hp).1,he]
    exact (hreg p hp).2.1
  · intro z v
    obtain ⟨_,_,_,_,_,_,hoff⟩ :=
      the_actual_inverse_sheet_coefficient_has_positive_quotient_determinant d y b u hu
    obtain ⟨_,_,_,_,_,_,hq,_⟩ := hoff hne
    have hq' : normalBlowdown d p hp (PT.mkQ (E (0,v))) =
        IT.mkQ (fderiv ℝ (globalBlowdown d ∘ orderedBranchInverse d y b) (u,0) (0,v)) :=
      source_quotient d y b u hu hne hp v
    rw [hq']
    exact hq z v


theorem the_actual_branch_numerator_extends_without_zero_in_a_positive_cutoff_frame :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (side : Bool),
    let c := sourceSheetComplexChart d y side
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let PT := fun p : PuncturedSource d =>
      LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
    let IT := fun p : PuncturedSource d =>
      LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    let g := orderedBranchInverse d y side
    let f := actualNumerator d y side
    ∀ (R : ℝ), 0 < R → ∀ B : ℂ → ℂ →L[ℝ] ℂ,
    (∀ᶠ u in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ B u) → 0 < (B 0).det →
    let a := fun u => (B u 1 - Complex.I * B u Complex.I) / 2
    let b := fun u => (B u 1 + Complex.I * B u Complex.I) / 2
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ρ < (disjointDoublePointSites d y).radius ∧ ∀ r : ℝ, 0 < r → r < ρ →
    ∃ (χ : ℂ → ℝ) (C : ℂ → ℂ →L[ℝ] ℂ) (W : ℂ → ℂ),
      ContDiff ℝ ∞ χ ∧ (∀ u, χ u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u, ‖u‖ ≤ r / 2 → χ u = 0) ∧ (∀ u, r ≤ ‖u‖ → χ u = 1) ∧
      (∀ u w, B u w = a u * w + b u * conj w) ∧
      (∀ u w, C u w = a u * w + (χ u : ℂ) * b u * conj w) ∧
      (∀ u, W u = a u * f u + (χ u : ℂ) * b u * (u / conj u) * conj (f u)) ∧
      (∀ u, ‖u‖ ≤ r / 2 → (∀ w, C u w = a u * w) ∧ W u = a u * f u) ∧
      (∀ u, u ≠ 0 → W u = u * C u (u⁻¹ * f u)) ∧
      (∀ u, r ≤ ‖u‖ → C u = B u ∧ W u = u * B u (u⁻¹ * f u)) ∧
      (∀ u, 0 < (B u).det → 0 < (C u).det ∧ (C u).IsInvertible) ∧
      (∀ u, ‖u‖ < ρ → ContDiffAt ℝ ∞ B u ∧ ContDiffAt ℝ ∞ f u ∧
        0 < (B u).det ∧ ‖b u‖ < ‖a u‖ ∧ f u ≠ 0 ∧
        ContDiffAt ℝ ∞ C u ∧ 0 < (C u).det ∧ (C u).IsInvertible ∧
        ContDiffAt ℝ ∞ W u ∧ W u ≠ 0) ∧
      (∀ u ∈ c.target, u ≠ 0 →
        let p := c.symm u
        let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u,0)
        let w := u⁻¹ * f u
        ∃ hp : d.map (p : E2) ∉ doubleImages d.map,
          g (u,0) = globalProperTransform d p ∧
          (∀ v : ℂ, (PT p).mkQ (E (0,v)) = actualPositiveNormal d p hp ↔ v = w) ∧
          normalBlowdown d p hp ((PT p).mkQ (E (0,w))) =
            (IT p).mkQ (F (p : E2) (basis2 0)) ∧
          (∀ z v : ℂ, normalBlowdown d p hp ((PT p).mkQ (E (0,v))) =
            (IT p).mkQ (F (p : E2) (Complex.orthonormalBasisOneI.repr z)) ↔
            v = u⁻¹ * filledTransition d y side u z) ∧
          (‖u‖ < ρ ∨ 0 < (B u).det →
            let v := (C u).inverse (u⁻¹ * W u)
            v = w ∧ (PT p).mkQ (E (0,v)) = actualPositiveNormal d p hp ∧
            normalBlowdown d p hp ((PT p).mkQ (E (0,v))) =
              (IT p).mkQ (F (p : E2) (basis2 0)) ∧
            (r ≤ ‖u‖ →
              let v₀ := (B u).inverse (u⁻¹ * W u)
              v₀ = w ∧ (PT p).mkQ (E (0,v₀)) = actualPositiveNormal d p hp ∧
              normalBlowdown d p hp ((PT p).mkQ (E (0,v₀))) =
                (IT p).mkQ (F (p : E2) (basis2 0))))) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ ∧ ∀ t : ℝ, 0 < t → t < ε →
      let v := fun θ => (branchClock t θ)⁻¹ * W (branchClock t θ)
      ContDiff ℝ ∞ v ∧ (∀ θ, v θ ≠ 0) ∧
      (∫ θ in (0:ℝ)..(2 * Real.pi), angularRate v θ) = -(2 * Real.pi) ∧
      (∫ θ in (0:ℝ)..(2 * Real.pi), angularRate (W ∘ branchClock t) θ) = 0 := by
  intro K d y side c F PT IT g f R hR B hB hd a b
  have hc : (0 : ℂ) ∈ c.target := by
    change (0 : ℂ) ∈ Metric.ball 0 (disjointDoublePointSites d y).radius
    exact Metric.mem_ball_self (disjointDoublePointSites d y).radius_pos
  have hf : ∀ᶠ u in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ f u := by
    filter_upwards [c.open_target.mem_nhds hc] with u hu
    exact numerator_smooth d y side u hu
  have hn : f 0 ≠ 0 :=
    ((the_actual_ordered_source_and_ambient_normal_have_their_filled_positive_transition
      d y side).1 0 hc).2.2.2.2.2.2.2
  obtain ⟨ρ,hρ,hlim,hselect⟩ := a_positive_real_frame_can_be_cut_off_to_cancel_the_simple_pole
    (min R (disjointDoublePointSites d y).radius)
    (lt_min hR (disjointDoublePointSites d y).radius_pos) B f hB hf hd hn
  refine ⟨ρ,hρ,(lt_min_iff.mp hlim).1,(lt_min_iff.mp hlim).2,?_⟩
  intro r hr hrρ
  obtain ⟨χ,C,W,hχ,hq,hzero,hone,hBform,hCform,hWform,hcore,hW,hout,hpos,hs⟩ :=
    hselect r hr hrρ
  refine ⟨χ,C,W,hχ,hq,hzero,hone,hBform,hCform,hWform,hcore,hW,hout,hpos,hs,?_,?_⟩
  · intro u hu hne p E w
    obtain ⟨hp,hg,hv,hread,hall⟩ := actual_quotient d y side u hu hne
    refine ⟨hp,hg,hv,hread,hall,?_⟩
    intro hallowed v
    have hdet : 0 < (B u).det := hallowed.elim (fun h => (hs u h).2.2.1) id
    have he : v = w := inverse_recovers (C u) u w (W u) hne (hpos u hdet).2 (hW u hne)
    refine ⟨he,(hv v).mpr he,?_,?_⟩
    · rw [he]
      exact hread
    · intro hr' v₀
      have he₀ : v₀ = w := by
        change (B u).inverse (u⁻¹ * W u) = w
        rw [← (hout u hr').1]
        exact he
      refine ⟨he₀,(hv v₀).mpr he₀,?_⟩
      rw [he₀]
      exact hread
  · refine small_periods f W C ρ hρ ?_ hW (actual_period_input d y side)
    intro u hu
    obtain ⟨_,_,_,_,_,hC,hD,_,hT,hN⟩ := hs u hu
    exact ⟨hC,hD,hT,hN⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (side : Bool),
    let c := sourceSheetComplexChart d y side
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let PT := fun p : PuncturedSource d =>
      LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
    let IT := fun p : PuncturedSource d =>
      LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    let g := orderedBranchInverse d y side
    let f := actualNumerator d y side
    ∀ (R : ℝ), 0 < R → ∀ B : ℂ → ℂ →L[ℝ] ℂ,
    (∀ᶠ u in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ B u) → 0 < (B 0).det →
    let a := fun u => (B u 1 - Complex.I * B u Complex.I) / 2
    let b := fun u => (B u 1 + Complex.I * B u Complex.I) / 2
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ρ < (disjointDoublePointSites d y).radius ∧ ∀ r : ℝ, 0 < r → r < ρ →
    ∃ (χ : ℂ → ℝ) (C : ℂ → ℂ →L[ℝ] ℂ) (W : ℂ → ℂ),
      ContDiff ℝ ∞ χ ∧ (∀ u, χ u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u, ‖u‖ ≤ r / 2 → χ u = 0) ∧ (∀ u, r ≤ ‖u‖ → χ u = 1) ∧
      (∀ u w, B u w = a u * w + b u * conj w) ∧
      (∀ u w, C u w = a u * w + (χ u : ℂ) * b u * conj w) ∧
      (∀ u, W u = a u * f u + (χ u : ℂ) * b u * (u / conj u) * conj (f u)) ∧
      (∀ u, ‖u‖ ≤ r / 2 → (∀ w, C u w = a u * w) ∧ W u = a u * f u) ∧
      (∀ u, u ≠ 0 → W u = u * C u (u⁻¹ * f u)) ∧
      (∀ u, r ≤ ‖u‖ → C u = B u ∧ W u = u * B u (u⁻¹ * f u)) ∧
      (∀ u, 0 < (B u).det → 0 < (C u).det ∧ (C u).IsInvertible) ∧
      (∀ u, ‖u‖ < ρ → ContDiffAt ℝ ∞ B u ∧ ContDiffAt ℝ ∞ f u ∧
        0 < (B u).det ∧ ‖b u‖ < ‖a u‖ ∧ f u ≠ 0 ∧
        ContDiffAt ℝ ∞ C u ∧ 0 < (C u).det ∧ (C u).IsInvertible ∧
        ContDiffAt ℝ ∞ W u ∧ W u ≠ 0) ∧
      (∀ u ∈ c.target, u ≠ 0 →
        let p := c.symm u
        let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u,0)
        let w := u⁻¹ * f u
        ∃ hp : d.map (p : E2) ∉ doubleImages d.map,
          g (u,0) = globalProperTransform d p ∧
          (∀ v : ℂ, (PT p).mkQ (E (0,v)) = actualPositiveNormal d p hp ↔ v = w) ∧
          normalBlowdown d p hp ((PT p).mkQ (E (0,w))) =
            (IT p).mkQ (F (p : E2) (basis2 0)) ∧
          (∀ z v : ℂ, normalBlowdown d p hp ((PT p).mkQ (E (0,v))) =
            (IT p).mkQ (F (p : E2) (Complex.orthonormalBasisOneI.repr z)) ↔
            v = u⁻¹ * filledTransition d y side u z) ∧
          (‖u‖ < ρ ∨ 0 < (B u).det →
            let v := (C u).inverse (u⁻¹ * W u)
            v = w ∧ (PT p).mkQ (E (0,v)) = actualPositiveNormal d p hp ∧
            normalBlowdown d p hp ((PT p).mkQ (E (0,v))) =
              (IT p).mkQ (F (p : E2) (basis2 0)) ∧
            (r ≤ ‖u‖ →
              let v₀ := (B u).inverse (u⁻¹ * W u)
              v₀ = w ∧ (PT p).mkQ (E (0,v₀)) = actualPositiveNormal d p hp ∧
              normalBlowdown d p hp ((PT p).mkQ (E (0,v₀))) =
                (IT p).mkQ (F (p : E2) (basis2 0))))) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ ∧ ∀ t : ℝ, 0 < t → t < ε →
      let v := fun θ => (branchClock t θ)⁻¹ * W (branchClock t θ)
      ContDiff ℝ ∞ v ∧ (∀ θ, v θ ≠ 0) ∧
      (∫ θ in (0:ℝ)..(2 * Real.pi), angularRate v θ) = -(2 * Real.pi) ∧
      (∫ θ in (0:ℝ)..(2 * Real.pi), angularRate (W ∘ branchClock t) θ) = 0 := the_actual_branch_numerator_extends_without_zero_in_a_positive_cutoff_frame

end KnotHolonomy.ProofExecution20261113.OriginalActualBranchPoleCancelsInAPositiveCutoffFrame
