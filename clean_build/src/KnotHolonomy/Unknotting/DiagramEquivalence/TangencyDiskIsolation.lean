import KnotHolonomy.Unknotting.DiagramEquivalence.TangencyNormalizedMotion
import KnotHolonomy.Unknotting.DiagramEquivalence.CriticalFibreIsolation

/-!
# Actual shrinking disk isolation for coherent RII movies

The actual critical fibre is exactly the two event nodes. Compactness captures
nearby precut fibres in the SAME coarse coordinates. The actual cutoff inverse
and anisotropic raw model then force every normalized disk point into a final
literal source arc with parameter in (-8,8), uniformly over all constructed
normalized data from the same R/C witnesses.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TangencyDiskIsolation
open PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness
open TangencyBranchNormalForm TangencyMoveLocalization TangencySourceArcs
open CommonTangencyCoordinates TangencyNormalizedMotion UniformCutoffMotions
attribute [local instance] Classical.propDecidable
local instance : DecidableEq Circle := Classical.decEq Circle

/-- The canonical Euclidean open disk of radius eight in model coordinates.
The norm on Fin2 functions is not silently substituted for Euclidean norm. -/
def disk8 : Set Plane := {q | q 0^2+q 1^2 < 64}

/-- The actual normalized projected RII movie with signed quadratic time. -/
def normalizedCurve {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)}
    {C : Coordinates R x.2} {d : ℝ} (N : NormalizedData R C d) (τ : ℝ) (z : Circle) : Plane :=
  N.planeMotion τ (planeFamily H a (x.1+R.scale*d^2*τ) (N.sourceMotion τ z))

/-- The actual precut family depends on the fixed coherent R/C only. -/
def precutCurve {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)}
    (C : Coordinates R x.2) (p : ℝ × Circle) : Plane :=
  eventPoint H a x+C.Ψ p.1 (planeFamily H a (x.1+p.1) (C.ρ p.1 p.2)-eventPoint H a x)

@[simp] theorem precutCurve_zero {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)}
    (C : Coordinates R x.2) (z : Circle) : precutCurve C (0,z) = planeFamily H a x.1 z := by
  simp only [precutCurve,C.source_zero,C.plane_zero,add_zero,add_sub_cancel]

theorem precutCurve_continuous {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)}
    (C : Coordinates R x.2) : Continuous (precutCurve C) := by
  have hF : Continuous (fun p : ℝ × Circle => planeFamily H a (x.1+p.1) (C.ρ p.1 p.2)) :=
    (planeFamily_contMDiff hH a).continuous.comp
      ((continuous_const.add continuous_fst).prodMk C.source_smooth.continuous)
  exact continuous_const.add (C.plane_smooth.continuous.comp
    (continuous_fst.prodMk (hF.sub continuous_const)))

/-- Actual zero RII tests and distinct source nodes exhaust the complete
critical fibre by the proved tangent-fibre theorem. -/
theorem actual_tangency_fibre {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 2)
    (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0)
    (z : Circle) (he : planeFamily H a x.1 z = eventPoint H a x) :
    ∃ i : Fin 2, z = Circle.exp (x.2 i) := by
  have hpq : Circle.exp (x.2 0) ≠ Circle.exp (x.2 1) := hx.2.ne (by decide)
  have hc : planeFamily H a x.1 (Circle.exp (x.2 0)) =
      planeFamily H a x.1 (Circle.exp (x.2 1)) := sub_eq_zero.mp (congrArg Prod.fst hz)
  have hd : detPlane (circleVelocity H a x.1 (Circle.exp (x.2 0)))
      (circleVelocity H a x.1 (Circle.exp (x.2 1))) = 0 := by
    rw [circleVelocity_exp hH,circleVelocity_exp hH]
    exact congrArg Prod.snd hz
  have hf := CriticalFibreIsolation.rii_fibre_eq_pair hH hg.base x.1 hx.1 hpq hc hd
  have hzPair := (Set.ext_iff.mp hf z).mp he
  rcases hzPair with h0 | h1
  · exact ⟨0,h0⟩
  · exact ⟨1,h1⟩

theorem disk8_coordinate_bounds {q : Plane} (hq : q ∈ disk8) : ∀ i, |q i| < 8 := by
  change q 0^2+q 1^2 < 64 at hq
  intro i
  fin_cases i
  · change |q 0| < 8
    apply abs_lt.mpr
    constructor <;> nlinarith [sq_nonneg (q 0),sq_nonneg (q 1),sq_nonneg (q 0-8),sq_nonneg (q 0+8)]
  · change |q 1| < 8
    apply abs_lt.mpr
    constructor <;> nlinarith [sq_nonneg (q 0),sq_nonneg (q 1),sq_nonneg (q 1-8),sq_nonneg (q 1+8)]

/-- The exact actual vertical inverse point. -/
def inversePoint (τ : ℝ) (q : Plane) : Plane := ![q 0,q 1/cutoffUnit τ (q 0)]

theorem cutoff_inverse_disk8 {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)}
    {C : Coordinates R x.2} {d : ℝ} (N : NormalizedData R C d)
    (τ : ℝ) (ht : τ ∈ cutoffInterval) (q : Plane) (hq : q ∈ disk8) :
    (N.cutoffMotion τ).symm q = inversePoint τ q ∧
      |inversePoint τ q 0| ≤ 8 ∧ |inversePoint τ q 1| ≤ 16 := by
  have hb := disk8_coordinate_bounds hq
  obtain ⟨he,_,h0,h1⟩ := N.cutoff_inverse_box τ ht q (fun i => (hb i).le)
  have he' : (N.cutoffMotion τ).symm q = inversePoint τ q := he
  rw [he'] at h0 h1
  exact ⟨he',h0,h1⟩

/-- Both RII branches have exactly their source parameter as first coordinate. -/
theorem uncut_parameter_lt_eight (τ : ℝ) (i : Fin 2) (s : ℝ) (q : Plane)
    (hq : q ∈ disk8) (he : uncutModel τ i s = inversePoint τ q) : |s| < 8 := by
  have hh := congrArg (fun w : Plane => w 0) he
  have hs : s = q 0 := by
    fin_cases i <;> simpa [uncutModel,inversePoint] using hh
  simpa only [hs] using disk8_coordinate_bounds hq 0

/-- Anisotropic scaling uniformly collapses the complete bounded inverse box
through the SAME actual physical chart, including d=0 in the continuous formula. -/
private theorem exists_scaled_chart_bound {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)}
    (C : Coordinates R x.2) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ d, |d| < r → ∀ q : Plane,
      |q 0| ≤ 16 → |q 1| ≤ 16 →
      dist (eventPoint H a x+C.e (d*q 0,d^2*q 1)) (eventPoint H a x) < ε := by
  have hc : Continuous (fun p : ℝ × (ℝ × ℝ) =>
      dist (eventPoint H a x+C.e (p.1*p.2.1,p.1^2*p.2.2)) (eventPoint H a x)) := by fun_prop
  have he : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ z ∈ Icc (-16 : ℝ) 16 ×ˢ Icc (-16 : ℝ) 16,
      dist (eventPoint H a x+C.e (d*z.1,d^2*z.2)) (eventPoint H a x) < ε := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro z hz
    apply hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds ?_)
    simpa only [zero_mul,zero_pow (by decide : 2 ≠ 0),← Prod.zero_eq_mk,C.e_zero,add_zero,dist_self] using hε
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨r,hr,fun d hd q h0 h1 =>
    hball (by simpa using hd) (q 0,q 1) ⟨abs_le.mp h0,abs_le.mp h1⟩⟩



/-- Every sufficiently small normalized fibre in the canonical radius-eight
disk lies on a FINAL source arc with |s|<8, uniformly over ANY actual normalized
data from the SAME R/C witnesses. The actual generic event supplies the fibre. -/
theorem exists_disk8_capture {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 2)
    (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0)
    (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1))
    (C : Coordinates R x.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d, 0 < d → d < ε → ∀ N : NormalizedData R C d,
      ∀ τ ∈ cutoffInterval, ∀ z : Circle,
        normalizedCurve N τ z ∈ N.chart '' disk8 →
        ∃ (i : Fin 2) (s : ℝ), |s| < 8 ∧ z = (N.arcs i).chart s ∧
          normalizedCurve N τ z = N.chart (Reidemeister.riiTemplate τ i s) := by
  have hfibre : ∀ z, precutCurve C (0,z) = eventPoint H a x → Reidemeister.covered C.arcs z := by
    intro z he
    rw [precutCurve_zero] at he
    obtain ⟨i,hi⟩ := actual_tangency_fibre hH hg x hx hz z he
    exact ⟨i,0,by norm_num,(C.arcs_center i).trans hi.symm⟩
  obtain ⟨rc,hrc,hcapture⟩ := LocalMoveCollars.exists_uniform_arc_isolation
    (precutCurve C) (precutCurve_continuous hH C) 0 (eventPoint H a x) C.arcs hfibre
  obtain ⟨rs,hrs,hscale⟩ := exists_scaled_chart_bound C rc hrc
  have hcoeff : 0 < |R.scale|+1 := by positivity
  let ε := min rs (min 1 (rc/(|R.scale|+1)))
  have hε : 0 < ε := lt_min hrs (lt_min (by norm_num) (div_pos hrc hcoeff))
  refine ⟨ε,hε,?_⟩
  intro d hd hsmall N τ ht z hzDisk
  obtain ⟨q,hq,hqCurve⟩ := hzDisk
  let t := R.scale*d^2*τ
  have hinner : N.cutoffMotion τ (N.chart.symm (precutCurve C (t,z))) = q := by
    apply N.chart.injective
    calc N.chart (N.cutoffMotion τ (N.chart.symm (precutCurve C (t,z)))) = normalizedCurve N τ z := by
           unfold normalizedCurve precutCurve
           rw [N.planeMotion_formula,N.sourceMotion_eq]
         _ = N.chart q := hqCurve.symm
  obtain ⟨hinverse,hb0,hb1⟩ := cutoff_inverse_disk8 N τ ht q hq
  have hpre : precutCurve C (t,z) = N.chart (inversePoint τ q) := by
    rw [← hinverse,← hinner]
    simp only [Diffeomorph.symm_apply_apply,Diffeomorph.apply_symm_apply]
  have hds : |d| < rs := by rw [abs_of_pos hd]; exact hsmall.trans_le (min_le_left _ _)
  have hdist : dist (precutCurve C (t,z)) (eventPoint H a x) < rc := by
    rw [hpre,N.chart_apply]
    exact hscale d hds _ (by linarith [hb0]) hb1
  have htbound : |t| ≤ |R.scale| *d^2/4 := by
    calc |t| = |R.scale| *d^2*|τ| := by dsimp [t]; simp only [abs_mul,abs_pow,sq_abs]
         _ ≤ |R.scale| *d^2*(1/4) := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity)
         _ = |R.scale| *d^2/4 := by ring
  have htime : |t| ≤ C.δ := htbound.trans N.time_small
  have hd1 : d < 1 := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdcoeff : d*(|R.scale|+1) < rc := (lt_div_iff₀ hcoeff).mp
    (hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hd2 : d^2 ≤ d := by nlinarith
  have htcap : |t| < rc := htbound.trans_lt (by
    have hh := mul_le_mul_of_nonneg_left hd2 (abs_nonneg R.scale)
    nlinarith [abs_nonneg R.scale])
  have hcoarse := hcapture t (by simpa only [Real.dist_eq,sub_zero] using htcap) z hdist
  obtain ⟨i,σ,hσ,hσz⟩ := hcoarse
  obtain ⟨_,_,_,_,_,_,hTransport,hImage⟩ := C.closed_model i t σ htime (abs_lt.mpr hσ).le
  have hActual : coordinateBranch R i t (C.r*σ) =
      planeFamily H a (x.1+t) (C.ρ t ((C.arcs i).chart σ))-eventPoint H a x := by
    rw [hTransport]
    fin_cases i <;> rfl
  have hraw : precutCurve C (t,z) = eventPoint H a x+C.e (rawModel R.scale t i (C.r*σ)) := by
    rw [← hσz]
    unfold precutCurve
    rw [← hActual,hImage]
  let s : ℝ := C.r/d*σ
  have hdsEq : d*s = C.r*σ := by dsimp [s]; field_simp [hd.ne']
  have hrawNorm : uncutModel τ i s = inversePoint τ q := by
    apply (scaledPlaneToProd d hd.ne').injective
    change scaledPlaneToProd d hd.ne' (uncutModel τ i s) =
      scaledPlaneToProd d hd.ne' (inversePoint τ q)
    rw [scaled_uncutModel R,hdsEq]
    have heq := hraw.symm.trans (hpre.trans (N.chart_apply _))
    exact C.e.injective (add_left_cancel heq)
  have hs8 := uncut_parameter_lt_eight τ i s q hq hrawNorm
  have hsource : z = (N.arcs i).chart s := by
    rw [N.arcs_formula]
    have hsσ : (d/C.r)*s = σ := by dsimp [s]; field_simp [hd.ne',C.r_pos.ne']
    rw [hsσ]
    exact hσz.symm
  refine ⟨i,s,hs8,hsource,?_⟩
  rw [hsource]
  exact N.literal_identity τ ht i s (by linarith)

/-- The actual radius-five generator disk is contained in this canonical disk. -/
theorem modelDisk_subset_disk8 : Reidemeister.modelDisk ⊆ disk8 := by
  intro q hq
  change q 0^2+q 1^2 < 25 at hq
  change q 0^2+q 1^2 < 64
  linarith

/-- The actual radius-five no-other-strands condition uses the FINAL literal
arcs, as a consequence of the complete shrinking disk capture. -/
theorem exists_modelDisk_no_other_strands {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 2)
    (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0)
    (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1))
    (C : Coordinates R x.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d, 0 < d → d < ε → ∀ N : NormalizedData R C d,
      ∀ τ ∈ cutoffInterval, ∀ z : Circle,
        normalizedCurve N τ z ∈ N.chart '' Reidemeister.modelDisk → Reidemeister.covered N.arcs z := by
  obtain ⟨ε,hε,hcapture⟩ := exists_disk8_capture hH hg x hx hz R C
  refine ⟨ε,hε,?_⟩
  intro d hd hsmall N τ ht z hz
  obtain ⟨i,s,hs,hsource,_⟩ := hcapture d hd hsmall N τ ht z
    (image_mono modelDisk_subset_disk8 hz)
  exact ⟨i,s,abs_lt.mp (by linarith : |s| < 10),hsource.symm⟩



/-- Actual GoodSeparated RII data construct the SAME R/C, normalized movies
at all small scales, and complete radius-eight capture for ANY such movie. -/
theorem generic_rii_disk_isolation {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 2)
    (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0) :
    ∃ (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)) (C : Coordinates R x.2),
      ∃ ε : ℝ, 0 < ε ∧ ∀ d, 0 < d → d < ε →
        Nonempty (NormalizedData R C d) ∧ ∀ N : NormalizedData R C d,
          ∀ τ ∈ cutoffInterval, ∀ z : Circle,
            normalizedCurve N τ z ∈ N.chart '' disk8 →
            ∃ (i : Fin 2) (s : ℝ), |s| < 8 ∧ z = (N.arcs i).chart s ∧
              normalizedCurve N τ z = N.chart (Reidemeister.riiTemplate τ i s) := by
  obtain ⟨R,C,_,_⟩ := generic_rii_common_coordinates hH hg.base x hx hz
  obtain ⟨εc,hεc,hcapture⟩ := exists_disk8_capture hH hg x hx hz R C
  obtain ⟨εn,hεn,hnormalized⟩ := TangencyNormalizedMotion.exists_all_small_scales R C
  refine ⟨R,C,min εc εn,lt_min hεc hεn,?_⟩
  intro d hd hsmall
  exact ⟨hnormalized d hd (hsmall.trans_le (min_le_right _ _)),
    hcapture d hd (hsmall.trans_le (min_le_left _ _))⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.TangencyDiskIsolation


