import KnotHolonomy.Unknotting.DiagramEquivalence.TripleBufferedMotion
import KnotHolonomy.Unknotting.DiagramEquivalence.CriticalFibreIsolation

/-!
# Actual shrinking disk isolation for a buffered RIII movie

The actual critical fibre is exactly the three event sources. Compactness
captures nearby precut fibres in the same physical package's coarse arcs.
The actual rectangle cutoff inverse and the literal coarse model identity
then force the normalized parameter into (-8,8), hence into the final arcs.
The radius is uniform over every genuine BufferedData from that SAME package.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TripleDiskIsolation
open CommonTripleCoordinates TripleNormalizedMotion TripleBufferedMotion
  PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness
  TripleBranchNormalForm TripleMoveLocalization UniformCutoffMotions
attribute [local instance] Classical.propDecidable
local instance : DecidableEq Circle := Classical.decEq Circle

/-- The canonical Euclidean open disk of radius eight in the model plane. -/
def disk8 : Set Plane := {q | q 0^2+q 1^2 < 64}

/-- The actual normalized projected movie in the buffered coordinates. -/
def normalizedCurve {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) (τ : ℝ) (z : Circle) : PlanarMovieJets.Plane :=
  B.core.planeMotion τ (planeFamily H a (x.1+δ*τ) (B.core.sourceMotion τ z))

/-- The actual precut movie, retaining the fixed common coordinate package. -/
def precutCurve {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    (p : ℝ × Circle) : PlanarMovieJets.Plane :=
  D.planeMotion p.1 (planeFamily H a (x.1+p.1) (D.sourceMotion p.1 p.2))

@[simp] theorem precutCurve_zero {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    (z : Circle) : precutCurve D (0,z) = planeFamily H a x.1 z := by
  simp [precutCurve,D.sourceMotion_zero,D.planeMotion_zero]

 theorem precutCurve_continuous {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} {x : AngleConfig 3} {U : Set PlanarMovieJets.Plane}
    (D : CoordinateData H a x (basePoint H a x) U) : Continuous (precutCurve D) := by
  have hF : Continuous (fun p : ℝ × Circle =>
      planeFamily H a (x.1+p.1) (D.sourceMotion p.1 p.2)) :=
    (planeFamily_contMDiff hH a).continuous.comp
      ((continuous_const.add continuous_fst).prodMk D.sourceMotion_smooth.continuous)
  exact D.planeMotion_smooth.continuous.comp (continuous_fst.prodMk hF)

/-- The actual zero triple test, with its distinct actual sources, exhausts
its entire projected fibre by the proved no-fourth-point theorem. -/
theorem actual_triple_fibre {H : Homotopy} {a : Param} (hg : GoodSeparated H a)
    (x : AngleConfig 3) (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    (z : Circle) (he : planeFamily H a x.1 z = basePoint H a x) :
    ∃ i : Fin 3, z = Circle.exp (x.2 i) := by
  let nodes : Fin 3 → Circle := fun i => Circle.exp (x.2 i)
  let S : Finset Circle := Finset.univ.image nodes
  have hcard : S.card = 3 := by
    rw [Finset.card_image_of_injective _ hx.2]
    simp
  have hS : TripleEvent H a x.1 S := by
    refine ⟨hcard,basePoint H a x,?_⟩
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact triple_values_eq_base hz i
  have hp : nodes 0 ∈ S := Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
  have hf := CriticalFibreIsolation.riii_fibre_eq_support hg.base x.1 hx.1 hS hp
  have hzS : z ∈ S := (Set.ext_iff.mp hf z).mp he
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hzS
  exact ⟨i,hi.symm⟩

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

/-- The exact inverse point of the actual vertical cutoff. -/
def inversePoint (τ : ℝ) (q : Plane) : Plane :=
  ![q 0,q 1/TripleCutoffMotion.cutoffUnit τ (q 0)]

 theorem inversePoint_bounds (τ : ℝ) (ht : τ ∈ cutoffInterval)
    (q : Plane) (hq : q ∈ disk8) :
    |inversePoint τ q 0| < 8 ∧ |inversePoint τ q 1| < 16 := by
  have hb := disk8_coordinate_bounds hq
  have hv := (CutoffDiskControl.riii_unit_bounds τ ht (q 0)).1
  have hp : 0 < TripleCutoffMotion.cutoffUnit τ (q 0) := by linarith
  refine ⟨hb 0,?_⟩
  change |q 1/TripleCutoffMotion.cutoffUnit τ (q 0)| < 16
  rw [abs_div,abs_of_pos hp]
  apply (div_lt_iff₀ hp).mpr
  linarith [hb 1]

/-- Buffered rectangle control determines the inverse on the larger radius
EIGHT disk; the original radius-five inverse field is not used. -/
theorem cutoff_inverse_disk8 {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) (τ : ℝ) (ht : τ ∈ cutoffInterval)
    (q : Plane) (hq : q ∈ disk8) :
    (B.core.cutoffMotion τ).symm q = inversePoint τ q := by
  have hb := inversePoint_bounds τ ht q hq
  have hrect : inversePoint τ q ∈ CutoffDiskControl.controlRectangle := by
    apply CutoffDiskControl.mem_controlRectangle_of_abs
    intro i
    fin_cases i
    · change |inversePoint τ q 0| ≤ 200; linarith [hb.1]
    · change |inversePoint τ q 1| ≤ 200; linarith [hb.2]
  have hv : TripleCutoffMotion.cutoffUnit τ (q 0) ≠ 0 :=
    ne_of_gt (TripleCutoffMotion.cutoffUnit_pos τ (abs_le.mpr ht) (q 0))
  apply (B.core.cutoffMotion τ).injective
  change B.core.cutoffMotion τ ((B.core.cutoffMotion τ).symm q) = B.core.cutoffMotion τ (inversePoint τ q)
  rw [(B.core.cutoffMotion τ).apply_symm_apply,B.cutoff_rectangle τ ht _ hrect]
  ext i
  fin_cases i <;> simp [inversePoint]
  field_simp [hv]

/-- The axes and third raw branch improve the general inverse bound sixteen
to the exact normalized source-parameter bound eight. -/
theorem uncut_parameter_lt_eight (τ : ℝ) (i : Fin 3) (s : ℝ) (q : Plane)
    (hq : q ∈ disk8) (he : TripleCutoffMotion.uncutModel τ i s = inversePoint τ q) :
    |s| < 8 := by
  have hfirst := congrArg (fun w : Plane => w 0) he
  have hsecond := congrArg (fun w : Plane => w 1) he
  have hb := disk8_coordinate_bounds hq
  fin_cases i
  · have hs : s = q 0 := by simpa [TripleCutoffMotion.uncutModel,inversePoint] using hfirst
    simpa only [hs] using hb 0
  · have hq0 : q 0 = 0 := by simpa [TripleCutoffMotion.uncutModel,inversePoint] using hfirst.symm
    have hs : s = q 1 := by
      simpa [TripleCutoffMotion.uncutModel,inversePoint,hq0,
        TripleCutoffMotion.cutoffUnit_one τ (by norm_num : |(0 : ℝ)| ≤ 1)] using hsecond
    simpa only [hs] using hb 1
  · have hs : s = q 0 := by simpa [TripleCutoffMotion.uncutModel,inversePoint] using hfirst
    simpa only [hs] using hb 0

/-- Scaling uniformly collapses the complete bounded inverse rectangle to the
actual critical point through the supplied common physical plane chart. -/
private theorem exists_scaled_chart_bound {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ q : Plane,
      |q 0| ≤ 16 → |q 1| ≤ 16 →
      dist (D.planeChart (δ*q 0,δ*q 1)) (basePoint H a x) < ε := by
  have hc : Continuous (fun p : ℝ × (ℝ × ℝ) =>
      dist (D.planeChart (p.1*p.2.1,p.1*p.2.2)) (basePoint H a x)) := by fun_prop
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ Icc (-16 : ℝ) 16 ×ˢ Icc (-16 : ℝ) 16,
      dist (D.planeChart (δ*z.1,δ*z.2)) (basePoint H a x) < ε := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro z hz
    apply hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds ?_)
    simpa only [zero_mul,← Prod.zero_eq_mk,D.planeChart_zero,dist_self] using hε
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨r,hr,fun δ hδ q h0 h1 =>
    hball (by simpa using hδ) (q 0,q 1) ⟨abs_le.mp h0,abs_le.mp h1⟩⟩

/-- Every sufficiently small actual buffered normalized fibre in the canonical
radius-eight disk is on a FINAL source arc, with normalized parameter in
(-8,8). The radius works for every BufferedData of the same physical package.
Only the actual triple event and actual smooth generic movie are inputs. -/
theorem exists_disk8_capture {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ, 0 < δ → δ < ε → ∀ B : BufferedData D δ,
      ∀ τ ∈ cutoffInterval, ∀ z : Circle,
        normalizedCurve B τ z ∈ B.core.chart '' disk8 →
        ∃ (i : Fin 3) (s : ℝ), |s| < 8 ∧ z = (B.core.arcs i).chart s ∧
          normalizedCurve B τ z = B.core.chart (Reidemeister.riiiTemplate τ i s) := by
  have hfibre : ∀ z, precutCurve D (0,z) = basePoint H a x →
      Reidemeister.covered D.fixedArcs z := by
    intro z he
    rw [precutCurve_zero] at he
    obtain ⟨i,hi⟩ := actual_triple_fibre hg x hx hz z he
    exact ⟨i,0,by norm_num,(D.fixedArcs_base i).trans hi.symm⟩
  obtain ⟨rc,hrc,hcapture⟩ := LocalMoveCollars.exists_uniform_arc_isolation
    (precutCurve D) (precutCurve_continuous hH D) 0 (basePoint H a x) D.fixedArcs hfibre
  obtain ⟨rs,hrs,hscale⟩ := exists_scaled_chart_bound D rc hrc
  refine ⟨min rc rs,lt_min hrc hrs,?_⟩
  intro δ hδ hsmall B τ ht z hzDisk
  obtain ⟨q,hq,hqCurve⟩ := hzDisk
  have hinner : B.core.cutoffMotion τ (B.core.chart.symm (precutCurve D (δ*τ,z))) = q := by
    apply B.core.chart.injective
    change B.core.chart (B.core.cutoffMotion τ (B.core.chart.symm (precutCurve D (δ*τ,z)))) = B.core.chart q
    rw [hqCurve]
    unfold normalizedCurve precutCurve
    rw [B.core.planeMotion_formula,B.core.sourceMotion_eq]
  have hpre : precutCurve D (δ*τ,z) = B.core.chart (inversePoint τ q) := by
    rw [← cutoff_inverse_disk8 B τ ht q hq,← hinner]
    simp only [Diffeomorph.symm_apply_apply,Diffeomorph.apply_symm_apply]
  have hb := inversePoint_bounds τ ht q hq
  have hδs : |δ| < rs := by rw [abs_of_pos hδ]; exact hsmall.trans_le (min_le_right _ _)
  have hdist : dist (precutCurve D (δ*τ,z)) (basePoint H a x) < rc := by
    rw [hpre,B.core.chart_apply]
    exact hscale δ hδs _ (by linarith [hb.1]) hb.2.le
  have htbound : |δ*τ| ≤ δ/4 := by
    rw [abs_mul,abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hδ.le).trans (by ring_nf; rfl)
  have htime : |δ*τ| < D.timeRadius := htbound.trans_lt B.core.time_small
  have hcoarse := hcapture (δ*τ) (by
    rw [Real.dist_eq,sub_zero]
    exact htbound.trans_lt (by linarith [hsmall.trans_le (min_le_left _ _)])) z hdist
  obtain ⟨i,σ,hσ,hσz⟩ := hcoarse
  have hraw : precutCurve D (δ*τ,z) = D.planeChart (tripleModel (δ*τ) i (D.radius*σ)) := by
    rw [← hσz]
    exact D.literal_identity htime i (abs_lt.mpr hσ)
  let s : ℝ := D.radius/δ*σ
  have hδsEq : δ*s = D.radius*σ := by dsimp [s]; field_simp [hδ.ne']
  have hrawNorm : TripleCutoffMotion.uncutModel τ i s = inversePoint τ q := by
    apply (scaledPlaneToProd δ hδ.ne').injective
    change scaledPlaneToProd δ hδ.ne' (TripleCutoffMotion.uncutModel τ i s) =
      scaledPlaneToProd δ hδ.ne' (inversePoint τ q)
    rw [scaled_uncutModel,hδsEq]
    exact D.planeChart.injective (hraw.symm.trans (hpre.trans (B.core.chart_apply _)))
  have hs8 := uncut_parameter_lt_eight τ i s q hq hrawNorm
  have hsource : z = (B.core.arcs i).chart s := by
    rw [B.core.arcs_formula]
    have hsσ : (δ/D.radius)*s = σ := by dsimp [s]; field_simp [hδ.ne',D.radius_pos.ne']
    rw [hsσ]
    exact hσz.symm
  refine ⟨i,s,hs8,hsource,?_⟩
  rw [hsource]
  exact B.core.literal_identity τ ht i s (by linarith)

/-- The radius-five generator disk lies in the canonical radius-eight disk. -/
theorem modelDisk_subset_disk8 : Reidemeister.modelDisk ⊆ disk8 := by
  intro q hq
  change q 0^2+q 1^2 < 25 at hq
  change q 0^2+q 1^2 < 64
  linarith

/-- All-small-scale no-other-strands for the literal final RIII generator
arcs follows from the actual radius-eight shrinking capture. -/
theorem exists_modelDisk_no_other_strands {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ, 0 < δ → δ < ε → ∀ B : BufferedData D δ,
      ∀ τ ∈ cutoffInterval, ∀ z : Circle,
        normalizedCurve B τ z ∈ B.core.chart '' Reidemeister.modelDisk →
          Reidemeister.covered B.core.arcs z := by
  obtain ⟨ε,hε,hcapture⟩ := exists_disk8_capture hH hg x hx hz D
  refine ⟨ε,hε,?_⟩
  intro δ hδ hsmall B τ ht z hz
  obtain ⟨i,s,hs,hsource,_⟩ := hcapture δ hδ hsmall B τ ht z
    (image_mono modelDisk_subset_disk8 hz)
  exact ⟨i,s,abs_lt.mp (by linarith : |s| < 10),hsource.symm⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.TripleDiskIsolation



