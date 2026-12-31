import KnotHolonomy.Geometry.NeatDiskCollarRegularity
import KnotHolonomy.Geometry.NeatDiskNormalizingReparametrization
import KnotHolonomy.Geometry.ImmersedDiskReparametrization
import KnotHolonomy.Geometry.NeighborhoodImmersedDisk

/-!
# Actual collar straightening of neat immersed disks

The source is changed by a proved orientation-preserving diffeomorphism. On an
actual open seam its norm-level normal form agrees exactly with the outer map.
Angular freezing creates the literal radial collar. All coincidences remain in
the unchanged core, so actual double images and their signs are preserved.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff EuclideanSpace InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Geometry.NeatDiskCollarStraightening
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.NeighborhoodImmersedDisk
open KnotHolonomy.Geometry.NeatDiskBoundaryCollar
open KnotHolonomy.Geometry.NeatDiskNormCoordinates
open KnotHolonomy.Geometry.NeatDiskNormAnnulus
open KnotHolonomy.Geometry.NeatDiskNormalizingReparametrization
open KnotHolonomy.Geometry.NeatDiskCollarRegularity
open KnotHolonomy.Geometry.CollaredCrossingAttachment
open KnotHolonomy.Geometry.ImmersedDiskBoundarySeparation
open KnotHolonomy.Geometry.ImmersedDiskReparametrization
open KnotHolonomy.Geometry.RadialDiskReparametrization

/-- Actual norm shell, source separation, and scalar seam parameters.
No property of the modified map is a field. -/
structure CollarParameters (f : E2→E4) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  r₀ : ℝ
  C : ℝ
  s₀ : ℝ
  t₀ : ℝ
  t₁ : ℝ
  a_pos : 0<a
  a_lt_one : a<1
  b_gt_one : 1<b
  c_pos : 0<c
  c_lt_one : c<1
  d_gt_one : 1<d
  r₀_mem : r₀∈Ioo (0:ℝ) 1
  r₀_le_a : r₀≤a
  lower_lt_seam : lowerEnd c<s₀
  core_lt_seam : C<s₀
  seam_lt_start : s₀<t₀
  start_lt_end : t₀<t₁
  end_lt_one : t₁<1
  radial_bound : ∀p:E2,a≤‖p‖→‖p‖≤b→0<‖f p‖ ∧ 0<radialNormDerivative f p
  radial_mono : ∀z:Circle,StrictMonoOn (fun t=>radialNorm f (t,z)) (Icc a b)
  endpoints : ∀z:Circle,radialNorm f (a,z)<c ∧ d<radialNorm f (b,z)
  separated : ∀p∈closedOuterAnnulus r₀,∀q∈closedD2,f p=f q→p=q
  core_bound : ∀p:E2,‖p‖≤a→‖f p‖≤C

/-- The actual geometric hypotheses provide all scalar and shell parameters. -/
theorem exists_collarParameters (K : Representative) (f : E2→E4)
    (hf : ContDiff ℝ ∞ f)
    (hRegular : ∀p∈closedD2,Injective (fderiv ℝ f p))
    (hBoundary : ∀z:Circle,f (circlePoint z)=ambientKnot K z)
    (hInterior : ∀p∈interiorD2,‖f p‖<1)
    (hNeat : ∀z:Circle,0<⟪ambientKnot K z,fderiv ℝ f (circlePoint z) (circlePoint z)⟫_ℝ)
    (hTransverse : ∀p∈interiorD2,∀q∈interiorD2,p≠q→f p=f q→doublePointDeterminant f p q≠0) :
    Nonempty (CollarParameters f) := by
  obtain ⟨r₀,a,b,c,d,ε,C,hr₀,ha,hra,ha1,hb,hc,hc1,hd,hε,hC,hBound,hMono,hEnds,hSep,hCore⟩ :=
    exists_normAnnulus_inputs K f hf hRegular hBoundary hInterior hNeat hTransverse
  let m := max (lowerEnd c) C
  have hm : m<1 := max_lt (by dsimp [lowerEnd]; linarith) hC.2
  let s₀ := (m+1)/2
  let t₀ := (s₀+1)/2
  let t₁ := (t₀+1)/2
  have hms : m<s₀ := by dsimp [s₀]; linarith
  have hs1 : s₀<1 := by dsimp [s₀]; linarith
  have hst : s₀<t₀ := by dsimp [t₀]; linarith
  have ht1 : t₀<1 := by dsimp [t₀]; linarith
  have htt : t₀<t₁ := by dsimp [t₁]; linarith
  have htt1 : t₁<1 := by dsimp [t₁]; linarith
  exact ⟨⟨a,b,c,d,r₀,C,s₀,t₀,t₁,ha,ha1,hb,hc,hc1,hd,hr₀,hra,
    lt_of_le_of_lt (le_max_left _ _) hms,lt_of_le_of_lt (le_max_right _ _) hms,
    hst,htt,htt1,fun p hp hp' => ⟨(hBound p hp hp').1,hε.trans_le (hBound p hp hp').2⟩,
    hMono,hEnds,hSep,hCore⟩⟩

/-- The literal smooth angular freezing profile. -/
def collarTime (t₀ t₁ r : ℝ) : ℝ :=
  r+Real.smoothTransition ((r-t₀)/(t₁-t₀))*(1-r)

theorem collarTime_smooth (t₀ t₁ : ℝ) : ContDiff ℝ ∞ (collarTime t₀ t₁) := by
  unfold collarTime
  fun_prop

theorem collarTime_source {t₀ t₁ r : ℝ} (ht : t₀<t₁) (hr : r≤t₀) :
    collarTime t₀ t₁ r=r := by
  have h : (r-t₀)/(t₁-t₀)≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp only [collarTime,Real.smoothTransition.zero_of_nonpos h,zero_mul,add_zero]

theorem collarTime_target {t₀ t₁ r : ℝ} (ht : t₀<t₁) (hr : t₁≤r) :
    collarTime t₀ t₁ r=1 := by
  have h : 1≤(r-t₀)/(t₁-t₀) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  rw [collarTime,Real.smoothTransition.one_of_one_le h]
  ring

namespace CollarParameters
variable {f:E2→E4}
private theorem ab (P:CollarParameters f) : P.a≤P.b := (P.a_lt_one.trans P.b_gt_one).le
private theorem seam_lt_one (P:CollarParameters f) : P.s₀<1 :=
  P.seam_lt_start.trans (P.start_lt_end.trans P.end_lt_one)
private theorem seam_pos (P:CollarParameters f) : 0<P.s₀ := by
  have h := P.c_pos
  have hs := P.lower_lt_seam
  dsimp [lowerEnd] at hs
  linarith
private theorem seam_target (P:CollarParameters f) : P.s₀∈Ioo P.c P.d := by
  have hc := P.c_lt_one
  have hs := P.lower_lt_seam
  have h1 := P.seam_lt_one
  have hd := P.d_gt_one
  dsimp [lowerEnd] at hs
  constructor <;> linarith
private theorem seam_band (P:CollarParameters f) : P.s₀∈Ioo (lowerEnd P.c) (upperStart P.d) := by
  exact ⟨P.lower_lt_seam,P.seam_lt_one.trans (by dsimp [upperStart]; linarith [P.d_gt_one])⟩

/-- The actual source diffeomorphism used in collar straightening. -/
def sourceDiffeomorph (P:CollarParameters f) (hf:ContDiff ℝ ∞ f) : E2≃ₘ[ℝ]E2 :=
  normalizingDiffeomorph f hf P.a_pos P.b_gt_one P.ab P.c_pos P.c_lt_one P.d_gt_one
    P.endpoints P.radial_bound P.radial_mono

/-- The unchanged inner map after the genuine source diffeomorphism. -/
def innerMap (P:CollarParameters f) (hf:ContDiff ℝ ∞ f) : E2→E4 :=
  reparametrizedMap 1 f (P.sourceDiffeomorph hf)

/-- The actual outer sphere annulus with a frozen boundary angular profile. -/
def outerMap (P:CollarParameters f) : E2→E4 :=
  normLevelAnnulus f P.a P.b (collarTime P.t₀ P.t₁)

/-- The literal modified map, glued along its actual norm-level seam. -/
def straightenedMap (P:CollarParameters f) (hf:ContDiff ℝ ∞ f) (p:E2) : E4 :=
  if ‖p‖≤P.s₀ then P.innerMap hf p else P.outerMap p

theorem innerMap_apply (P:CollarParameters f) (hf:ContDiff ℝ ∞ f) (p:E2) :
    P.innerMap hf p=f (P.sourceDiffeomorph hf p) := by
  simp only [innerMap,reparametrizedMap,one_smul]

/-- All actual outer source radii use genuine norm levels at most one. -/
theorem collarTime_mem (P:CollarParameters f) {r:ℝ} (hr:P.s₀≤r) :
    collarTime P.t₀ P.t₁ r∈Ioo P.c P.d ∧ collarTime P.t₀ P.t₁ r≤1 := by
  by_cases ht : P.t₁≤r
  · rw [collarTime_target P.start_lt_end ht]
    exact ⟨⟨P.c_lt_one,P.d_gt_one⟩,le_rfl⟩
  · have hr1 : r≤1 := (not_le.mp ht).le.trans P.end_lt_one.le
    have hχ := Real.smoothTransition.nonneg ((r-P.t₀)/(P.t₁-P.t₀))
    have hχ1 := Real.smoothTransition.le_one ((r-P.t₀)/(P.t₁-P.t₀))
    have hLo : r≤collarTime P.t₀ P.t₁ r := by unfold collarTime; nlinarith
    have hHi : collarTime P.t₀ P.t₁ r≤1 := by unfold collarTime; nlinarith
    exact ⟨⟨P.seam_target.1.trans_le (hr.trans hLo),hHi.trans_lt P.d_gt_one⟩,hHi⟩

/-- Literal source normal-form equality on an actual open collar band. -/
theorem innerMap_normal_form (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    {p:E2} (hp:‖p‖∈Ioo (lowerEnd P.c) (upperStart P.d)) :
    P.innerMap hf p=‖p‖•normalizedLevel f P.a P.b (‖p‖,polarCircle p) := by
  have hp0 : p≠0 := norm_pos_iff.mp (by
    have hs := hp.1; dsimp [lowerEnd] at hs; linarith [P.c_pos])
  rw [innerMap_apply]
  have hH := normalizingDiffeomorph_radial_collar f hf P.a_pos P.b_gt_one P.ab P.c_pos
    P.c_lt_one P.d_gt_one P.endpoints P.radial_bound P.radial_mono hp (polarCircle p)
  rw [norm_smul_circlePoint_polarCircle hp0] at hH
  change (P.sourceDiffeomorph hf) p = _ at hH
  rw [hH]
  exact normSource_image_normal_form f P.a P.b (‖p‖,polarCircle p) (norm_pos_iff.mpr hp0).ne'

/-- On a genuine open seam neighborhood both actual formulas agree exactly. -/
theorem seam_eq (P:CollarParameters f) (hf:ContDiff ℝ ∞ f) {p:E2}
    (hp:‖p‖∈Ioo (lowerEnd P.c) P.t₀) : P.innerMap hf p=P.outerMap p := by
  have hUpper : ‖p‖<upperStart P.d := hp.2.trans
    ((P.start_lt_end.trans P.end_lt_one).trans (by dsimp [upperStart]; linarith [P.d_gt_one]))
  rw [innerMap_normal_form P hf ⟨hp.1,hUpper⟩]
  simp only [outerMap,normLevelAnnulus,collarTime_source P.start_lt_end hp.2.le]

/-- The seam is equality of maps on an open neighborhood, not just equality of jets. -/
theorem straightenedMap_eventually_inner (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    {p:E2} (hp:‖p‖<P.t₀) : P.straightenedMap hf=ᶠ[𝓝 p]P.innerMap hf := by
  have hN : {q:E2 | ‖q‖<P.t₀}∈𝓝 p := (isOpen_lt continuous_norm continuous_const).mem_nhds hp
  filter_upwards [hN] with q hq
  by_cases hqs : ‖q‖≤P.s₀
  · simp only [straightenedMap,ite_eq_left hqs]
  · simp only [straightenedMap,ite_eq_right hqs]
    exact (P.seam_eq hf ⟨P.lower_lt_seam.trans (not_le.mp hqs),hq⟩).symm

/-- Outside the seam the map is literally the actual sphere annulus locally. -/
theorem straightenedMap_eventually_outer (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    {p:E2} (hp:P.s₀<‖p‖) : P.straightenedMap hf=ᶠ[𝓝 p]P.outerMap := by
  have hN : {q:E2 | P.s₀<‖q‖}∈𝓝 p := (isOpen_lt continuous_const continuous_norm).mem_nhds hp
  filter_upwards [hN] with q hq
  simp only [straightenedMap,ite_eq_right (not_le.mpr hq)]

/-- Actual global C∞ follows from open seam equality and smooth annulus coordinates. -/
theorem straightenedMap_smooth (P:CollarParameters f) (hf:ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (P.straightenedMap hf) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : ‖p‖<P.t₀
  · have hInner : ContDiff ℝ ∞ (P.innerMap hf) := by
      exact reparametrizedMap_smooth 1 f hf (P.sourceDiffeomorph hf)
    exact hInner.contDiffAt.congr_of_eventuallyEq (P.straightenedMap_eventually_inner hf hp)
  · have hs : P.s₀<‖p‖ := P.seam_lt_start.trans_le (not_lt.mp hp)
    have hp0 : p≠0 := norm_pos_iff.mp (P.seam_pos.trans hs)
    exact (normLevelAnnulus_contDiffAt f hf P.a_pos P.ab P.c_pos P.endpoints P.radial_bound
      P.radial_mono (collarTime_smooth P.t₀ P.t₁) hp0 (P.collarTime_mem hs.le).1).congr_of_eventuallyEq
        (P.straightenedMap_eventually_outer hf hs)


/-- Literal closed-disk source containment, supplied by the actual diffeomorphism. -/
theorem source_closed_image (P:CollarParameters f) (hf:ContDiff ℝ ∞ f) (K:Representative)
    (hBoundary:∀z:Circle,f (circlePoint z)=ambientKnot K z) :
    P.sourceDiffeomorph hf '' closedD2=closedD2 :=
  normalizingDiffeomorph_image_closedD2 K f hf P.a_pos P.a_lt_one P.b_gt_one P.ab P.c_pos
    P.c_lt_one P.d_gt_one hBoundary P.endpoints P.radial_bound P.radial_mono

/-- Literal interior source coverage, so no old interior double source is lost. -/
theorem source_interior_image (P:CollarParameters f) (hf:ContDiff ℝ ∞ f) (K:Representative)
    (hBoundary:∀z:Circle,f (circlePoint z)=ambientKnot K z) :
    P.sourceDiffeomorph hf '' interiorD2=interiorD2 :=
  normalizingDiffeomorph_image_interiorD2 K f hf P.a_pos P.a_lt_one P.b_gt_one P.ab P.c_pos
    P.c_lt_one P.d_gt_one hBoundary P.endpoints P.radial_bound P.radial_mono

/-- Actual positivity of the source Jacobian preserves both sheet orientations. -/
theorem source_jacobian_pos (P:CollarParameters f) (hf:ContDiff ℝ ∞ f) (p:E2) :
    0<sourceJacobian (P.sourceDiffeomorph hf) p :=
  normalizingDiffeomorph_sourceJacobian_pos f hf P.a_pos P.b_gt_one P.ab P.c_pos P.c_lt_one
    P.d_gt_one P.endpoints P.radial_bound P.radial_mono p

/-- The unmodified inner source change preserves literal double images. -/
theorem innerMap_doubleImages (P:CollarParameters f) (hf:ContDiff ℝ ∞ f) (K:Representative)
    (hBoundary:∀z:Circle,f (circlePoint z)=ambientKnot K z) :
    doubleImages (P.innerMap hf)=doubleImages f := by
  have hClosed := (P.source_closed_image hf K hBoundary).subset
  have hI := P.source_interior_image hf K hBoundary
  have hCover : ∀p∈interiorD2,∀q∈interiorD2,p≠q→f p=f q→
      p∈P.sourceDiffeomorph hf '' interiorD2 ∧ q∈P.sourceDiffeomorph hf '' interiorD2 := by
    intro p hp q hq _ _
    rw [hI]
    exact ⟨hp,hq⟩
  simpa only [innerMap,one_smul,Set.image_id'] using
    reparametrizedMap_doubleImages 1 (by norm_num) f (P.sourceDiffeomorph hf) hClosed hCover

/-- Exact positive images use the proved actual positive Jacobian. -/
theorem innerMap_positiveDoubleImages (P:CollarParameters f) (hf:ContDiff ℝ ∞ f) (K:Representative)
    (hBoundary:∀z:Circle,f (circlePoint z)=ambientKnot K z) :
    positiveDoubleImages (P.innerMap hf)=positiveDoubleImages f := by
  have hClosed := (P.source_closed_image hf K hBoundary).subset
  have hI := P.source_interior_image hf K hBoundary
  have hCover : ∀p∈interiorD2,∀q∈interiorD2,p≠q→f p=f q→
      p∈P.sourceDiffeomorph hf '' interiorD2 ∧ q∈P.sourceDiffeomorph hf '' interiorD2 := by
    intro p hp q hq _ _
    rw [hI]
    exact ⟨hp,hq⟩
  simpa only [innerMap,one_smul,Set.image_id'] using
    reparametrizedMap_positiveDoubleImages 1 (by norm_num) f hf (P.sourceDiffeomorph hf)
      (P.source_jacobian_pos hf) hClosed hCover

/-- Source-radius norm is the exact target-radius norm on the outer annulus. -/
theorem outerMap_norm (P:CollarParameters f) (hf:ContDiff ℝ ∞ f) (p:E2) (hp:P.s₀≤‖p‖) :
    ‖P.outerMap p‖=‖p‖ := by
  have ht := P.collarTime_mem hp
  have hn := normalizedLevel_norm f (collarTime P.t₀ P.t₁ ‖p‖,polarCircle p)
    (P.c_pos.trans ht.1.1)
    (normLevelRadius_spec_on_target f hf.continuous P.ab P.endpoints ht.1 (polarCircle p)).2
  simp only [outerMap,normLevelAnnulus,norm_smul,Real.norm_eq_abs,abs_norm,hn,mul_one]

/-- The seam itself is also the literal sphere annulus value. -/
theorem straightenedMap_eq_outer (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    (p:E2) (hp:P.s₀≤‖p‖) : P.straightenedMap hf p=P.outerMap p := by
  by_cases hps : ‖p‖≤P.s₀
  · have heq : ‖p‖=P.s₀ := le_antisymm hps hp
    rw [straightenedMap,ite_eq_left hps]
    exact P.seam_eq hf (by rw [heq]; exact ⟨P.lower_lt_seam,P.seam_lt_start⟩)
  · simp only [straightenedMap,ite_eq_right hps]

/-- The entire unchanged strict inner core stays below the seam image norm. -/
theorem straightenedMap_core_norm_lt (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    (p:E2) (hp:‖p‖<P.s₀) : ‖P.straightenedMap hf p‖<P.s₀ := by
  rw [straightenedMap,ite_eq_left hp.le,innerMap_apply]
  exact normalizingDiffeomorph_core_image_norm_lt f hf P.a_pos P.b_gt_one P.ab P.c_pos
    P.c_lt_one P.d_gt_one P.endpoints P.radial_bound P.radial_mono P.seam_band
    P.core_bound P.core_lt_seam p hp

/-- Each actual circle level is injective, and norm separates distinct levels. -/
theorem outerMap_injective_on_closed_annulus (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    (K:Representative) (hBoundary:∀z:Circle,f (circlePoint z)=ambientKnot K z)
    {p q:E2} (_hp:p∈closedD2) (_hq:q∈closedD2) (hps:P.s₀≤‖p‖) (hqs:P.s₀≤‖q‖)
    (heq:P.outerMap p=P.outerMap q) : p=q := by
  have hn : ‖p‖=‖q‖ := by
    have h := congrArg norm heq
    simpa only [P.outerMap_norm hf p hps,P.outerMap_norm hf q hqs] using h
  have hp0 : p≠0 := norm_pos_iff.mp (P.seam_pos.trans_le hps)
  have hq0 : q≠0 := norm_pos_iff.mp (P.seam_pos.trans_le hqs)
  have hJ : normalizedLevel f P.a P.b (collarTime P.t₀ P.t₁ ‖p‖,polarCircle p)=
      normalizedLevel f P.a P.b (collarTime P.t₀ P.t₁ ‖p‖,polarCircle q) := by
    apply smul_right_injective E4 (norm_pos_iff.mpr hp0).ne'
    change P.outerMap p=‖p‖•normalizedLevel f P.a P.b (collarTime P.t₀ P.t₁ ‖p‖,polarCircle q)
    rw [heq]
    simp only [outerMap,normLevelAnnulus,hn]
  have hAngle : polarCircle p=polarCircle q :=
    normalizedLevel_circle_injective K f hf.continuous P.a_pos P.a_lt_one P.b_gt_one
      P.r₀_le_a P.c_pos hBoundary P.endpoints P.radial_mono P.separated
      (P.collarTime_mem hps).1 (P.collarTime_mem hps).2 hJ
  calc
    p=‖p‖•circlePoint (polarCircle p) := (norm_smul_circlePoint_polarCircle hp0).symm
    _=‖q‖•circlePoint (polarCircle q) := by rw [hn,hAngle]
    _=q := norm_smul_circlePoint_polarCircle hq0

/-- No outer source can coincide with a different closed-disk source. -/
theorem straightenedMap_outer_collision (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    (K:Representative) (hBoundary:∀z:Circle,f (circlePoint z)=ambientKnot K z)
    {p q:E2} (hp:p∈closedD2) (hq:q∈closedD2) (hps:P.s₀≤‖p‖)
    (heq:P.straightenedMap hf p=P.straightenedMap hf q) : p=q := by
  by_cases hqs : P.s₀≤‖q‖
  · exact P.outerMap_injective_on_closed_annulus hf K hBoundary hp hq hps hqs
      ((P.straightenedMap_eq_outer hf p hps).symm.trans
        (heq.trans (P.straightenedMap_eq_outer hf q hqs)))
  · have hLo : P.s₀≤‖P.straightenedMap hf p‖ := by
      rw [P.straightenedMap_eq_outer hf p hps,P.outerMap_norm hf p hps]
      exact hps
    have hHi := P.straightenedMap_core_norm_lt hf q (not_le.mp hqs)
    rw [←heq] at hHi
    exact (not_lt_of_ge hLo hHi).elim

/-- Every actual modified coincidence pair lies strictly in the unchanged core. -/
theorem straightenedMap_pair_core (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    (K:Representative) (hBoundary:∀z:Circle,f (circlePoint z)=ambientKnot K z)
    {p q:E2} (hp:p∈closedD2) (hq:q∈closedD2) (hpq:p≠q)
    (heq:P.straightenedMap hf p=P.straightenedMap hf q) : ‖p‖<P.s₀ ∧ ‖q‖<P.s₀ := by
  constructor
  · by_contra h
    exact hpq (P.straightenedMap_outer_collision hf K hBoundary hp hq (not_lt.mp h) heq)
  · by_contra h
    exact hpq (P.straightenedMap_outer_collision hf K hBoundary hq hp (not_lt.mp h) heq.symm).symm

/-- Old coincidence sources are also strictly in the same core after the source change. -/
theorem innerMap_pair_core (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    (K:Representative) (hBoundary:∀z:Circle,f (circlePoint z)=ambientKnot K z)
    {p q:E2} (hp:p∈closedD2) (hq:q∈closedD2) (hpq:p≠q)
    (heq:P.innerMap hf p=P.innerMap hf q) : ‖p‖<P.s₀ ∧ ‖q‖<P.s₀ := by
  let H := P.sourceDiffeomorph hf
  have hClosed := (P.source_closed_image hf K hBoundary).subset
  have hpH : H p∈closedD2 := hClosed ⟨p,hp,rfl⟩
  have hqH : H q∈closedD2 := hClosed ⟨q,hq,rfl⟩
  have hEq : f (H p)=f (H q) := by simpa only [innerMap_apply] using heq
  have hDistinct : H p≠H q := H.injective.ne hpq
  have hPair : ‖H p‖<P.r₀ ∧ ‖H q‖<P.r₀ := by
    constructor
    · by_contra h
      exact hDistinct (P.separated (H p) ⟨hpH,not_lt.mp h⟩ (H q) hqH hEq)
    · by_contra h
      exact hDistinct (P.separated (H q) ⟨hqH,not_lt.mp h⟩ (H p) hpH hEq.symm).symm
  constructor
  · have ht := normalizingDiffeomorph_inverse_source_core f hf P.a_pos P.b_gt_one P.ab
      P.c_pos P.c_lt_one P.d_gt_one P.endpoints P.radial_bound P.radial_mono P.seam_band
      (H p) (hPair.1.le.trans P.r₀_le_a)
    change ‖H.symm (H p)‖<P.s₀ at ht
    simpa only [H.symm_apply_apply] using ht
  · have ht := normalizingDiffeomorph_inverse_source_core f hf P.a_pos P.b_gt_one P.ab
      P.c_pos P.c_lt_one P.d_gt_one P.endpoints P.radial_bound P.radial_mono P.seam_band
      (H q) (hPair.2.le.trans P.r₀_le_a)
    change ‖H.symm (H q)‖<P.s₀ at ht
    simpa only [H.symm_apply_apply] using ht

/-- Actual first derivatives agree everywhere in the unchanged strict core. -/
theorem straightenedMap_core_fderiv (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    {p:E2} (hp:‖p‖<P.s₀) : fderiv ℝ (P.straightenedMap hf) p=fderiv ℝ (P.innerMap hf) p :=
  (P.straightenedMap_eventually_inner hf (hp.trans P.seam_lt_start)).fderiv_eq

/-- The literal actual determinant agrees on every unchanged pair. -/
theorem straightenedMap_core_determinant (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    {p q:E2} (hp:‖p‖<P.s₀) (hq:‖q‖<P.s₀) :
    doublePointDeterminant (P.straightenedMap hf) p q=doublePointDeterminant (P.innerMap hf) p q := by
  change (KnotHolonomy.Geometry.DoublePointTransversality.tangentMatrix
    (fderiv ℝ (P.straightenedMap hf) p) (fderiv ℝ (P.straightenedMap hf) q)).det = _
  rw [P.straightenedMap_core_fderiv hf hp,P.straightenedMap_core_fderiv hf hq]
  rfl

/-- Exact actual double-image equality follows from both directions of pair-core containment. -/
theorem straightenedMap_doubleImages (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    (K:Representative) (hBoundary:∀z:Circle,f (circlePoint z)=ambientKnot K z) :
    doubleImages (P.straightenedMap hf)=doubleImages f := by
  rw [←P.innerMap_doubleImages hf K hBoundary]
  ext x
  constructor
  · rintro ⟨p,hp,q,hq,hpq,hpx,hqx⟩
    have hCore := P.straightenedMap_pair_core hf K hBoundary
      (interiorD2_subset_closedD2 hp) (interiorD2_subset_closedD2 hq) hpq (hpx.trans hqx.symm)
    exact ⟨p,hp,q,hq,hpq,by simpa only [straightenedMap,ite_eq_left hCore.1.le] using hpx,
      by simpa only [straightenedMap,ite_eq_left hCore.2.le] using hqx⟩
  · rintro ⟨p,hp,q,hq,hpq,hpx,hqx⟩
    have hCore := P.innerMap_pair_core hf K hBoundary
      (interiorD2_subset_closedD2 hp) (interiorD2_subset_closedD2 hq) hpq (hpx.trans hqx.symm)
    exact ⟨p,hp,q,hq,hpq,by simpa only [straightenedMap,ite_eq_left hCore.1.le] using hpx,
      by simpa only [straightenedMap,ite_eq_left hCore.2.le] using hqx⟩

/-- Signs are preserved because the actual derivatives agree at both unchanged sources. -/
theorem straightenedMap_positiveDoubleImages (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    (K:Representative) (hBoundary:∀z:Circle,f (circlePoint z)=ambientKnot K z) :
    positiveDoubleImages (P.straightenedMap hf)=positiveDoubleImages f := by
  rw [←P.innerMap_positiveDoubleImages hf K hBoundary]
  ext x
  constructor
  · rintro ⟨p,hp,q,hq,hpq,hpx,hqx,hpos⟩
    have hCore := P.straightenedMap_pair_core hf K hBoundary
      (interiorD2_subset_closedD2 hp) (interiorD2_subset_closedD2 hq) hpq (hpx.trans hqx.symm)
    rw [P.straightenedMap_core_determinant hf hCore.1 hCore.2] at hpos
    exact ⟨p,hp,q,hq,hpq,by simpa only [straightenedMap,ite_eq_left hCore.1.le] using hpx,
      by simpa only [straightenedMap,ite_eq_left hCore.2.le] using hqx,hpos⟩
  · rintro ⟨p,hp,q,hq,hpq,hpx,hqx,hpos⟩
    have hCore := P.innerMap_pair_core hf K hBoundary
      (interiorD2_subset_closedD2 hp) (interiorD2_subset_closedD2 hq) hpq (hpx.trans hqx.symm)
    exact ⟨p,hp,q,hq,hpq,by simpa only [straightenedMap,ite_eq_left hCore.1.le] using hpx,
      by simpa only [straightenedMap,ite_eq_left hCore.2.le] using hqx,
      by rwa [P.straightenedMap_core_determinant hf hCore.1 hCore.2]⟩


/-- Actual rank two on the whole closed disk, including the genuine open seam. -/
theorem straightenedMap_regular (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    (K:Representative) (hRegular:∀p∈closedD2,Injective (fderiv ℝ f p))
    (hBoundary:∀z:Circle,f (circlePoint z)=ambientKnot K z) :
    ∀p∈closedD2,Injective (fderiv ℝ (P.straightenedMap hf) p) := by
  intro p hp
  by_cases hpt : ‖p‖<P.t₀
  · rw [(P.straightenedMap_eventually_inner hf hpt).fderiv_eq]
    exact reparametrizedMap_regular 1 (by norm_num) f hf hRegular (P.sourceDiffeomorph hf)
      (P.source_closed_image hf K hBoundary).subset p hp
  · have hs : P.s₀<‖p‖ := P.seam_lt_start.trans_le (not_lt.mp hpt)
    rw [(P.straightenedMap_eventually_outer hf hs).fderiv_eq]
    exact normLevelAnnulus_fderiv_injective K f hf P.a_pos P.a_lt_one P.b_gt_one P.c_pos
      hRegular hBoundary P.endpoints P.radial_bound P.radial_mono (collarTime_smooth P.t₀ P.t₁)
      (norm_pos_iff.mp (P.seam_pos.trans hs)) (P.collarTime_mem hs.le).1 (P.collarTime_mem hs.le).2

/-- The unchanged interior and the norm-one outer family both map strictly inside B4. -/
theorem straightenedMap_interior_mem (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    (K:Representative) (hBoundary:∀z:Circle,f (circlePoint z)=ambientKnot K z)
    (hInterior:∀p∈interiorD2,‖f p‖<1) :
    ∀p∈interiorD2,‖P.straightenedMap hf p‖<1 := by
  intro p hp
  by_cases hs : ‖p‖≤P.s₀
  · rw [straightenedMap,ite_eq_left hs,innerMap_apply]
    exact hInterior _ ((P.source_interior_image hf K hBoundary).subset ⟨p,hp,rfl⟩)
  · rw [P.straightenedMap_eq_outer hf p (not_le.mp hs).le,P.outerMap_norm hf p (not_le.mp hs).le]
    simpa only [interiorD2,Metric.mem_ball,dist_zero_right] using hp

/-- Literal radial collar of positive width, obtained by actual angular freezing. -/
theorem straightenedMap_collar (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    (K:Representative) (hBoundary:∀z:Circle,f (circlePoint z)=ambientKnot K z)
    (r:ℝ) (hr:r∈Icc P.t₁ 1) (z:Circle) :
    P.straightenedMap hf (r•circlePoint z)=r•ambientKnot K z := by
  have hs : P.s₀<r := (P.seam_lt_start.trans P.start_lt_end).trans_le hr.1
  have hr0 : 0<r := P.seam_pos.trans hs
  have hn : ‖r•circlePoint z‖=r := by
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hr0,circlePoint_norm,mul_one]
  rw [P.straightenedMap_eq_outer hf _ (by rw [hn]; exact hs.le)]
  simp only [outerMap,normLevelAnnulus,hn,polarCircle_radial hr0 z,
    collarTime_target P.start_lt_end hr.1]
  rw [normalizedLevel_one K f P.a_lt_one P.b_gt_one hBoundary P.radial_mono]

/-- Actual no-triple behavior follows because every coincident pair is unchanged. -/
theorem straightenedMap_noTriple (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    (K:Representative) (hBoundary:∀z:Circle,f (circlePoint z)=ambientKnot K z)
    (hNoTriple:∀p∈interiorD2,∀q∈interiorD2,∀r∈interiorD2,
      f p=f q→f p=f r→p=q∨p=r∨q=r) :
    ∀p∈interiorD2,∀q∈interiorD2,∀r∈interiorD2,
      P.straightenedMap hf p=P.straightenedMap hf q→
      P.straightenedMap hf p=P.straightenedMap hf r→p=q∨p=r∨q=r := by
  intro p hp q hq r hr hpq hpr
  by_cases hpq' : p=q
  · exact Or.inl hpq'
  by_cases hpr' : p=r
  · exact Or.inr (Or.inl hpr')
  have hpqc := P.straightenedMap_pair_core hf K hBoundary
    (interiorD2_subset_closedD2 hp) (interiorD2_subset_closedD2 hq) hpq' hpq
  have hprc := P.straightenedMap_pair_core hf K hBoundary
    (interiorD2_subset_closedD2 hp) (interiorD2_subset_closedD2 hr) hpr' hpr
  simp only [straightenedMap,ite_eq_left hpqc.1.le,ite_eq_left hpqc.2.le,
    ite_eq_left hprc.2.le] at hpq hpr
  exact reparametrizedMap_noTriple 1 (by norm_num) f hNoTriple (P.sourceDiffeomorph hf)
    (P.source_closed_image hf K hBoundary).subset p hp q hq r hr hpq hpr

/-- Actual transversality follows from unchanged actual jets and positive source Jacobians. -/
theorem straightenedMap_transverse (P:CollarParameters f) (hf:ContDiff ℝ ∞ f)
    (K:Representative) (hBoundary:∀z:Circle,f (circlePoint z)=ambientKnot K z)
    (hTransverse:∀p∈interiorD2,∀q∈interiorD2,p≠q→f p=f q→doublePointDeterminant f p q≠0) :
    ∀p∈interiorD2,∀q∈interiorD2,p≠q→P.straightenedMap hf p=P.straightenedMap hf q→
      doublePointDeterminant (P.straightenedMap hf) p q≠0 := by
  intro p hp q hq hpq heq
  have hCore := P.straightenedMap_pair_core hf K hBoundary
    (interiorD2_subset_closedD2 hp) (interiorD2_subset_closedD2 hq) hpq heq
  rw [P.straightenedMap_core_determinant hf hCore.1 hCore.2]
  simp only [straightenedMap,ite_eq_left hCore.1.le,ite_eq_left hCore.2.le] at heq
  exact reparametrizedMap_transverse 1 (by norm_num) f hf hTransverse (P.sourceDiffeomorph hf)
    (P.source_jacobian_pos hf) (P.source_closed_image hf K hBoundary).subset p hp q hq hpq heq

end CollarParameters

private theorem neat_transverse {K:Representative} (D:NeighborhoodNeatImmersedDisk K) :
    ∀p∈interiorD2,∀q∈interiorD2,p≠q→D.map p=D.map q→doublePointDeterminant D.map p q≠0 := by
  intro p hp q hq hpq heq
  exact (KnotHolonomy.Geometry.DoublePointTransversality.doublePointDeterminant_ne_zero_iff D.map p q).mpr
    (D.transverse p hp q hq hpq heq)

/-- The literal actual collar-straightened disk for a globally smooth neat input. -/
def collaredDisk_of_globalNeat {K:Representative} (D:NeighborhoodNeatImmersedDisk K)
    (hf:ContDiff ℝ ∞ D.map) (P:CollarParameters D.map) : ImmersedDisk K where
  map := P.straightenedMap hf
  smooth := P.straightenedMap_smooth hf
  regular := P.straightenedMap_regular hf K D.regular D.boundary_eq
  interior_mem := P.straightenedMap_interior_mem hf K D.boundary_eq D.interior_mem
  collarWidth := 1-P.t₁
  collarWidth_pos := by linarith [P.end_lt_one]
  collarWidth_lt_one := by linarith [P.seam_pos,P.seam_lt_start,P.start_lt_end]
  collar_eq := by
    intro r hr z
    apply P.straightenedMap_collar hf K D.boundary_eq r _ z
    simpa only [sub_sub_cancel] using hr
  noTriple := P.straightenedMap_noTriple hf K D.boundary_eq D.noTriple
  transverse := P.straightenedMap_transverse hf K D.boundary_eq (neat_transverse D)
  finiteDoubleImages := by
    rw [P.straightenedMap_doubleImages hf K D.boundary_eq]
    exact KnotHolonomy.Geometry.ImmersedDiskFiniteness.doubleImages_finite K D.map hf D.regular
      D.boundary_eq D.interior_mem (neat_transverse D)

@[simp] theorem collaredDisk_of_globalNeat_map {K:Representative} (D:NeighborhoodNeatImmersedDisk K)
    (hf:ContDiff ℝ ∞ D.map) (P:CollarParameters D.map) :
    (collaredDisk_of_globalNeat D hf P).map=P.straightenedMap hf := rfl

/-- Both actual image sets are exactly preserved by the concrete construction. -/
theorem collaredDisk_of_globalNeat_images {K:Representative} (D:NeighborhoodNeatImmersedDisk K)
    (hf:ContDiff ℝ ∞ D.map) (P:CollarParameters D.map) :
    doubleImages (collaredDisk_of_globalNeat D hf P).map=doubleImages D.map ∧
    positiveDoubleImages (collaredDisk_of_globalNeat D hf P).map=positiveDoubleImages D.map :=
  ⟨P.straightenedMap_doubleImages hf K D.boundary_eq,
    P.straightenedMap_positiveDoubleImages hf K D.boundary_eq⟩

/-- Every actual neighborhood-smooth neat disk has an actual collared disk with
exactly the same double images and exactly the same positive double images. -/
theorem exists_collaredDisk_same_images {K:Representative} (D:NeighborhoodNeatImmersedDisk K) :
    ∃ G:ImmersedDisk K,doubleImages G.map=doubleImages D.map ∧
      positiveDoubleImages G.map=positiveDoubleImages D.map := by
  obtain ⟨F,hF,_,_,_,hDouble,hPositive⟩ := D.exists_globalRepresentative
  obtain ⟨P⟩ := exists_collarParameters K F.map hF F.regular F.boundary_eq F.interior_mem F.neat
    (neat_transverse F)
  have h := collaredDisk_of_globalNeat_images F hF P
  exact ⟨collaredDisk_of_globalNeat F hF P,h.1.trans hDouble,h.2.trans hPositive⟩

/-- A selected actual collar-straightened disk, backed by the concrete construction. -/
def straighten {K:Representative} (D:NeighborhoodNeatImmersedDisk K) : ImmersedDisk K :=
  (exists_collaredDisk_same_images D).choose

theorem straighten_doubleImages {K:Representative} (D:NeighborhoodNeatImmersedDisk K) :
    doubleImages (straighten D).map=doubleImages D.map :=
  (exists_collaredDisk_same_images D).choose_spec.1

theorem straighten_positiveDoubleImages {K:Representative} (D:NeighborhoodNeatImmersedDisk K) :
    positiveDoubleImages (straighten D).map=positiveDoubleImages D.map :=
  (exists_collaredDisk_same_images D).choose_spec.2

theorem straighten_totalDoublePointCount {K:Representative} (D:NeighborhoodNeatImmersedDisk K) :
    totalDoublePointCount (straighten D)=(doubleImages D.map).ncard := by
  unfold totalDoublePointCount
  rw [straighten_doubleImages D]

theorem straighten_positiveDoublePointCount {K:Representative} (D:NeighborhoodNeatImmersedDisk K) :
    positiveDoublePointCount (straighten D)=(positiveDoubleImages D.map).ncard := by
  unfold positiveDoublePointCount
  rw [straighten_positiveDoubleImages D]

end KnotHolonomy.Geometry.NeatDiskCollarStraightening
