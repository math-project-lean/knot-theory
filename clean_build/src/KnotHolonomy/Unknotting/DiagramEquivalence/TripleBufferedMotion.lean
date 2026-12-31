import KnotHolonomy.Unknotting.DiagramEquivalence.TripleNormalizedMotion

/-!
# Genuine enlarged RIII source charts and a stationary collar

The actual cutoff family is constructed on the entire control rectangle.
One actual normalized family then has a genuine larger source chart on
(-20,20), with the final literal ten arcs inside it and an actual stationary
collar wherever the fixed cutoff vanishes. No exterior flow is assumed.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TripleBufferedMotion
open CommonTripleCoordinates TripleNormalizedMotion GenericPlanarMovie PlanarMovieJets
open TripleBranchNormalForm UniformCutoffMotions

/-- Interpret one actual SourceArc's parameter u as normalized parameter 2u. -/
def expandedChart (B : Reidemeister.SourceArc) : OpenPartialHomeomorph ℝ Circle :=
  (TripleSourceArcs.sourceDilation (1/2) (by norm_num)).toHomeomorph.toOpenPartialHomeomorph.trans B.chart

@[simp] theorem expandedChart_apply (B : Reidemeister.SourceArc) (s : ℝ) :
    expandedChart B s = B.chart ((1/2)*s) := rfl

theorem expandedChart_source (B : Reidemeister.SourceArc) :
    (expandedChart B).source = Ioo (-20 : ℝ) 20 := by
  ext s
  change (s ∈ (univ : Set ℝ) ∧ (1/2)*s ∈ B.chart.source) ↔ s ∈ Ioo (-20 : ℝ) 20
  rw [B.source_eq]
  simp only [mem_univ,true_and,mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem expandedChart_target (B : Reidemeister.SourceArc) :
    (expandedChart B).target = B.chart.target := by
  ext z
  change (z ∈ B.chart.target ∧ B.chart.symm z ∈ (univ : Set ℝ)) ↔ z ∈ B.chart.target
  simp

theorem expandedChart_smooth (B : Reidemeister.SourceArc) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ (expandedChart B) (expandedChart B).source ∧
    ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (expandedChart B).symm (expandedChart B).target := by
  constructor
  · exact B.smooth.comp ((TripleSourceArcs.sourceDilation (1/2) (by norm_num)).contMDiff.contMDiffOn.mono
      inter_subset_left) inter_subset_right
  · exact (TripleSourceArcs.sourceDilation (1/2) (by norm_num)).symm.contMDiff.comp_contMDiffOn
      (B.inverse_smooth.mono inter_subset_left)

/-- Every raw branch through the whole larger closed interval fits the actual
rectangle on which the one joint cutoff family is constructed. -/
theorem raw_twenty_mem_rectangle (τ : ℝ) (ht : τ ∈ cutoffInterval) (i : Fin 3)
    (s : ℝ) (hs : |s| ≤ 20) :
    TripleCutoffMotion.uncutModel τ i s ∈ CutoffDiskControl.controlRectangle := by
  apply CutoffDiskControl.mem_controlRectangle_of_abs
  intro j
  fin_cases i <;> fin_cases j <;> norm_num [TripleCutoffMotion.uncutModel] <;>
    apply abs_le.mpr <;> constructor <;> linarith [ht.1,ht.2,(abs_le.mp hs).1,(abs_le.mp hs).2]

/-- One actually constructed family controls the whole rectangle, all enlarged
model branches, and every inverse point of the model disk simultaneously. -/
theorem exists_buffered_cutoff_motion :
    ∃ (C : ℝ → Plane ≃ₘ[ℝ] Plane) (L : Set Plane),
      IsCompact L ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => C p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => (C p.1).symm p.2) ∧
      (∀ z, C 0 z = z) ∧ (∀ τ z, z ∉ L → C τ z = z) ∧
      (∀ τ ∈ cutoffInterval, ∀ z ∈ CutoffDiskControl.controlRectangle,
        C τ z = ![z 0,TripleCutoffMotion.cutoffUnit τ (z 0)*z 1]) ∧
      (∀ τ ∈ cutoffInterval, ∀ (i : Fin 3) s, |s| ≤ 20 →
        C τ (TripleCutoffMotion.uncutModel τ i s) = Reidemeister.riiiTemplate τ i s) ∧
      (∀ τ ∈ cutoffInterval, ∀ z ∈ Reidemeister.modelDisk,
        (C τ).symm z = ![z 0,z 1/TripleCutoffMotion.cutoffUnit τ (z 0)] ∧
        (C τ).symm z ∈ CutoffDiskControl.controlRectangle ∧
        |(C τ).symm z 0| < 5 ∧ |(C τ).symm z 1| < 10) ∧
      (∀ τ ∈ cutoffInterval, (C τ) ⁻¹' Reidemeister.modelDisk ⊆ CutoffDiskControl.controlRectangle) ∧
      ∀ τ, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane,
        (∀ v : unitInterval, ∀ z, z ∉ L → Φ (v,z) = z) ∧ ∀ z, Φ.final z = C τ z := by
  let v : ℝ × ℝ → ℝ := fun p => TripleCutoffMotion.cutoffUnit p.1 p.2
  have hv : ContDiffOn ℝ ∞ v (timeBand ×ˢ univ) :=
    fun p hp => (riii_unit_contDiffAt (abs_lt.mpr hp.1)).contDiffWithinAt
  have hp : ∀ t ∈ timeBand, ∀ z, 0 < v (t,z) :=
    fun t ht z => riii_unit_pos t z (abs_lt.mpr ht)
  have hz : ∀ z, v (0,z) = 1 := by intro z; simp [v,TripleCutoffMotion.cutoffUnit]
  have hl : ∀ τ ∈ cutoffInterval, ∀ z, (1/2 : ℝ) ≤ v (τ,z) :=
    fun τ ht z => (CutoffDiskControl.riii_unit_bounds τ ht z).1
  obtain ⟨C,L,hL,hC,hCi,hC0,hfix,hrect,hinv,hpath⟩ :=
    CutoffDiskControl.exists_vertical_rectangle_disk_control v hv hp hz hl
  refine ⟨C,L,hL,hC,hCi,hC0,hfix,hrect,?_,hinv,?_,hpath⟩
  · intro τ ht i s hs
    exact (hrect τ ht _ (raw_twenty_mem_rectangle τ ht i s hs)).trans
      (TripleCutoffMotion.cutoff_scale_model τ (abs_le.mpr ht) i s)
  · intro τ ht
    exact CutoffDiskControl.preimage_modelDisk_subset_rectangle (C τ) (fun z hz => (hinv τ ht z hz).2.1)

/-- Actual larger source charts retain the same normalized motion and chart.
The final literal ten arcs agree with the enlarged normalized parameter. -/
structure BufferedData {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U) (δ : ℝ) where
  core : NormalizedData D δ
  scale_le_half_radius : δ ≤ D.radius/2
  wideArcs : Fin 3 → Reidemeister.SourceArc
  wide_formula : ∀ i u, (wideArcs i).chart u = (D.fixedArcs i).chart ((2*δ/D.radius)*u)
  wide_subset : ∀ i, (wideArcs i).chart.target ⊆ (D.fixedArcs i).chart.target
  wide_disjoint : ∀ i j, i ≠ j → Disjoint (wideArcs i).chart.target (wideArcs j).chart.target
  final_apply : ∀ i s, (core.arcs i).chart s = expandedChart (wideArcs i) s
  cutoff_rectangle : ∀ τ ∈ cutoffInterval, ∀ z ∈ CutoffDiskControl.controlRectangle,
    core.cutoffMotion τ z = ![z 0,TripleCutoffMotion.cutoffUnit τ (z 0)*z 1]
  literal_twenty : ∀ τ ∈ cutoffInterval, ∀ (i : Fin 3) s, |s| < 20 →
    core.planeMotion τ (planeFamily H a (x.1+δ*τ)
      (core.sourceMotion τ (expandedChart (wideArcs i) s))) =
        core.chart (Reidemeister.riiiTemplate τ i s)



/-- Genuine buffered normalization, retaining one actual family on the complete
larger chart and on the final fixed arcs simultaneously. -/
theorem exists_buffered_motion {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    (δ : ℝ) (hδ : 0 < δ) (hδr : δ ≤ D.radius/2) (htime : δ/4 < D.timeRadius) :
    Nonempty (BufferedData D δ) := by
  have hdr : δ ≤ D.radius := by linarith [D.radius_pos]
  obtain ⟨N⟩ := exists_normalized_motion D δ hδ hdr htime
  obtain ⟨C,L,hL,hC,hCi,hC0,hCfix,hrect,hCarcs,hCdisk,hCpre,hCpath⟩ := exists_buffered_cutoff_motion
  let q := δ/D.radius
  have hq : 0 < q := div_pos hδ D.radius_pos
  have hqhalf : q ≤ 1/2 := (div_le_iff₀ D.radius_pos).mpr (by linarith)
  have hq2 : 0 < 2*q := by positivity
  have hq21 : 2*q ≤ 1 := by linarith
  let wide := fun i : Fin 3 => shrinkSourceArc (D.fixedArcs i) (2*q) hq2 hq21
  let e := N.chart
  let Q := composeMotion e D.planeMotion C δ
  let K := D.planeSupport ∪ e '' L
  have houtsideA : ∀ z, z ∉ K → z ∉ D.planeSupport := fun z hz h => hz (Or.inl h)
  have houtsideC : ∀ z, z ∉ K → e.symm z ∉ L := by
    intro z hz h
    exact hz (Or.inr ⟨e.symm z,h,e.apply_symm_apply z⟩)
  have hwideparam (i : Fin 3) (s : ℝ) : expandedChart (wide i) s = (D.fixedArcs i).chart (q*s) := by
    change (D.fixedArcs i).chart ((2*q)*((1/2)*s)) = _
    congr 1
    ring
  have hfinal : ∀ i s, (N.arcs i).chart s = expandedChart (wide i) s := by
    intro i s
    rw [N.arcs_formula,hwideparam]
  have hliteral : ∀ τ ∈ cutoffInterval, ∀ (i : Fin 3) s, |s| < 20 →
      Q τ (planeFamily H a (x.1+δ*τ) (N.sourceMotion τ (expandedChart (wide i) s))) =
        e (Reidemeister.riiiTemplate τ i s) := by
    intro τ hτ i s hs
    have ht : |δ*τ| < D.timeRadius := by
      rw [abs_mul,abs_of_pos hδ]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr hτ) hδ.le).trans_lt
        (by simpa only [div_eq_mul_inv,one_mul] using htime)
    have hqs : |q*s| < 10 := by
      rw [abs_mul,abs_of_pos hq]
      have hb := mul_le_mul_of_nonneg_right hqhalf (abs_nonneg s)
      linarith
    have hscale : D.radius*(q*s) = δ*s := by
      dsimp [q]
      field_simp [D.radius_pos.ne']
    have hraw := D.literal_identity ht i hqs
    rw [hscale] at hraw
    change e (C τ (e.symm (D.planeMotion (δ*τ)
      (planeFamily H a (x.1+δ*τ) (N.sourceMotion τ (expandedChart (wide i) s)))))) = _
    rw [N.sourceMotion_eq,hwideparam,hraw]
    have heRaw : e (TripleCutoffMotion.uncutModel τ i s) = D.planeChart (tripleModel (δ*τ) i (δ*s)) := by
      rw [N.chart_apply]
      exact congrArg D.planeChart (scaled_uncutModel δ τ s hδ.ne' i)
    rw [← heRaw,e.symm_apply_apply,hCarcs τ hτ i s hs.le]
  let M : NormalizedData D δ := {
    N with
    cutoffMotion := C, cutoffSupport := L, cutoffSupport_compact := hL,
    cutoffMotion_smooth := hC, cutoffMotion_inverse_smooth := hCi,
    cutoffMotion_zero := hC0, cutoffMotion_fixed := hCfix,
    cutoffMotion_arcs := fun τ ht i s hs => hCarcs τ ht i s (by linarith [abs_le.mpr hs]),
    cutoffMotion_disk_inverse := hCdisk, cutoffMotion_disk_preimage := hCpre, cutoffMotion_endpoint := hCpath,
    planeMotion := Q, planeMotion_formula := fun τ z => rfl,
    planeSupport := K, planeSupport_eq := rfl,
    planeSupport_compact := D.planeSupport_compact.union (hL.image e.continuous),
    planeMotion_smooth := composeMotion_contDiff e D.planeMotion C δ D.planeMotion_smooth hC,
    planeMotion_inverse_smooth := composeMotion_inverse_contDiff e D.planeMotion C δ D.planeMotion_inverse_smooth hCi,
    planeMotion_zero := by
      intro z
      change e (C 0 (e.symm (D.planeMotion (δ*0) z))) = z
      rw [mul_zero,D.planeMotion_zero,hC0,e.apply_symm_apply],
    planeMotion_fixed := by
      intro τ z hz
      change e (C τ (e.symm (D.planeMotion (δ*τ) z))) = z
      rw [D.planeMotion_fixed (δ*τ) z (houtsideA z hz),hCfix τ (e.symm z) (houtsideC z hz),e.apply_symm_apply],
    planeMotion_endpoint := by
      intro τ
      obtain ⟨ΦA,hΦA,hEndA⟩ := D.planeMotion_endpoint (δ*τ)
      obtain ⟨ΦC,hΦC,hEndC⟩ := hCpath τ
      refine ⟨ΦA.trans (CommonPlaneChart.conjugateDiffeotopy e.symm ΦC),?_,?_⟩
      · intro v z hz
        rw [TauCeti.Diffeotopy.trans_apply,hΦA v z (houtsideA z hz),CommonPlaneChart.conjugateDiffeotopy_apply]
        change e (ΦC (v,e.symm z)) = z
        rw [hΦC v (e.symm z) (houtsideC z hz),e.apply_symm_apply]
      · intro z
        rw [TauCeti.Diffeotopy.final_trans]
        change e (ΦC.final (e.symm (ΦA.final z))) = e (C τ (e.symm (D.planeMotion (δ*τ) z)))
        rw [hEndA,hEndC],
    literal_identity := by
      intro τ ht i s hs
      rw [hfinal]
      exact hliteral τ ht i s (by linarith) }
  refine ⟨{
    core := M, scale_le_half_radius := hδr, wideArcs := wide,
    wide_formula := ?_,
    wide_subset := fun i => shrinkSourceArc_target_subset (D.fixedArcs i) (2*q) hq2 hq21,
    wide_disjoint := fun i j hij => (D.fixedArcs_disjoint i j hij).mono
      (shrinkSourceArc_target_subset (D.fixedArcs i) (2*q) hq2 hq21)
      (shrinkSourceArc_target_subset (D.fixedArcs j) (2*q) hq2 hq21),
    final_apply := hfinal, cutoff_rectangle := hrect, literal_twenty := hliteral }⟩
  intro i u
  change (D.fixedArcs i).chart ((2*q)*u) = _
  congr 1
  dsimp [q]
  ring

/-- The actual cutoff template is constant in time throughout its collar. -/
theorem template_static (τ : ℝ) (i : Fin 3) (s : ℝ) (hs : 3/2 ≤ |s|) :
    Reidemeister.riiiTemplate τ i s = Reidemeister.riiiTemplate 0 i s := by
  simp [Reidemeister.riiiTemplate,Reidemeister.cutoff_zero hs]

/-- The normalized physical movie itself is exactly stationary on the genuine
larger chart's collar, throughout the whole normalized time interval. -/
theorem BufferedData.static_collar {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) (τ : ℝ) (ht : τ ∈ cutoffInterval)
    (i : Fin 3) (s : ℝ) (hs : 3/2 ≤ |s|) (h20 : |s| < 20) :
    B.core.planeMotion τ (planeFamily H a (x.1+δ*τ)
      (B.core.sourceMotion τ (expandedChart (B.wideArcs i) s))) =
        planeFamily H a x.1 (expandedChart (B.wideArcs i) s) := by
  have hzero := B.literal_twenty 0 (by norm_num [cutoffInterval]) i s h20
  simp only [mul_zero,add_zero,B.core.sourceMotion_zero,B.core.planeMotion_zero] at hzero
  exact (B.literal_twenty τ ht i s h20).trans ((congrArg B.core.chart (template_static τ i s hs)).trans hzero.symm)

/-- The entire closed final source interval, including its endpoints, lies
strictly inside the genuine larger actual source window. -/
theorem BufferedData.closed_final_mem_wide {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) (i : Fin 3) (s : ℝ) (hs : |s| ≤ 10) :
    (B.core.arcs i).chart s ∈ (B.wideArcs i).chart.target := by
  rw [B.final_apply,← expandedChart_target]
  apply (expandedChart (B.wideArcs i)).map_source
  rw [expandedChart_source]
  exact abs_lt.mp (by linarith : |s| < 20)

/-- Every sufficiently small positive scale admits the genuine buffer. -/
theorem exists_all_small_buffered_scales {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → Nonempty (BufferedData D δ) := by
  let ε := min (D.radius/2) D.timeRadius
  have hε : 0 < ε := lt_min (half_pos D.radius_pos) D.timeRadius_pos
  refine ⟨ε,hε,?_⟩
  intro δ hδ hδε
  have hdr : δ ≤ D.radius/2 := (hδε.trans_le (min_le_left _ _)).le
  have hdt : δ/4 < D.timeRadius := by
    have hh : δ < D.timeRadius := hδε.trans_le (min_le_right _ _)
    linarith
  exact exists_buffered_motion D δ hδ hdr hdt

/-- Actual GoodTests produce the coherent physical package and all-small-scale
buffered actual motions. No stationary-collar certificate is an input. -/
theorem generic_triple_buffered_motion {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    (U : Set PlanarMovieJets.Plane) (hU : IsOpen U) (hUbase : basePoint H a x ∈ U) :
    ∃ D : CoordinateData H a x (basePoint H a x) U,
      ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → Nonempty (BufferedData D δ) := by
  obtain ⟨D⟩ := generic_triple_common_coordinates_physical hH hg x hx hz U hU hUbase
  exact ⟨D,exists_all_small_buffered_scales D⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.TripleBufferedMotion


