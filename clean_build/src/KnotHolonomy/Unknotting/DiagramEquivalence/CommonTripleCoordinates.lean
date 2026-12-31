import KnotHolonomy.Unknotting.DiagramEquivalence.CommonPlaneChart
import KnotHolonomy.Unknotting.DiagramEquivalence.CommonSourceArcs

/-!
# Common actual source and plane coordinates for one RIII event

The source cores, fixed source arcs, global source motion, common plane chart,
and actual plane motion use the same raw P/S witnesses. Every model identity
is stated on the whole literal source interval. No exterior matching, cutoff
movie, Reidemeister generator, or free equivalence is asserted here.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CommonTripleCoordinates
open TripleNormalForms TripleBranchNormalForm TripleSourceArcs
open PlanarMovieJets GenericPlanarMovie TripleMoveLocalization

abbrev CircleDiffeomorphism := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle

theorem shrinkSource_inside (a : Reidemeister.SourceArc) (q : ℝ)
    (hq : 0 < q) (hq1 : q ≤ 1) : ∀ s ∈ Ioo (-10 : ℝ) 10, q*s ∈ a.chart.source := by
  intro s hs
  rw [a.source_eq]
  apply abs_lt.mp
  rw [abs_mul,abs_of_pos hq]
  have hle : q * |s| ≤ |s| := mul_le_of_le_one_left (abs_nonneg s) hq1
  linarith [abs_lt.mpr hs]

/-- Shrink an actual fixed-domain SourceArc by one positive factor at most one. -/
def shrinkSourceArc (a : Reidemeister.SourceArc) (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    Reidemeister.SourceArc :=
  scaledSourceArc a.chart a.smooth a.inverse_smooth q hq (shrinkSource_inside a q hq hq1)

@[simp] theorem shrinkSourceArc_apply (a : Reidemeister.SourceArc) (q : ℝ)
    (hq : 0 < q) (hq1 : q ≤ 1) (s : ℝ) :
    (shrinkSourceArc a q hq hq1).chart s = a.chart (q*s) := rfl

theorem shrinkSourceArc_target_subset (a : Reidemeister.SourceArc) (q : ℝ)
    (hq : 0 < q) (hq1 : q ≤ 1) :
    (shrinkSourceArc a q hq hq1).chart.target ⊆ a.chart.target :=
  scaledSourceArc_target_subset a.chart a.smooth a.inverse_smooth q hq (shrinkSource_inside a q hq hq1)
/-- At time zero every standard triple branch has zero parameter exactly at zero. -/
theorem tripleModel_zero_parameter {i : Fin 3} {u : ℝ}
    (h : tripleModel 0 i u = 0) : u = 0 := by
  fin_cases i <;> simp_all [tripleModel]

/-- The SAME actual S choices have zero coordinates, as a consequence of the
actual common-plane identity at the genuine zero event. -/
theorem source_zero_of_common_plane {H : Homotopy} {a : Param} {x : AngleConfig 3}
    (hz : test tripleTest H (a,x) = 0)
    (S : Fin 3 → ℝ → OpenPartialHomeomorph ℝ ℝ)
    (e : (ℝ × ℝ) ≃ₘ[ℝ] PlanarMovieJets.Plane) (he0 : e 0 = 0)
    (Ψ : ℝ → PlanarMovieJets.Plane ≃ₘ[ℝ] PlanarMovieJets.Plane)
    (hΨ0 : ∀ z, Ψ 0 z = z)
    (hmodel : ∀ i, Ψ 0 (eventBranch H a x i (0,0)) = e (tripleModel 0 i (S i 0 0))) :
    ∀ i, S i 0 0 = 0 := by
  intro i
  apply (tripleModel_zero_parameter (i := i))
  apply e.injective
  change e (tripleModel 0 i (S i 0 0)) = e 0
  rw [he0, ← hmodel i, eventBranch_zero hz i, hΨ0]

/-- Actual inverse source cores, restricted to one common model phase box.
Their entire targets retain raw S inverse/source guards and that same box. -/
theorem exists_restricted_source_cores
    (S : Fin 3 → ℝ → OpenPartialHomeomorph ℝ ℝ)
    (hS : ∀ i, SmoothChartFamily (S i))
    (hsource : ∀ i, ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), p.2 ∈ (S i p.1).source)
    (hSz : ∀ i, S i 0 0 = 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : Fin 3 → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (∀ i, ContDiffOn ℝ ∞ (A i) (A i).source) ∧
      (∀ i, ContDiffOn ℝ ∞ (A i).symm (A i).target) ∧
      (∀ i p, (A i p).1 = p.1) ∧
      (∀ i, (0,0) ∈ (A i).source) ∧ (∀ i, A i (0,0) = (0,0)) ∧
      ∀ i q, q ∈ (A i).target →
        q.2 ∈ (S i q.1).target ∧ (A i).symm q = (q.1,(S i q.1).symm q.2) ∧
        (S i q.1).symm q.2 ∈ (S i q.1).source ∧
        |q.1| < δ ∧ |(S i q.1).symm q.2| < δ := by
  have hcores : ∀ i : Fin 3, ∃ (g : ℝ × ℝ → ℝ)
      (B : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      ContDiff ℝ ∞ g ∧ g (0,0) = 0 ∧ (∀ p, B p = (p.1,g p)) ∧ (0,0) ∈ B.source ∧
      ContDiffOn ℝ ∞ B B.source ∧ ContDiffOn ℝ ∞ B.symm B.target ∧
      (∀ p ∈ B.source, p.2 ∈ (S i p.1).source ∧ g p = S i p.1 p.2) ∧
      ∀ q ∈ B.target, q.2 ∈ (S i q.1).target ∧ B.symm q = (q.1,(S i q.1).symm q.2) :=
    fun i => exists_source_spacetime_core (S i) (hS i) (hsource i) (hSz i)
  choose g B hg hg0 hB hB0 hBs hBi hraw hinv using hcores
  let W : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have hW0 : ((0,0) : ℝ × ℝ) ∈ W :=
    ⟨⟨neg_lt_zero.mpr hδ,hδ⟩,⟨neg_lt_zero.mpr hδ,hδ⟩⟩
  let A : Fin 3 → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) := fun i => (B i).restrOpen W hW
  have hAtime : ∀ i p, (A i p).1 = p.1 := by
    intro i p
    change (B i p).1 = p.1
    rw [hB]
  have hA0 : ∀ i, A i (0,0) = (0,0) := by
    intro i
    change B i (0,0) = (0,0)
    rw [hB,hg0]
  refine ⟨A, (fun i => (hBs i).mono inter_subset_left),
    (fun i => (hBi i).mono inter_subset_left), hAtime,
    (fun i => ⟨hB0 i,hW0⟩), hA0, ?_⟩
  intro i q hq
  obtain ⟨hTarget, hInv⟩ := hinv i q hq.1
  have hp := (A i).map_target hq
  have hguard := hraw i ((A i).symm q) hp.1
  have hInv' : (A i).symm q = (q.1,(S i q.1).symm q.2) := hInv
  rw [hInv'] at hguard hp
  exact ⟨hTarget,hInv',hguard.1,abs_lt.mpr hp.2.1,abs_lt.mpr hp.2.2⟩


/-- The actual fixed event-plane point, used only for the explicit centering. -/
def basePoint (H : Homotopy) (a : Param) (x : AngleConfig 3) : PlanarMovieJets.Plane :=
  planeFamily H a x.1 (Circle.exp (x.2 0))

/-- The literal projected family in the actual centered coordinates. -/
def centeredProjection (H : Homotopy) (a : Param) (x : AngleConfig 3) (t : ℝ) (z : Circle) :
    PlanarMovieJets.Plane := planeFamily H a (x.1+t) z - basePoint H a x

/-- Actual common coordinate data, with the SAME raw P/S witnesses throughout.
The fixed model arcs may be smaller than the disjoint support carriers. -/
structure CoordinateData (H : Homotopy) (a : Param) (x : AngleConfig 3)
    (shift : PlanarMovieJets.Plane) (U : Set PlanarMovieJets.Plane) where
  P : ℝ → OpenPartialHomeomorph PlanarMovieJets.Plane (ℝ × ℝ)
  S : Fin 3 → ℝ → OpenPartialHomeomorph ℝ ℝ
  P_smooth : SmoothChartFamily P
  S_smooth : ∀ i, SmoothChartFamily (S i)
  planeChart : (ℝ × ℝ) ≃ₘ[ℝ] PlanarMovieJets.Plane
  planeChart_zero : planeChart 0 = shift
  planeMotion : ℝ → PlanarMovieJets.Plane ≃ₘ[ℝ] PlanarMovieJets.Plane
  planeSupport : Set PlanarMovieJets.Plane
  planeSupport_compact : IsCompact planeSupport
  planeSupport_subset : planeSupport ⊆ U
  planeMotion_smooth : ContDiff ℝ ∞ (fun p : ℝ × PlanarMovieJets.Plane => planeMotion p.1 p.2)
  planeMotion_inverse_smooth : ContDiff ℝ ∞ (fun p : ℝ × PlanarMovieJets.Plane => (planeMotion p.1).symm p.2)
  planeMotion_zero : ∀ z, planeMotion 0 z = z
  planeMotion_fixed : ∀ t z, z ∉ planeSupport → planeMotion t z = z
  planeMotion_endpoint : ∀ t, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, PlanarMovieJets.Plane) ∞ PlanarMovieJets.Plane,
    (∀ v : unitInterval, ∀ z, z ∉ planeSupport → Φ (v,z) = z) ∧ ∀ z, Φ.final z = planeMotion t z
  sourceMotion : ℝ → CircleDiffeomorphism
  sourceMotion_smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
    (fun p : ℝ × Circle => sourceMotion p.1 p.2)
  sourceMotion_inverse_smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
    (fun p : ℝ × Circle => (sourceMotion p.1).symm p.2)
  sourceMotion_zero : ∀ z, sourceMotion 0 z = z
  carriers : Fin 3 → Reidemeister.SourceArc
  carrierScale : ℝ
  carrierScale_pos : 0 < carrierScale
  carrier_formula : ∀ i s, (carriers i).chart s = Circle.exp (x.2 i+carrierScale*s)
  carriers_disjoint : ∀ i j, i ≠ j → Disjoint (carriers i).chart.target (carriers j).chart.target
  sourceMotion_fixed : ∀ t z, (∀ i, z ∉ (carriers i).chart.target) → sourceMotion t z = z
  fixedArcs : Fin 3 → Reidemeister.SourceArc
  fixedArcs_base : ∀ i, (fixedArcs i).chart 0 = Circle.exp (x.2 i)
  fixedArcs_disjoint : ∀ i j, i ≠ j → Disjoint (fixedArcs i).chart.target (fixedArcs j).chart.target
  fixedArcs_subset : ∀ i, (fixedArcs i).chart.target ⊆ (carriers i).chart.target
  radius : ℝ
  radius_pos : 0 < radius
  timeRadius : ℝ
  timeRadius_pos : 0 < timeRadius
  fixed_formula : ∀ i s, |s| < 10 →
    (fixedArcs i).chart s = Circle.exp (x.2 i+(S i 0).symm (radius*s))
  coordinates : ∀ t, |t| < timeRadius → ∀ i s, |s| < 10 →
    let u := (S i t).symm (radius*s)
    radius*s ∈ (S i 0).target ∧ radius*s ∈ (S i t).target ∧
    u ∈ (S i t).source ∧ S i t u = radius*s ∧
    sourceMotion t ((fixedArcs i).chart s) = Circle.exp (x.2 i+u) ∧
    centeredProjection H a x t (sourceMotion t ((fixedArcs i).chart s)) ∈ (P t).source ∧
    tripleModel t i (radius*s) ∈ (P t).target ∧
    P t (centeredProjection H a x t (sourceMotion t ((fixedArcs i).chart s))) = tripleModel t i (radius*s) ∧
    planeMotion t (centeredProjection H a x t (sourceMotion t ((fixedArcs i).chart s))+shift) =
      planeChart (tripleModel t i (radius*s))

/-- Actual GoodTests RIII data produce one coherent source/plane package.
No independently chosen normal-form chart or arc certificate is combined. -/
theorem generic_triple_common_coordinates {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    (U : Set PlanarMovieJets.Plane) (hU : IsOpen U) (hU0 : (0 : PlanarMovieJets.Plane) ∈ U) :
    Nonempty (CoordinateData H a x 0 U) := by
  obtain ⟨P,S,e,Ψ,K,δ,hP,hS,hδ,he0,hKc,hKU,hΨ,hΨi,hΨ0,hΨfix,hΨendpoint,hmodel⟩ :=
    CommonPlaneChart.generic_triple_common_chart hH hg x hx hz U hU hU0
  have hSz : ∀ i, S i 0 0 = 0 := source_zero_of_common_plane hz S e he0 Ψ hΨ0
    (fun i => (hmodel 0 (by simpa using hδ) 0 (by simpa using hδ.le) i).2.2.2.2)
  have hS0 : ∀ i, (0 : ℝ) ∈ (S i 0).source :=
    fun i => (hmodel 0 (by simpa using hδ) 0 (by simpa using hδ.le) i).1
  have hsource : ∀ i, ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), p.2 ∈ (S i p.1).source := by
    intro i
    filter_upwards [isOpen_Ioo.prod isOpen_Ioo |>.mem_nhds
      (show ((0,0) : ℝ × ℝ) ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ from
        ⟨⟨neg_lt_zero.mpr hδ,hδ⟩,⟨neg_lt_zero.mpr hδ,hδ⟩⟩)] with p hp
    exact (hmodel p.1 (abs_lt.mpr hp.1) p.2 (abs_lt.mpr hp.2).le i).1
  obtain ⟨A,hA,hAi,hAtime,hA0source,hA0,hInv⟩ :=
    exists_restricted_source_cores S hS hsource hSz δ hδ
  obtain ⟨d,hd,carriers,hCarrier,hCarrierDisj,ε,hε,rG,hrG,ρ,hρ,hρi,hρ0,hρfix,hρtrack⟩ :=
    CommonSourceArcs.exists_global_inverse_chart_straightening x.2 hx.2 A hA hAi
      (fun i p _ => hAtime i p) hA0source hA0
  have hslice : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i,
      u ∈ (S i 0).source ∧ eventBranch H a x i (0,u) ∈ (P 0).source ∧
        P 0 (eventBranch H a x i (0,u)) = tripleModel 0 i (S i 0 u) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with u hu
    intro i
    have hh := hmodel 0 (by simpa using hδ) u (abs_lt.mpr hu).le i
    exact ⟨hh.1,hh.2.1,hh.2.2.2.1⟩
  obtain ⟨rA,hrA,largeArcs,hLargeBase,hLargeDisj,hLarge⟩ := exists_raw_source_arcs x.2 hx.2
    (fun i => S i 0) (fun i => (hS i).1 0) hS0 hSz
    (fun i u => eventBranch H a x i (0,u)) (P 0) (tripleModel 0) hslice
  let r : ℝ := min rA rG
  have hr : 0 < r := lt_min hrA hrG
  let qA : ℝ := r/rA
  let qG : ℝ := r/rG
  have hqA : 0 < qA := div_pos hr hrA
  have hqG : 0 < qG := div_pos hr hrG
  have hqA1 : qA ≤ 1 := (div_le_one hrA).mpr (min_le_left rA rG)
  have hqG1 : qG ≤ 1 := (div_le_one hrG).mpr (min_le_right rA rG)
  have hsmallA : ∀ s, |s| < 10 → |qA*s| < 10 := by
    intro s hs
    rw [abs_mul,abs_of_pos hqA]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg s) hqA1) hs
  have hsmallG : ∀ s, |s| < 10 → |qG*s| < 10 := by
    intro s hs
    rw [abs_mul,abs_of_pos hqG]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg s) hqG1) hs
  have hscaleA (s : ℝ) : rA*(qA*s) = r*s := by
    dsimp [qA]
    field_simp [hrA.ne']
  have hscaleG (s : ℝ) : rG*(qG*s) = r*s := by
    dsimp [qG]
    field_simp [hrG.ne']
  let arcs : Fin 3 → Reidemeister.SourceArc := fun i => shrinkSourceArc (largeArcs i) qA hqA hqA1
  have hArcFormula : ∀ i s, |s| < 10 →
      (arcs i).chart s = Circle.exp (x.2 i+(S i 0).symm (r*s)) := by
    intro i s hs
    have hh := (hLarge i (qA*s) (abs_lt.mp (hsmallA s hs))).1
    change (shrinkSourceArc (largeArcs i) qA hqA hqA1).chart s = _
    rw [shrinkSourceArc_apply,hh,hscaleA]
  have hArcBase : ∀ i, (arcs i).chart 0 = Circle.exp (x.2 i) := by
    intro i
    change (shrinkSourceArc (largeArcs i) qA hqA hqA1).chart 0 = _
    rw [shrinkSourceArc_apply,mul_zero,hLargeBase]
  have hArcDisj : ∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target :=
    fun i j hij => (hLargeDisj i j hij).mono
      (shrinkSourceArc_target_subset (largeArcs i) qA hqA hqA1)
      (shrinkSourceArc_target_subset (largeArcs j) qA hqA hqA1)
  have htrackRaw : ∀ i t s, |t| < ε → |s| < 10 →
      r*s ∈ (S i 0).target ∧ r*s ∈ (S i t).target ∧
      Circle.exp (x.2 i+(S i 0).symm (r*s)) ∈ (carriers i).chart.target ∧
      Circle.exp (x.2 i+(S i t).symm (r*s)) ∈ (carriers i).chart.target ∧
      ρ t (Circle.exp (x.2 i+(S i 0).symm (r*s))) = Circle.exp (x.2 i+(S i t).symm (r*s)) ∧
      (S i t).symm (r*s) ∈ (S i t).source ∧ |t| < δ ∧ |(S i t).symm (r*s)| < δ := by
    intro i t s ht hs
    have hh := hρtrack i t (qG*s) ht (hsmallG s hs)
    rw [hscaleG] at hh
    have hi0 := hInv i (0,r*s) hh.1
    have hit := hInv i (t,r*s) hh.2.1
    have hc0 : Circle.exp (x.2 i+(S i 0).symm (r*s)) ∈ (carriers i).chart.target := by
      simpa only [hi0.2.1] using hh.2.2.1
    have hct : Circle.exp (x.2 i+(S i t).symm (r*s)) ∈ (carriers i).chart.target := by
      simpa only [hit.2.1] using hh.2.2.2.1
    have ha : ρ t (Circle.exp (x.2 i+(S i 0).symm (r*s))) = Circle.exp (x.2 i+(S i t).symm (r*s)) := by
      simpa only [hi0.2.1,hit.2.1] using hh.2.2.2.2
    exact ⟨hi0.1,hit.1,hc0,hct,ha,hit.2.2.1,hit.2.2.2.1,hit.2.2.2.2⟩
  have hArcSubset : ∀ i, (arcs i).chart.target ⊆ (carriers i).chart.target := by
    intro i z hzarc
    let s := (arcs i).chart.symm z
    have hs : |s| < 10 := by
      dsimp only [s]
      apply abs_lt.mpr
      simpa only [(arcs i).source_eq, mem_Ioo] using (arcs i).chart.map_target hzarc
    have hm := (htrackRaw i 0 s (by simpa using hε) hs).2.2.1
    rw [← hArcFormula i s hs] at hm
    change (arcs i).chart ((arcs i).chart.symm z) ∈ (carriers i).chart.target at hm
    simpa only [(arcs i).chart.right_inv hzarc] using hm
  refine ⟨{
    P := P, S := S, P_smooth := hP, S_smooth := hS,
    planeChart := e, planeChart_zero := he0,
    planeMotion := Ψ, planeSupport := K,
    planeSupport_compact := hKc, planeSupport_subset := hKU,
    planeMotion_smooth := hΨ, planeMotion_inverse_smooth := hΨi,
    planeMotion_zero := hΨ0, planeMotion_fixed := hΨfix, planeMotion_endpoint := hΨendpoint,
    sourceMotion := ρ, sourceMotion_smooth := hρ, sourceMotion_inverse_smooth := hρi,
    sourceMotion_zero := hρ0,
    carriers := carriers, carrierScale := d, carrierScale_pos := hd, carrier_formula := hCarrier,
    carriers_disjoint := hCarrierDisj, sourceMotion_fixed := hρfix,
    fixedArcs := arcs, fixedArcs_base := hArcBase, fixedArcs_disjoint := hArcDisj,
    fixedArcs_subset := hArcSubset, radius := r, radius_pos := hr,
    timeRadius := ε, timeRadius_pos := hε, fixed_formula := hArcFormula,
    coordinates := ?_ }⟩
  intro t ht i s hs
  have hh := htrackRaw i t s ht hs
  let u := (S i t).symm (r*s)
  have hrawcoord : S i t u = r*s := (S i t).right_inv hh.2.1
  have hSourceAction : ρ t ((arcs i).chart s) = Circle.exp (x.2 i+u) := by
    rw [hArcFormula i s hs]
    exact hh.2.2.2.2.1
  have hLiteral : centeredProjection H a x t (ρ t ((arcs i).chart s)) = eventBranch H a x i (t,u) := by
    rw [hSourceAction]
    rfl
  have hm := hmodel t hh.2.2.2.2.2.2.1 u hh.2.2.2.2.2.2.2.le i
  rw [hrawcoord] at hm
  exact ⟨hh.1,hh.2.1,hh.2.2.2.2.2.1,hrawcoord,hSourceAction,
    hLiteral ▸ hm.2.1,hm.2.2.1,hLiteral ▸ hm.2.2.2.1,
    by simpa only [add_zero,hLiteral] using hm.2.2.2.2⟩

/-- A fixed translation used as coordinates; no free-move assertion is attached. -/
def planeTranslation (b : PlanarMovieJets.Plane) : PlanarMovieJets.Plane ≃ₘ[ℝ] PlanarMovieJets.Plane where
  toFun z := z+b
  invFun z := z-b
  left_inv z := add_sub_cancel_right z b
  right_inv z := sub_add_cancel z b
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

@[simp] theorem planeTranslation_apply (b z : PlanarMovieJets.Plane) :
    planeTranslation b z = z+b := rfl

@[simp] theorem planeTranslation_symm_apply (b z : PlanarMovieJets.Plane) :
    (planeTranslation b).symm z = z-b := rfl

/-- Transport the actual package by a fixed spatial translation. The source
choices and all raw P/S guards stay literally the same; only actual plane
motions are conjugated and the common chart is translated. -/
def translateData {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {V : Set PlanarMovieJets.Plane} (D : CoordinateData H a x 0 V)
    (b : PlanarMovieJets.Plane) (U : Set PlanarMovieJets.Plane)
    (hVU : ∀ z ∈ V, z+b ∈ U) : CoordinateData H a x b U := by
  let g := planeTranslation (-b)
  let Ψ := CommonPlaneChart.conjugateFamily g D.planeMotion
  let K := g.symm '' D.planeSupport
  have hKU : K ⊆ U := by
    rintro z ⟨w,hw,rfl⟩
    simpa only [g,planeTranslation_symm_apply,sub_neg_eq_add] using hVU w (D.planeSupport_subset hw)
  have houtside : ∀ z, z ∉ K → g z ∉ D.planeSupport := by
    intro z hz hgz
    exact hz ⟨g z,hgz,g.symm_apply_apply z⟩
  refine {
    P := D.P, S := D.S, P_smooth := D.P_smooth, S_smooth := D.S_smooth,
    planeChart := D.planeChart.trans (planeTranslation b), planeChart_zero := ?_,
    planeMotion := Ψ, planeSupport := K,
    planeSupport_compact := D.planeSupport_compact.image g.symm.continuous,
    planeSupport_subset := hKU,
    planeMotion_smooth := CommonPlaneChart.conjugateFamily_contDiff g D.planeMotion D.planeMotion_smooth,
    planeMotion_inverse_smooth := CommonPlaneChart.conjugateFamily_inverse_contDiff g D.planeMotion D.planeMotion_inverse_smooth,
    planeMotion_zero := ?_, planeMotion_fixed := ?_, planeMotion_endpoint := ?_,
    sourceMotion := D.sourceMotion, sourceMotion_smooth := D.sourceMotion_smooth,
    sourceMotion_inverse_smooth := D.sourceMotion_inverse_smooth, sourceMotion_zero := D.sourceMotion_zero,
    carriers := D.carriers, carrierScale := D.carrierScale, carrierScale_pos := D.carrierScale_pos,
    carrier_formula := D.carrier_formula, carriers_disjoint := D.carriers_disjoint,
    sourceMotion_fixed := D.sourceMotion_fixed,
    fixedArcs := D.fixedArcs, fixedArcs_base := D.fixedArcs_base, fixedArcs_disjoint := D.fixedArcs_disjoint,
    fixedArcs_subset := D.fixedArcs_subset, radius := D.radius, radius_pos := D.radius_pos,
    timeRadius := D.timeRadius, timeRadius_pos := D.timeRadius_pos,
    fixed_formula := D.fixed_formula, coordinates := ?_ }
  · change D.planeChart 0+b=b
    rw [D.planeChart_zero,zero_add]
  · intro z
    change g.symm (D.planeMotion 0 (g z))=z
    rw [D.planeMotion_zero,g.symm_apply_apply]
  · intro t z hz
    change g.symm (D.planeMotion t (g z))=z
    rw [D.planeMotion_fixed t (g z) (houtside z hz),g.symm_apply_apply]
  · intro t
    obtain ⟨Φ,hfix,hend⟩ := D.planeMotion_endpoint t
    refine ⟨CommonPlaneChart.conjugateDiffeotopy g Φ,?_,?_⟩
    · intro v z hz
      change g.symm (Φ (v,g z))=z
      rw [hfix v (g z) (houtside z hz),g.symm_apply_apply]
    · intro z
      change g.symm (Φ.final (g z))=g.symm (D.planeMotion t (g z))
      rw [hend]
  · intro t ht i s hs
    have hc := D.coordinates t ht i s hs
    refine ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1,hc.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.1,hc.2.2.2.2.2.2.2.1,?_⟩
    change (D.planeMotion t ((centeredProjection H a x t (D.sourceMotion t ((D.fixedArcs i).chart s))+b)+(-b)))-(-b) =
      D.planeChart (tripleModel t i (D.radius*s))+b
    rw [add_assoc,add_neg_cancel,add_zero,sub_neg_eq_add]
    exact congrArg (fun z : PlanarMovieJets.Plane => z+b)
      (by simpa only [add_zero] using hc.2.2.2.2.2.2.2.2)

/-- Actual common coordinates for the UNTRANSLATED literal projected movie.
The support may be prescribed in any open neighborhood of the actual event
point, and the same chosen P/S, fixed source arcs, and source motion are retained. -/
theorem generic_triple_common_coordinates_physical {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    (U : Set PlanarMovieJets.Plane) (hU : IsOpen U) (hUbase : basePoint H a x ∈ U) :
    Nonempty (CoordinateData H a x (basePoint H a x) U) := by
  let b := basePoint H a x
  let V : Set PlanarMovieJets.Plane := (planeTranslation b) ⁻¹' U
  have hV : IsOpen V := hU.preimage (planeTranslation b).continuous
  have hV0 : (0 : PlanarMovieJets.Plane) ∈ V := by
    change 0+b ∈ U
    simpa only [zero_add] using hUbase
  obtain ⟨D⟩ := generic_triple_common_coordinates hH hg x hx hz V hV hV0
  exact ⟨translateData D b U (fun z hz => hz)⟩

/-- The resulting physical package has the full literal source/plane identity
on every chosen fixed arc and every |s|<10, throughout one uniform time window. -/
theorem CoordinateData.literal_identity {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    {t : ℝ} (ht : |t| < D.timeRadius) (i : Fin 3) {s : ℝ} (hs : |s| < 10) :
    D.planeMotion t (planeFamily H a (x.1+t) (D.sourceMotion t ((D.fixedArcs i).chart s))) =
      D.planeChart (tripleModel t i (D.radius*s)) := by
  have hc := (D.coordinates t ht i s hs).2.2.2.2.2.2.2.2
  simpa only [centeredProjection,sub_add_cancel] using hc
end KnotHolonomy.Unknotting.DiagramEquivalence.CommonTripleCoordinates
