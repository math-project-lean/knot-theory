import KnotHolonomy.Unknotting.DiagramEquivalence.TripleSourceArcs
import KnotHolonomy.Unknotting.DiagramEquivalence.TangencyMoveLocalization

/-!
# Actual compact motion inserting the RIII cutoff

A positive smooth vertical unit fixes both coordinate axes and sends the
uncut translated diagonal to the prescribed cutoff diagonal. The ambient
compact motion is constructed from the actual vertical local motion and its
actual inverse, using the already proved compact local-motion extension.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TripleCutoffMotion
open PlanarMovieJets GenericPlanarMovie TripleBranchNormalForm TripleSourceArcs

/-- The genuine removable-pole vertical unit. On the whole core its
numerator correction is zero, including where the denominator is zero. -/
def cutoffUnit (τ x : ℝ) : ℝ := 1 + τ * (Reidemeister.cutoff x - 1) / (x + τ)

theorem cutoffUnit_one (τ : ℝ) {x : ℝ} (hx : |x| ≤ 1) : cutoffUnit τ x = 1 := by
  simp [cutoffUnit, Reidemeister.cutoff_one hx]

/-- Outside the core the actual denominator is separated from zero. -/
theorem cutoff_denominator_ne_zero {τ x : ℝ} (hτ : |τ| ≤ 1/4) (hx : 1 ≤ |x|) :
    x + τ ≠ 0 := by
  intro hz
  have hxτ : x = -τ := by linarith
  rw [hxτ, abs_neg] at hx
  linarith

/-- Joint smoothness at every admissible time/source point: near the possible
pole the function is literally constant; elsewhere it is the actual quotient. -/
theorem cutoffUnit_contDiffAt {p : ℝ × ℝ} (hτ : |p.1| ≤ 1/4) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => cutoffUnit q.1 q.2) p := by
  by_cases hx : |p.2| < 1
  · have hnear : ∀ᶠ q in 𝓝 p, |q.2| < 1 :=
      (isOpen_lt continuous_snd.abs continuous_const).mem_nhds hx
    have heq : (fun q : ℝ × ℝ => cutoffUnit q.1 q.2) =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
      filter_upwards [hnear] with q hq
      exact cutoffUnit_one q.1 hq.le
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · exact contDiffAt_const.add
      ((contDiffAt_fst.mul ((Reidemeister.cutoff_smooth.contDiffAt.comp p contDiffAt_snd).sub
        contDiffAt_const)).div (contDiffAt_snd.add contDiffAt_fst)
          (cutoff_denominator_ne_zero hτ (le_of_not_gt hx)))

theorem cutoffUnit_contDiff (τ : ℝ) (hτ : |τ| ≤ 1/4) : ContDiff ℝ ∞ (cutoffUnit τ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (cutoffUnit_contDiffAt (p := (τ, x)) hτ).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

/-- The quotient representation is only used where its actual denominator is nonzero. -/
theorem cutoffUnit_eq_ratio {τ x : ℝ} (hd : x + τ ≠ 0) :
    cutoffUnit τ x = (x + τ * Reidemeister.cutoff x) / (x + τ) := by
  unfold cutoffUnit
  field_simp [hd]
  ring

/-- Both numerator and denominator have the sign of x outside the core. -/
theorem cutoffUnit_pos (τ : ℝ) (hτ : |τ| ≤ 1/4) (x : ℝ) : 0 < cutoffUnit τ x := by
  by_cases hx : |x| ≤ 1
  · rw [cutoffUnit_one τ hx]
    norm_num
  · have hx' : 1 < |x| := lt_of_not_ge hx
    have hd := cutoff_denominator_ne_zero hτ hx'.le
    have hb : |τ * Reidemeister.cutoff x| ≤ (1/4 : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Reidemeister.cutoff_nonneg x)]
      calc
        |τ| * Reidemeister.cutoff x ≤ (1/4 : ℝ) * Reidemeister.cutoff x :=
          mul_le_mul_of_nonneg_right hτ (Reidemeister.cutoff_nonneg x)
        _ ≤ 1/4 := by nlinarith [Reidemeister.cutoff_le_one x]
    obtain ⟨hτlo, hτhi⟩ := abs_le.mp hτ
    obtain ⟨hblo, hbhi⟩ := abs_le.mp hb
    rw [cutoffUnit_eq_ratio hd]
    rcases lt_abs.mp hx' with hxpos | hxneg
    · apply div_pos <;> linarith
    · apply div_pos_of_neg_of_neg <;> linarith

/-- Exact conversion of the whole diagonal, including the removable pole. -/
theorem cutoffUnit_mul (τ : ℝ) (hτ : |τ| ≤ 1/4) (x : ℝ) :
    cutoffUnit τ x * (x + τ) = x + τ * Reidemeister.cutoff x := by
  by_cases hx : |x| ≤ 1
  · simp [cutoffUnit_one τ hx, Reidemeister.cutoff_one hx]
  · have hd := cutoff_denominator_ne_zero hτ (lt_of_not_ge hx).le
    rw [cutoffUnit_eq_ratio hd]
    exact div_mul_cancel₀ _ hd

/-- The three raw polynomial branches, in the actual diagram plane type. -/
def uncutModel (τ : ℝ) (i : Fin 3) (s : ℝ) : Plane :=
  if i = 0 then ![s, 0] else if i = 1 then ![0, s] else ![s, s + τ]

theorem uncutModel_contDiff (τ : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (uncutModel τ i) := by
  fin_cases i <;> apply contDiff_pi.mpr <;> intro j <;> fin_cases j <;>
    simp [uncutModel] <;> fun_prop

/-- The actual global vertical scaling fixes both axes and transforms all
three raw branches exactly into the prescribed fixed cutoff templates. -/
theorem cutoff_scale_model (τ : ℝ) (hτ : |τ| ≤ 1/4) (i : Fin 3) (s : ℝ) :
    TangencyMoveLocalization.verticalScale (cutoffUnit τ) (uncutModel τ i s) =
      Reidemeister.riiiTemplate τ i s := by
  fin_cases i <;> ext j <;> fin_cases j
  · rfl
  · simp [TangencyMoveLocalization.verticalScale, uncutModel, Reidemeister.riiiTemplate]
  · rfl
  · simp [TangencyMoveLocalization.verticalScale, uncutModel, Reidemeister.riiiTemplate,
      cutoffUnit_one τ (by norm_num : |(0 : ℝ)| ≤ 1)]
  · rfl
  · exact cutoffUnit_mul τ hτ s

/-- An actually constructed compact-support ambient plane diffeotopy inserts
the prescribed cutoff on all three full closed model attachment intervals. -/
theorem exists_cutoff_diffeotopy (τ : ℝ) (hτ : |τ| ≤ 1/4) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane, ∃ L : Set Plane,
      IsCompact L ∧ (∀ t : unitInterval, ∀ z ∉ L, Φ (t,z) = z) ∧
      ∀ (i : Fin 3) (s : ℝ), s ∈ Icc (-10 : ℝ) 10 →
        Φ.final (uncutModel τ i s) = Reidemeister.riiiTemplate τ i s := by
  let K : Set Plane := (uncutModel τ 0 '' Icc (-10 : ℝ) 10) ∪
    (uncutModel τ 1 '' Icc (-10 : ℝ) 10) ∪ (uncutModel τ 2 '' Icc (-10 : ℝ) 10)
  have hK : IsCompact K :=
    ((isCompact_Icc.image (uncutModel_contDiff τ 0).continuous).union
      (isCompact_Icc.image (uncutModel_contDiff τ 1).continuous)).union
        (isCompact_Icc.image (uncutModel_contDiff τ 2).continuous)
  obtain ⟨Φ,L,hL,hfix,hfinal⟩ := TangencyMoveLocalization.exists_compact_verticalScale
    (cutoffUnit τ) (cutoffUnit_contDiff τ hτ) (cutoffUnit_pos τ hτ) K hK
  refine ⟨Φ,L,hL,hfix,?_⟩
  intro i s hs
  have hm : uncutModel τ i s ∈ K := by
    fin_cases i
    · exact Or.inl (Or.inl ⟨s,hs,rfl⟩)
    · exact Or.inl (Or.inr ⟨s,hs,rfl⟩)
    · exact Or.inr ⟨s,hs,rfl⟩
  exact (hfinal _ hm).trans (cutoff_scale_model τ hτ i s)


/-- Convert the actual raw pair coordinates into the diagram plane, with the
same common source scale on both spatial axes. This does not extend a local
plane chart to a global plane diffeomorphism. -/
def normalize (r : ℝ) (q : ℝ × ℝ) : Plane := ![q.1 / r, q.2 / r]

theorem normalize_tripleModel (r : ℝ) (hr : r ≠ 0) (t : ℝ) (i : Fin 3) (s : ℝ) :
    normalize r (tripleModel t i (r * s)) = uncutModel (t / r) i s := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [normalize, tripleModel, uncutModel, add_div, hr]

/-- On the actual whole source arcs obtained from GoodTests, the constructed
compact ambient motion inserts the cutoff after the proved common spatial
normalization. The actual plane coordinates remain local. -/
theorem generic_triple_cutoff_arcs {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a, x) = 0) :
    ∃ (P : ℝ → OpenPartialHomeomorph PlanarMovieJets.Plane (ℝ × ℝ))
      (S : Fin 3 → ℝ → OpenPartialHomeomorph ℝ ℝ),
      SmoothChartFamily P ∧ (∀ i, SmoothChartFamily (S i)) ∧
      ∃ ε > 0, ∃ r > 0, ∀ t : ℝ, |t| < ε → |t / r| ≤ 1/4 →
        ∃ (arcs : Fin 3 → Reidemeister.SourceArc)
          (Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane) (L : Set Plane),
          (∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target) ∧
          IsCompact L ∧ (∀ u : unitInterval, ∀ z ∉ L, Φ (u,z) = z) ∧
          ∀ i s, s ∈ Ioo (-10 : ℝ) 10 →
            (arcs i).chart s = Circle.exp (x.2 i + (S i t).symm (r * s)) ∧
            planeFamily H a (x.1 + t) ((arcs i).chart s) -
              planeFamily H a x.1 (Circle.exp (x.2 0)) ∈ (P t).source ∧
            Φ.final (normalize r (P t (planeFamily H a (x.1 + t) ((arcs i).chart s) -
              planeFamily H a x.1 (Circle.exp (x.2 0))))) =
                Reidemeister.riiiTemplate (t / r) i s := by
  obtain ⟨P,S,hP,hS,ε,hε,r,hr,_,hnear⟩ := generic_triple_source_arcs_nearby hH hg x hx hz
  refine ⟨P,S,hP,hS,ε,hε,r,hr,?_⟩
  intro t ht hsmall
  obtain ⟨arcs,hdisj,harcs⟩ := hnear t ht
  obtain ⟨Φ,L,hL,hfix,hfinal⟩ := exists_cutoff_diffeotopy (t/r) hsmall
  refine ⟨arcs,Φ,L,hdisj,hL,hfix,?_⟩
  intro i s hs
  obtain ⟨hchart,_,_,_,hplane,hmodel⟩ := harcs i s hs
  refine ⟨hchart,hplane,?_⟩
  rw [hmodel,normalize_tripleModel r hr.ne']
  exact hfinal i s ⟨hs.1.le,hs.2.le⟩
end KnotHolonomy.Unknotting.DiagramEquivalence.TripleCutoffMotion

