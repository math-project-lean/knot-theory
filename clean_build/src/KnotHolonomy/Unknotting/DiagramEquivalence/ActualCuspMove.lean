import KnotHolonomy.Unknotting.DiagramEquivalence.CuspActualCollaredMove
import KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointGlobalDiagram
import KnotHolonomy.Unknotting.DiagramEquivalence.PlaneTranslationMove
import KnotHolonomy.Unknotting.DiagramEquivalence.FiniteMoveAssembly

/-!
# Actual RI bridges for the original generic embedded movie

The actual endpoint localization families, compact plane translations, and
constructed collared RI move connect the original scaled movie slices. An
isolated window in the actual finite critical-time set then connects arbitrary
regular times on opposite sides of the RI event through regular intervals.
No local free-equivalence or attachment certificate is an input.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.ActualCuspMove
open Reidemeister CuspNormalization CuspPhysicalGluing CuspGlobalDiagram
  PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness
attribute [local instance] Classical.propDecidable

/-- The original actual-time Diagram connects to the explicitly centered
initial localization Diagram by an actual compactly supported plane motion. -/
theorem freeEquiv_to_centered (H : Homotopy) (a : Param) (t₀ T : ℝ) (p : Circle)
    (D E : Diagram)
    (hD : ∀ x, D.curve x = planeFamily H a (t₀+T) x)
    (hE : ∀ x, E.curve x = CuspEndpointPhysical.centeredCurve
      (actualPlaneMovie H a) t₀ p (T,x))
    (hhD : CompatibleHeight D (fun x => perturb H a (t₀+T) x 2))
    (hhE : CompatibleHeight E (fun x => perturb H a (t₀+T) x 2)) :
    FreeEquiv D E := by
  apply PlaneTranslationMove.freeEquiv_of_translate_curve_compatible_height D E
    (actualPlaneMovie H a (t₀,p) - actualPlaneMovie H a (t₀+T,p)) ?_ hhD hhE
  intro x
  rw [hE x, hD x]
  unfold CuspEndpointPhysical.centeredCurve actualPlaneMovie
  abel

section ActualEvent
variable {H : Homotopy} {a : Param}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hg : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    (t₀ : ℝ) (ht : t₀ ∈ Ioo (0 : ℝ) 1) (p : Circle) (hp : CuspEvent H a t₀ p)
include hH hg h0 h1 ht hp

/-- Every sufficiently small scaled pair of ORIGINAL movie slices is freely
equivalent. The actual nearby heights determine their crossing labels. The
normalization time scale may have either sign. -/
theorem exists_scaled_original_freeEquiv
    (hemb : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t₀)) :
    ∃ h : OrdinaryCusp (angularMovie (actualPlaneMovie H a) t₀ p),
      ∃ r : ℝ, 0 < r ∧ ∀ δ, 0 < δ → δ < r → ∀ D E : Diagram,
        (∀ x, D.curve x = planeFamily H a (t₀ + timeScale h * (δ^2*beforeTime)) x) →
        CompatibleHeight D (fun x => perturb H a (t₀ + timeScale h * (δ^2*beforeTime)) x 2) →
        (∀ x, E.curve x = planeFamily H a (t₀ + timeScale h * (δ^2*afterTime)) x) →
        CompatibleHeight E (fun x => perturb H a (t₀ + timeScale h * (δ^2*afterTime)) x 2) →
        FreeEquiv D E := by
  obtain ⟨h,rl,hrl,hlocalized⟩ := CuspActualCollaredMove.exists_localized_ri_freeEquiv
    hH t₀ p hp hg ht hemb
  obtain ⟨rj,hrj,hfamilies⟩ := CuspEndpointGlobalDiagram.exists_endpoint_diagram_families
    hH hg h0 h1 t₀ ht p hp hemb h
  refine ⟨h,min rl rj,lt_min hrl hrj,?_⟩
  intro δ hδ hsmall D E hD hhD hE hhE
  obtain ⟨w,he,Lb,La,hLb,hLa,hhLb,hhLa,hri⟩ :=
    hlocalized δ hδ (hsmall.trans_le (min_le_left _ _))
  obtain ⟨Jb,_,hhJb,hfreeJb,hJb0,hJb1,hhJb0⟩ :=
    hfamilies δ hδ (hsmall.trans_le (min_le_right _ _)) w he beforeTime (Or.inl rfl)
  obtain ⟨Ja,_,hhJa,hfreeJa,hJa0,hJa1,hhJa0⟩ :=
    hfamilies δ hδ (hsmall.trans_le (min_le_right _ _)) w he afterTime (Or.inr rfl)
  have hDb : FreeEquiv D (Jb 0) :=
    freeEquiv_to_centered H a t₀ (timeScale h * (δ^2*beforeTime)) p D (Jb 0)
      hD hJb0 hhD hhJb0
  have hEa : FreeEquiv E (Ja 0) :=
    freeEquiv_to_centered H a t₀ (timeScale h * (δ^2*afterTime)) p E (Ja 0)
      hE hJa0 hhE hhJa0
  have hbl : FreeEquiv (Jb 1) Lb :=
    RegularDiagramMovie.freeEquiv_of_same_curve_compatible_height _ _
      (fun x => (hLb x).trans (hJb1 x).symm) (hhJb 1) hhLb
  have hal : FreeEquiv (Ja 1) La :=
    RegularDiagramMovie.freeEquiv_of_same_curve_compatible_height _ _
      (fun x => (hLa x).trans (hJa1 x).symm) (hhJa 1) hhLa
  exact hDb.trans (hfreeJb.trans (hbl.trans
    (hri.trans (hal.symm.trans (hfreeJa.symm.trans hEa.symm)))))

end ActualEvent

/-- A finite actual critical-time set has a closed isolated window inside
an ambient open interval. Only the specified time may remain critical. -/
private theorem exists_isolated_window {S : Set ℝ} (hS : S.Finite)
    {l c r : ℝ} (hl : l < c) (hr : c < r) :
    ∃ ε : ℝ, 0 < ε ∧ l < c-ε ∧ c+ε < r ∧
      ∀ t ∈ Icc (c-ε) (c+ε), t ∈ S → t=c := by
  have ho : IsOpen (Ioo l r ∩ (S \ {c})ᶜ) :=
    isOpen_Ioo.inter ((hS.sdiff : (S \ {c}).Finite).isClosed.isOpen_compl)
  have hc : c ∈ Ioo l r ∩ (S \ {c})ᶜ := ⟨⟨hl,hr⟩,by simp⟩
  obtain ⟨η,hη,he⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hc)
  refine ⟨η/2,by positivity,?_,?_,?_⟩
  · exact (he (show c-η/2 ∈ Metric.ball c η by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (by linarith)]; linarith)).1.1
  · exact (he (show c+η/2 ∈ Metric.ball c η by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (by linarith)]; linarith)).1.2
  · intro t ht hs
    have hm := he (show t ∈ Metric.ball c η by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [ht.1,ht.2])
    by_contra hn
    exact hm.2 ⟨hs,by simpa using hn⟩

/-- Actual embeddings and exact compatible regular-time Diagrams connect
any two times in an open interval avoiding the literal critical-time set. -/
private theorem freeEquiv_on_eventless_open_interval {H : Homotopy} {a : Param}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t))
    (D : ℝ → Diagram)
    (hcurve : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a →
      ∀ x, (D t).curve x = planeFamily H a t x)
    (hheight : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a →
      CompatibleHeight (D t) (fun x => perturb H a t x 2))
    {l r : ℝ} (hinside : Ioo l r ⊆ Icc (0 : ℝ) 1)
    (hno : ∀ t ∈ Ioo l r, t ∉ criticalTimes H a)
    {u v : ℝ} (hu : u ∈ Ioo l r) (hv : v ∈ Ioo l r) : FreeEquiv (D u) (D v) := by
  have bridge (u v : ℝ) (hu : u ∈ Ioo l r) (hv : v ∈ Ioo l r) (huv : u ≤ v) :
      FreeEquiv (D u) (D v) := by
    have hsub : Icc u v ⊆ Ioo l r := fun t ht =>
      ⟨lt_of_lt_of_le hu.1 ht.1,lt_of_le_of_lt ht.2 hv.2⟩
    apply RegularDiagramMovie.freeEquiv_on_closed_interval
      (CuspEndpointGlobalDiagram.actualSpaceMovie H a) D
      (CuspEndpointGlobalDiagram.actualSpaceMovie_contMDiff hH a) huv
    · intro t ht
      exact hemb t (hinside (hsub ht))
    · intro t ht
      exact hcurve t (hinside (hsub ht)) (hno t (hsub ht))
    · intro t ht
      exact hheight t (hinside (hsub ht)) (hno t (hsub ht))
  rcases le_total u v with huv | hvu
  · exact bridge u v hu hv huv
  · exact (bridge v u hv hu hvu).symm

/-- The RI punctured-neighborhood obligation for the original actual generic
embedded movie, in the exact real-indexed form consumed by FiniteMoveAssembly.
All actual local geometry and crossing labels are constructed in the proof. -/
theorem exists_punctured_freeEquiv {H : Homotopy} {a : Param}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hg : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    (t₀ : ℝ) (ht : t₀ ∈ Ioo (0 : ℝ) 1) (p : Circle) (hp : CuspEvent H a t₀ p)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t))
    (D : ℝ → Diagram)
    (hcurve : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a →
      ∀ x, (D t).curve x = planeFamily H a t x)
    (hheight : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a →
      CompatibleHeight (D t) (fun x => perturb H a t x 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v,
      u ∈ Icc (0 : ℝ) 1 → u ∉ criticalTimes H a →
      v ∈ Icc (0 : ℝ) 1 → v ∉ criticalTimes H a →
      u ∈ Ioo (t₀-ε) t₀ → v ∈ Ioo t₀ (t₀+ε) → FreeEquiv (D u) (D v) := by
  obtain ⟨h,r,hr,hpaired⟩ := exists_scaled_original_freeEquiv hH hg h0 h1 t₀ ht p hp
    (hemb t₀ ⟨ht.1.le,ht.2.le⟩)
  obtain ⟨ε,hε,hleft,hright,hisolated⟩ :=
    exists_isolated_window (finite_criticalTimes hH hg h0 h1) ht.1 ht.2
  obtain ⟨rt,hrt,hbound⟩ := CuspEndpointGlobalDiagram.exists_scaled_outside_time_bound h ε hε
  let δ : ℝ := min r rt / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ < r := by dsimp [δ]; linarith [min_le_left r rt]
  have hδt : |δ| < rt := by rw [abs_of_pos hδ]; dsimp [δ]; linarith [min_le_right r rt]
  have htb : |timeScale h * (δ^2*beforeTime)| < ε := by
    simpa only [CuspEndpointPhysical.outsideTime,sub_zero,mul_one] using
      hbound δ hδt 0 (by norm_num) beforeTime (by norm_num [beforeTime])
  have hta : |timeScale h * (δ^2*afterTime)| < ε := by
    simpa only [CuspEndpointPhysical.outsideTime,sub_zero,mul_one] using
      hbound δ hδt 0 (by norm_num) afterTime (by norm_num [afterTime])
  let tb : ℝ := t₀ + timeScale h * (δ^2*beforeTime)
  let ta : ℝ := t₀ + timeScale h * (δ^2*afterTime)
  have htbw : tb ∈ Ioo (t₀-ε) (t₀+ε) := by
    dsimp [tb]; constructor <;> linarith [(abs_lt.mp htb).1,(abs_lt.mp htb).2]
  have htaw : ta ∈ Ioo (t₀-ε) (t₀+ε) := by
    dsimp [ta]; constructor <;> linarith [(abs_lt.mp hta).1,(abs_lt.mp hta).2]
  have hinside : Ioo (t₀-ε) (t₀+ε) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have htbne : tb ≠ t₀ := by
    dsimp [tb]
    have hn : timeScale h * (δ^2*beforeTime) ≠ 0 :=
      mul_ne_zero (timeScale_ne_zero h)
        (mul_ne_zero (pow_ne_zero 2 (ne_of_gt hδ)) (by norm_num [beforeTime]))
    exact fun he => hn (by linarith)
  have htane : ta ≠ t₀ := by
    dsimp [ta]
    have hn : timeScale h * (δ^2*afterTime) ≠ 0 :=
      mul_ne_zero (timeScale_ne_zero h)
        (mul_ne_zero (pow_ne_zero 2 (ne_of_gt hδ)) (by norm_num [afterTime]))
    exact fun he => hn (by linarith)
  have hno (t : ℝ) (ht : t ∈ Ioo (t₀-ε) (t₀+ε)) (hne : t ≠ t₀) :
      t ∉ criticalTimes H a := fun hs => hne (hisolated t ⟨ht.1.le,ht.2.le⟩ hs)
  have hpair : FreeEquiv (D tb) (D ta) := hpaired δ hδ hδr (D tb) (D ta)
    (hcurve tb (hinside htbw) (hno tb htbw htbne))
    (hheight tb (hinside htbw) (hno tb htbw htbne))
    (hcurve ta (hinside htaw) (hno ta htaw htane))
    (hheight ta (hinside htaw) (hno ta htaw htane))
  have hanchors : ∃ l r : ℝ, l ∈ Ioo (t₀-ε) t₀ ∧ r ∈ Ioo t₀ (t₀+ε) ∧
      FreeEquiv (D l) (D r) := by
    rcases timeScale_sign h with hk | hk
    · have hkδ : timeScale h * δ^2 < 0 := mul_neg_of_neg_of_pos hk (by positivity : (0 : ℝ) < δ^2)
      refine ⟨ta,tb,⟨htaw.1,?_⟩,⟨?_,htbw.2⟩,hpair.symm⟩
      · dsimp [ta]; norm_num [afterTime]; nlinarith
      · dsimp [tb]; norm_num [beforeTime]; nlinarith
    · have hkδ : 0 < timeScale h * δ^2 := mul_pos hk (by positivity : (0 : ℝ) < δ^2)
      refine ⟨tb,ta,⟨htbw.1,?_⟩,⟨?_,htaw.2⟩,hpair⟩
      · dsimp [tb]; norm_num [beforeTime]; nlinarith
      · dsimp [ta]; norm_num [afterTime]; nlinarith
  obtain ⟨l,r,hl,hrr,hlr⟩ := hanchors
  refine ⟨ε,hε,?_⟩
  intro u v _ _ _ _ hu hv
  have hleftInside : Ioo (t₀-ε) t₀ ⊆ Icc (0 : ℝ) 1 := by
    intro t ht; exact hinside ⟨ht.1,by linarith [ht.2]⟩
  have hrightInside : Ioo t₀ (t₀+ε) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht; exact hinside ⟨by linarith [ht.1],ht.2⟩
  have hleftNo (t : ℝ) (ht : t ∈ Ioo (t₀-ε) t₀) : t ∉ criticalTimes H a :=
    hno t ⟨ht.1,by linarith [ht.2]⟩ (ne_of_lt ht.2)
  have hrightNo (t : ℝ) (ht : t ∈ Ioo t₀ (t₀+ε)) : t ∉ criticalTimes H a :=
    hno t ⟨by linarith [ht.1],ht.2⟩ (ne_of_gt ht.1)
  exact (freeEquiv_on_eventless_open_interval hH hemb D hcurve hheight
    hleftInside hleftNo hu hl).trans (hlr.trans
      (freeEquiv_on_eventless_open_interval hH hemb D hcurve hheight
        hrightInside hrightNo hrr hv))

end KnotHolonomy.Unknotting.DiagramEquivalence.ActualCuspMove

