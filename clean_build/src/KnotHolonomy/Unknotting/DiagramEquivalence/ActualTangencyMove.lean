import KnotHolonomy.Unknotting.DiagramEquivalence.TangencyFreezingExistence
import KnotHolonomy.Unknotting.DiagramEquivalence.ActualEventWindowBridge

/-!
# Actual RII bridges for the original generic embedded movie

Actual generic normal coordinates, buffered normalization and actual relative
freezing construct the RII endpoint attachment. No normal form, normalized
movie, raw freezing, local attachment, or FreeEquiv is an input. Signed
quadratic-time endpoint pairs give arbitrarily close chronological anchors;
the actual finite critical-time set then supplies the punctured bridge.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.ActualTangencyMove
open PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness
  TangencyBranchNormalForm TangencyMoveLocalization CommonTangencyCoordinates
  TangencyNormalizedMotion Reidemeister

/-- Actual generic RII geometry constructs all common/normalized/freezing
data and connects every sufficiently small original signed-time pair. -/
theorem exists_scaled_original_freeEquiv {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 2)
    (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t)) :
    ∃ R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1),
      ∃ r : ℝ, 0 < r ∧ ∀ d, 0 < d → d < r → ∀ Qb Qa : Diagram,
        (∀ z, Qb.curve z = planeFamily H a (x.1+R.scale*d^2*beforeTime) z) →
        CompatibleHeight Qb (fun z => perturb H a (x.1+R.scale*d^2*beforeTime) z 2) →
        (∀ z, Qa.curve z = planeFamily H a (x.1+R.scale*d^2*afterTime) z) →
        CompatibleHeight Qa (fun z => perturb H a (x.1+R.scale*d^2*afterTime) z 2) → FreeEquiv Qb Qa := by
  obtain ⟨R,C,rf,hrf,hfreezing⟩ := TangencyFreezingExistence.generic_rii_freezing hH hg x hx hz
  obtain ⟨ra,hra,hassembly⟩ := TangencyFrozenAttachment.exists_freeEquiv_of_freezing hH hg x hx hz hemb R C
  refine ⟨R,min rf ra,lt_min hrf hra,?_⟩
  intro d hd hsmall Qb Qa hQb hhQb hQa hhQa
  obtain ⟨⟨N⟩,hraw⟩ := hfreezing d hd (hsmall.trans_le (min_le_left _ _))
  obtain ⟨F⟩ := hraw N
  exact hassembly d hd (hsmall.trans_le (min_le_right _ _)) N F Qb Qa hQb hhQb hQa hhQa

private theorem scaled_time_abs_lt (κ d τ ε : ℝ) (hd : 0 < d) (hd1 : d < 1)
    (hsmall : d*(|κ|+1) < ε) (hτ : |τ| ≤ 1/4) : |κ*d^2*τ| < ε := by
  have hd2 : d^2 ≤ d := by nlinarith
  have hb : |κ*d^2*τ| ≤ |κ| * d^2/4 := by
    calc |κ*d^2*τ| = |κ| * d^2*|τ| := by simp only [abs_mul,abs_pow,sq_abs]
         _ ≤ |κ| * d^2*(1/4) := mul_le_mul_of_nonneg_left hτ (by positivity)
         _ = |κ| * d^2/4 := by ring
  apply hb.trans_lt
  have hh := mul_le_mul_of_nonneg_left hd2 (abs_nonneg κ)
  nlinarith [abs_nonneg κ]

/-- The exact actual RII punctured-neighborhood obligation consumed by finite
movie assembly. All anchors and their equivalence are constructed from the
actual generic event; no supplied local/freezing/completeness certificate
remains among these inputs. Both signs of the physical time scale are handled. -/
theorem exists_punctured_freeEquiv {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    (x : AngleConfig 2) (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t))
    (Q : ℝ → Diagram)
    (hcurve : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a →
      ∀ z, (Q t).curve z = planeFamily H a t z)
    (hheight : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a →
      CompatibleHeight (Q t) (fun z => perturb H a t z 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v,
      u ∈ Icc (0 : ℝ) 1 → u ∉ criticalTimes H a →
      v ∈ Icc (0 : ℝ) 1 → v ∉ criticalTimes H a →
      u ∈ Ioo (x.1-ε) x.1 → v ∈ Ioo x.1 (x.1+ε) → FreeEquiv (Q u) (Q v) := by
  obtain ⟨R,r,hr,hpaired⟩ := exists_scaled_original_freeEquiv hH hg x hx hz hemb
  apply ActualEventWindowBridge.exists_punctured_freeEquiv_of_arbitrarily_close_anchors
    hH hg h0 h1 x.1 hx.1 hemb Q hcurve hheight
  intro ε hε
  obtain ⟨η,hη,hleft,hright,hisolated⟩ := ActualEventWindowBridge.exists_isolated_window
    (finite_criticalTimes hH hg h0 h1) hx.1.1 hx.1.2
  have hcoeff : 0 < |R.scale|+1 := by positivity
  have hquot : 0 < min ε η/(|R.scale|+1) := div_pos (lt_min hε hη) hcoeff
  let d : ℝ := min r (min 1 (min ε η/(|R.scale|+1)))/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdr : d < r := by dsimp [d]; linarith [min_le_left r (min 1 (min ε η/(|R.scale|+1)))]
  have hd1 : d < 1 := by
    dsimp [d]
    linarith [min_le_right r (min 1 (min ε η/(|R.scale|+1))),min_le_left 1 (min ε η/(|R.scale|+1))]
  have hdsmall : d*(|R.scale|+1) < min ε η := (lt_div_iff₀ hcoeff).mp (by
    dsimp [d]
    linarith [min_le_right r (min 1 (min ε η/(|R.scale|+1))),min_le_right 1 (min ε η/(|R.scale|+1))])
  have htb := scaled_time_abs_lt R.scale d beforeTime (min ε η) hd hd1 hdsmall (by norm_num [beforeTime])
  have hta := scaled_time_abs_lt R.scale d afterTime (min ε η) hd hd1 hdsmall (by norm_num [afterTime])
  let tb : ℝ := x.1+R.scale*d^2*beforeTime
  let ta : ℝ := x.1+R.scale*d^2*afterTime
  have hwindow (τ : ℝ) (hτ : |R.scale*d^2*τ| < min ε η) :
      x.1+R.scale*d^2*τ ∈ Ioo (x.1-η) (x.1+η) := by
    have ht := abs_lt.mp (hτ.trans_le (min_le_right _ _))
    constructor <;> linarith [ht.1,ht.2]
  have htbw : tb ∈ Ioo (x.1-η) (x.1+η) := hwindow beforeTime htb
  have htaw : ta ∈ Ioo (x.1-η) (x.1+η) := hwindow afterTime hta
  have hinside : Ioo (x.1-η) (x.1+η) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have htbne : tb ≠ x.1 := by
    dsimp [tb]
    have hn : R.scale*d^2*beforeTime ≠ 0 :=
      mul_ne_zero (mul_ne_zero R.scale_ne_zero (pow_ne_zero 2 hd.ne')) (by norm_num [beforeTime])
    exact fun he => hn (by linarith)
  have htane : ta ≠ x.1 := by
    dsimp [ta]
    have hn : R.scale*d^2*afterTime ≠ 0 :=
      mul_ne_zero (mul_ne_zero R.scale_ne_zero (pow_ne_zero 2 hd.ne')) (by norm_num [afterTime])
    exact fun he => hn (by linarith)
  have hno (t : ℝ) (ht : t ∈ Ioo (x.1-η) (x.1+η)) (hne : t ≠ x.1) :
      t ∉ criticalTimes H a := fun hs => hne (hisolated t ⟨ht.1.le,ht.2.le⟩ hs)
  have hpair : FreeEquiv (Q tb) (Q ta) := hpaired d hd hdr (Q tb) (Q ta)
    (hcurve tb (hinside htbw) (hno tb htbw htbne))
    (hheight tb (hinside htbw) (hno tb htbw htbne))
    (hcurve ta (hinside htaw) (hno ta htaw htane))
    (hheight ta (hinside htaw) (hno ta htaw htane))
  have hεb : tb ∈ Ioo (x.1-ε) (x.1+ε) := by
    have hh := abs_lt.mp (htb.trans_le (min_le_left _ _))
    dsimp [tb]; constructor <;> linarith [hh.1,hh.2]
  have hεa : ta ∈ Ioo (x.1-ε) (x.1+ε) := by
    have hh := abs_lt.mp (hta.trans_le (min_le_left _ _))
    dsimp [ta]; constructor <;> linarith [hh.1,hh.2]
  rcases lt_or_gt_of_ne R.scale_ne_zero with hk | hk
  · have hkδ : R.scale*d^2 < 0 := mul_neg_of_neg_of_pos hk (by positivity : (0 : ℝ) < d^2)
    refine ⟨ta,tb,⟨hεa.1,?_⟩,⟨?_,hεb.2⟩,hpair.symm⟩
    · dsimp [ta]; norm_num [afterTime]; nlinarith
    · dsimp [tb]; norm_num [beforeTime]; nlinarith
  · have hkδ : 0 < R.scale*d^2 := mul_pos hk (by positivity : (0 : ℝ) < d^2)
    refine ⟨tb,ta,⟨hεb.1,?_⟩,⟨?_,hεa.2⟩,hpair⟩
    · dsimp [tb]; norm_num [beforeTime]; nlinarith
    · dsimp [ta]; norm_num [afterTime]; nlinarith

end KnotHolonomy.Unknotting.DiagramEquivalence.ActualTangencyMove

