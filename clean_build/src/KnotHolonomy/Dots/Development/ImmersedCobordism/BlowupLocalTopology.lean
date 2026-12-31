import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupLocalCoordinates

/-! # Actual local charts and closed-subset topology of the local blow-up -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def localBlowupSphere (x : LocalBlowup) : BlowupSphere := x.val.2

theorem localBlowupSphere_continuous : Continuous localBlowupSphere :=
  continuous_snd.comp continuous_subtype_val

theorem localBlowdown_continuous : Continuous localBlowdown :=
  continuous_fst.comp continuous_subtype_val

/-- The defining relation is actually closed in C²×S². -/
theorem localBlowupSet_isClosed : IsClosed localBlowupSet := by
  have ht : Continuous (fun w : (ℂ × ℂ) × BlowupSphere => (blowupHeight w.2 : ℂ)) :=
    Complex.ofRealCLM.continuous.comp (blowupHeight_continuous.comp continuous_snd)
  have hb : Continuous (fun w : (ℂ × ℂ) × BlowupSphere => blowupComplex w.2) :=
    blowupComplex_continuous.comp continuous_snd
  have hu : Continuous (fun w : (ℂ × ℂ) × BlowupSphere => w.1.1) := continuous_fst.comp continuous_fst
  have hv : Continuous (fun w : (ℂ × ℂ) × BlowupSphere => w.1.2) := continuous_snd.comp continuous_fst
  have heq : localBlowupSet =
      {w | (1 - (blowupHeight w.2 : ℂ)) * w.1.1 = star (blowupComplex w.2) * w.1.2} ∩
      {w | (1 + (blowupHeight w.2 : ℂ)) * w.1.2 = blowupComplex w.2 * w.1.1} := by
    ext w
    exact localBlowup_mem_iff w
  rw [heq]
  exact (isClosed_eq ((continuous_const.sub ht).mul hu) (hb.star.mul hv)).inter
    (isClosed_eq ((continuous_const.add ht).mul hv) (hb.mul hu))

/-- Properness follows from the actual closed subset and the compact sphere factor. -/
theorem localBlowdown_isProperMap : IsProperMap localBlowdown :=
  isProperMap_fst_of_compactSpace.comp localBlowupSet_isClosed.isProperMap_subtypeVal

theorem northBlowupFrom_continuous : Continuous northBlowupFrom :=
  ((continuous_snd.prodMk (continuous_snd.mul continuous_fst)).prodMk
    (northSphere_continuous.comp continuous_fst)).subtype_mk _

theorem southBlowupFrom_continuous : Continuous southBlowupFrom :=
  (((continuous_fst.mul continuous_snd).prodMk continuous_snd).prodMk
    (southSphere_continuous.comp continuous_fst)).subtype_mk _

theorem northBlowupTo_continuousOn :
    ContinuousOn northBlowupTo {x : LocalBlowup | blowupHeight x.val.2 ≠ -1} :=
  (northSlope_continuousOn.comp localBlowupSphere_continuous.continuousOn (fun _ hx => hx)).prodMk
    (continuous_fst.comp localBlowdown_continuous).continuousOn

theorem southBlowupTo_continuousOn :
    ContinuousOn southBlowupTo {x : LocalBlowup | blowupHeight x.val.2 ≠ 1} :=
  (southSlope_continuousOn.comp localBlowupSphere_continuous.continuousOn (fun _ hx => hx)).prodMk
    (continuous_snd.comp localBlowdown_continuous).continuousOn

/-- First actual real-four-dimensional chart on the inherited closed-subset topology. -/
def northBlowupChart : OpenPartialHomeomorph LocalBlowup (ℂ × ℂ) where
  toFun := northBlowupTo
  invFun := northBlowupFrom
  source := {x | blowupHeight x.val.2 ≠ -1}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' v _ := northSphere_height_ne_neg_one v.1
  left_inv' x hx := northBlowupFrom_to x hx
  right_inv' v _ := northBlowupTo_from v
  open_source := isOpen_ne.preimage (blowupHeight_continuous.comp localBlowupSphere_continuous)
  open_target := isOpen_univ
  continuousOn_toFun := northBlowupTo_continuousOn
  continuousOn_invFun := northBlowupFrom_continuous.continuousOn

/-- Second chart, with the explicitly checked minus-imaginary sphere formula. -/
def southBlowupChart : OpenPartialHomeomorph LocalBlowup (ℂ × ℂ) where
  toFun := southBlowupTo
  invFun := southBlowupFrom
  source := {x | blowupHeight x.val.2 ≠ 1}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' v _ := southSphere_height_ne_one v.1
  left_inv' x hx := southBlowupFrom_to x hx
  right_inv' v _ := southBlowupTo_from v
  open_source := isOpen_ne.preimage (blowupHeight_continuous.comp localBlowupSphere_continuous)
  open_target := isOpen_univ
  continuousOn_toFun := southBlowupTo_continuousOn
  continuousOn_invFun := southBlowupFrom_continuous.continuousOn

theorem localBlowupCharts_cover (x : LocalBlowup) :
    x ∈ northBlowupChart.source ∨ x ∈ southBlowupChart.source :=
  blowupSphereCharts_cover x.val.2

end KnotHolonomy.Dots.Development.ImmersedCobordism
