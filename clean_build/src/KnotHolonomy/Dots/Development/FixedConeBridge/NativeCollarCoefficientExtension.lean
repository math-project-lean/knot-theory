import KnotHolonomy.Dots.Development.ReferenceConnection.GlobalForm

/-!
# Actual global smooth extensions of native collar coefficients

A coefficient smooth on the genuine punctured tube is multiplied by the
existing radial cutoff and extended by zero.  The existing closed cutoff
region gives zero neighborhoods at the tube edge.  On the strictly smaller
inner tube this global smooth function has exactly the original coefficient
germ.  No compactness of the support near the omitted knot is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open ReferenceConnection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Literal radial-cutoff extension of a coefficient on the actual complement. -/
def nativeCollarCoefficientExtension (K : Representative) (f : Complement K → V) :
    Complement K → V := by
  classical
  exact fun p => if p ∈ puncturedTube K then radialCutoff K (tubeInverse K p).2 • f p else 0

theorem nativeCollarCoefficientExtension_eq_tube (K : Representative)
    (f : Complement K → V) {p : Complement K} (hp : p ∈ puncturedTube K) :
    nativeCollarCoefficientExtension K f p = radialCutoff K (tubeInverse K p).2 • f p := by
  simp only [nativeCollarCoefficientExtension, hp, ↓reduceIte]

theorem nativeCollarCoefficientExtension_zero_outside_cutoff (K : Representative)
    (f : Complement K → V) {p : Complement K} (hp : p ∉ cutoffRegion K) :
    nativeCollarCoefficientExtension K f p = 0 := by
  by_cases ht : p ∈ puncturedTube K
  · rw [nativeCollarCoefficientExtension_eq_tube K f ht,
      radialCutoff_tubeInverse_eq_zero K ht hp, zero_smul]
  · simp only [nativeCollarCoefficientExtension, ht, ↓reduceIte]

theorem nativeCollarCoefficientExtension_tsupport (K : Representative)
    (f : Complement K → V) :
    tsupport (nativeCollarCoefficientExtension K f) ⊆ cutoffRegion K := by
  apply closure_minimal _ (cutoffRegion_isClosed K)
  intro p hp
  by_contra hn
  exact hp (nativeCollarCoefficientExtension_zero_outside_cutoff K f hn)

/-- Genuine global smoothness follows from local smoothness and the existing
closed cutoff margin, including across the actual outer tube boundary. -/
theorem nativeCollarCoefficientExtension_contMDiff (K : Representative)
    (f : Complement K → V)
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ,V) ∞ f (puncturedTube K)) :
    ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (nativeCollarCoefficientExtension K f) := by
  have hrad : ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞
      (fun x : Source => radialCutoff K x.2) :=
    (radialCutoff_contDiff K).contMDiff.comp contMDiff_snd
  intro p
  by_cases hp : p ∈ puncturedTube K
  · have hn := (puncturedTube_isOpen K).mem_nhds hp
    have hi := (tubeInverse_contMDiffOn K p hp).contMDiffAt hn
    have hr := hrad.contMDiffAt.comp p hi
    have hloc := hr.smul ((hf p hp).contMDiffAt hn)
    apply hloc.congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    rw [nativeCollarCoefficientExtension_eq_tube K f hy]
    rfl
  · have hc : p ∉ cutoffRegion K := fun h => hp (cutoffRegion_subset_puncturedTube K h)
    have hn := (cutoffRegion_isClosed K).isOpen_compl.mem_nhds hc
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    rw [nativeCollarCoefficientExtension_zero_outside_cutoff K f hy]

/-- Pointwise equality on the closed inner radius. -/
theorem nativeCollarCoefficientExtension_near (K : Representative)
    (f : Complement K → V) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ ≤ innerRadius K) :
    nativeCollarCoefficientExtension K f p = f p := by
  rw [nativeCollarCoefficientExtension_eq_tube K f hp,
    radialCutoff_eq_one K hr, one_smul]

/-- The original coefficient and the global smooth extension have the same
actual germ at every point strictly inside the inner tube. -/
theorem nativeCollarCoefficientExtension_germ (K : Representative)
    (f : Complement K → V) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ < innerRadius K) :
    nativeCollarCoefficientExtension K f =ᶠ[𝓝 p] f := by
  have hn := (puncturedTube_isOpen K).mem_nhds hp
  have hi := ((tubeInverse_contMDiffOn K p hp).contMDiffAt hn).continuousAt
  have hc : ContinuousAt (fun y : Complement K => ‖(tubeInverse K y).2‖) p :=
    hi.snd.norm
  have hrad : ∀ᶠ y in 𝓝 p, ‖(tubeInverse K y).2‖ < innerRadius K :=
    hc.eventually (gt_mem_nhds hr)
  filter_upwards [hn, hrad] with y hy hyr
  exact nativeCollarCoefficientExtension_near K f hy hyr.le

end KnotHolonomy.Dots.Development.FixedConeBridge
