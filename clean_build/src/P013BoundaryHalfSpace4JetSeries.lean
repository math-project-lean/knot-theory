import P013BoundaryHalfSpace4CompactJets
import P013BoundaryHalfSpace4JetMap
import P013BoundaryHalfSpace4SeriesDerivative

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Set Filter Function
open scoped Topology ContDiff Classical

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013HalfSpace4

def lowerHalfSpace : Set E := {x | x 0 ≤ 0}

@[simp] theorem mem_lowerHalfSpace (x : E) : x ∈ lowerHalfSpace ↔ x 0 ≤ 0 := Iff.rfl

theorem lowerHalfSpace_closed : IsClosed lowerHalfSpace :=
  isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0) continuous_const

theorem lowerHalfSpace_convex : Convex ℝ lowerHalfSpace := by
  intro x hx y hy a b ha hb _
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)

theorem H_union_lowerHalfSpace : H ∪ lowerHalfSpace = univ := by
  ext x
  simp only [mem_union,mem_H,mem_lowerHalfSpace,mem_univ,iff_true]
  exact le_total 0 (x 0)

theorem H_mem_nhds_of_pos (x : E) (hx : 0 < x 0) : H ∈ 𝓝 x := by
  have hOpen : IsOpen {y : E | 0 < y 0} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0)
  exact Filter.mem_of_superset (hOpen.mem_nhds hx) (fun y hy => (mem_H y).mpr hy.le)

theorem lowerHalfSpace_mem_nhds_of_neg (x : E) (hx : x 0 < 0) : lowerHalfSpace ∈ 𝓝 x := by
  have hOpen : IsOpen {y : E | y 0 < 0} :=
    isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0) continuous_const
  exact Filter.mem_of_superset (hOpen.mem_nhds hx) (fun y hy => (mem_lowerHalfSpace y).mpr hy.le)

theorem normalDilation_maps_lower (b : ℝ) (hb : 0 ≤ b) :
    MapsTo (normalDilation b) lowerHalfSpace H := by
  intro x hx
  rw [mem_H,normalDilation_apply_zero]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hb) hx

def reflectionTerm (a : ℕ → ℝ) (f : E → E) (k n : ℕ) (x : E) : Jet k :=
  a n • dilationJetMap k (2 ^ n) (jet f k (normalDilation (2 ^ n) x))

def negativeJet (a : ℕ → ℝ) (f : E → E) (k : ℕ) (x : E) : Jet k :=
  ∑' n, reflectionTerm a f k n x

def extensionJet (a : ℕ → ℝ) (f : E → E) (k : ℕ) (x : E) : Jet k :=
  if x ∈ H then jet f k x else negativeJet a f k x

def extension (a : ℕ → ℝ) (f : E → E) (x : E) : E :=
  if x ∈ H then f x else ∑' n, a n • f (normalDilation (2 ^ n) x)

theorem reflectionTerm_bound (a : ℕ → ℝ) (f : E → E) (k n : ℕ) (M : ℝ)
    (hM : ∀ z ∈ H, ‖jet f k z‖ ≤ M) (x : E) (hx : x ∈ lowerHalfSpace) :
    ‖reflectionTerm a f k n x‖ ≤ M * (|a n| * (2 ^ n) ^ k) := by
  rw [reflectionTerm,norm_smul,Real.norm_eq_abs]
  have hz := normalDilation_maps_lower (2 ^ n) (by positivity) hx
  calc
    |a n| * ‖dilationJetMap k (2 ^ n) (jet f k (normalDilation (2 ^ n) x))‖ ≤
        |a n| * ((2 ^ n) ^ k * ‖jet f k (normalDilation (2 ^ n) x)‖) :=
      mul_le_mul_of_nonneg_left
        (dilationJetMap_norm_apply_le k (2 ^ n) (one_le_pow₀ (by norm_num)) _)
        (abs_nonneg _)
    _ ≤ |a n| * ((2 ^ n) ^ k * M) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hM _ hz) (by positivity)) (abs_nonneg _)
    _ = M * (|a n| * (2 ^ n) ^ k) := by ring

theorem reflectionTerm_summable (a : ℕ → ℝ) (f : E → E)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f)) (k : ℕ)
    (hSum : Summable fun n => |a n| * (2 ^ n) ^ k) (x : E) (hx : x ∈ lowerHalfSpace) :
    Summable fun n => reflectionTerm a f k n x := by
  obtain ⟨M,_,hM⟩ := exists_jet_bound hf hs k
  exact (hSum.const_smul M).of_norm_bounded (fun n => reflectionTerm_bound a f k n M hM x hx)

theorem negativeJet_continuousOn (a : ℕ → ℝ) (f : E → E)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f)) (k : ℕ)
    (hSum : Summable fun n => |a n| * (2 ^ n) ^ k) :
    ContinuousOn (negativeJet a f k) lowerHalfSpace := by
  obtain ⟨M,_,hM⟩ := exists_jet_bound hf hs k
  have hCont (n : ℕ) : ContinuousOn (reflectionTerm a f k n) lowerHalfSpace :=
    ((dilationJetMap k (2 ^ n)).continuous.comp_continuousOn
      ((jet_continuousOn hf k).comp (normalDilation (2 ^ n)).continuous.continuousOn
        (normalDilation_maps_lower (2 ^ n) (by positivity)))).const_smul (a n)
  exact continuousOn_tsum hCont (hSum.const_smul M)
    (fun n x hx => reflectionTerm_bound a f k n M hM x hx)

theorem reflectionTerm_hasFDerivWithinAt (a : ℕ → ℝ) (f : E → E)
    (hf : ContDiffOn ℝ ∞ f H) (k n : ℕ) (x : E) (hx : x ∈ lowerHalfSpace) :
    HasFDerivWithinAt (reflectionTerm a f k n)
      (reflectionTerm a f (k+1) n x).curryLeft lowerHalfSpace x := by
  have hMaps := normalDilation_maps_lower (2 ^ n) (by positivity)
  have hJet := (jet_hasFDerivWithinAt hf k (hMaps hx)).comp x
    (normalDilation (2 ^ n)).hasFDerivAt.hasFDerivWithinAt hMaps
  have hPre := (dilationJetMap k (2 ^ n)).hasFDerivAt.comp_hasFDerivWithinAt x hJet
  have hScaled := hPre.const_smul (a n)
  apply hScaled.congr_fderiv
  dsimp only [reflectionTerm]
  change a n • (dilationJetMap k (2 ^ n) ∘L
      ((jet f (k+1) (normalDilation (2 ^ n) x)).curryLeft ∘L normalDilation (2 ^ n))) =
    (a n • dilationJetMap (k+1) (2 ^ n) (jet f (k+1) (normalDilation (2 ^ n) x))).curryLeft
  rw [← ContinuousLinearMap.comp_assoc,← dilationJetMap_curryLeft]
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousMultilinearMap.ext
  intro v
  simp

theorem negativeJet_hasFDerivWithinAt (a : ℕ → ℝ) (f : E → E)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f))
    (hSum : ∀ k : ℕ, Summable fun n => |a n| * (2 ^ n) ^ k)
    (k : ℕ) (x : E) (hx : x ∈ lowerHalfSpace) :
    HasFDerivWithinAt (negativeJet a f k) (negativeJet a f (k+1) x).curryLeft lowerHalfSpace x := by
  obtain ⟨M,_,hM⟩ := exists_jet_bound hf hs (k+1)
  have hD := hasFDerivWithinAt_tsum_of_summable_bound lowerHalfSpace lowerHalfSpace_convex
    (reflectionTerm a f k) (fun n y => (reflectionTerm a f (k+1) n y).curryLeft)
    (fun n => M * (|a n| * (2 ^ n) ^ (k+1))) ((hSum (k+1)).const_smul M)
    (fun n y hy => reflectionTerm_hasFDerivWithinAt a f hf k n y hy)
    (fun n y hy => by
      rw [ContinuousMultilinearMap.curryLeft_norm]
      exact reflectionTerm_bound a f (k+1) n M hM y hy)
    (fun y hy => reflectionTerm_summable a f hf hs k (hSum k) y hy) x hx
  apply hD.congr_fderiv
  let curryMap : Jet (k+1) →L[ℝ] (E →L[ℝ] Jet k) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) E).toLinearIsometry.toContinuousLinearMap
  exact (curryMap.map_tsum (reflectionTerm_summable a f hf hs (k+1) (hSum (k+1)) x hx)).symm

theorem negativeJet_boundary (a : ℕ → ℝ) (f : E → E)
    (hSum : ∀ k : ℕ, Summable fun n => |a n| * (2 ^ n) ^ k)
    (hMoment : ∀ k : ℕ, ∑' n, a n * (-(2 : ℝ) ^ n) ^ k = 1)
    (k : ℕ) (x : E) (hx : x 0 = 0) : negativeJet a f k x = jet f k x := by
  simp only [negativeJet,reflectionTerm,normalDilation_fixes_boundary _ x hx]
  exact dilationJet_moments a hSum hMoment k (jet f k x)

theorem extensionJet_eq_H (a : ℕ → ℝ) (f : E → E) (k : ℕ) (x : E) (hx : x ∈ H) :
    extensionJet a f k x = jet f k x := by simp [extensionJet,hx]

theorem extension_eq_H (a : ℕ → ℝ) (f : E → E) (x : E) (hx : x ∈ H) :
    extension a f x = f x := by simp [extension,hx]

theorem extensionJet_eq_lower (a : ℕ → ℝ) (f : E → E)
    (hSum : ∀ k : ℕ, Summable fun n => |a n| * (2 ^ n) ^ k)
    (hMoment : ∀ k : ℕ, ∑' n, a n * (-(2 : ℝ) ^ n) ^ k = 1)
    (k : ℕ) (x : E) (hx : x ∈ lowerHalfSpace) : extensionJet a f k x = negativeJet a f k x := by
  by_cases hxH : x ∈ H
  · rw [extensionJet_eq_H a f k x hxH,
      negativeJet_boundary a f hSum hMoment k x (le_antisymm hx ((mem_H x).mp hxH))]
  · simp [extensionJet,hxH]

theorem extensionJet_continuous (a : ℕ → ℝ) (f : E → E)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f))
    (hSum : ∀ k : ℕ, Summable fun n => |a n| * (2 ^ n) ^ k)
    (hMoment : ∀ k : ℕ, ∑' n, a n * (-(2 : ℝ) ^ n) ^ k = 1) (k : ℕ) :
    Continuous (extensionJet a f k) := by
  have hUpper := (jet_continuousOn hf k).congr (fun x hx => extensionJet_eq_H a f k x hx)
  have hLower := (negativeJet_continuousOn a f hf hs k (hSum k)).congr
    (fun x hx => extensionJet_eq_lower a f hSum hMoment k x hx)
  have hUnion := hUpper.union_of_isClosed hLower H_closed lowerHalfSpace_closed
  rw [H_union_lowerHalfSpace] at hUnion
  exact continuousOn_univ.mp hUnion

theorem extensionJet_hasFDerivAt (a : ℕ → ℝ) (f : E → E)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f))
    (hSum : ∀ k : ℕ, Summable fun n => |a n| * (2 ^ n) ^ k)
    (hMoment : ∀ k : ℕ, ∑' n, a n * (-(2 : ℝ) ^ n) ^ k = 1) (k : ℕ) (x : E) :
    HasFDerivAt (extensionJet a f k) (extensionJet a f (k+1) x).curryLeft x := by
  have hUpper (hx : x ∈ H) :
      HasFDerivWithinAt (extensionJet a f k) (extensionJet a f (k+1) x).curryLeft H x := by
    rw [extensionJet_eq_H a f (k+1) x hx]
    exact (jet_hasFDerivWithinAt hf k hx).congr' (fun y hy => extensionJet_eq_H a f k y hy) hx
  have hLower (hx : x ∈ lowerHalfSpace) :
      HasFDerivWithinAt (extensionJet a f k) (extensionJet a f (k+1) x).curryLeft lowerHalfSpace x := by
    rw [extensionJet_eq_lower a f hSum hMoment (k+1) x hx]
    exact (negativeJet_hasFDerivWithinAt a f hf hs hSum k x hx).congr'
      (fun y hy => extensionJet_eq_lower a f hSum hMoment k y hy) hx
  by_cases hxH : x ∈ H
  · by_cases hxL : x ∈ lowerHalfSpace
    · have hUnion := (hUpper hxH).union (hLower hxL)
      rw [H_union_lowerHalfSpace] at hUnion
      exact hasFDerivWithinAt_univ.mp hUnion
    · exact (hUpper hxH).hasFDerivAt (H_mem_nhds_of_pos x (lt_of_not_ge hxL))
  · have hxNeg : x 0 < 0 := lt_of_not_ge ((mem_H x).not.mp hxH)
    exact (hLower hxNeg.le).hasFDerivAt (lowerHalfSpace_mem_nhds_of_neg x hxNeg)

theorem extensionJet_zero_eq (a : ℕ → ℝ) (f : E → E)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f))
    (hSum : ∀ k : ℕ, Summable fun n => |a n| * (2 ^ n) ^ k) (x : E) :
    (extensionJet a f 0 x).curry0 = extension a f x := by
  by_cases hxH : x ∈ H
  · rw [extensionJet_eq_H a f 0 x hxH,extension_eq_H a f x hxH]
    rfl
  · simp only [extensionJet,extension,if_neg hxH]
    change (∑' n, reflectionTerm a f 0 n x) 0 = ∑' n, a n • f (normalDilation (2 ^ n) x)
    rw [tsum_apply (reflectionTerm_summable a f hf hs 0 (hSum 0) x (le_of_not_ge ((mem_H x).not.mp hxH)))]
    apply tsum_congr
    intro n
    simp [reflectionTerm,dilationJetMap_apply,jet]

theorem extension_hasFTaylorSeries (a : ℕ → ℝ) (f : E → E)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f))
    (hSum : ∀ k : ℕ, Summable fun n => |a n| * (2 ^ n) ^ k)
    (hMoment : ∀ k : ℕ, ∑' n, a n * (-(2 : ℝ) ^ n) ^ k = 1) :
    HasFTaylorSeriesUpToOn ∞ (extension a f) (fun x k => extensionJet a f k x) univ := by
  refine { zero_eq := ?_, fderivWithin := ?_, cont := ?_ }
  · intro x _
    exact extensionJet_zero_eq a f hf hs hSum x
  · intro k _ x _
    exact (extensionJet_hasFDerivAt a f hf hs hSum hMoment k x).hasFDerivWithinAt
  · intro k _
    exact (extensionJet_continuous a f hf hs hSum hMoment k).continuousOn

theorem extension_smooth (a : ℕ → ℝ) (f : E → E)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f))
    (hSum : ∀ k : ℕ, Summable fun n => |a n| * (2 ^ n) ^ k)
    (hMoment : ∀ k : ℕ, ∑' n, a n * (-(2 : ℝ) ^ n) ^ k = 1) :
    ContDiff ℝ ∞ (extension a f) :=
  contDiffOn_univ.mp (extension_hasFTaylorSeries a f hf hs hSum hMoment).contDiffOn

def seeleyExtension (f : E → E) : E → E :=
  extension KnotHolonomy.Geometry.HalfSpace2ExtensionCoefficients.coefficient f

theorem seeleyExtension_smooth (f : E → E) (hf : ContDiffOn ℝ ∞ f H)
    (hs : IsCompact (relativeSupport f)) : ContDiff ℝ ∞ (seeleyExtension f) :=
  extension_smooth _ f hf hs
    KnotHolonomy.Geometry.HalfSpace2ExtensionCoefficients.coefficient_weighted_summable
    KnotHolonomy.Geometry.HalfSpace2ExtensionCoefficients.coefficient_negative_moment

theorem seeleyExtension_eq_H (f : E → E) : EqOn (seeleyExtension f) f H :=
  fun x hx => extension_eq_H _ f x hx

theorem exists_global_smooth_extension_on_halfSpace (f : E → E)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f)) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ EqOn F f H :=
  ⟨seeleyExtension f, seeleyExtension_smooth f hf hs, seeleyExtension_eq_H f⟩

#print axioms exists_global_smooth_extension_on_halfSpace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013HalfSpace4
