import P037MetricNative
import P037FiniteDeckSmooth
import P037GlobalSignedCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037GlobalMetric
open P037NativeAtlas P037MetricGluing P037OriginalFlat

universe u v w
variable {M : Type u} [TopologicalSpace M]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type u}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (cover : ∀ p : M, ∃ i, p ∈ (C i).source)
  (g : NativeMetricData (ofDiffeomorphicCover I C cover))

theorem native_covariance (i j : ι) (z : NativeE m)
    (hz : z ∈ (overlap I C i j).source) (v w : NativeE m) :
    g.tensor j (overlap I C i j z)
      (fderiv ℝ (overlap I C i j) z v) (fderiv ℝ (overlap I C i j) z w) = g.tensor i z v w := by
  have h := g.arrow_covariant (i,j) z hz v w
  change g.tensor j (overlap I C i j z)
    ((overlapDerivative I C i j z).toContinuousLinearMap v)
    ((overlapDerivative I C i j z).toContinuousLinearMap w) = _ at h
  rw [overlapDerivative_eq I C i j z hz,
    fderivWithin_of_isOpen (overlap I C i j).open_source hz] at h
  exact h

/-- The coordinate metric defines its actual tangent tensor. The choice of
chart disappears in `tangentTensor_chart`, by the proved overlap law. -/
def tangentTensor (p : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  let i := Classical.choose (cover p)
  (g.tensor i (C i p)).bilinearComp (mfderiv I 𝓘(ℝ,NativeE m) (C i) p)
    (mfderiv I 𝓘(ℝ,NativeE m) (C i) p)

theorem tangentTensor_chart (i : ι) (z : NativeE m) (hz : z ∈ (C i).target)
    (v w : NativeE m) :
    chartTensor I (tangentTensor I C cover g) (C i) z v w = g.tensor i z v w := by
  let p := (C i).symm z
  let j := Classical.choose (cover p)
  have hj : p ∈ (C j).source := Classical.choose_spec (cover p)
  have hsource : z ∈ (overlap I C i j).source := ⟨hz,hj⟩
  have hd : fderiv ℝ (overlap I C i j) z =
      (mfderiv I 𝓘(ℝ,NativeE m) (C j) p).comp
        (mfderiv 𝓘(ℝ,NativeE m) I (C i).symm z) := by
    have hc := mfderiv_comp z ((C j).mdifferentiableAt (by simp) hj)
      ((C i).symm.mdifferentiableAt (by simp) hz)
    change (mfderiv 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) (overlap I C i j) z :
      NativeE m →L[ℝ] NativeE m) = _ at hc
    rw [mfderiv_eq_fderiv] at hc
    exact hc
  have hc := native_covariance I C cover g i j z hsource v w
  rw [hd] at hc
  exact hc

theorem tangentTensor_at_chart (i : ι) (p : M) (hp : p ∈ (C i).source) (v w : E) :
    tangentTensor I C cover g p v w = g.tensor i (C i p)
      (mfderiv I 𝓘(ℝ,NativeE m) (C i) p v)
      (mfderiv I 𝓘(ℝ,NativeE m) (C i) p w) := by
  have h := tangentTensor_chart I C cover g i (C i p) ((C i).map_source hp)
    (mfderiv I 𝓘(ℝ,NativeE m) (C i) p v) (mfderiv I 𝓘(ℝ,NativeE m) (C i) p w)
  erw [chartTensor_apply,(C i).left_inv hp,
    partial_right_tangent 𝓘(ℝ,NativeE m) I (C i).symm p hp v,
    partial_right_tangent 𝓘(ℝ,NativeE m) I (C i).symm p hp w] at h
  exact h

theorem tangent_isometry_coordinates (F : Diffeomorph I I M M ∞)
    (hF : ∀ p v w, tangentTensor I C cover g (F p)
      (mfderiv I I F p v) (mfderiv I I F p w) = tangentTensor I C cover g p v w)
    (i j : ι) (z : NativeE m)
    (hz : z ∈ (((C i).symm.trans F.toPartialDiffeomorph).trans (C j)).source)
    (v w : NativeE m) :
    g.tensor j (((C i).symm.trans F.toPartialDiffeomorph).trans (C j) z)
      (fderiv ℝ (((C i).symm.trans F.toPartialDiffeomorph).trans (C j)) z v)
      (fderiv ℝ (((C i).symm.trans F.toPartialDiffeomorph).trans (C j)) z w) =
      g.tensor i z v w := by
  let G := ((C i).symm.trans F.toPartialDiffeomorph).trans (C j)
  rw [← tangentTensor_chart I C cover g j (G z) ((C j).map_source hz.2) _ _,
    ← tangentTensor_chart I C cover g i z hz.1.1 v w]
  exact chartTensor_cross I I F.toPartialDiffeomorph (C i) (C j)
    (tangentTensor I C cover g) (tangentTensor I C cover g) (fun p _ => hF p) z hz v w

section Iterates
variable (f : M → M) (hf : ContMDiff I I ∞ f)
  (metric : M → E →L[ℝ] E →L[ℝ] ℝ)
  (hmetric : ∀ p v w, metric (f p) (mfderiv I I f p v) (mfderiv I I f p w) = metric p v w)

include hf in
theorem smooth_iterate (r : ℕ) : ContMDiff I I ∞ f^[r] := by
  induction r with
  | zero => exact contMDiff_id
  | succ r ih =>
    have he : f^[r+1] = f ∘ f^[r] := Function.iterate_succ' f r
    rw [he]
    exact hf.comp ih

include hf hmetric in
theorem metric_iterate (r : ℕ) (p : M) (v w : E) :
    metric (f^[r] p) (mfderiv I I f^[r] p v) (mfderiv I I f^[r] p w) = metric p v w := by
  induction r with
  | zero =>
    change metric p (mfderiv I I id p v) (mfderiv I I id p w) = _
    rw [mfderiv_id]
    rfl
  | succ r ih =>
    rw [Function.iterate_succ',mfderiv_comp p ((hf _).mdifferentiableAt (by simp))
      (((smooth_iterate I f hf r) p).mdifferentiableAt (by simp))]
    exact (hmetric (f^[r] p) (mfderiv I I f^[r] p v) (mfderiv I I f^[r] p w)).trans ih
end Iterates

section PostedPieces
variable {M₀ E₀ H₀ : Type*} [TopologicalSpace M₀]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [TopologicalSpace H₀] [ChartedSpace H₀ M₀]
  (I₀ : ModelWithCorners ℝ E₀ H₀)

theorem chartTensor_inverse_readback
    (metric : M₀ → E₀ →L[ℝ] E₀ →L[ℝ] ℝ)
    (c : PartialDiffeomorph I₀ 𝓘(ℝ,NativeE m) M₀ (NativeE m) ∞)
    (p : M₀) (hp : p ∈ c.source) (v w : E₀) :
    chartTensor I₀ metric c (c p)
      (mfderiv I₀ 𝓘(ℝ,NativeE m) c p v)
      (mfderiv I₀ 𝓘(ℝ,NativeE m) c p w) = metric p v w := by
  erw [chartTensor_apply,c.left_inv hp,
    partial_right_tangent 𝓘(ℝ,NativeE m) I₀ c.symm p hp v,
    partial_right_tangent 𝓘(ℝ,NativeE m) I₀ c.symm p hp w]

/-- Actual local metric readback along a genuine full-source posting.
Only the literal coordinate identity of that posting is used. -/
theorem posting_metric_readback
    (P : PartialDiffeomorph I₀ I M₀ M ∞) (hP : P.source = univ)
    (metric : M₀ → E₀ →L[ℝ] E₀ →L[ℝ] ℝ)
    (c : PartialDiffeomorph I₀ 𝓘(ℝ,NativeE m) M₀ (NativeE m) ∞)
    (i : ι)
    (hsource : ∀ p ∈ c.source, P p ∈ (C i).source)
    (hvalue : ∀ p ∈ c.source, C i (P p) = c p)
    (hmetric : ∀ z v w, g.tensor i z v w = chartTensor I₀ metric c z v w)
    (p : M₀) (hp : p ∈ c.source) (v w : E₀) :
    tangentTensor I C cover g (P p) (mfderiv I₀ I P p v) (mfderiv I₀ I P p w) =
      metric p v w := by
  have hpP : p ∈ P.source := by rw [hP];trivial
  have heq : ((C i) ∘ P) =ᶠ[𝓝 p] c := by
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    exact hvalue q hq
  have hd := heq.mfderiv_eq (I := I₀) (I' := 𝓘(ℝ,NativeE m))
  rw [mfderiv_comp p ((C i).mdifferentiableAt (by simp) (hsource p hp))
    (P.mdifferentiableAt (by simp) hpP)] at hd
  have hs (a : E₀) : mfderiv I 𝓘(ℝ,NativeE m) (C i) (P p) (mfderiv I₀ I P p a) =
      mfderiv I₀ 𝓘(ℝ,NativeE m) c p a := congrArg (fun D => D a) hd
  erw [tangentTensor_at_chart I C cover g i (P p) (hsource p hp),
    hvalue p hp,hs v,hs w,hmetric]
  exact chartTensor_inverse_readback I₀ metric c p hp v w

/-- A full-source genuine posting transports the original piece isometry
to every actual ambient tangent vector. -/
theorem isometry_on_posting
    (P : PartialDiffeomorph I₀ I M₀ M ∞) (hP : P.source = univ)
    (metric₀ : M₀ → E₀ →L[ℝ] E₀ →L[ℝ] ℝ)
    (metric : M → E →L[ℝ] E →L[ℝ] ℝ)
    (readback : ∀ (p : M₀) (v w : E₀), metric (P p) (mfderiv I₀ I P p v) (mfderiv I₀ I P p w) = metric₀ p v w)
    (F : M → M) (hF : ContMDiff I I ∞ F)
    (f : M₀ → M₀) (hf : ContMDiff I₀ I₀ ∞ f)
    (commutes : ∀ p, F (P p) = P (f p))
    (preserves : ∀ (p : M₀) (v w : E₀), metric₀ (f p)
      (mfderiv I₀ I₀ f p v) (mfderiv I₀ I₀ f p w) = metric₀ p v w)
    (p : M₀) (v w : E) :
    metric (F (P p)) (mfderiv I I F (P p) v) (mfderiv I I F (P p) w) = metric (P p) v w := by
  have hp : p ∈ P.source := by rw [hP];trivial
  have hfp : f p ∈ P.source := by rw [hP];trivial
  let a : E₀ := mfderiv I I₀ P.symm (P p) v
  let b : E₀ := mfderiv I I₀ P.symm (P p) w
  have ha : mfderiv I₀ I P p a = v := by
    have h := partial_right_tangent I₀ I P (P p) (P.map_source hp) v
    erw [P.left_inv hp] at h
    exact h
  have hb : mfderiv I₀ I P p b = w := by
    have h := partial_right_tangent I₀ I P (P p) (P.map_source hp) w
    erw [P.left_inv hp] at h
    exact h
  have heq : F ∘ P =ᶠ[𝓝 p] P ∘ f := Filter.Eventually.of_forall commutes
  have hd := heq.mfderiv_eq (I := I₀) (I' := I)
  change (mfderiv I₀ I (F ∘ P) p : E₀ →L[ℝ] E) = mfderiv I₀ I (P ∘ f) p at hd
  rw [mfderiv_comp p ((hF _).mdifferentiableAt (by simp))
      (P.mdifferentiableAt (by simp) hp),
    mfderiv_comp p (P.mdifferentiableAt (by simp) hfp)
      ((hf p).mdifferentiableAt (by simp))] at hd
  have hdv : mfderiv I I F (P p) v =
      mfderiv I₀ I P (f p) (mfderiv I₀ I₀ f p a) := by
    rw [← ha]
    exact congrArg (fun D => D a) hd
  have hdw : mfderiv I I F (P p) w =
      mfderiv I₀ I P (f p) (mfderiv I₀ I₀ f p b) := by
    rw [← hb]
    exact congrArg (fun D => D b) hd
  erw [commutes p,hdv,hdw,readback,preserves,← readback p a b,ha,hb]
end PostedPieces

#print axioms tangentTensor_chart
#print axioms tangentTensor_at_chart
#print axioms tangent_isometry_coordinates
#print axioms metric_iterate
#print axioms posting_metric_readback
#print axioms isometry_on_posting
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037GlobalMetric
