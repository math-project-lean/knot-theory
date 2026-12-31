import Pro002Resume.NativeMetricFrameParity

noncomputable section
open Set Function Bundle
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.SignChartTangent (sign sign_mul_self)
open Pro002Resume.SignChartReselection
open Pro002Resume.NativeMetricFrameParity
open scoped Manifold ContDiff Topology BigOperators Matrix MatrixOrder
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Pro002Resume.NativeMetricTransport

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [cOld : ChartedSpace (Model n) M] [hOld : IsManifold (𝓡 n) ∞ M]

theorem signed_extChartAt_target (s : M → Bool) (a : M) :
    let old := (extChartAt (𝓡 n) a).target
    letI := signChartedSpace (E := Model n) s
    (extChartAt (𝓡 n) a).target = (fun x => sign (s a) • x) ⁻¹' old := by
  dsimp only
  simp [extChartAt, OpenPartialHomeomorph.extend,
    signChartedSpace, Pro002Resume.ChartReselection.selectedCharts, selectedChart,
    OpenPartialHomeomorph.trans_target] <;> rfl

theorem signed_extChartAt_symm (s : M → Bool) (a : M) (x : Model n) :
    let old := (extChartAt (𝓡 n) a).symm (sign (s a) • x)
    letI := signChartedSpace (E := Model n) s
    (extChartAt (𝓡 n) a).symm x = old := rfl

theorem chartFrame_sign_transport_at (s : M → Bool) (a : M) (x : Model n)
    (hx : sign (s a) • x ∈ (extChartAt (𝓡 n) a).target) (i : Fin n) :
    let q := (extChartAt (𝓡 n) a).symm (sign (s a) • x)
    let old := chartFrame a (sign (s a) • x) i
    letI := signChartedSpace (E := Model n) s
    letI := @signChartedSpace_isManifold (Model n) M _ _ _ cOld hOld s
    chartFrame a x i = (sign (s q) * sign (s a)) • old := by
  dsimp only
  let c := extChartAt (𝓡 n) a
  let q := c.symm (sign (s a) • x)
  have hq : q ∈ (chartAt (Model n) a).source := by
    simpa only [← extChartAt_source (𝓡 n), q, c] using c.map_target hx
  have hqOld : c q = sign (s a) • x := c.right_inv hx
  have hqOld' : extChartAt (𝓡 n) a q = sign (s a) • x := hqOld
  have hOldFrame : (chartFrame a (extChartAt (𝓡 n) a q) i : Model n) =
      (chartFrame a (sign (s a) • x) i : Model n) :=
    congrArg (fun y : Model n => (chartFrame a y i : Model n)) hqOld'
  have h := chartFrame_sign_transport s a q hq i
  letI := signChartedSpace (E := Model n) s
  letI := @signChartedSpace_isManifold (Model n) M _ _ _ cOld hOld s
  have hqNew : extChartAt (𝓡 n) a q = x := by
    change sign (s a) • (c q) = x
    rw [hqOld, ← mul_smul, sign_mul_self, one_smul]
  rw [hqNew] at h
  change chartFrame a x i = (sign (s q) * sign (s a)) • _
  exact h.trans (congrArg (fun v : Model n => (sign (s q) * sign (s a)) • v) hOldFrame)

theorem bilinear_sign_product_invariant
    (L : Model n →L[ℝ] Model n →L[ℝ] ℝ)
    (u v : Model n) (b c : Bool) :
    L ((sign b * sign c) • u) ((sign b * sign c) • v) = L u v := by
  have hh : (sign b * sign c) * (sign b * sign c) = 1 := by
    calc
      _ = (sign b * sign b) * (sign c * sign c) := by ring
      _ = 1 := by simp
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, hh, one_mul]

/-- The original metric tensor remains smooth after signed reselection.
The nonmeasurable pointwise sign cancels in the two tangent arguments. -/
theorem unchangedTensor_coefficients_smooth (s : M → Bool) (g : SmoothMetric (n := n) M)
    (a : M) (i j : Fin n) :
    let tensor : M → Model n →L[ℝ] Model n →L[ℝ] ℝ :=
      fun q => @SmoothMetric.tensor n M _ cOld g q
    letI := signChartedSpace (E := Model n) s
    ContDiffOn ℝ ∞ (fun x =>
      tensor ((extChartAt (𝓡 n) a).symm x)
        (chartFrame a x i) (chartFrame a x j))
      (extChartAt (𝓡 n) a).target := by
  intro tensor
  let c := extChartAt (𝓡 n) a
  let f := fun x => tensor (c.symm x) (chartFrame a x i) (chartFrame a x j)
  let b := fun x : Model n => sign (s a) • x
  have hf : ContDiffOn ℝ ∞ f c.target := g.coefficients_smooth a i j
  have hb : ContDiff ℝ ∞ b := contDiff_const_smul (sign (s a))
  have hc : ContDiffOn ℝ ∞ (f ∘ b) (b ⁻¹' c.target) :=
    hf.comp hb.contDiffOn (fun _ hx => hx)
  have ht := signed_extChartAt_target (n := n) s a
  have hinv := signed_extChartAt_symm (n := n) s a
  have hframe := chartFrame_sign_transport_at (n := n) s a
  letI := signChartedSpace (E := Model n) s
  letI := @signChartedSpace_isManifold (Model n) M _ _ _ cOld hOld s
  rw [ht]
  apply hc.congr
  intro x hx
  rw [hinv x, hframe x hx i, hframe x hx j]
  exact bilinear_sign_product_invariant _ _ _ _ _

/-- The actual old numerical bilinear tensor, with its smoothness proof
transported to the reselected charts. No alternate metric is substituted. -/
def signTransportMetric (g : SmoothMetric (n := n) M) (s : M → Bool) :
    @SmoothMetric n M _ (signChartedSpace (E := Model n) s) := by
  exact @SmoothMetric.mk n M _ (signChartedSpace (E := Model n) s)
    (fun q => @SmoothMetric.tensor n M _ cOld g q)
    (fun q u v => g.symmetric q u v)
    (fun q v hv => g.positive q v hv)
    (fun a i j => unchangedTensor_coefficients_smooth s g a i j)

theorem signTransportMetric_tensor (g : SmoothMetric (n := n) M) (s : M → Bool)
    (q : M) (v w : Model n) :
    @SmoothMetric.tensor n M _ (signChartedSpace (E := Model n) s)
      (signTransportMetric g s) q v w = g.tensor q v w := rfl

/-- Exact original CFC frame comparison for the constructed transported
metric. This is a numerical equality of the two preferred coordinates. -/
theorem transported_metricFrame (g : SmoothMetric (n := n) M) (s : M → Bool)
    (q : M) (i : Fin n) :
    let old := CovariantSobolev.metricFrame g q i
    let gNew := signTransportMetric g s
    letI := signChartedSpace (E := Model n) s
    letI := @signChartedSpace_isManifold (Model n) M _ _ _ cOld hOld s
    CovariantSobolev.metricFrame gNew q i = old := by
  exact metricFrame_numerical_congr g (signChartedSpace (E := Model n) s)
    (signChartedSpace_isManifold (E := Model n) s) (signTransportMetric g s)
    (fun _ _ _ => rfl) q i

end Pro002Resume.NativeMetricTransport
