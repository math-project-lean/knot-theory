import Pro002Resume.NativeMetricTransport
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout

noncomputable section
open Set Function Bundle
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open Pro002Resume.SignChartTangent (sign sign_mul_self)
open Pro002Resume.SignChartReselection
open Pro002Resume.NativeMetricTransport
open scoped Manifold ContDiff Topology BigOperators Matrix MatrixOrder
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Pro002Resume.NativeTensorTransport

variable {n p : ℕ} {M : Type*} [TopologicalSpace M]
  [cOld : ChartedSpace (Model n) M] [hOld : IsManifold (𝓡 n) ∞ M]
  {V : M → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]

/-- Covariant tensors transported by the central tangent sign. Their
numerical coefficients acquire one sign for every covariant slot. -/
def signedTensor (s : M → Bool) (T : CovariantSobolev.Tensor (n := n) (V := V) p) :
    @CovariantSobolev.Tensor n M _ (signChartedSpace (E := Model n) s) V _ _ p :=
  fun q => (sign (s q)) ^ p • T q

theorem sign_tensor_frame_cancel {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (v : Fin p → Model n) (a b : Bool) :
    ((sign a) ^ p • T) (fun j => (sign a * sign b) • v j) = (sign b) ^ p • T v := by
  rw [ContinuousMultilinearMap.smul_apply, T.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_smul, mul_pow, ← mul_assoc, ← mul_pow, sign_mul_self, one_pow, one_mul]

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- Original native SmoothTensor transports for arbitrary selectors. This
does not assert measurability of the transported preferred readout. -/
theorem signedTensor_smooth (s : M → Bool)
    (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    (hT : CovariantSobolev.SmoothTensor F T) :
    let Tnew := signedTensor s T
    letI := signChartedSpace (E := Model n) s
    CovariantSobolev.SmoothTensor F Tnew := by
  dsimp only
  intro a index
  let c := extChartAt (𝓡 n) a
  let t := trivializationAt F V a
  let f := fun z => (t ⟨c.symm z, T (c.symm z) (fun j => chartFrame a z (index j))⟩).2
  let d := c.target ∩ c.symm ⁻¹' t.baseSet
  let b := fun z : Model n => sign (s a) • z
  have hf : ContDiffOn ℝ ∞ f d := hT a index
  have hb : ContDiff ℝ ∞ b := contDiff_const_smul (sign (s a))
  have hc : ContDiffOn ℝ ∞ (fun z => (sign (s a)) ^ p • f (b z)) (b ⁻¹' d) :=
    ContDiffOn.const_smul _ (hf.comp hb.contDiffOn (fun _ hx => hx))
  have ht := signed_extChartAt_target (n := n) s a
  have hinv := signed_extChartAt_symm (n := n) s a
  have hframe := chartFrame_sign_transport_at (n := n) s a
  letI := signChartedSpace (E := Model n) s
  letI := @signChartedSpace_isManifold (Model n) M _ _ _ cOld hOld s
  have hd : (extChartAt (𝓡 n) a).target ∩
      (extChartAt (𝓡 n) a).symm ⁻¹' t.baseSet = b ⁻¹' d := by
    ext z
    simp only [mem_inter_iff, mem_preimage, d, b, ht, hinv]
    rfl
  rw [hd]
  apply hc.congr
  intro z hz
  have hframes : (fun j => chartFrame a z (index j)) =
      fun j => (sign (s (c.symm (b z))) * sign (s a)) •
        @chartFrame n M _ cOld a (b z) (index j) := by
    funext j
    exact hframe z hz.1 (index j)
  change (t ⟨_, ((sign (s _)) ^ p • T _) (fun j => chartFrame a z (index j))⟩).2 = _
  rw [hinv z, hframes]
  change (t ⟨c.symm (b z),
    ((sign (s (c.symm (b z)))) ^ p • T (c.symm (b z)))
      (fun j => (sign (s (c.symm (b z))) * sign (s a)) •
        @chartFrame n M _ cOld a (b z) (index j))⟩).2 = _
  have hcancel := sign_tensor_frame_cancel (n := n) (p := p)
    (T (c.symm (b z))) (fun j => @chartFrame n M _ cOld a (b z) (index j))
    (s (c.symm (b z))) (s a)
  have hread := congrArg (fun w : V (c.symm (b z)) => (t ⟨c.symm (b z), w⟩).2) hcancel
  exact hread.trans ((t.linear ℝ hz.2).map_smul _ _)

/-- Exact original CFC readout parity for the actual transported metric and
the physical covariant tensor. No alternate readout is introduced. -/
theorem originalTensorReadout_sign_transport (g : SmoothMetric (n := n) M)
    (s : M → Bool) (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    {r : ℕ} (basis : Module.Basis (Fin r) ℝ F) (q : M) :
    let old := CFCMetricReadout.originalTensorReadout F g q basis (T q)
    let gNew := signTransportMetric g s
    let Tnew := signedTensor s T
    letI := signChartedSpace (E := Model n) s
    letI := @signChartedSpace_isManifold (Model n) M _ _ _ cOld hOld s
    CFCMetricReadout.originalTensorReadout F gNew q basis (Tnew q) =
      (sign (s q)) ^ p • old := by
  dsimp only
  let L := CFCMetricReadout.originalTensorReadout (p := p) (V := V) F g q basis
  have hm := L.map_smul ((sign (s q)) ^ p) (T q)
  have hframe := transported_metricFrame g s q
  letI := signChartedSpace (E := Model n) s
  letI := @signChartedSpace_isManifold (Model n) M _ _ _ cOld hOld s
  calc
    _ = L ((sign (s q)) ^ p • T q) := by
      simp only [CFCMetricReadout.originalTensorReadout, L, signedTensor, hframe]
      rfl
    _ = _ := hm

end Pro002Resume.NativeTensorTransport
