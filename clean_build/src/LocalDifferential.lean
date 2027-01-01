import LocalStep
/-! Comparing two weighted core evaluations in common coordinates. -/
noncomputable section
namespace Knot036.LocalStep
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativePositiveWeights NativeInvariantSmoothing
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace
open Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12288
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

set_option quotPrecheck false
variable {M F : Type*} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {A : NativeAtlasData M}
  (C : LocalConnectionCoefficients A (fun _ => F))
  (g : NativeMetricData A) (H : NativeHodgeTwoData A (fun _ => F))


variable (L : NativeAtlasLaws A) {B : NativeAdjointData A (fun _ => F)}
  (BL : NativeAdjointLaws A L (fun _ => F) B)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (R0 : NativeOrderedTensorData A (fun _ => F) B 0)
  (R1 : NativeOrderedTensorData A (fun _ => F) B 1)
  (R2 : NativeOrderedTensorData A (fun _ => F) B 2)
  (Ra : NativeAlternatingTensorData A (fun _ => F) B 2)
  (HL : NativeHodgeTwoLaws A (fun _ => F) B Ra H)
  (w : BaseWeight A)
local notation "op" => conjugatedNormalizedCore L BL C g hA hΓ hCov R0 R1 R2 Ra H HL w

theorem differential
    (s a : ActualNativeCores.Source A (fun _ => F) B R1)
    (i j : A.Chart) (z : A.Model) (hi : z ∈ A.domain i) (hj : z ∈ A.domain j)
    (hcol : C.coefficient i z = C.coefficient j z)
    (hlc : C.christoffel i z = C.christoffel j z)
    (hg : g.tensor i z = g.tensor j z) (hh : ∀ t, H.star i z t = H.star j z t)
    (m c : ℝ) (hw : w.val (A.projection i z) * m = c * w.val (A.projection j z))
    (he : ∀ᶠ y in 𝓝 z, w.val (A.projection i y) • (s.val i y) =
       c • (w.val (A.projection j y) • (a.val j y))) :
    ((op) s).1.val i z Fin.elim0 = m • ((op) a).1.val j z Fin.elim0 ∧
    ((op) s).2.val.val i z = m • ((op) a).2.val.val j z := by
  let W := NativePositiveWeights.coreEquiv R1.toNativeLinearTransport w
  have ha := ((NativeCompactCore.core_smooth (W a) j).differentiableOn (by simp)).differentiableAt
    ((A.domain_open j).mem_nhds hj)
  have hT := tensor_germ C i j z ((W s).val i) ((W a).val j) ha hcol hlc c he
  constructor
  · rw [conjugatedNormalizedCore_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi,
        conjugatedNormalizedCore_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
    rw [hT,metric_germ g i j z hg,← smul_neg]
    exact cancel_weight _ _ m c (w.pos _) (w.pos _) hw _
  · rw [conjugatedNormalizedCore_sd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi,
        conjugatedNormalizedCore_sd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
    rw [hT,hodge_germ H i j z hh,smul_comm (Real.sqrt 2) c]
    exact cancel_weight _ _ m c (w.pos _) (w.pos _) hw _

#print axioms differential
end Knot036.LocalStep
end
