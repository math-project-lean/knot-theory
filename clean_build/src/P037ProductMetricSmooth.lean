import P037MetricSmooth
import P037OpenPartialDiffeomorphs

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037MetricGluing
variable {Y E H : Type*} [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H Y]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ Y]

/-- The genuine tensor product with the Euclidean real-time metric. -/
def realProductForm (g : E →L[ℝ] E →L[ℝ] ℝ) : (E×ℝ) →L[ℝ] (E×ℝ) →L[ℝ] ℝ :=
  g.bilinearComp (ContinuousLinearMap.fst ℝ E ℝ) (ContinuousLinearMap.fst ℝ E ℝ) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.snd ℝ E ℝ) (ContinuousLinearMap.snd ℝ E ℝ)

theorem realProductForm_apply (g : E →L[ℝ] E →L[ℝ] ℝ) (v w : E×ℝ) :
    realProductForm g v w = g v.1 w.1 + v.2*w.2 := rfl

theorem realProductForm_symmetric (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hg : ∀ v w, g v w = g w v) (v w : E×ℝ) : realProductForm g v w = realProductForm g w v := by
  simp only [realProductForm_apply,hg v.1 w.1,mul_comm]

theorem realProductForm_positive (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hg : ∀ v, v ≠ 0 → 0 < g v v) (v : E×ℝ) (hv : v ≠ 0) : 0 < realProductForm g v v := by
  rw [realProductForm_apply]
  by_cases h : v.1 = 0
  · have h2 : v.2 ≠ 0 := by intro h2;apply hv;exact Prod.ext h h2
    simpa [h] using (mul_self_pos.mpr h2)
  · exact add_pos_of_pos_of_nonneg (hg v.1 h) (mul_self_nonneg v.2)

theorem realProductMetric_quadratic_smooth (T : TopologicalSpace.Opens ℝ)
    (g : Y → E →L[ℝ] E →L[ℝ] ℝ)
    (hg : ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞ (fun z : TangentBundle I Y => g z.proj z.snd z.snd)) :
    ContMDiff (I.prod 𝓘(ℝ,ℝ)).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (I.prod 𝓘(ℝ,ℝ)) (Y × T) => realProductForm (g z.proj.1) z.snd z.snd) := by
  let J := I.prod 𝓘(ℝ,ℝ)
  have hfst : ContMDiff J I ∞ (Prod.fst : Y×T → Y) := contMDiff_fst
  have hs : ContMDiff J.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle J (Y×T) => g z.proj.1 z.snd.1 z.snd.1) := by
    have h := hg.comp (hfst.contMDiff_tangentMap (m := ∞) (by simp))
    convert h using 1
    funext z
    change g z.proj.1 z.snd.1 z.snd.1 =
      g z.proj.1 (mfderiv (I.prod 𝓘(ℝ,ℝ)) I Prod.fst z.proj z.snd)
        (mfderiv (I.prod 𝓘(ℝ,ℝ)) I Prod.fst z.proj z.snd)
    rw [mfderiv_fst]
    rfl
  let time : Y×T → ℝ := fun p => p.2.val
  have htime : ContMDiff J 𝓘(ℝ,ℝ) ∞ time := contMDiff_subtype_val.comp contMDiff_snd
  have hD (p : Y×T) : mfderiv J 𝓘(ℝ,ℝ) time p = ContinuousLinearMap.snd ℝ E ℝ := by
    have h := mfderiv_comp p
      (((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := T) (n := ∞)) p.2).mdifferentiableAt (by simp))
      (((contMDiff_snd (I := I) (J := 𝓘(ℝ,ℝ)) (n := ∞)) p).mdifferentiableAt (by simp))
    rw [GC01.openSubtype_mfderiv_identity,mfderiv_snd] at h
    exact h
  have ht : ContMDiff J.tangent 𝓘(ℝ,ℝ) ∞ (fun z : TangentBundle J (Y×T) => z.snd.2) := by
    have h := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ) (n := ∞)).comp
      (htime.contMDiff_tangentMap (m := ∞) (by simp))
    convert h using 1
    funext z
    change z.snd.2 = mfderiv J 𝓘(ℝ,ℝ) time z.proj z.snd
    rw [hD]
    rfl
  exact hs.add (ht.mul ht)

open P037OpenPartial

theorem productOpenInclusion_derivative (T : TopologicalSpace.Opens ℝ) (hT : Nonempty T)
    (z : Y × T) : mfderiv (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ))
      (productOpenInclusion I T hT) z = ContinuousLinearMap.id ℝ (E×ℝ) := by
  change mfderiv (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ))
    (Prod.map (id : Y → Y) (Subtype.val : T → ℝ)) z = _
  rw [mfderiv_prodMap mdifferentiableAt_id
      (((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := T) (n := ∞)) z.2).mdifferentiableAt (by simp)),
    mfderiv_id,GC01.openSubtype_mfderiv_identity]
  rfl

theorem productBetweenOpens_derivative (T U : TopologicalSpace.Opens ℝ)
    (hT : Nonempty T) (hU : Nonempty U) (hTU : T ≤ U) (z : Y × T) :
    mfderiv (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ))
      (productBetweenOpens I T U hT hU) z = ContinuousLinearMap.id ℝ (E×ℝ) := by
  let J := I.prod 𝓘(ℝ,ℝ)
  let f := productBetweenOpens (M := Y) I T U hT hU
  let iT := productOpenInclusion (M := Y) I T hT
  let iU := productOpenInclusion (M := Y) I U hU
  have he : iU ∘ f = iT := by
    funext p
    rw [Function.comp_apply,productBetweenOpens_value I T U hT hU hTU]
    rfl
  have hz : z ∈ f.source := by rw [productBetweenOpens_source I T U hT hU hTU];trivial
  have hq : f z ∈ iU.source := by rw [productOpenInclusion_source];trivial
  have hc := mfderiv_comp z (iU.mdifferentiableAt (by simp) hq) (f.mdifferentiableAt (by simp) hz)
  rw [he] at hc
  rw [productOpenInclusion_derivative I,productOpenInclusion_derivative I] at hc
  change ContinuousLinearMap.id ℝ (E×ℝ) = mfderiv J J f z at hc
  exact hc.symm

#print axioms realProductMetric_quadratic_smooth
#print axioms productBetweenOpens_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037MetricGluing
