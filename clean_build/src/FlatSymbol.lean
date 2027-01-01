import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import K036CapSquareReads
import CutNaturality
noncomputable section
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeInvariantSmoothing NativePositiveWeights P036OriginalTargetDensity
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open Filter Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1820000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 10300
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe u v w s
variable (D : OriginalNativeAnalyticChannel.{u,v})
    (S : OriginalNativeAnalyticChannel.{w,s})
    (i : D.atlas.Chart) (x : D.atlas.Model) (j : S.atlas.Chart) (y : S.atlas.Model)
    (L : D.atlas.Model ≃L[ℝ] S.atlas.Model) (J : S.colour j ≃ₗᵢ[ℝ] D.colour i)
local notation "DA" => D.atlas
local notation "SA" => S.atlas
local notation "ij" => (DA).projection i x
local notation "jy" => (SA).projection j y

local notation "pD" => (DA).projection i
local notation "pS" => (SA).projection j

open KnotHolonomy.Dots.SharedGeometry
open P043EuclideanMetricPullback
local notation "std" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

def SmoothMetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E → E →L[ℝ] E →L[ℝ] ℝ) (p : E) : Prop :=
  ContDiffAt ℝ ∞ a p ∧ (∀ᶠ q in 𝓝 p, ∀ v w, a q v w = a q w v) ∧
    (∀ v, v ≠ 0 → 0 < a p v v)

theorem smooth_metric (hx : x ∈ (DA).domain i) : SmoothMetric (D.metric.tensor i) x := by
  have h := ((DA).domain_open i).mem_nhds hx
  exact ⟨(D.metric.smooth i).contDiffAt h,(by filter_upwards [h] with q hq; exact D.metric.symmetric i q hq),D.metric.positive i x hx⟩

theorem flat_lc (a b : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ) (z : E4)
    (φ : E4 → E4) (L : E4 ≃L[ℝ] E4) (hφ : ContDiffAt ℝ ∞ φ z)
    (hL : fderiv ℝ φ z = L.toContinuousLinearMap)
    (ha : SmoothMetric a z) (hb : SmoothMetric b (φ z))
    (hg : ∀ᶠ q in 𝓝 z, ∀ v w, b (φ q) (fderiv ℝ φ q v) (fderiv ℝ φ q w) = a q v w) :
    ∀ v w, L (coefficient a z v w) =
      fderiv ℝ (fderiv ℝ φ) z v w + coefficient b (φ z) (L v) (L w) := by
  have h := coefficient_pullback a b φ z hφ ha.1 hb.1 ha.2.1.self_of_nhds ha.2.2 hb.2.1 hb.2.2 hg
  rw [hL] at h
  exact h

theorem flat_star {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (a b : E4 →L[ℝ] E4 →L[ℝ] ℝ) (l : E4 ≃L[ℝ] E4) (c : Y ≃ₗᵢ[ℝ] X)
    (hpos : 0 < l.toLinearMap.det)
    (hm : ∀ v w, b (l v) (l w) = a v w) :
    ∀ t : NativeAlternating 4 2 Y,
      P039CalibratedHodge.starOperator (std) X a
        (P030GG42Retained.alternatingPullbackEquiv 2 l c t) =
      P030GG42Retained.alternatingPullbackEquiv 2 l c
        (P039CalibratedHodge.starOperator (std) Y b t) := by
  intro t
  rw [P039CalibratedHodge.starOperator_actual,P039CalibratedHodge.starOperator_actual]
  exact calibrated_copy a b l c hpos hm t

theorem flat_symbol
    (BL : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
    (CL : NativeAdjointLaws S.atlas S.atlasLaws S.colour S.adjoint)
    (hx : x ∈ (DA).domain i) (hy : y ∈ (SA).domain j)
    (e : Fin (SA).dimension ≃ Fin (DA).dimension)
    (hg : ∀ v w, S.metric.tensor j y (L v) (L w) = D.metric.tensor i x v w)
    (hstar : StarCopy D.hodge i x S.hodge j y L J)
    (φ : (DA).Model → (SA).Model)
    (f : D.Base → ℝ) (hf : ∀ p, 0 ≤ f p)
    (s : S.SourceCore) (r : D.SourceCore) (t : D.TargetCore)
    (hyx : φ x = y) (hφ : ContDiffAt ℝ ∞ φ x)
    (hk : DifferentiableAt ℝ (fun z => f (pD z)) x)
    (hL : fderiv ℝ φ x = L.toContinuousLinearMap)
    (hcol : ∀ v u, D.connection.coefficient i x v u = 0)
    (hcol' : ∀ v u, S.connection.coefficient j y v u = 0)
    (hmet : ∀ v u, L (D.connection.christoffel i x v u) =
      fderiv ℝ (fderiv ℝ φ) x v u + S.connection.christoffel j y (L v) (L u))
    (hw : ∀ᶠ z in 𝓝 x, f (pD z) ≠ 0 → D.weight.val (pD z) = S.weight.val (pS (φ z)))
    (he : ∀ᶠ z in 𝓝 x, ∀ v, r.val i z ![v] =
      f (pD z) • J (s.val j (φ z) ![fderiv ℝ φ z v]))
    (h₀ : t.1.val i x Fin.elim0 = f (ij) • J ((nativeCore S CL s).1.val j y Fin.elim0))
    (h₂ : ∀ v : Fin 2 → (DA).Model, t.2.val.val i x v =
      f (ij) • J ((nativeCore S CL s).2.val.val j y (fun a => L (v a)))) :
    SymbolAt D (nativeCore D BL r - t) f (ij) (sourceEnergy S 0 s (jy)) := by
  let T := J.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine natural_symbol D S i x j y L J BL CL hx hy e hg hstar φ (fun _ => T)
    f hf s r t hyx (hφ.differentiableAt (by simp))
    ((hφ.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp))
    (differentiableAt_const _) hk hL (fun _ => rfl) ?_ hmet hw ?_ ?_
  · intro v u
    rw [hcol,hcol',map_zero,fderiv_const_apply]
    simp
  · filter_upwards [he] with z hz
    intro v
    rw [hz,map_smul]
    exact congrArg (fun a => f (pD z) • a) (J.symm_apply_apply _)
  · exact Prod.ext h₀ (ContinuousAlternatingMap.ext h₂)

#print axioms SmoothMetric
#print axioms smooth_metric
#print axioms flat_lc
#print axioms flat_star
#print axioms flat_symbol
end Knot036.Cutoff
end
