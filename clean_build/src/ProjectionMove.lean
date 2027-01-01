import TailEntry
import ReverseCore
import MetricSymbol
import OriginalTargetTail
import NativePairNorm
import K036SourceInverse
import CylinderTravelEscape
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeInvariantSmoothing NativePositiveWeights
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.Dots.SharedGeometry
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1660000
set_option maxRecDepth 10200
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (g : NativeMetricData A) (H : NativeHodgeTwoData A V) (i : A.Chart) (x : A.Model)

theorem covariant_first (C : LocalConnectionCoefficients A V)
    {r : ℕ} (s : A.Model → NativeOrdered A.dimension r (V i)) :
    orderedCovariantTensor C i s x =
      P043NativeTensorAlgebra.jet (C.christoffel i) (C.coefficient i) s 1 x := by
  apply ContinuousMultilinearMap.ext
  intro a
  rw [orderedCovariantTensor_apply, tangentSlotDifferential_apply,
    P043NativeTensorAlgebra.jet_succ, P026TensorAllSlots.derivative_apply]
  rfl

variable {N : Type*} [TopologicalSpace N] [T2Space N] {B : NativeAtlasData N}
  {W : B.Chart → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, InnerProductSpace ℝ (W j)]
  (h : NativeMetricData B) (G : NativeHodgeTwoData B W) (j : B.Chart) (y : B.Model)
  (L : A.Model ≃L[ℝ] B.Model) (J : W j ≃ₗᵢ[ℝ] V i)

def StarCopy : Prop :=
  ∀ t : NativeAlternating B.dimension 2 (W j),
    H.star i x (P030GG42Retained.alternatingPullbackEquiv 2 L J t) =
      P030GG42Retained.alternatingPullbackEquiv 2 L J (G.star j y t)

theorem trace_copy
    (hx : x ∈ A.domain i) (hy : y ∈ B.domain j)
    (e : Fin B.dimension ≃ Fin A.dimension)
    (hg : ∀ v w, h.tensor j y (L v) (L w) = g.tensor i x v w)
    (s : NativeOrdered A.dimension 2 (V i)) (t : NativeOrdered B.dimension 2 (W j))
    (hread : ∀ v w, s ![v,w] = J (t ![L v,L w])) :
    metricTrace g i x s = J (metricTrace h j y t) := by
  let b := Geometry.GG37.nativeMetricFrame A g i x
  let f := fun k => L (b (e k))
  have hf (k l : Fin B.dimension) :
      h.tensor j y (f k) (f l) = if k=l then 1 else 0 := by
    simp only [f,b,hg, Geometry.GG37.nativeMetricFrame_orthonormal A g i x hx,
      EmbeddingLike.apply_eq_iff_eq]
  rw [← frameTrace_eq_metricTrace h j y hy f hf t]
  change (∑ k, s (fun _ => b k)) = J (∑ k, t (fun _ => f k))
  rw [map_sum]
  symm
  refine Fintype.sum_equiv e _ _ ?_
  intro k
  have h₁ : (fun _ : Fin 2 => b (e k)) = ![b (e k),b (e k)] := by
    funext a; fin_cases a <;> rfl
  have h₂ : (fun _ : Fin 2 => f k) = ![L (b (e k)),L (b (e k))] := by
    funext a; fin_cases a <;> rfl
  rw [h₁,h₂,hread]

theorem projection_copy
    (hx : x ∈ A.domain i) (hy : y ∈ B.domain j)
    (e : Fin B.dimension ≃ Fin A.dimension)
    (hg : ∀ v w, h.tensor j y (L v) (L w) = g.tensor i x v w)
    (hs : StarCopy H i x G j y L J)
    (s : NativeOrdered A.dimension 2 (V i)) (t : NativeOrdered B.dimension 2 (W j))
    (hread : ∀ v w, s ![v,w] = J (t ![L v,L w])) :
    project g H i x s =
      (J (project h G j y t).1,
        P030GG42Retained.alternatingPullbackEquiv 2 L J (project h G j y t).2) := by
  let R := P030GG42Retained.alternatingPullbackEquiv 2 L J
  have ha : realAlternationLinear A.dimension 2 (V i) s =
      R (realAlternationLinear B.dimension 2 (W j) t) := by
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : v = ![v 0,v 1] := by funext k; fin_cases k <;> rfl
    have he (v w : A.Model) :
        (realAlternationLinear A.dimension 2 (V i) s) ![v,w] =
        J ((realAlternationLinear B.dimension 2 (W j) t) ![L v,L w]) := by
      rw [realAlternationLinear_two,realAlternationLinear_two,hread,hread,map_sub]
    rw [hv]
    have hl : (fun k : Fin 2 => L (![v 0,v 1] k)) = ![L (v 0),L (v 1)] := by
      funext k; fin_cases k <;> rfl
    change _ = J ((realAlternationLinear B.dimension 2 (W j) t)
      (fun k : Fin 2 => L (![v 0,v 1] k)))
    rw [hl,he]
  apply Prod.ext
  · change -metricTrace g i x s = J (-metricTrace h j y t)
    rw [trace_copy g i x h j y L J hx hy e hg s t hread, map_neg]
  · change Real.sqrt 2 • nativeSelfDualProjection A V H i x
        (realAlternationLinear A.dimension 2 (V i) s) =
      R (Real.sqrt 2 • nativeSelfDualProjection B W G j y
        (realAlternationLinear B.dimension 2 (W j) t))
    rw [ha,map_smul]
    unfold nativeSelfDualProjection
    rw [map_smul,map_add,hs]

theorem calibrated_copy {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (a b : E4 →L[ℝ] E4 →L[ℝ] ℝ) (l : E4 ≃L[ℝ] E4)
    (c : Y ≃ₗᵢ[ℝ] X) (hpos : 0 < l.toLinearMap.det)
    (hm : ∀ v w, b (l v) (l w) = a v w)
    (u : NativeAlternating 4 2 Y) :
    P037Hodge.calibratedHodge P037BandFields.nativeBasis a 1
      (P030GG42Retained.alternatingPullbackEquiv 2 l c u) =
      P030GG42Retained.alternatingPullbackEquiv 2 l c
        (P037Hodge.calibratedHodge P037BandFields.nativeBasis b 1 u) :=
  P037Matching.calibratedHodge_pullback P037BandFields.nativeBasis a b l c 1 1
    (by norm_num) (by norm_num) (by simpa only [one_mul,mul_one] using hpos) hm u

#print axioms covariant_first
#print axioms StarCopy
#print axioms trace_copy
#print axioms projection_copy
#print axioms calibrated_copy
end Knot036.Cutoff
end
