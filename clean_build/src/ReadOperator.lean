import FrameTransfer
import WeightRead
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 9600

open Set Function
open scoped ContDiff Topology

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeInvariantSmoothing
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.P007I13.OperatorNormalization

local notation "W" => EuclideanSpace ℝ (Fin 12)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (V : A.Chart → Type*)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (g : NativeMetricData A) (C : LocalConnectionCoefficients A V)
  (H : NativeHodgeTwoData A V) (i : A.Chart)
  (S : A.Model → W →L[ℝ] NativeOrdered A.dimension 1 (V i))
  (T : A.Model → (V i × NativeAlternating A.dimension 2 (V i)) →L[ℝ] W)

def readOperator (f : A.Model → W) (z : A.Model) : W :=
  T z (Knot036.Cutoff.project g H i z (orderedCovariantTensor C i (fun y => S y (f y)) z))

private theorem alternation_smooth (F : A.Model → NativeOrdered A.dimension 2 (V i))
    (hF : ContDiffOn ℝ ∞ F (A.domain i)) :
    ContDiffOn ℝ ∞ (fun z => realAlternationLinear A.dimension 2 (V i) (F z)) (A.domain i) := by
  let P : NativeOrdered A.dimension 2 (V i) →L[ℝ] NativeAlternating A.dimension 2 (V i) :=
    (2 : ℝ) • P043AlternatingTwoProjection.continuousLinear
  have hRead (a : NativeOrdered A.dimension 2 (V i)) :
      P a = realAlternationLinear A.dimension 2 (V i) a := by
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : v = ![v 0, v 1] := by
      funext k
      fin_cases k <;> rfl
    rw [hv, realAlternationLinear_two]
    change (2 : ℝ) • (P043AlternatingTwoProjection.project a ![v 0, v 1]) =
      a ![v 0, v 1] - a ![v 1, v 0]
    have hSwap : (![v 0, v 1] : Fin 2 → A.Model) ∘ Equiv.swap 0 1 = ![v 1, v 0] := by
      funext k
      fin_cases k <;> simp [Function.comp_apply]
    rw [P043AlternatingTwoProjection.project_apply, hSwap, smul_smul]
    norm_num
  apply (P.contDiff.comp_contDiffOn hF).congr
  exact fun z _ => (hRead (F z)).symm


theorem readOperator_smooth
    (hS : ContDiffOn ℝ ∞ S (A.domain i)) (hT : ContDiffOn ℝ ∞ T (A.domain i))
    (hC : ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (f : A.Model → W) (hf : ContDiffOn ℝ ∞ f (A.domain i)) :
    ContDiffOn ℝ ∞ (readOperator A V g C H i S T f) (A.domain i) := by
  let D := orderedCovariantTensor C i (fun y => S y (f y))
  have hD : ContDiffOn ℝ ∞ D (A.domain i) :=
    orderedCovariantTensor_smooth C i (fun y => S y (f y)) (A.domain i)
      (A.domain_open i) (hS.clm_apply hf) hC hΓ
  have hTrace := (metricTrace_smooth g i D hD).neg
  have hAlt := alternation_smooth A V i D hD
  have hSD := nativeSelfDualProjection_smooth A V H i
    (fun z => realAlternationLinear A.dimension 2 (V i) (D z)) hAlt
  have hSecond : ContDiffOn ℝ ∞
      (fun z => Real.sqrt 2 • nativeSelfDualProjection A V H i z
        (realAlternationLinear A.dimension 2 (V i) (D z))) (A.domain i) :=
    (contDiffOn_const (c := (Real.sqrt 2 : ℝ))).smul hSD
  exact hT.clm_apply (hTrace.prodMk hSecond)


theorem readOperator_linear (hS : ContDiffOn ℝ ∞ S (A.domain i))
    (f k : A.Model → W) (hf : ContDiffOn ℝ ∞ f (A.domain i))
    (hk : ContDiffOn ℝ ∞ k (A.domain i)) (c : ℝ) (z : A.Model) (hz : z ∈ A.domain i) :
    readOperator A V g C H i S T (fun y => f y + c • k y) z =
      readOperator A V g C H i S T f z + c • readOperator A V g C H i S T k z := by
  let F := fun y => S y (f y)
  let K := fun y => S y (k y)
  have hOpen := (A.domain_open i).mem_nhds hz
  have hF : DifferentiableAt ℝ F z := ((hS.clm_apply hf).contDiffAt hOpen).differentiableAt (by simp)
  have hK : DifferentiableAt ℝ K z := ((hS.clm_apply hk).contDiffAt hOpen).differentiableAt (by simp)
  have hInput : (fun y => S y (f y + c • k y)) = fun y => F y + c • K y := by
    funext y
    exact (map_add (S y) (f y) (c • k y)).trans
      (congrArg (fun b => S y (f y) + b) (map_smul (S y) c (k y)))
  unfold readOperator
  rw [hInput, orderedCovariantTensor_add C i F (fun y => c • K y) z hF (hK.const_smul c),
    orderedCovariantTensor_smul C i K z hK c]
  simp only [F, K, map_add, map_smul]


theorem readOperator_local (hS : ContDiffOn ℝ ∞ S (A.domain i))
    (f k : A.Model → W) (hf : ContDiffOn ℝ ∞ f (A.domain i))
    (hk : ContDiffOn ℝ ∞ k (A.domain i)) (z : A.Model) (hz : z ∈ A.domain i)
    (he : f z = k z) (hd : fderiv ℝ f z = fderiv ℝ k z) :
    readOperator A V g C H i S T f z = readOperator A V g C H i S T k z := by
  let F := fun y => S y (f y)
  let K := fun y => S y (k y)
  have hOpen := (A.domain_open i).mem_nhds hz
  have hSd := (hS.contDiffAt hOpen).differentiableAt (by simp)
  have hFd := (hf.contDiffAt hOpen).differentiableAt (by simp)
  have hKd := (hk.contDiffAt hOpen).differentiableAt (by simp)
  have hEq : F z = K z := congrArg (S z) he
  have hDeriv : fderiv ℝ F z = fderiv ℝ K z := by
    change fderiv ℝ (fun y => S y (f y)) z = fderiv ℝ (fun y => S y (k y)) z
    rw [fderiv_clm_apply hSd hFd, fderiv_clm_apply hSd hKd, he, hd]
  have hCov : orderedCovariantTensor C i F z = orderedCovariantTensor C i K z := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [orderedCovariantTensor_apply, orderedCovariantTensor_apply, hDeriv, hEq]
  exact congrArg (fun a => T z (Knot036.Cutoff.project g H i z a)) hCov

#print axioms readOperator
#print axioms readOperator_smooth
#print axioms readOperator_linear
#print axioms readOperator_local


end Knot036.Chart
end
