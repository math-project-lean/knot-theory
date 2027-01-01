import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07ProductChartDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeDGlobal
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 310000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology MeasureTheory
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open SC01 ContinuousAlternatingMap
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H)
local notation "Rt" => 𝓘(ℝ,ℝ)
local notation "Re" => 𝓘(ℝ,E)
local notation "IP" => I.prod Rt

theorem contractTime_block (k : ℕ) (L : E →L[ℝ] E)
    (A : TimeForms (X := E) (k+1)) :
    contractTime k (A.compContinuousLinearMap (L.prodMap (ContinuousLinearMap.id ℝ ℝ))) =
      (contractTime k A).compContinuousLinearMap L := by
  ext v
  rw [contractTime_eval,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,contractTime_eval]
  apply congrArg A
  funext j
  cases j using Fin.cases with
  | zero => simp [ContinuousLinearMap.prodMap]
  | succ j => simp [ContinuousLinearMap.prodMap]

def basePrismChartLin (p : M) (z : E) : E →L[ℝ] E :=
  mfderivWithin Re I (extChartAt I p).symm (range I) z

theorem timeCoordinate_raw [IsManifold I 1 M] (k : ℕ)
    (A : PointForms (M := M × ℝ) IP k) (p : M) (z : E)
    (hz : z ∈ (extChartAt I p).target) (t : ℝ) :
    nativeCoordinate IP k A (p,0) (z,t) =
      (A ((extChartAt I p).symm z,t)).compContinuousLinearMap
        ((basePrismChartLin I p z).prodMap (ContinuousLinearMap.id ℝ ℝ)) := by
  unfold nativeCoordinate
  dsimp only
  have hv := timeChart_inv_value I p (z,t)
  have hd := timeChart_inv_derivative I p z t hz
  change (A ((extChartAt IP (p,(0:ℝ))).symm (z,t))).compContinuousLinearMap
    ((mfderivWithin 𝓘(ℝ,E × ℝ) IP (extChartAt IP (p,(0:ℝ))).symm
      (range IP) (z,t) : E × ℝ →L[ℝ] E × ℝ) ∘SL _) = _
  rw [hv,hd]
  rfl

theorem rawTimeSlice_continuous [IsManifold I 1 M] (k : ℕ)
    (A : NativeSmooth (M := M × ℝ) IP k) (p : M) :
    Continuous (show ℝ → TimeForms (X := E) k from fun t => A.val (p,t)) := by
  let e := extChartAt I p
  let z := e p
  have hs : p ∈ e.source := mem_extChartAt_source p
  have hz : z ∈ e.target := e.map_source hs
  have hi : basePrismChartLin I p z = ContinuousLinearMap.id ℝ E :=
    mfderivWithin_range_extChartAt_symm (I := I) (x := p)
  have h := continuousOn_univ.mp ((A.property (p,0)).continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) (by
      intro t ht
      rw [timeChart_target I p]
      exact ⟨hz,mem_univ _⟩))
  have he (t : ℝ) : nativeCoordinate IP k A.val (p,0) (z,t) = (show TimeForms (X:=E) k from A.val (p,t)) := by
    rw [timeCoordinate_raw I k A.val p z hz t,hi]
    change (A.val (e.symm (e p),t)).compContinuousLinearMap _ = _
    rw [e.left_inv hs]
    rfl
  convert h using 1
  funext t
  exact (he t).symm

theorem nativePrism_coordinate [IsManifold I 1 M] (k : ℕ)
    (A : NativeSmooth (M := M × ℝ) IP (k+1)) (p : M) (z : E)
    (hz : z ∈ (extChartAt I p).target) :
    nativeCoordinate I k (nativeRawPrism I k A.val) p z =
      prismK k (nativeCoordinate IP (k+1) A.val (p,0)) z := by
  let y := (extChartAt I p).symm z
  let L := basePrismChartLin I p z
  let C : BaseForms (X:=E) k →L[ℝ] BaseForms (X:=E) k := compContinuousLinearMapCLM L
  have hf : Continuous (fun t : ℝ => contractTime k (A.val (y,t))) :=
    (contractTime (X:=E) k).continuous.comp (rawTimeSlice_continuous I (k+1) A y)
  have hI : IntervalIntegrable (fun t : ℝ => contractTime k (A.val (y,t))) volume 0 1 :=
    hf.intervalIntegrable 0 1
  change C (∫ t in (0:ℝ)..1, contractTime k (A.val (y,t))) = _
  rw [← C.intervalIntegral_comp_comm hI]
  unfold prismK
  apply intervalIntegral.integral_congr
  intro t _
  change C (contractTime k (A.val (y,t))) = contractTime k (nativeCoordinate IP (k+1) A.val (p,0) (z,t))
  rw [timeCoordinate_raw I (k+1) A.val p z hz t,contractTime_block]
  rfl

#print axioms contractTime_block
#print axioms rawTimeSlice_continuous
#print axioms nativePrism_coordinate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
