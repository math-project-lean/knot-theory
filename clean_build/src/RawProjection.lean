import ProjectedTransfer
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 9200
set_option maxHeartbeats 1710000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Set Function Manifold
open scoped Topology Manifold ContDiff BigOperators
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeTensorTraceLast
open NativeMetricCoordinates NativeTensorTraceCoordinates NativeWeakCurvatureConstruction
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.P036OriginalDifferentialPhysical
open KnotHolonomy.P036OriginalNativePhysicalCore KnotHolonomy.P036OriginalAllJets
open NativeFiniteJets NativePositiveWeights KnotHolonomy.P002I02

universe u
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω₁ : ℝ}
  (S : ASDSetup.Raw.{u} d ν ω₁)

open P026Ordinary
open KnotHolonomy.P036OriginalDifferentialCore

variable (hS : S.GeometryConditions)
    (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 0)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (w : BaseWeight (originalNativeAtlas S)) (s : OriginalCore S 1 R1)
local notation "ws" => weightedInput S R1 w s
local notation "wjet" => (jet S ⟨physicalTensor S R1 (ws),physicalTensor_smooth S R1 (ws)⟩ 1).val
local notation "t₀" => Knot036.Atlas.runLinear (operatorCore S hS R0 R1 R2 Ra w) s
local notation "ord" => NativeTargetJets.alternatingCoreToOrdered Ra R2

theorem physical_weight (q : Complement S.completion) (v : Fin 1 → TangentSpace (𝓡 4) q) :
    physicalTensor S R1 (ws) q v = w.val q.val • physicalTensor S R1 s q v := by
  let F := (centerFrame S q).symm
  let y := regularCenter S q
  let a := fun j => (regularTangentEquiv S q y (regularCenter_mem S q)).symm (v j)
  have h : w.val ((originalNativeAtlas S).projection (.inr q) y) = w.val q.val := by
    exact congrArg (fun p : Complement S.completion => w.val p.val) (regularCenter_point S q)
  change F (w.val ((originalNativeAtlas S).projection (.inr q) y) •
      s.val (.inr q) y a) = w.val q.val • F (s.val (.inr q) y a)
  rw [h,map_smul]

theorem raw_weight {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : E4 → Complement S.completion) (z : E4)
    (L : V ≃ₗᵢ[ℝ] AdjointModel) (a b : NativeOrdered 4 1 V)
    (ha : ∀ v, L (a v) = KnotHolonomy.P043OriginalRegularTensor.value S (physicalTensor S R1 s) P z v)
    (hb : ∀ v, L (b v) = KnotHolonomy.P043OriginalRegularTensor.value S (physicalTensor S R1 (ws)) P z v) :
    b = w.val (P z).val • a := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply ContinuousMultilinearMap.ext
  intro v
  apply L.injective
  rw [ContinuousMultilinearMap.smul_apply, map_smul,hb,ha]
  let e := (actualOriginalFrame S.bundle (P z)).symm
  let c := fun k => mfderiv (𝓡 4) (𝓡 4) P z (v k)
  change e (physicalTensor S R1 (ws) (P z) c) = w.val (P z).val • e (physicalTensor S R1 s (P z) c)
  rw [physical_weight,map_smul]

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (g : NativeMetricData A) (H : NativeHodgeTwoData A V) (i : A.Chart) (z : A.Model)
  (q : Complement S.completion)
  (T : A.Model →L[ℝ] TangentSpace (𝓡 4) q)
  (L : V i ≃ₗᵢ[ℝ] AdjointModel)
local notation "W" => (actualOriginalFrame S.bundle q).symm
local notation "J" => (W).trans L.symm

theorem raw_project
    (hz : z ∈ A.domain i) (e : Fin 4 ≃ Fin A.dimension)
    (hg : ∀ v u, g.tensor i z v u = S.metricData.metric.tensor q (T v) (T u))
    (hs : StarRead S H i z q T (J))
    (R : NativeOrdered A.dimension 2 (V i)) (a : NativeOrdered A.dimension 0 (V i))
    (b : NativeOrdered A.dimension 2 (V i))
    (hr : ∀ v, L (R v) = W (wjet q (fun k => T (v k))))
    (ha : ∀ v, L (a v) = W (physicalTensor S R0 (t₀).1 q (fun k => T (v k))))
    (hb : ∀ v, L (b v) = W (physicalTensor S R2 (ord (t₀).2.val) q (fun k => T (v k)))) :
    let B := project g H i z ((w.val q.val)⁻¹ • R)
    B.1 = a Fin.elim0 ∧ ∀ v, B.2 v = b v := by
  have hr' : ∀ v, R v = J (weightedFirst S R1 w s q (fun k => T (v k))) := by
    intro v
    exact L.eq_symm_apply.mpr (by rw [← weighted_first_jet]; exact hr v)
  have hp := physically_projected S g H i z q T (J) hz e hg hs hS R0 R1 R2 Ra w s R hr'
  have ha' := ha Fin.elim0
  have h₀ : (fun k : Fin 0 => T (Fin.elim0 k)) = Fin.elim0 := by funext k; exact Fin.elim0 k
  rw [h₀] at ha'
  exact ⟨hp.1.trans (L.eq_symm_apply.mpr ha').symm,
    fun v => (hp.2 v).trans (L.eq_symm_apply.mpr (hb v)).symm⟩

#print axioms physical_weight
#print axioms raw_weight
#print axioms raw_project
end Knot036.Cutoff
end
