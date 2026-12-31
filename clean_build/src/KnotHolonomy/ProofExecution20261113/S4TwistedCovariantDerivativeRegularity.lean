import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth
import KnotHolonomy.ProofExecution20261113.S4FundamentalConnectionCoordinates
import KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantDerivativeSmooth
import KnotHolonomy.ProofExecution20261113.S4NativeSpinHermitianCompatibility
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularityHelper

noncomputable section
open Set Function Filter Bundle Manifold Module InnerProductSpace
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix Matrix.Norms.Elementwise TensorProduct InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDSectors
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedCovariantDerivative
universe u
local instance : InnerProductSpace ℂ H4 := PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
variable (E : ASDSectors.NativeSU2Bundle.{u} S4)
run_cmd do let e ← IO.getStderr; e.putStrLn "B160:SOURCE_BEGIN:NOT_PASS"; e.flush

/-- Ordinary real smoothness of the fixed complex operations. -/
local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
        (@id (ℂ × ℂ)) := by
      rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]
      exact contMDiff_id
    exact (show ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) from contDiff_mul).contMDiff.comp h

local instance : ContMDiffSMul 𝓘(ℝ, ℂ) 𝓘(ℝ, SU2Model) ∞ ℂ SU2Model where
  contMDiff_smul := by
    have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℂ × SU2Model) ∞
        (@id (ℂ × SU2Model)) := by
      rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]
      exact contMDiff_id
    exact (show ContDiff ℝ ∞ (fun p : ℂ × SU2Model => p.1 • p.2) from contDiff_smul).contMDiff.comp h

local instance : ContMDiffConstSMul 𝓘(ℝ, SU2Model) ∞ ℂ SU2Model where
  contMDiff_const_smul c := (contDiff_const_smul (𝕜 := ℝ) (F := SU2Model) c).contMDiff

local instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiffAt_inv₀ x hx := (contDiffAt_inv ℝ hx).contMDiffAt

attribute [local instance] S4TwistedClifford.importSafePlusNormedSpaceReal
  S4TwistedClifford.importSafeMinusNormedSpaceReal
  S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

theorem tensor_connection_local_metric :
(∀ (E:ASDSectors.NativeSU2Bundle.{u} S4)(A:CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p) → (∀ (s t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q=>Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q=>Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4)(u:TangentSpace (𝓡 4) p),
 mvfderiv (𝓡 4) (fun q:S4=>inner ℂ (s q) (t q)) p u =
 inner ℂ (A s p u) (t p) + inner ℂ (s p) (A t p u)) → ∀ (U:Set S4), IsOpen U →
 ∀ (σ τ:(q:S4)→TwistedPlus E q),
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞ (fun q=>Bundle.TotalSpace.mk' TensorModel q (σ q)) U →
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞ (fun q=>Bundle.TotalSpace.mk' TensorModel q (τ q)) U →
 ∀ (p:S4), p∈U → ∀ (u:TangentSpace (𝓡 4) p),
 mvfderiv (𝓡 4) (fun q:S4=>inner ℂ (σ q) (τ q)) p u =
 inner ℂ (tensorConnectionPlus E A σ p u) (τ p) +
 inner ℂ (σ p) (tensorConnectionPlus E A τ p u)) ∧
(∀ (E:ASDSectors.NativeSU2Bundle.{u} S4)(A:CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p) → (∀ (s t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q=>Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q=>Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4)(u:TangentSpace (𝓡 4) p),
 mvfderiv (𝓡 4) (fun q:S4=>inner ℂ (s q) (t q)) p u =
 inner ℂ (A s p u) (t p) + inner ℂ (s p) (A t p u)) → ∀ (U:Set S4), IsOpen U →
 ∀ (σ τ:(q:S4)→TwistedMinus E q),
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞ (fun q=>Bundle.TotalSpace.mk' TensorModel q (σ q)) U →
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞ (fun q=>Bundle.TotalSpace.mk' TensorModel q (τ q)) U →
 ∀ (p:S4), p∈U → ∀ (u:TangentSpace (𝓡 4) p),
 mvfderiv (𝓡 4) (fun q:S4=>inner ℂ (σ q) (τ q)) p u =
 inner ℂ (tensorConnectionMinus E A σ p u) (τ p) +
 inner ℂ (σ p) (tensorConnectionMinus E A τ p u)) := by
  constructor
  · intro E A
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    intro hA hC hH U hU σ τ hσ hτ p hp v
    let V : Set S4 := U ∩ plusBase E p p
    have hV : IsOpen V := hU.inter (plus_base_open E p p)
    have hpV : p ∈ V := ⟨hp, plus_base_cover E p⟩
    exact plus_metric_on_fixed_frame E A hC hH p p V hV (fun _ hx => hx.2) σ τ
      (hσ.mono (fun _ hx => hx.1)) (hτ.mono (fun _ hx => hx.1)) p hpV v
  · intro E A
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    intro hA hC hH U hU σ τ hσ hτ p hp v
    let V : Set S4 := U ∩ minusBase E p p
    have hV : IsOpen V := hU.inter (minus_base_open E p p)
    have hpV : p ∈ V := ⟨hp, minus_base_cover E p⟩
    exact minus_metric_on_fixed_frame E A hC hH p p V hV (fun _ hx => hx.2) σ τ
      (hσ.mono (fun _ hx => hx.1)) (hτ.mono (fun _ hx => hx.1)) p hpV v

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:WHOLE_METRIC_DRAFT:NOT_PASS"; e.flush

set_option maxHeartbeats 200000 in
set_option maxSynthPendingDepth 4 in
private theorem plus_coordinate_transport (E : ASDSectors.NativeSU2Bundle.{u} S4) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (p₀ q : S4) (hq : q ∈ plusBase E p₀ p₀)
    (hqT : q ∈ (chartAt S4StereographicMetric.E4 p₀).source)
    (T : TangentSpace (𝓡 4) q →L[ℝ] TwistedPlus E q)
    (f : S4 → TensorModel) (G : TangentSpace (𝓡 4) q → TensorModel),
    (∀ v, plusEquiv E p₀ p₀ q hq (T v) = mvfderiv (𝓡 4) f q v + G v) →
    ∀ x : S4StereographicMetric.E4,
    ContinuousLinearMap.inCoordinates S4StereographicMetric.E4 (TangentSpace (𝓡 4))
      TensorModel (TwistedPlus E) p₀ q p₀ q T x = tensorDerivativeCoords f p₀ q x +
        G ((trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀).symmL ℝ q x) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro p₀ q hq hqT T f G h x
  have hf (z : TwistedPlus E q) :
      (trivializationAt TensorModel (TwistedPlus E) p₀).continuousLinearMapAt ℝ q z =
        plusEquiv E p₀ p₀ q hq z := by
    rw [(trivializationAt TensorModel (TwistedPlus E) p₀).continuousLinearMapAt_apply_of_mem ℝ hq]
    change (plusPretrivialization E p₀ p₀ (Bundle.TotalSpace.mk' TensorModel q z)).2 = _
    rw [congrFun (plus_pretrivialization_values E p₀ p₀).1 (Bundle.TotalSpace.mk' TensorModel q z)]
    simp only [dif_pos hq]
  unfold ContinuousLinearMap.inCoordinates tensorDerivativeCoords
  rw [inTangentCoordinates_eq (I := 𝓡 4) (I' := 𝓘(ℝ,TensorModel)) (id : S4 → S4)
    f (mfderiv (𝓡 4) 𝓘(ℝ,TensorModel) f) hqT (by simp)]
  simp only [id_eq]
  rw [← TangentBundle.symmL_trivializationAt_eq_core hqT]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hf]
  simpa [mvfderiv, TangentBundle.coordChange_model_space,
    NormedSpace.fromTangentSpace, tangentSpaceCastModel] using!
    h ((trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀).symmL ℝ q x)

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:PLUS_COORD_TRANSPORT_DRAFT:NOT_PASS"; e.flush

set_option maxHeartbeats 200000 in
set_option maxSynthPendingDepth 4 in
private theorem minus_coordinate_transport (E : ASDSectors.NativeSU2Bundle.{u} S4) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (p₀ q : S4) (hq : q ∈ minusBase E p₀ p₀)
    (hqT : q ∈ (chartAt S4StereographicMetric.E4 p₀).source)
    (T : TangentSpace (𝓡 4) q →L[ℝ] TwistedMinus E q)
    (f : S4 → TensorModel) (G : TangentSpace (𝓡 4) q → TensorModel),
    (∀ v, minusEquiv E p₀ p₀ q hq (T v) = mvfderiv (𝓡 4) f q v + G v) →
    ∀ x : S4StereographicMetric.E4,
    ContinuousLinearMap.inCoordinates S4StereographicMetric.E4 (TangentSpace (𝓡 4))
      TensorModel (TwistedMinus E) p₀ q p₀ q T x = tensorDerivativeCoords f p₀ q x +
        G ((trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀).symmL ℝ q x) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro p₀ q hq hqT T f G h x
  have hf (z : TwistedMinus E q) :
      (trivializationAt TensorModel (TwistedMinus E) p₀).continuousLinearMapAt ℝ q z =
        minusEquiv E p₀ p₀ q hq z := by
    rw [(trivializationAt TensorModel (TwistedMinus E) p₀).continuousLinearMapAt_apply_of_mem ℝ hq]
    change (minusPretrivialization E p₀ p₀ (Bundle.TotalSpace.mk' TensorModel q z)).2 = _
    rw [congrFun (minus_pretrivialization_values E p₀ p₀).1 (Bundle.TotalSpace.mk' TensorModel q z)]
    simp only [dif_pos hq]
  unfold ContinuousLinearMap.inCoordinates tensorDerivativeCoords
  rw [inTangentCoordinates_eq (I := 𝓡 4) (I' := 𝓘(ℝ,TensorModel)) (id : S4 → S4)
    f (mfderiv (𝓡 4) 𝓘(ℝ,TensorModel) f) hqT (by simp)]
  simp only [id_eq]
  rw [← TangentBundle.symmL_trivializationAt_eq_core hqT]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hf]
  simpa [mvfderiv, TangentBundle.coordChange_model_space,
    NormedSpace.fromTangentSpace, tangentSpaceCastModel] using!
    h ((trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀).symmL ℝ q x)

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:MINUS_COORD_TRANSPORT_DRAFT:NOT_PASS"; e.flush

set_option maxHeartbeats 200000 in
set_option maxSynthPendingDepth 4 in
private theorem plus_connection_column_coordinates (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀     (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • t q) p v = f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p)
    (σ : (q : S4) → TwistedPlus E q)
    (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) Set.univ)
    (p₀ q : S4) (hq : q ∈ plusBase E p₀ p₀)
    (hqT : q ∈ (chartAt S4StereographicMetric.E4 p₀).source)
    (x : S4StereographicMetric.E4),
    ContinuousLinearMap.inCoordinates S4StereographicMetric.E4 (TangentSpace (𝓡 4))
      TensorModel (TwistedPlus E) p₀ q p₀ q (tensorConnectionPlus E A σ q) x =
      tensorDerivativeCoords (fun q => ((plusPretrivialization E p₀ p₀)
        (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p₀ q x +
      (TensorProduct.mapL (S4NativeSpinBundles.matrixActionComplex (plusSpinGamma p₀ q
          ((trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀).symmL ℝ q x)))
        (ContinuousLinearMap.id ℂ SU2Model) +
      TensorProduct.mapL (ContinuousLinearMap.id ℂ H2)
        (S4NativeSpinBundles.matrixActionComplex (S4FundamentalConnectionCoordinates.fundamentalGamma E A p₀ q
          ((trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀).symmL ℝ q x)))) (((plusPretrivialization E p₀ p₀)
        (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hC σ hσ p₀ q hq hqT x
  let f : S4 → TensorModel := fun r => ((plusPretrivialization E p₀ p₀)
    (Bundle.TotalSpace.mk' TensorModel r (σ r))).2
  let G : TangentSpace (𝓡 4) q → TensorModel := fun v =>
    (TensorProduct.mapL (S4NativeSpinBundles.matrixActionComplex (plusSpinGamma p₀ q v))
        (ContinuousLinearMap.id ℂ SU2Model) +
      TensorProduct.mapL (ContinuousLinearMap.id ℂ H2)
        (S4NativeSpinBundles.matrixActionComplex
          (S4FundamentalConnectionCoordinates.fundamentalGamma E A p₀ q v))) (f q)
  apply plus_coordinate_transport E p₀ q hq hqT (tensorConnectionPlus E A σ q) f G ?_ x
  intro v
  exact
    tensor_connection_any_chart.1 E A hC p₀ p₀ (plusBase E p₀ p₀)
      (plus_base_open E p₀ p₀) (fun _ h => h) σ (hσ.mono (Set.subset_univ _)) q hq v

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:PLUS_CONNECTION_COLUMN_DRAFT:NOT_PASS"; e.flush

set_option maxHeartbeats 200000 in
set_option maxSynthPendingDepth 4 in
private theorem minus_connection_column_coordinates (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀     (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • t q) p v = f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p)
    (σ : (q : S4) → TwistedMinus E q)
    (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) Set.univ)
    (p₀ q : S4) (hq : q ∈ minusBase E p₀ p₀)
    (hqT : q ∈ (chartAt S4StereographicMetric.E4 p₀).source)
    (x : S4StereographicMetric.E4),
    ContinuousLinearMap.inCoordinates S4StereographicMetric.E4 (TangentSpace (𝓡 4))
      TensorModel (TwistedMinus E) p₀ q p₀ q (tensorConnectionMinus E A σ q) x =
      tensorDerivativeCoords (fun q => ((minusPretrivialization E p₀ p₀)
        (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) p₀ q x +
      (TensorProduct.mapL (S4NativeSpinBundles.matrixActionComplex (minusSpinGamma p₀ q
          ((trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀).symmL ℝ q x)))
        (ContinuousLinearMap.id ℂ SU2Model) +
      TensorProduct.mapL (ContinuousLinearMap.id ℂ H2)
        (S4NativeSpinBundles.matrixActionComplex (S4FundamentalConnectionCoordinates.fundamentalGamma E A p₀ q
          ((trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀).symmL ℝ q x)))) (((minusPretrivialization E p₀ p₀)
        (Bundle.TotalSpace.mk' TensorModel q (σ q))).2) := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hC σ hσ p₀ q hq hqT x
  let f : S4 → TensorModel := fun r => ((minusPretrivialization E p₀ p₀)
    (Bundle.TotalSpace.mk' TensorModel r (σ r))).2
  let G : TangentSpace (𝓡 4) q → TensorModel := fun v =>
    (TensorProduct.mapL (S4NativeSpinBundles.matrixActionComplex (minusSpinGamma p₀ q v))
        (ContinuousLinearMap.id ℂ SU2Model) +
      TensorProduct.mapL (ContinuousLinearMap.id ℂ H2)
        (S4NativeSpinBundles.matrixActionComplex
          (S4FundamentalConnectionCoordinates.fundamentalGamma E A p₀ q v))) (f q)
  apply minus_coordinate_transport E p₀ q hq hqT (tensorConnectionMinus E A σ q) f G ?_ x
  intro v
  exact
    tensor_connection_any_chart.2 E A hC p₀ p₀ (minusBase E p₀ p₀)
      (minus_base_open E p₀ p₀) (fun _ h => h) σ (hσ.mono (Set.subset_univ _)) q hq v

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:MINUS_CONNECTION_COLUMN_DRAFT:NOT_PASS"; e.flush

set_option maxHeartbeats 200000 in
set_option maxSynthPendingDepth 4 in
private theorem plus_hom_from_columns (E : ASDSectors.NativeSU2Bundle.{u} S4) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (T : (q : S4) → TangentSpace (𝓡 4) q →L[ℝ] TwistedPlus E q)
    (f : S4 → TensorModel) (p₀ : S4)
    (G : TangentBundle (𝓡 4) S4 → (TensorModel →L[ℂ] TensorModel)),
    ContMDiffAt (𝓡 4) 𝓘(ℝ,TensorModel) ∞ f p₀ →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,TensorModel →L[ℂ] TensorModel) ∞ G
      ((fun z : TangentBundle (𝓡 4) S4 => z.proj) ⁻¹' (plusBase E p₀ p₀)) →
    (∀ (q : S4), q ∈ plusBase E p₀ p₀ →
      q ∈ (chartAt S4StereographicMetric.E4 p₀).source → ∀ x : S4StereographicMetric.E4,
      ContinuousLinearMap.inCoordinates S4StereographicMetric.E4 (TangentSpace (𝓡 4))
        TensorModel (TwistedPlus E) p₀ q p₀ q (T q) x = tensorDerivativeCoords f p₀ q x +
        G (Bundle.TotalSpace.mk' S4StereographicMetric.E4 q
          ((trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀).symmL ℝ q x)) (f q)) →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,S4StereographicMetric.E4 →L[ℝ] TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' (S4StereographicMetric.E4 →L[ℝ] TensorModel) q (T q)) p₀ := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedPlus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  intro T f p₀ G hf hG hcoord
  have hD := tensorDerivativeCoords_smooth_at f p₀ hf
  let L : S4 → (S4StereographicMetric.E4 →L[ℝ] TensorModel) := fun q =>
    ContinuousLinearMap.inCoordinates S4StereographicMetric.E4 (TangentSpace (𝓡 4))
      TensorModel (TwistedPlus E) p₀ q p₀ q (T q) - tensorDerivativeCoords f p₀ q
  have hcols : ∀ i : Fin 4, ContMDiffAt (𝓡 4) 𝓘(ℝ,TensorModel) ∞
      (fun q => L q ((EuclideanSpace.basisFun (Fin 4) ℝ) i)) p₀ := by
    intro i
    have hg := tensor_gamma_column_smooth p₀ i (plusBase E p₀ p₀) (plus_base_open E p₀ p₀)
      (plus_base_cover E p₀) G hG f hf
    apply hg.congr_of_eventuallyEq
    filter_upwards [(plus_base_open E p₀ p₀).mem_nhds (plus_base_cover E p₀),
      (chartAt S4StereographicMetric.E4 p₀).open_source.mem_nhds
        (mem_chart_source S4StereographicMetric.E4 p₀)] with q hq hqT
    have hc := hcoord q hq hqT ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
    symm
    change G (Bundle.TotalSpace.mk' S4StereographicMetric.E4 q
      ((trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀).symmL ℝ q
        ((EuclideanSpace.basisFun (Fin 4) ℝ) i))) (f q) =
      L q ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
    dsimp [L]
    try simp only [ContinuousLinearMap.sub_apply]
    rw [hc]
    simp
  have hL := operator_smooth_of_columns L p₀ hcols
  have heq : (fun q => ContinuousLinearMap.inCoordinates S4StereographicMetric.E4 (TangentSpace (𝓡 4))
      TensorModel (TwistedPlus E) p₀ q p₀ q (T q)) =ᶠ[𝓝 p₀]
      (fun q => tensorDerivativeCoords f p₀ q + L q) := by
    filter_upwards with q
    dsimp [L]
    abel
  have hc := (hD.add hL).congr_of_eventuallyEq heq
  apply (contMDiffAt_hom_bundle (fun q : S4 =>
    Bundle.TotalSpace.mk' (S4StereographicMetric.E4 →L[ℝ] TensorModel) q (T q))).mpr
  exact ⟨contMDiffAt_id, hc⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:PLUS_HOM_FROM_COLUMNS_DRAFT:NOT_PASS"; e.flush

set_option maxHeartbeats 200000 in
set_option maxSynthPendingDepth 4 in
private theorem minus_hom_from_columns (E : ASDSectors.NativeSU2Bundle.{u} S4) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (T : (q : S4) → TangentSpace (𝓡 4) q →L[ℝ] TwistedMinus E q)
    (f : S4 → TensorModel) (p₀ : S4)
    (G : TangentBundle (𝓡 4) S4 → (TensorModel →L[ℂ] TensorModel)),
    ContMDiffAt (𝓡 4) 𝓘(ℝ,TensorModel) ∞ f p₀ →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,TensorModel →L[ℂ] TensorModel) ∞ G
      ((fun z : TangentBundle (𝓡 4) S4 => z.proj) ⁻¹' (minusBase E p₀ p₀)) →
    (∀ (q : S4), q ∈ minusBase E p₀ p₀ →
      q ∈ (chartAt S4StereographicMetric.E4 p₀).source → ∀ x : S4StereographicMetric.E4,
      ContinuousLinearMap.inCoordinates S4StereographicMetric.E4 (TangentSpace (𝓡 4))
        TensorModel (TwistedMinus E) p₀ q p₀ q (T q) x = tensorDerivativeCoords f p₀ q x +
        G (Bundle.TotalSpace.mk' S4StereographicMetric.E4 q
          ((trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀).symmL ℝ q x)) (f q)) →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,S4StereographicMetric.E4 →L[ℝ] TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' (S4StereographicMetric.E4 →L[ℝ] TensorModel) q (T q)) p₀ := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  intro T f p₀ G hf hG hcoord
  have hD := tensorDerivativeCoords_smooth_at f p₀ hf
  let L : S4 → (S4StereographicMetric.E4 →L[ℝ] TensorModel) := fun q =>
    ContinuousLinearMap.inCoordinates S4StereographicMetric.E4 (TangentSpace (𝓡 4))
      TensorModel (TwistedMinus E) p₀ q p₀ q (T q) - tensorDerivativeCoords f p₀ q
  have hcols : ∀ i : Fin 4, ContMDiffAt (𝓡 4) 𝓘(ℝ,TensorModel) ∞
      (fun q => L q ((EuclideanSpace.basisFun (Fin 4) ℝ) i)) p₀ := by
    intro i
    have hg := tensor_gamma_column_smooth p₀ i (minusBase E p₀ p₀) (minus_base_open E p₀ p₀)
      (minus_base_cover E p₀) G hG f hf
    apply hg.congr_of_eventuallyEq
    filter_upwards [(minus_base_open E p₀ p₀).mem_nhds (minus_base_cover E p₀),
      (chartAt S4StereographicMetric.E4 p₀).open_source.mem_nhds
        (mem_chart_source S4StereographicMetric.E4 p₀)] with q hq hqT
    have hc := hcoord q hq hqT ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
    symm
    change G (Bundle.TotalSpace.mk' S4StereographicMetric.E4 q
      ((trivializationAt S4StereographicMetric.E4 (TangentSpace (𝓡 4)) p₀).symmL ℝ q
        ((EuclideanSpace.basisFun (Fin 4) ℝ) i))) (f q) =
      L q ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
    dsimp [L]
    try simp only [ContinuousLinearMap.sub_apply]
    rw [hc]
    simp
  have hL := operator_smooth_of_columns L p₀ hcols
  have heq : (fun q => ContinuousLinearMap.inCoordinates S4StereographicMetric.E4 (TangentSpace (𝓡 4))
      TensorModel (TwistedMinus E) p₀ q p₀ q (T q)) =ᶠ[𝓝 p₀]
      (fun q => tensorDerivativeCoords f p₀ q + L q) := by
    filter_upwards with q
    dsimp [L]
    abel
  have hc := (hD.add hL).congr_of_eventuallyEq heq
  apply (contMDiffAt_hom_bundle (fun q : S4 =>
    Bundle.TotalSpace.mk' (S4StereographicMetric.E4 →L[ℝ] TensorModel) q (T q))).mpr
  exact ⟨contMDiffAt_id, hc⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:MINUS_HOM_FROM_COLUMNS_DRAFT:NOT_PASS"; e.flush

set_option maxHeartbeats 200000 in
set_option maxSynthPendingDepth 4 in
private theorem plus_connection_hom_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • t q) p v = f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p)
    (σ : (q : S4) → TwistedPlus E q),
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (∞ + 1)
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) Set.univ →
    ∀ p₀ : S4,
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,S4StereographicMetric.E4 →L[ℝ] TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' (S4StereographicMetric.E4 →L[ℝ] TensorModel) q
        (tensorConnectionPlus E A σ q)) p₀ := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC σ hσ p₀
  have hσSmooth : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) Set.univ := by simpa using hσ
  let f : S4 → TensorModel := fun q => ((plusPretrivialization E p₀ p₀)
    (Bundle.TotalSpace.mk' TensorModel q (σ q))).2
  have hf : ContMDiffAt (𝓡 4) 𝓘(ℝ,TensorModel) ∞ f p₀ :=
    plus_coordinate_smooth E σ p₀ (contMDiffOn_univ.mp hσSmooth p₀)
  let G : TangentBundle (𝓡 4) S4 → (TensorModel →L[ℂ] TensorModel) := fun z =>
    TensorProduct.mapL (S4NativeSpinBundles.matrixActionComplex (plusSpinGamma p₀ z.proj z.snd))
        (ContinuousLinearMap.id ℂ SU2Model) +
      TensorProduct.mapL (ContinuousLinearMap.id ℂ H2)
        (S4NativeSpinBundles.matrixActionComplex
          (S4FundamentalConnectionCoordinates.fundamentalGamma E A p₀ z.proj z.snd))
  have hG : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,TensorModel →L[ℂ] TensorModel) ∞ G
      ((fun z : TangentBundle (𝓡 4) S4 => z.proj) ⁻¹' (plusBase E p₀ p₀)) := by
    simpa [G, plusBase] using plus_tensor_gamma_smooth E A hA p₀ p₀
  apply plus_hom_from_columns E (fun q => tensorConnectionPlus E A σ q) f p₀ G hf hG
  intro q hq hqT x
  simpa [f, G] using plus_connection_column_coordinates E A hC σ hσSmooth p₀ q hq hqT x

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:PLUS_HOM_AT_DRAFT:NOT_PASS"; e.flush

set_option maxHeartbeats 200000 in
set_option maxSynthPendingDepth 4 in
private theorem minus_connection_hom_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber) :
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • t q) p v = f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p)
    (σ : (q : S4) → TwistedMinus E q),
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (∞ + 1)
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) Set.univ →
    ∀ p₀ : S4,
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,S4StereographicMetric.E4 →L[ℝ] TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' (S4StereographicMetric.E4 →L[ℝ] TensorModel) q
        (tensorConnectionMinus E A σ q)) p₀ := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC σ hσ p₀
  have hσSmooth : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) Set.univ := by simpa using hσ
  let f : S4 → TensorModel := fun q => ((minusPretrivialization E p₀ p₀)
    (Bundle.TotalSpace.mk' TensorModel q (σ q))).2
  have hf : ContMDiffAt (𝓡 4) 𝓘(ℝ,TensorModel) ∞ f p₀ :=
    minus_coordinate_smooth E σ p₀ (contMDiffOn_univ.mp hσSmooth p₀)
  let G : TangentBundle (𝓡 4) S4 → (TensorModel →L[ℂ] TensorModel) := fun z =>
    TensorProduct.mapL (S4NativeSpinBundles.matrixActionComplex (minusSpinGamma p₀ z.proj z.snd))
        (ContinuousLinearMap.id ℂ SU2Model) +
      TensorProduct.mapL (ContinuousLinearMap.id ℂ H2)
        (S4NativeSpinBundles.matrixActionComplex
          (S4FundamentalConnectionCoordinates.fundamentalGamma E A p₀ z.proj z.snd))
  have hG : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,TensorModel →L[ℂ] TensorModel) ∞ G
      ((fun z : TangentBundle (𝓡 4) S4 => z.proj) ⁻¹' (minusBase E p₀ p₀)) := by
    simpa [G, minusBase] using minus_tensor_gamma_smooth E A hA p₀ p₀
  apply minus_hom_from_columns E (fun q => tensorConnectionMinus E A σ q) f p₀ G hf hG
  intro q hq hqT x
  simpa [f, G] using minus_connection_column_coordinates E A hC σ hσSmooth p₀ q hq hqT x

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:MINUS_HOM_AT_DRAFT:NOT_PASS"; e.flush

theorem tensor_connection_hom_smooth :
(∀ (E:ASDSectors.NativeSU2Bundle.{u} S4)(A:CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p) → ∀ (σ:(q:S4)→TwistedPlus E q),
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (∞+1) (fun q=>Bundle.TotalSpace.mk' TensorModel q (σ q)) Set.univ →
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,S4StereographicMetric.E4→L[ℝ]TensorModel)) ∞
 (fun q:S4=>Bundle.TotalSpace.mk' (S4StereographicMetric.E4→L[ℝ]TensorModel) q (tensorConnectionPlus E A σ q)) Set.univ) ∧
(∀ (E:ASDSectors.NativeSU2Bundle.{u} S4)(A:CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p) → ∀ (σ:(q:S4)→TwistedMinus E q),
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (∞+1) (fun q=>Bundle.TotalSpace.mk' TensorModel q (σ q)) Set.univ →
 ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,S4StereographicMetric.E4→L[ℝ]TensorModel)) ∞
 (fun q:S4=>Bundle.TotalSpace.mk' (S4StereographicMetric.E4→L[ℝ]TensorModel) q (tensorConnectionMinus E A σ q)) Set.univ) := by
  constructor
  · intro E A
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    intro hA hC σ hσ
    apply contMDiffOn_univ.mpr
    intro p₀
    exact plus_connection_hom_smooth_at E A hA hC σ hσ p₀
  · intro E A
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    intro hA hC σ hσ
    apply contMDiffOn_univ.mpr
    intro p₀
    exact minus_connection_hom_smooth_at E A hA hC σ hσ p₀

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:WHOLE_HOM_DRAFT:NOT_PASS"; e.flush

theorem tensor_connection_covariant_smooth :
(∀ (E:ASDSectors.NativeSU2Bundle.{u} S4)(A:CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p) → CovariantDerivative.ContMDiffCovariantDerivative (tensorConnectionPlus E A) ∞) ∧
(∀ (E:ASDSectors.NativeSU2Bundle.{u} S4)(A:CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p) → CovariantDerivative.ContMDiffCovariantDerivative (tensorConnectionMinus E A) ∞) := by
  constructor
  · intro E A
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    intro hA hC
    exact ⟨⟨fun {σ} hσ => tensor_connection_hom_smooth.1 E A hA hC σ hσ⟩⟩
  · intro E A
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    intro hA hC
    exact ⟨⟨fun {σ} hσ => tensor_connection_hom_smooth.2 E A hA hC σ hσ⟩⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B160:WHOLE_COVARIANT_DRAFT:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal
