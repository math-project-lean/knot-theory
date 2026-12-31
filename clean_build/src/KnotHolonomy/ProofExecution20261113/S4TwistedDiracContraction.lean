import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordNamespaced
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Algebra.Order.Chebyshev

noncomputable section
open Set Function Bundle Manifold
open scoped BigOperators Topology Manifold TensorProduct InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedClifford
open S4NativeProjectedConnection

private abbrev S4 := S4StereographicMetric.S4
private abbrev E5 := S4StereographicMetric.E5
private abbrev H4 := S4NativeSpinBundles.H4
universe u

local instance h4Inner : InnerProductSpace ℂ H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
local instance plusReal (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    NormedSpace ℝ (TwistedPlus E p) := NormedSpace.restrictScalars ℝ ℂ (TwistedPlus E p)
local instance minusReal (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    NormedSpace ℝ (TwistedMinus E p) := NormedSpace.restrictScalars ℝ ℂ (TwistedMinus E p)
local instance plusTower (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    IsScalarTower ℝ ℂ (TwistedPlus E p) := IsScalarTower.restrictScalars ℝ ℂ (TwistedPlus E p)
local instance minusTower (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    IsScalarTower ℝ ℂ (TwistedMinus E p) := IsScalarTower.restrictScalars ℝ ℂ (TwistedMinus E p)
local instance plusComm (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    SMulCommClass ℂ ℝ (TwistedPlus E p) := IsScalarTower.to_smulCommClass'
local instance minusComm (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    SMulCommClass ℂ ℝ (TwistedMinus E p) := IsScalarTower.to_smulCommClass'
local instance plusComm' (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    SMulCommClass ℝ ℂ (TwistedPlus E p) := IsScalarTower.to_smulCommClass
local instance minusComm' (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    SMulCommClass ℝ ℂ (TwistedMinus E p) := IsScalarTower.to_smulCommClass

local instance plusBounded (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    IsBoundedSMul ℂ (TwistedPlus E p) := NormedSpace.toIsBoundedSMul (𝕜 := ℂ) (E := TwistedPlus E p)
local instance minusBounded (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    IsBoundedSMul ℂ (TwistedMinus E p) := NormedSpace.toIsBoundedSMul (𝕜 := ℂ) (E := TwistedMinus E p)
local instance plusContinuous (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    ContinuousSMul ℂ (TwistedPlus E p) := IsBoundedSMul.continuousSMul
local instance minusContinuous (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    ContinuousSMul ℂ (TwistedMinus E p) := IsBoundedSMul.continuousSMul
local instance plusConstContinuous (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    ContinuousConstSMul ℂ (TwistedPlus E p) := ContinuousSMul.continuousConstSMul
local instance minusConstContinuous (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    ContinuousConstSMul ℂ (TwistedMinus E p) := ContinuousSMul.continuousConstSMul
private def projected (p : S4) (a : Fin 5) : TangentSpace (𝓡 4) p :=
  tangentProjection p (EuclideanSpace.single a (1 : ℝ))

run_cmd do let e ← IO.getStderr; e.putStrLn "B153:DATA_BEGIN:NOT_PASS"; e.flush

private def evalReal (p : S4) (v : TangentSpace (𝓡 4) p) :
    (TangentSpace (𝓡 4) p →L[ℝ] ℝ) →L[ℝ] ℝ :=
  { toFun := fun J => J v
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    cont := continuous_eval_const v }
def roundSharp (p : S4) : (TangentSpace (𝓡 4) p →L[ℝ] ℝ) →L[ℝ] TangentSpace (𝓡 4) p :=
  ∑ a : Fin 5, (evalReal p (projected p a)).smulRight (projected p a)

private def evalPlus (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4)
    (v : TangentSpace (𝓡 4) p) :
    (TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p) →L[ℂ] TwistedPlus E p :=
  { toFun := fun J => J v
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    cont := continuous_eval_const v }

private def evalMinus (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4)
    (v : TangentSpace (𝓡 4) p) :
    (TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p) →L[ℂ] TwistedMinus E p :=
  { toFun := fun J => J v
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    cont := continuous_eval_const v }
def cliffordContractPlus (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    (TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p) →L[ℂ] TwistedMinus E p :=
  ∑ a : Fin 5, (twistedCliffordPlus E p (projected p a)).comp (evalPlus E p (projected p a))

def cliffordContractMinus (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    (TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p) →L[ℂ] TwistedPlus E p :=
  ∑ a : Fin 5, (twistedCliffordMinus E p (projected p a)).comp (evalMinus E p (projected p a))

run_cmd do let e ← IO.getStderr; e.putStrLn "B153:DATA_END:NOT_PASS"; e.flush

theorem contraction_data_values :
  ((fun (p : S4) (α : TangentSpace (𝓡 4) p →L[ℝ] ℝ) => roundSharp p α) = (fun (p : S4) (α : TangentSpace (𝓡 4) p →L[ℝ] ℝ) => ∑ a : Fin 5, α (tangentProjection p (EuclideanSpace.single a (1 : ℝ))) • (tangentProjection p (EuclideanSpace.single a (1 : ℝ))))) ∧
((fun (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (J : TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p) => cliffordContractPlus E p J) = (fun (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (J : TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p) => ∑ a : Fin 5, twistedCliffordPlus E p (tangentProjection p (EuclideanSpace.single a (1 : ℝ))) (J (tangentProjection p (EuclideanSpace.single a (1 : ℝ)))))) ∧
((fun (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (J : TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p) => cliffordContractMinus E p J) = (fun (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (J : TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p) => ∑ a : Fin 5, twistedCliffordMinus E p (tangentProjection p (EuclideanSpace.single a (1 : ℝ))) (J (tangentProjection p (EuclideanSpace.single a (1 : ℝ)))))) := by
  simp [roundSharp, cliffordContractPlus, cliffordContractMinus, projected, evalReal, evalPlus, evalMinus]

open Module

private theorem projected_inner (p : S4) (a : Fin 5) (v : TangentSpace (𝓡 4) p) :
    S4StereographicMetric.roundInner p (projected p a) v =
      inner ℝ (EuclideanSpace.single a (1 : ℝ))
        (S4OutwardNativeOrientation.ambientColumn p v) := by
  change inner ℝ (S4OutwardNativeOrientation.ambientColumn p (projected p a))
    (S4OutwardNativeOrientation.ambientColumn p v) = _
  rw [show S4OutwardNativeOrientation.ambientColumn p (projected p a) =
    EuclideanSpace.single a (1 : ℝ) -
      (inner ℝ (p : E5) (EuclideanSpace.single a (1 : ℝ))) • (p : E5) from
    projection_values.1 p _]
  have hv : inner ℝ (p : E5) (S4OutwardNativeOrientation.ambientColumn p v) = 0 := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    exact (ambientTangentEquiv p v).property
  simp [inner_sub_left, inner_smul_left, hv]

private theorem projected_tight_frame (p : S4) (v : TangentSpace (𝓡 4) p) :
    (∑ a : Fin 5, S4StereographicMetric.roundInner p (projected p a) v • projected p a) = v := by
  simp_rw [projected_inner]
  change (∑ a : Fin 5, inner ℝ (EuclideanSpace.single a (1 : ℝ))
    (S4OutwardNativeOrientation.ambientColumn p v) •
    tangentProjection p (EuclideanSpace.single a (1 : ℝ))) = v
  simp_rw [← map_smul]
  rw [← map_sum]
  rw [(show (∑ a : Fin 5, inner ℝ (EuclideanSpace.single a (1 : ℝ))
      (S4OutwardNativeOrientation.ambientColumn p v) • EuclideanSpace.single a (1 : ℝ)) =
      S4OutwardNativeOrientation.ambientColumn p v by
        simpa only [EuclideanSpace.basisFun_apply] using
          (EuclideanSpace.basisFun (Fin 5) ℝ).sum_repr' (S4OutwardNativeOrientation.ambientColumn p v))]
  exact projection_values.2 p v
theorem roundSharp_metric_dual :
    ∀ (p : S4) (α : TangentSpace (𝓡 4) p →L[ℝ] ℝ) (v : TangentSpace (𝓡 4) p),
      S4StereographicMetric.roundInner p (roundSharp p α) v = α v := by
  intro p α v
  have h : roundSharp p α = ∑ a : Fin 5, α (projected p a) • projected p a := by
    simp [roundSharp, evalReal]
  calc
    S4StereographicMetric.roundInner p (roundSharp p α) v =
        ∑ a : Fin 5, α (projected p a) * S4StereographicMetric.roundInner p (projected p a) v := by
      rw [h]
      change inner ℝ (S4OutwardNativeOrientation.ambientColumn p
        (∑ a : Fin 5, α (projected p a) • projected p a))
        (S4OutwardNativeOrientation.ambientColumn p v) = _
      simp only [S4OutwardNativeOrientation.ambientColumn, S4StereographicMetric.roundInner, map_sum, map_smul, sum_inner, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    _ = α (∑ a : Fin 5, S4StereographicMetric.roundInner p (projected p a) v • projected p a) := by
      simp [map_sum, mul_comm]
    _ = α v := by rw [projected_tight_frame]
theorem round_orthonormal_basis_exists :
    ∀ (p : S4), ∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p), ∀ i j : Fin 4,
      S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0 := by
  intro p
  letI : Fact (Module.finrank ℝ E5 = 4 + 1) := ⟨by simp [E5, finrank_euclideanSpace_fin]⟩
  let ob := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 4
    (ne_zero_of_mem_unit_sphere p)
  let b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p) := ob.toBasis.map (ambientTangentEquiv p).symm
  refine ⟨b, ?_⟩
  intro i j
  change inner ℝ ((ambientTangentEquiv p (b i) : OrthogonalTangent p) : E5)
    ((ambientTangentEquiv p (b j) : OrthogonalTangent p) : E5) = _
  simpa [b] using (orthonormal_iff_ite.mp ob.orthonormal i j)
private def plusTangentLinear (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    TangentSpace (𝓡 4) p →ₗ[ℝ] (TwistedPlus E p →L[ℂ] TwistedMinus E p) where
  toFun := twistedCliffordPlus E p
  map_add' v w := by
    simpa using twisted_clifford_real_tangent_linearity.1 E p v w 1
  map_smul' r v := by
    have hzero : twistedCliffordPlus E p 0 = 0 := by
      ext z
      have h := congrArg (fun f : TwistedPlus E p →L[ℂ] TwistedMinus E p => f z)
        (twisted_clifford_real_tangent_linearity.1 E p 0 0 1)
      have hz : twistedCliffordPlus E p 0 z + 0 = twistedCliffordPlus E p 0 z + twistedCliffordPlus E p 0 z := by
        simpa only [one_smul, add_zero, ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply] using h
      exact (add_left_cancel hz).symm
    simpa [hzero] using twisted_clifford_real_tangent_linearity.1 E p 0 v r

private def minusTangentLinear (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    TangentSpace (𝓡 4) p →ₗ[ℝ] (TwistedMinus E p →L[ℂ] TwistedPlus E p) where
  toFun := twistedCliffordMinus E p
  map_add' v w := by
    simpa using twisted_clifford_real_tangent_linearity.2 E p v w 1
  map_smul' r v := by
    have hzero : twistedCliffordMinus E p 0 = 0 := by
      ext z
      have h := congrArg (fun f : TwistedMinus E p →L[ℂ] TwistedPlus E p => f z)
        (twisted_clifford_real_tangent_linearity.2 E p 0 0 1)
      have hz : twistedCliffordMinus E p 0 z + 0 = twistedCliffordMinus E p 0 z + twistedCliffordMinus E p 0 z := by
        simpa only [one_smul, add_zero, ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply] using h
      exact (add_left_cancel hz).symm
    simpa [hzero] using twisted_clifford_real_tangent_linearity.2 E p 0 v r
theorem contraction_rank_one_symbol :
  (∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (α : TangentSpace (𝓡 4) p →L[ℝ] ℝ) (z : TwistedPlus E p),
 cliffordContractPlus E p (α.smulRight z) = twistedCliffordPlus E p (roundSharp p α) z) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (α : TangentSpace (𝓡 4) p →L[ℝ] ℝ) (z : TwistedMinus E p),
 cliffordContractMinus E p (α.smulRight z) = twistedCliffordMinus E p (roundSharp p α) z) := by
  constructor <;> intro E p α z
  · change (∑ a : Fin 5, twistedCliffordPlus E p (projected p a) (α (projected p a) • z)) =
      plusTangentLinear E p (∑ a : Fin 5, α (projected p a) • projected p a) z
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    apply Finset.sum_congr rfl
    intro a ha
    exact (twistedCliffordPlus E p (projected p a)).toLinearMap.map_smul_of_tower _ _
  · change (∑ a : Fin 5, twistedCliffordMinus E p (projected p a) (α (projected p a) • z)) =
      minusTangentLinear E p (∑ a : Fin 5, α (projected p a) • projected p a) z
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    apply Finset.sum_congr rfl
    intro a ha
    exact (twistedCliffordMinus E p (projected p a)).toLinearMap.map_smul_of_tower _ _
theorem contraction_symbol_clifford_ellipticity :
  (∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (α : TangentSpace (𝓡 4) p →L[ℝ] ℝ) (z : TwistedPlus E p),
 cliffordContractMinus E p (α.smulRight (cliffordContractPlus E p (α.smulRight z))) =
  ((-S4StereographicMetric.roundInner p (roundSharp p α) (roundSharp p α) : ℝ) : ℂ) • z ∧
 ‖cliffordContractPlus E p (α.smulRight z)‖ ^ 2 =
  S4StereographicMetric.roundInner p (roundSharp p α) (roundSharp p α) * ‖z‖ ^ 2) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (α : TangentSpace (𝓡 4) p →L[ℝ] ℝ) (z : TwistedMinus E p),
 cliffordContractPlus E p (α.smulRight (cliffordContractMinus E p (α.smulRight z))) =
  ((-S4StereographicMetric.roundInner p (roundSharp p α) (roundSharp p α) : ℝ) : ℂ) • z ∧
 ‖cliffordContractMinus E p (α.smulRight z)‖ ^ 2 =
  S4StereographicMetric.roundInner p (roundSharp p α) (roundSharp p α) * ‖z‖ ^ 2) := by
  constructor <;> intro E p α z
  · rw [contraction_rank_one_symbol.1, contraction_rank_one_symbol.2]
    constructor
    · have h := twisted_clifford_relations.1 E p (roundSharp p α) (roundSharp p α) z
      have h' := congrArg (fun x : TwistedPlus E p => ((2 : ℂ)⁻¹) • x) h
      have hh : ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) = 1 := by norm_num
      have hs : (2 : ℂ)⁻¹ * ((-2 : ℂ) * (S4StereographicMetric.roundInner p (roundSharp p α) (roundSharp p α) : ℂ)) =
          -(S4StereographicMetric.roundInner p (roundSharp p α) (roundSharp p α) : ℂ) := by ring
      simp only [smul_add, ← add_smul, smul_smul, hh, one_smul, hs] at h'
      rw [Complex.ofReal_neg]
      exact h'
    · exact twisted_clifford_norm_square.1 E p (roundSharp p α) z
  · rw [contraction_rank_one_symbol.2, contraction_rank_one_symbol.1]
    constructor
    · have h := twisted_clifford_relations.2 E p (roundSharp p α) (roundSharp p α) z
      have h' := congrArg (fun x : TwistedMinus E p => ((2 : ℂ)⁻¹) • x) h
      have hh : ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) = 1 := by norm_num
      have hs : (2 : ℂ)⁻¹ * ((-2 : ℂ) * (S4StereographicMetric.roundInner p (roundSharp p α) (roundSharp p α) : ℂ)) =
          -(S4StereographicMetric.roundInner p (roundSharp p α) (roundSharp p α) : ℂ) := by ring
      simp only [smul_add, ← add_smul, smul_smul, hh, one_smul, hs] at h'
      rw [Complex.ofReal_neg]
      exact h'
    · exact twisted_clifford_norm_square.2 E p (roundSharp p α) z
private theorem frame_coordinates (p : S4) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (v : TangentSpace (𝓡 4) p) (i : Fin 4) :
    b.repr v i = S4StereographicMetric.roundInner p (b i) v := by
  have h : S4StereographicMetric.roundInner p (b i) v =
      ∑ j : Fin 4, b.repr v j * S4StereographicMetric.roundInner p (b i) (b j) := by
    calc
      S4StereographicMetric.roundInner p (b i) v =
          S4StereographicMetric.roundInner p (b i) (∑ j : Fin 4, b.repr v j • b j) :=
        congrArg (S4StereographicMetric.roundInner p (b i)) (b.sum_repr v).symm
      _ = _ := by
        simp only [S4StereographicMetric.roundInner, map_sum, map_smul, inner_sum, inner_smul_right, smul_eq_mul]
  simpa only [hb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h.symm

private theorem projected_frame_coefficients (p : S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (i j : Fin 4) :
    (∑ a : Fin 5, S4StereographicMetric.roundInner p (b i) (projected p a) *
      S4StereographicMetric.roundInner p (b j) (projected p a)) = if i = j then 1 else 0 := by
  have h : S4StereographicMetric.roundInner p (b i) (b j) =
      ∑ a : Fin 5, S4StereographicMetric.roundInner p (projected p a) (b j) *
        S4StereographicMetric.roundInner p (b i) (projected p a) := by
    calc
      S4StereographicMetric.roundInner p (b i) (b j) =
          S4StereographicMetric.roundInner p (b i)
            (∑ a : Fin 5, S4StereographicMetric.roundInner p (projected p a) (b j) • projected p a) :=
        congrArg (S4StereographicMetric.roundInner p (b i)) (projected_tight_frame p (b j)).symm
      _ = _ := by
        simp only [S4StereographicMetric.roundInner, map_sum, map_smul, inner_sum, inner_smul_right, smul_eq_mul]
  rw [hb] at h
  apply Eq.trans _ h.symm
  apply Finset.sum_congr rfl
  intro a ha
  rw [mul_comm]
  congr 1
  exact real_inner_comm _ _
private theorem norm_sum_four {V : Type*} [NormedAddCommGroup V] (f : Fin 4 → V) :
    ‖∑ i : Fin 4, f i‖ ^ 2 ≤ 4 * ∑ i : Fin 4, ‖f i‖ ^ 2 := by
  have h := norm_sum_le Finset.univ f
  have hs : (∑ i : Fin 4, ‖f i‖) ^ 2 ≤ 4 * ∑ i : Fin 4, ‖f i‖ ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin 4 => ‖f i‖))
  have hn : 0 ≤ ‖∑ i : Fin 4, f i‖ := norm_nonneg _
  have hm : 0 ≤ ∑ i : Fin 4, ‖f i‖ := Finset.sum_nonneg (by intros; exact norm_nonneg _)
  nlinarith
private theorem plus_bound_given_frame (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (J : TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p)
    (h : cliffordContractPlus E p J = ∑ i : Fin 4, twistedCliffordPlus E p (b i) (J (b i))) :
    ‖cliffordContractPlus E p J‖ ^ 2 ≤ 4 * ∑ i : Fin 4, ‖J (b i)‖ ^ 2 := by
  rw [h]
  calc
    ‖∑ i : Fin 4, twistedCliffordPlus E p (b i) (J (b i))‖ ^ 2 ≤
        4 * ∑ i : Fin 4, ‖twistedCliffordPlus E p (b i) (J (b i))‖ ^ 2 :=
      norm_sum_four (V := TwistedMinus E p) (fun i : Fin 4 => twistedCliffordPlus E p (b i) (J (b i)))
    _ = 4 * ∑ i : Fin 4, ‖J (b i)‖ ^ 2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have he := twisted_clifford_norm_square.1 E p (b i) (J (b i))
      simpa only [hb i i, ite_true, one_mul] using he

private theorem minus_bound_given_frame (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (J : TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p)
    (h : cliffordContractMinus E p J = ∑ i : Fin 4, twistedCliffordMinus E p (b i) (J (b i))) :
    ‖cliffordContractMinus E p J‖ ^ 2 ≤ 4 * ∑ i : Fin 4, ‖J (b i)‖ ^ 2 := by
  rw [h]
  calc
    ‖∑ i : Fin 4, twistedCliffordMinus E p (b i) (J (b i))‖ ^ 2 ≤
        4 * ∑ i : Fin 4, ‖twistedCliffordMinus E p (b i) (J (b i))‖ ^ 2 :=
      norm_sum_four (V := TwistedPlus E p) (fun i : Fin 4 => twistedCliffordMinus E p (b i) (J (b i)))
    _ = 4 * ∑ i : Fin 4, ‖J (b i)‖ ^ 2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have he := twisted_clifford_norm_square.2 E p (b i) (J (b i))
      simpa only [hb i i, ite_true, one_mul] using he
private theorem plus_frame_candidate (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (J : TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p) :
    cliffordContractPlus E p J = ∑ i : Fin 4, twistedCliffordPlus E p (b i) (J (b i)) := by
  let A (a : Fin 5) (i : Fin 4) := b.repr (projected p a) i
  let X (i j : Fin 4) := twistedCliffordPlus E p (b i) (J (b j))
  have hc (a : Fin 5) : twistedCliffordPlus E p (projected p a) =
      ∑ i : Fin 4, A a i • twistedCliffordPlus E p (b i) := by
    change plusTangentLinear E p (projected p a) = ∑ i : Fin 4, A a i • plusTangentLinear E p (b i)
    dsimp only [A]
    simp_rw [← map_smul]
    rw [← map_sum, b.sum_repr]
  have hj (a : Fin 5) : J (projected p a) = ∑ i : Fin 4, A a i • J (b i) := by
    dsimp only [A]
    simp_rw [← map_smul]
    rw [← map_sum, b.sum_repr]
  have hcoeff (i j : Fin 4) : (∑ a : Fin 5, A a i * A a j) = if i = j then 1 else 0 := by
    simp only [A, frame_coordinates p b hb]
    exact projected_frame_coefficients p b hb i j
  calc
    cliffordContractPlus E p J = ∑ a : Fin 5, twistedCliffordPlus E p (projected p a) (J (projected p a)) := by
      simp [cliffordContractPlus, evalPlus]
    _ = ∑ a : Fin 5, ∑ i : Fin 4, ∑ j : Fin 4, (A a i * A a j) • X i j := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [hc a, hj a]
      simp only [X, map_sum, Finset.smul_sum, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hscalar : twistedCliffordPlus E p (b i) (A a j • J (b j)) = A a j • twistedCliffordPlus E p (b i) (J (b j)) := by
        exact (twistedCliffordPlus E p (b i)).map_smul_of_tower (A a j) (J (b j))
      rw [hscalar, smul_smul]
    _ = ∑ i : Fin 4, ∑ j : Fin 4, (∑ a : Fin 5, A a i * A a j) • X i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = ∑ i : Fin 4, twistedCliffordPlus E p (b i) (J (b i)) := by
      simp [hcoeff, X]
private theorem minus_frame_candidate (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (J : TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p) :
    cliffordContractMinus E p J = ∑ i : Fin 4, twistedCliffordMinus E p (b i) (J (b i)) := by
  let A (a : Fin 5) (i : Fin 4) := b.repr (projected p a) i
  let X (i j : Fin 4) := twistedCliffordMinus E p (b i) (J (b j))
  have hc (a : Fin 5) : twistedCliffordMinus E p (projected p a) =
      ∑ i : Fin 4, A a i • twistedCliffordMinus E p (b i) := by
    change minusTangentLinear E p (projected p a) = ∑ i : Fin 4, A a i • minusTangentLinear E p (b i)
    dsimp only [A]
    simp_rw [← map_smul]
    rw [← map_sum, b.sum_repr]
  have hj (a : Fin 5) : J (projected p a) = ∑ i : Fin 4, A a i • J (b i) := by
    dsimp only [A]
    simp_rw [← map_smul]
    rw [← map_sum, b.sum_repr]
  have hcoeff (i j : Fin 4) : (∑ a : Fin 5, A a i * A a j) = if i = j then 1 else 0 := by
    simp only [A, frame_coordinates p b hb]
    exact projected_frame_coefficients p b hb i j
  calc
    cliffordContractMinus E p J = ∑ a : Fin 5, twistedCliffordMinus E p (projected p a) (J (projected p a)) := by
      simp [cliffordContractMinus, evalMinus]
    _ = ∑ a : Fin 5, ∑ i : Fin 4, ∑ j : Fin 4, (A a i * A a j) • X i j := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [hc a, hj a]
      simp only [X, map_sum, Finset.smul_sum, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hscalar : twistedCliffordMinus E p (b i) (A a j • J (b j)) = A a j • twistedCliffordMinus E p (b i) (J (b j)) := by
        exact (twistedCliffordMinus E p (b i)).map_smul_of_tower (A a j) (J (b j))
      rw [hscalar, smul_smul]
    _ = ∑ i : Fin 4, ∑ j : Fin 4, (∑ a : Fin 5, A a i * A a j) • X i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = ∑ i : Fin 4, twistedCliffordMinus E p (b i) (J (b i)) := by
      simp [hcoeff, X]
theorem contraction_frame_independent :
  (∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
 (∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) → ∀ (J : TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p),
 cliffordContractPlus E p J = ∑ i : Fin 4, twistedCliffordPlus E p (b i) (J (b i))) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
 (∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) → ∀ (J : TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p),
 cliffordContractMinus E p J = ∑ i : Fin 4, twistedCliffordMinus E p (b i) (J (b i))) := by
  exact ⟨plus_frame_candidate, minus_frame_candidate⟩

theorem contraction_intrinsic_bound :
  (∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
 (∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) → ∀ (J : TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p),
 ‖cliffordContractPlus E p J‖ ^ 2 ≤ 4 * ∑ i : Fin 4, ‖J (b i)‖ ^ 2) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
 (∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) → ∀ (J : TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p),
 ‖cliffordContractMinus E p J‖ ^ 2 ≤ 4 * ∑ i : Fin 4, ‖J (b i)‖ ^ 2) := by
  constructor <;> intro E p b hb J
  · exact plus_bound_given_frame E p b hb J (plus_frame_candidate E p b hb J)
  · exact minus_bound_given_frame E p b hb J (minus_frame_candidate E p b hb J)

end KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction
-- Reuse the exact named dictionaries for appended expected TYPE/value checks.
attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.h4Inner
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusConstContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusConstContinuous































