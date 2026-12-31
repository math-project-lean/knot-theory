import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import KnotHolonomy.ProofExecution20261113.S4NativeClifford
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts
universe u

local instance : InnerProductSpace ℂ H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)

run_cmd do let e ← IO.getStderr; e.putStrLn "B142:BEGIN:NOT_PASS"; e.flush

def twistedCliffordPlus (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4)
    (v : TangentSpace (𝓡 4) p) : TwistedPlus E p →L[ℂ] TwistedMinus E p :=
  TensorProduct.mapL (LinearMap.toContinuousLinearMap (nativeCliffordPlus p v))
    (ContinuousLinearMap.id ℂ (E.Fiber p))

def twistedCliffordMinus (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4)
    (v : TangentSpace (𝓡 4) p) : TwistedMinus E p →L[ℂ] TwistedPlus E p :=
  TensorProduct.mapL (LinearMap.toContinuousLinearMap (nativeCliffordMinus p v))
    (ContinuousLinearMap.id ℂ (E.Fiber p))

run_cmd do let e ← IO.getStderr; e.putStrLn "B142:DATA_END:NOT_PASS"; e.flush

theorem twisted_clifford_data_values :
  (twistedCliffordPlus = (fun (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (v : TangentSpace (𝓡 4) p) => TensorProduct.mapL (LinearMap.toContinuousLinearMap (S4NativeSpinBundles.nativeCliffordPlus p v)) (ContinuousLinearMap.id ℂ (E.Fiber p)))) ∧
(twistedCliffordMinus = (fun (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (v : TangentSpace (𝓡 4) p) => TensorProduct.mapL (LinearMap.toContinuousLinearMap (S4NativeSpinBundles.nativeCliffordMinus p v)) (ContinuousLinearMap.id ℂ (E.Fiber p)))) := by
  exact ⟨rfl, rfl⟩

theorem twisted_clifford_tmul :
  (∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (v : TangentSpace (𝓡 4) p) (z : NativePlus p) (e : E.Fiber p), twistedCliffordPlus E p v (z ⊗ₜ[ℂ] e) = (S4NativeSpinBundles.nativeCliffordPlus p v z) ⊗ₜ[ℂ] e) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (v : TangentSpace (𝓡 4) p) (z : NativeMinus p) (e : E.Fiber p), twistedCliffordMinus E p v (z ⊗ₜ[ℂ] e) = (S4NativeSpinBundles.nativeCliffordMinus p v z) ⊗ₜ[ℂ] e) := by
  constructor <;> intro E p v z e
  · simp [twistedCliffordPlus]
  · simp [twistedCliffordMinus]

theorem twisted_clifford_relations :
  (∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (v w : TangentSpace (𝓡 4) p) (z : TwistedPlus E p), twistedCliffordMinus E p v (twistedCliffordPlus E p w z) + twistedCliffordMinus E p w (twistedCliffordPlus E p v z) = ((-2 : ℂ) * (S4StereographicMetric.roundInner p v w : ℂ)) • z) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (v w : TangentSpace (𝓡 4) p) (z : TwistedMinus E p), twistedCliffordPlus E p v (twistedCliffordMinus E p w z) + twistedCliffordPlus E p w (twistedCliffordMinus E p v z) = ((-2 : ℂ) * (S4StereographicMetric.roundInner p v w : ℂ)) • z) := by
  constructor <;> intro E p v w z
  · induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [twisted_clifford_tmul.1, twisted_clifford_tmul.2,
        ← TensorProduct.add_tmul, TensorProduct.smul_tmul']
      rw [(nativeClifford_chiral_relations p v w).1 x]
    | add x y hx hy =>
      simp only [map_add, smul_add]
      rw [add_add_add_comm, hx, hy]
  · induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [twisted_clifford_tmul.1, twisted_clifford_tmul.2,
        ← TensorProduct.add_tmul, TensorProduct.smul_tmul']
      rw [(nativeClifford_chiral_relations p v w).2 x]
    | add x y hx hy =>
      simp only [map_add, smul_add]
      rw [add_add_add_comm, hx, hy]

run_cmd do let e ← IO.getStderr; e.putStrLn "B142:RELATIONS_END:NOT_PASS"; e.flush

private theorem act_inner_adjoint (A : Mat4) (x y : H4) :
    inner ℂ (act A x) y = inner ℂ x (act Aᴴ y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, act, S4ProjectorFrames.pact,
    Matrix.star_mulVec]
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]

private theorem native_skew (p : S4) (v : TangentSpace (𝓡 4) p)
    (z : NativePlus p) (w : NativeMinus p) :
    inner ℂ (nativeCliffordPlus p v z) w =
      -inner ℂ z (nativeCliffordMinus p v w) := by
  change inner ℂ (act (S4NativeClifford.nativeClifford p v) z.1) w.1 =
    -inner ℂ z.1 (act (S4NativeClifford.nativeClifford p v) w.1)
  rw [act_inner_adjoint, (S4NativeClifford.native_clifford_contract.2.1 p v v).2.1]
  simp [act, S4ProjectorFrames.pact, Matrix.neg_mulVec]

theorem twisted_clifford_skew_pairing :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (v : TangentSpace (𝓡 4) p) (z : TwistedPlus E p) (w : TwistedMinus E p), inner ℂ (twistedCliffordPlus E p v z) w = -inner ℂ z (twistedCliffordMinus E p v w) := by
  intro E p v z w
  induction z using TensorProduct.inductionOn with
  | tmul x e =>
    induction w using TensorProduct.inductionOn with
    | tmul y f =>
      rw [twisted_clifford_tmul.1, twisted_clifford_tmul.2,
        TensorProduct.inner_tmul, TensorProduct.inner_tmul, native_skew]
      simp
    | add y f hy hf =>
      simp only [TensorProduct.inner_def] at hy hf ⊢
      simp only [map_add, hy, hf, neg_add]
  | add x e hx he =>
    simp only [TensorProduct.inner_def] at hx he ⊢
    simp only [map_add, LinearMap.add_apply, hx, he, neg_add]

run_cmd do let e ← IO.getStderr; e.putStrLn "B142:SKEW_END:NOT_PASS"; e.flush

theorem twisted_clifford_norm_square :
  (∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (v : TangentSpace (𝓡 4) p) (z : TwistedPlus E p), ‖twistedCliffordPlus E p v z‖ ^ 2 = S4StereographicMetric.roundInner p v v * ‖z‖ ^ 2) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (v : TangentSpace (𝓡 4) p) (z : TwistedMinus E p), ‖twistedCliffordMinus E p v z‖ ^ 2 = S4StereographicMetric.roundInner p v v * ‖z‖ ^ 2) := by
  constructor <;> intro E p v z
  · have h := (twisted_clifford_relations.1 E p v v z)
    have hc : twistedCliffordMinus E p v (twistedCliffordPlus E p v z) =
        (-(S4StereographicMetric.roundInner p v v : ℂ)) • z := by
      have h' := congrArg (fun x : TwistedPlus E p => ((2 : ℂ)⁻¹) • x) h
      have hh : ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) = 1 := by norm_num
      have hs : (2 : ℂ)⁻¹ * ((-2 : ℂ) * (S4StereographicMetric.roundInner p v v : ℂ)) =
          -(S4StereographicMetric.roundInner p v v : ℂ) := by ring
      simp only [smul_add, ← add_smul, smul_smul, hh, one_smul, hs] at h'
      exact h'
    have hs := twisted_clifford_skew_pairing E p v z (twistedCliffordPlus E p v z)
    rw [hc] at hs
    simp [TensorProduct.inner_def] at hs
    have hr := congrArg Complex.re hs
    have hn1 := inner_self_eq_norm_sq (𝕜 := ℂ) (twistedCliffordPlus E p v z)
    have hn2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
    simp only [TensorProduct.inner_def] at hn1 hn2
    rw [← hn1, ← hn2]
    simpa using hr
  · have h := (twisted_clifford_relations.2 E p v v z)
    have hc : twistedCliffordPlus E p v (twistedCliffordMinus E p v z) =
        (-(S4StereographicMetric.roundInner p v v : ℂ)) • z := by
      have h' := congrArg (fun x : TwistedMinus E p => ((2 : ℂ)⁻¹) • x) h
      have hh : ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) = 1 := by norm_num
      have hs : (2 : ℂ)⁻¹ * ((-2 : ℂ) * (S4StereographicMetric.roundInner p v v : ℂ)) =
          -(S4StereographicMetric.roundInner p v v : ℂ) := by ring
      simp only [smul_add, ← add_smul, smul_smul, hh, one_smul, hs] at h'
      exact h'
    have hs := twisted_clifford_skew_pairing E p v (twistedCliffordMinus E p v z) z
    rw [hc] at hs
    simp [TensorProduct.inner_def] at hs
    have hr := congrArg Complex.re hs
    have hn1 := inner_self_eq_norm_sq (𝕜 := ℂ) (twistedCliffordMinus E p v z)
    have hn2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
    simp only [TensorProduct.inner_def] at hn1 hn2
    rw [← hn1, ← hn2]
    simpa using hr.symm

run_cmd do let e ← IO.getStderr; e.putStrLn "B142:NORM_END:NOT_PASS"; e.flush

private def gammaLinearLocal : S4OutwardNativeOrientation.E5 →ₗ[ℝ] Mat4 where
  toFun := S4AmbientClifford.G
  map_add' x y := by
    simp [S4AmbientClifford.G, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [S4AmbientClifford.G, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ext j k
    simp [Complex.real_smul, Complex.ofReal_mul]

private theorem clifford_real_linear (p : S4) (v w : TangentSpace (𝓡 4) p) (r : ℝ) :
    S4NativeClifford.nativeClifford p (v + r • w) =
      S4NativeClifford.nativeClifford p v + r • S4NativeClifford.nativeClifford p w := by
  have h : S4OutwardNativeOrientation.ambientColumn p (v + r • w) =
      S4OutwardNativeOrientation.ambientColumn p v +
        r • S4OutwardNativeOrientation.ambientColumn p w := by
    simp [S4OutwardNativeOrientation.ambientColumn]
  have hg := gammaLinearLocal.map_add (S4OutwardNativeOrientation.ambientColumn p v)
    (r • S4OutwardNativeOrientation.ambientColumn p w)
  have hg' : S4AmbientClifford.G (r • S4OutwardNativeOrientation.ambientColumn p w) = r • S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p w) := gammaLinearLocal.map_smul r _
  change S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p v + r • S4OutwardNativeOrientation.ambientColumn p w) = S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p v) + S4AmbientClifford.G (r • S4OutwardNativeOrientation.ambientColumn p w) at hg
  simp only [S4NativeClifford.nativeClifford, h, hg, hg', Matrix.mul_add, Matrix.mul_smul]

private theorem native_plus_real_linear (p : S4) (v w : TangentSpace (𝓡 4) p) (r : ℝ)
    (z : NativePlus p) : nativeCliffordPlus p (v + r • w) z =
      nativeCliffordPlus p v z + r • nativeCliffordPlus p w z := by
  apply Subtype.ext
  change act (S4NativeClifford.nativeClifford p (v + r • w)) z.1 = _
  rw [clifford_real_linear]
  ext i
  simp [act, S4ProjectorFrames.pact, nativeCliffordPlus, cliffordPlus, Matrix.add_mulVec, Matrix.smul_mulVec]

private theorem native_minus_real_linear (p : S4) (v w : TangentSpace (𝓡 4) p) (r : ℝ)
    (z : NativeMinus p) : nativeCliffordMinus p (v + r • w) z =
      nativeCliffordMinus p v z + r • nativeCliffordMinus p w z := by
  apply Subtype.ext
  change act (S4NativeClifford.nativeClifford p (v + r • w)) z.1 = _
  rw [clifford_real_linear]
  ext i
  simp [act, S4ProjectorFrames.pact, nativeCliffordMinus, cliffordMinus, Matrix.add_mulVec, Matrix.smul_mulVec]

-- Canonical restriction of the existing complex tensor structures; no norm is changed.
local instance (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    NormedSpace ℝ (TwistedPlus E p) := NormedSpace.restrictScalars ℝ ℂ (TwistedPlus E p)
local instance (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    NormedSpace ℝ (TwistedMinus E p) := NormedSpace.restrictScalars ℝ ℂ (TwistedMinus E p)
local instance (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    IsScalarTower ℝ ℂ (TwistedPlus E p) := IsScalarTower.restrictScalars ℝ ℂ (TwistedPlus E p)
local instance (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    IsScalarTower ℝ ℂ (TwistedMinus E p) := IsScalarTower.restrictScalars ℝ ℂ (TwistedMinus E p)
local instance (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    SMulCommClass ℂ ℝ (TwistedPlus E p) := IsScalarTower.to_smulCommClass'
local instance (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) :
    SMulCommClass ℂ ℝ (TwistedMinus E p) := IsScalarTower.to_smulCommClass'

theorem twisted_clifford_real_tangent_linearity :
  (∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (v w : TangentSpace (𝓡 4) p) (r : ℝ), twistedCliffordPlus E p (v + r • w) = twistedCliffordPlus E p v + r • twistedCliffordPlus E p w) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (v w : TangentSpace (𝓡 4) p) (r : ℝ), twistedCliffordMinus E p (v + r • w) = twistedCliffordMinus E p v + r • twistedCliffordMinus E p w) := by
  constructor <;> intro E p v w r <;> ext z
  · induction z using TensorProduct.inductionOn with
    | tmul x e =>
      simp [twisted_clifford_tmul, native_plus_real_linear, TensorProduct.add_tmul,
        TensorProduct.smul_tmul']
    | add x y hx hy => simp [map_add, hx, hy, add_add_add_comm]
  · induction z using TensorProduct.inductionOn with
    | tmul x e =>
      simp [twisted_clifford_tmul, native_minus_real_linear, TensorProduct.add_tmul,
        TensorProduct.smul_tmul']
    | add x y hx hy => simp [map_add, hx, hy, add_add_add_comm]

run_cmd do let e ← IO.getStderr; e.putStrLn "B142:REAL_LINEAR_END:NOT_PASS"; e.flush

theorem twisted_clifford_actual_chart_values :
  (∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a c b p : S4) (v : TangentSpace (𝓡 4) p) (hp : p ∈ plusBase E a b) (hq : p ∈ minusBase E c b),
 (minusEquiv E c b p hq).toContinuousLinearMap ∘L (twistedCliffordPlus E p v) ∘L (plusEquiv E a b p hp).symm.toContinuousLinearMap =
 TensorProduct.mapL
  (((minusChart c).continuousLinearEquivAt ℂ p hq.1).toContinuousLinearMap ∘L
   (LinearMap.toContinuousLinearMap (S4NativeSpinBundles.nativeCliffordPlus p v)) ∘L
   ((plusChart a).continuousLinearEquivAt ℂ p hp.1).symm.toContinuousLinearMap)
  (ContinuousLinearMap.id ℂ ASDSectors.SU2Model)) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a c b p : S4) (v : TangentSpace (𝓡 4) p) (hp : p ∈ minusBase E a b) (hq : p ∈ plusBase E c b),
 (plusEquiv E c b p hq).toContinuousLinearMap ∘L (twistedCliffordMinus E p v) ∘L (minusEquiv E a b p hp).symm.toContinuousLinearMap =
 TensorProduct.mapL
  (((plusChart c).continuousLinearEquivAt ℂ p hq.1).toContinuousLinearMap ∘L
   (LinearMap.toContinuousLinearMap (S4NativeSpinBundles.nativeCliffordMinus p v)) ∘L
   ((minusChart a).continuousLinearEquivAt ℂ p hp.1).symm.toContinuousLinearMap)
  (ContinuousLinearMap.id ℂ ASDSectors.SU2Model)) := by
  constructor <;> intro E a c b p v hp hq <;> ext z
  · induction z using TensorProduct.inductionOn with
    | tmul x y =>
      change minusEquiv E c b p hq (twistedCliffordPlus E p v
        ((plusEquiv E a b p hp).symm (x ⊗ₜ[ℂ] y))) = _
      rw [plus_equiv_symm_tmul, twisted_clifford_tmul.1, minus_equiv_tmul,
        TensorProduct.mapL_tmul]
      simp only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply]
      congr 1
      exact ((fundamentalChart E b).continuousLinearEquivAt ℂ p hp.2).apply_symm_apply y
    | add x y hx hy => simp only [map_add, hx, hy]
  · induction z using TensorProduct.inductionOn with
    | tmul x y =>
      change plusEquiv E c b p hq (twistedCliffordMinus E p v
        ((minusEquiv E a b p hp).symm (x ⊗ₜ[ℂ] y))) = _
      rw [minus_equiv_symm_tmul, twisted_clifford_tmul.2, plus_equiv_tmul,
        TensorProduct.mapL_tmul]
      simp only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply]
      congr 1
      exact ((fundamentalChart E b).continuousLinearEquivAt ℂ p hp.2).apply_symm_apply y
    | add x y hx hy => simp only [map_add, hx, hy]

run_cmd do let e ← IO.getStderr; e.putStrLn "B142:SOURCE_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.S4TwistedClifford

-- Restore the same H4 dictionary for appended whole-contract checks.
local instance KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace : InnerProductSpace ℂ KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)

-- The full-contract append context must use the same canonical scalar restriction.
universe v
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts
-- Canonical restriction of the existing complex tensor structures; no norm is changed.
local instance KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal (E : ASDSectors.NativeSU2Bundle.{v} S4) (p : S4) :
    NormedSpace ℝ (TwistedPlus E p) := NormedSpace.restrictScalars ℝ ℂ (TwistedPlus E p)
local instance KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal (E : ASDSectors.NativeSU2Bundle.{v} S4) (p : S4) :
    NormedSpace ℝ (TwistedMinus E p) := NormedSpace.restrictScalars ℝ ℂ (TwistedMinus E p)
local instance KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex (E : ASDSectors.NativeSU2Bundle.{v} S4) (p : S4) :
    IsScalarTower ℝ ℂ (TwistedPlus E p) := IsScalarTower.restrictScalars ℝ ℂ (TwistedPlus E p)
local instance KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex (E : ASDSectors.NativeSU2Bundle.{v} S4) (p : S4) :
    IsScalarTower ℝ ℂ (TwistedMinus E p) := IsScalarTower.restrictScalars ℝ ℂ (TwistedMinus E p)
local instance KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal (E : ASDSectors.NativeSU2Bundle.{v} S4) (p : S4) :
    SMulCommClass ℂ ℝ (TwistedPlus E p) := IsScalarTower.to_smulCommClass'
local instance KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal (E : ASDSectors.NativeSU2Bundle.{v} S4) (p : S4) :
    SMulCommClass ℂ ℝ (TwistedMinus E p) := IsScalarTower.to_smulCommClass'

