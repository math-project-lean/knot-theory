import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
import KnotHolonomy.ProofExecution20261113.AdjointFirstCovariantTensor
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Ring

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 80000000
set_option linter.style.haveILetI false
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis Module

open CovariantSobolev
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalFirstNativeSplitAndProductSupplyTheFourBracketSteps

universe u

section

private theorem relabel {n m d : ℕ} (e : n = m)
    (v w : EuclideanSpace ℝ ((Fin m → Fin 4) × Fin d))
    (x y : EuclideanSpace ℝ ((Fin n → Fin 4) × Fin d))
    (hv : ∀ a, v a = x ((fun z => a.1 (Fin.cast e z)),a.2))
    (hw : ∀ a, w a = y ((fun z => a.1 (Fin.cast e z)),a.2)) :
    ⟪v,w⟫_ℝ = ⟪x,y⟫_ℝ := by
  subst m
  have hx : v = x := by
    apply PiLp.ext
    rintro ⟨a,b⟩
    exact hv (a,b)
  have hy : w = y := by
    apply PiLp.ext
    rintro ⟨a,b⟩
    exact hw (a,b)
  rw [hx,hy]

private abbrev J (d : ℕ) {P : Type u} [MeasurableSpace P] (μ : Measure P) (p k : ℕ) :=
  CovariantSobolev.JetL2 (n := 4) (r := d) μ p k

variable {P : Type u} [MeasurableSpace P] {μ : Measure P} {d p k : ℕ}

private theorem shift_norm (X : Submodule ℝ (J d μ p (k+1)))
    (Y : Submodule ℝ (J d μ (p+1) k))
    (D : X →L[ℝ] Y)
    (shift : ∀ j, tensorRank p (j+1) = tensorRank (p+1) j)
    (read : ∀ (x : X) (j : Fin (k+1)), ∀ᵐ q ∂μ,
      ∀ a : JetIndex (n := 4) (r := d) (p+1) j.val,
        (D x).val.ofLp j q a =
          x.val.ofLp j.succ q ((fun z => a.1 (Fin.cast (shift j.val) z)),a.2))
    (x : X) (j : Fin (k+1)) :
    ∀ᵐ q ∂μ, ‖(D x).val.ofLp j q‖ = ‖x.val.ofLp j.succ q‖ := by
  filter_upwards [read x j] with q hx
  have h := relabel (shift j.val) ((D x).val.ofLp j q) ((D x).val.ofLp j q)
    (x.val.ofLp j.succ q) (x.val.ofLp j.succ q) hx hx
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _))
    (le_of_sq_le_sq h.ge (norm_nonneg _))

private theorem inner_split (X : Submodule ℝ (J d μ p (k+1)))
    (Y : Submodule ℝ (J d μ (p+1) k))
    (D : X →L[ℝ] Y)
    (shift : ∀ j, tensorRank p (j+1) = tensorRank (p+1) j)
    (read : ∀ (x : X) (j : Fin (k+1)), ∀ᵐ q ∂μ,
      ∀ a : JetIndex (n := 4) (r := d) (p+1) j.val,
        (D x).val.ofLp j q a =
          x.val.ofLp j.succ q ((fun z => a.1 (Fin.cast (shift j.val) z)),a.2))
    (x y : X) :
    ⟪x,y⟫_ℝ = ⟪x.val.ofLp 0,y.val.ofLp 0⟫_ℝ + ⟪D x,D y⟫_ℝ := by
  change ⟪x.val,y.val⟫_ℝ =
    ⟪x.val.ofLp 0,y.val.ofLp 0⟫_ℝ + ⟪(D x).val,(D y).val⟫_ℝ
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_succ]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro j _
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [read x j,read y j] with q hx hy
  exact (relabel (shift j.val) _ _ _ _ hx hy).symm

private theorem inner_last (X : Submodule ℝ (J d μ p 0)) (x y : X) :
    ⟪x,y⟫_ℝ = ⟪x.val.ofLp 0,y.val.ofLp 0⟫_ℝ := by
  change ⟪x.val,y.val⟫_ℝ = _
  rw [PiLp.inner_apply,Fin.sum_univ_one]

private theorem norm_last (X : Submodule ℝ (J d μ p 0)) (x : X) :
    ‖x‖ = ‖x.val.ofLp 0‖ := by
  have he := inner_last X x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  exact le_antisymm (le_of_sq_le_sq he.le (norm_nonneg _))
    (le_of_sq_le_sq he.ge (norm_nonneg _))

private theorem zero_inner.{v} {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : Lp V 2 μ) (h : ∀ᵐ q ∂μ, ⟪x q,y q⟫_ℝ = 0) :
    ⟪x,y⟫_ℝ = 0 := by
  rw [L2.inner_def]
  exact integral_eq_zero_of_ae h

private theorem norm_split_le.{v,w,z} {E : Type v} {F : Type w} {G : Type z}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (x : E) (y : F) (z : G)
    (h : ⟪x,x⟫_ℝ = ⟪y,y⟫_ℝ + ⟪z,z⟫_ℝ) :
    ‖x‖ ≤ ‖y‖ + ‖z‖ := by
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [h,add_sq]
  linarith [mul_nonneg (norm_nonneg y) (norm_nonneg z)]

end

section

universe v

variable {U : Type u} [NormedAddCommGroup U]
variable {E F : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private def Bound (C : ℝ) (y : U) (s : ℝ) (x z : E) : Prop :=
  |⟪x,z⟫_ℝ| ≤ C * ‖y‖ * ‖x‖ ^ 2 ∧
  ‖z‖ ≤ C * (s + ‖y‖ * ‖x‖)

private theorem last (y : U) (s : ℝ) (x z : E)
    (h : ⟪x,z⟫_ℝ = 0) (hz : ‖z‖ ≤ s) :
    Bound 1 y s x z := by
  constructor
  · rw [h,abs_zero]
    positivity
  · rw [one_mul]
    exact hz.trans (le_add_of_nonneg_right (by positivity))

variable [NormedSpace ℝ U]

private theorem step (D : E →L[ℝ] F) (B : U →L[ℝ] E →L[ℝ] F)
    (hD : ‖D‖ ≤ 1) {C s : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s)
    {y : U} {x z : E} {w : F}
    (hz : ‖z‖ ≤ s + ‖D z‖)
    (hk : ⟪x,z⟫_ℝ = ⟪D x,D z⟫_ℝ)
    (hd : D z = w - B y x)
    (hw : Bound C y s (D x) w) :
    Bound (1 + C + ‖B‖) y s x z := by
  have hx : ‖D x‖ ≤ ‖x‖ := by
    refine (D.le_opNorm x).trans ?_
    exact (mul_le_mul_of_nonneg_right hD (norm_nonneg _)).trans_eq (one_mul _)
  have hb : ‖B y x‖ ≤ ‖B‖ * ‖y‖ * ‖x‖ :=
    ((B y).le_opNorm x).trans (mul_le_mul_of_nonneg_right (B.le_opNorm y) (norm_nonneg _))
  constructor
  · calc
      _ = |⟪D x,w⟫_ℝ - ⟪D x,B y x⟫_ℝ| := by rw [hk,hd,inner_sub_right]
      _ ≤ |⟪D x,w⟫_ℝ| + |⟪D x,B y x⟫_ℝ| := abs_sub _ _
      _ ≤ C * ‖y‖ * ‖x‖ ^ 2 + ‖x‖ * (‖B‖ * ‖y‖ * ‖x‖) := by
        refine add_le_add (hw.1.trans ?_) ((abs_real_inner_le_norm _ _).trans ?_)
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (by positivity)
        · exact mul_le_mul hx hb (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg y) (sq_nonneg ‖x‖)]
  · rw [hd] at hz
    calc
      _ ≤ s + (‖w‖ + ‖B y x‖) := hz.trans (add_le_add_right (norm_sub_le _ _) _)
      _ ≤ s + (C * (s + ‖y‖ * ‖x‖) + ‖B‖ * ‖y‖ * ‖x‖) := by
        refine add_le_add_right (add_le_add (hw.2.trans ?_) hb) _
        exact mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) _) hC
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg B) hs,
          mul_nonneg (norm_nonneg y) (norm_nonneg x)]

/-- R에 필요한 매끄러운 대표와 모든 0-슬롯 상계를 넣는다.
벡터 열, 모든 차수의 비선형 연산자, g의 비가중 L² 값은 요구하지 않는다. -/
private theorem order_four (V : ℕ → ℕ → Type v)
    [∀ p k, NormedAddCommGroup (V p k)] [∀ p k, InnerProductSpace ℝ (V p k)]
    (R : ∀ p k, U → ℝ → V p k → V p k → Prop)
    (h0 : ∀ (y : U) (s : ℝ) (x z : V 5 0), R 5 0 y s x z →
      ⟪x,z⟫_ℝ = 0 ∧ ‖z‖ ≤ s)
    (hstep : ∀ (p k : ℕ), 1 ≤ p → p + (k+1) = 5 →
      ∃ (D : V p (k+1) →L[ℝ] V (p+1) k)
        (B : U →L[ℝ] V p (k+1) →L[ℝ] V (p+1) k), ‖D‖ ≤ 1 ∧
        ∀ (y : U) (s : ℝ) (x z : V p (k+1)), R p (k+1) y s x z →
          0 ≤ s ∧ ‖z‖ ≤ s + ‖D z‖ ∧ ⟪x,z⟫_ℝ = ⟪D x,D z⟫_ℝ ∧
          ∃ w, D z = w - B y x ∧ R (p+1) k y s (D x) w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : U) (s : ℝ) (x z : V 1 4),
      R 1 4 y s x z → Bound C y s x z := by
  suffices aux : ∀ (k p : ℕ), 1 ≤ p → p + k = 5 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : U) (s : ℝ) (x z : V p k),
        R p k y s x z → Bound C y s x z from aux 4 1 (by decide) rfl
  intro k
  induction k with
  | zero =>
      intro p hp hh
      have he : p = 5 := by omega
      subst p
      refine ⟨1,zero_le_one,?_⟩
      intro y s x z h
      exact last y s x z (h0 y s x z h).1 (h0 y s x z h).2
  | succ k ih =>
      intro p hp hh
      obtain ⟨D,B,hD,h⟩ := hstep p k hp hh
      obtain ⟨C,hC,hb⟩ := ih (p+1) (by omega) (by omega)
      refine ⟨1+C+‖B‖,by positivity,?_⟩
      intro y s x z hR
      obtain ⟨hs,hz,hk,w,hw,hR'⟩ := h y s x z hR
      exact step D B hD hC hs hz hk hw (hb y s (D x) w hR')

end

private theorem append_zero.{v} {V : Type v} [Zero V] {p : ℕ} (x : Fin p → V) :
    Fin.append x (0 : Fin 0 → V) = x := by
  funext i
  exact Fin.append_left x (0 : Fin 0 → V) i

theorem first_right_product :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Br := fun q : P => originalAdjointCommutator (E.Fiber q);
  let first := fun (p : ℕ) (a : Tensor p) (ha : CovariantSobolev.SmoothTensor ad a)
      (q : P) => AdjointFirstCovariantTensor.firstTensor E J g Dref.val a ha q;
  ∀ (p : ℕ) (x : Tensor p) (u : Tensor 0)
      (hx : CovariantSobolev.SmoothTensor ad x)
      (hu : CovariantSobolev.SmoothTensor ad u),
    ∃ (z : Tensor p) (hz : CovariantSobolev.SmoothTensor ad z),
      (ASDAdjoint.OrbifoldSmoothTensor E S.atlas p x →
       ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 u →
       ASDAdjoint.OrbifoldSmoothTensor E S.atlas p z) ∧
      (∀ (q : P) (v : Fin p → Tan q), z q v = Br q (x q v) (u q 0)) ∧
      ∀ (q : P) (d : Tan q) (v : Fin p → Tan q),
        first p z hz q (Fin.cons d v) =
          Br q (first p x hx q (Fin.cons d v)) (u q 0) -
          Br q (first 0 u hu q (Fin.cons d (0 : Fin 0 → Tan q))) (x q v) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Dref ad hGeom Tan Tensor Br first p x u hx hu
  obtain ⟨z,hz,hO,hVal,hRule⟩ :=
    OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule.the_actual_native_bracket_tensor_is_orbifold_smooth_and_has_the_exact_first_leibniz_rule
      S hGeom p 0 x u hx hu
  refine ⟨z,hz,hO,?_,?_⟩
  · intro q v
    have hv := hVal q v 0
    simp only [append_zero] at hv
    exact hv
  · intro q d v
    have hSwap (a b : ASDAdjoint.Fiber E q) : Br q a b = -Br q b a := by
      apply Subtype.ext
      change (ASDAdjoint.AdjointFiber.toEnd _ a).comp (ASDAdjoint.AdjointFiber.toEnd _ b) -
        (ASDAdjoint.AdjointFiber.toEnd _ b).comp (ASDAdjoint.AdjointFiber.toEnd _ a) = -(_ - _)
      rw [neg_sub]
    have h := hRule q d v 0
    simp only [append_zero] at h
    change CovariantSobolev.jetAt ad g Dref.val z 1 q (Fin.cons d v) =
      Br q (CovariantSobolev.jetAt ad g Dref.val x 1 q (Fin.cons d v)) (u q 0) +
      Br q (x q v) (CovariantSobolev.jetAt ad g Dref.val u 1 q
        (Fin.cons d (0 : Fin 0 → Tan q))) at h
    have hRead {r : ℕ} (a : Tensor r) (ha : CovariantSobolev.SmoothTensor ad a)
        (t : Fin (r+1) → Tan q) :
        first r a ha q t = CovariantSobolev.jetAt ad g Dref.val a 1 q t :=
      congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val a ha q) t
    rw [hRead,hRead,hRead,h,hSwap (x q v),sub_eq_add_neg]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Br := fun q : P => originalAdjointCommutator (E.Fiber q);
  let first := fun (p : ℕ) (a : Tensor p) (ha : CovariantSobolev.SmoothTensor ad a)
      (q : P) => AdjointFirstCovariantTensor.firstTensor E J g Dref.val a ha q;
  ∀ (p : ℕ) (x : Tensor p) (u : Tensor 0)
      (hx : CovariantSobolev.SmoothTensor ad x)
      (hu : CovariantSobolev.SmoothTensor ad u),
    ∃ (z : Tensor p) (hz : CovariantSobolev.SmoothTensor ad z),
      (ASDAdjoint.OrbifoldSmoothTensor E S.atlas p x →
       ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 u →
       ASDAdjoint.OrbifoldSmoothTensor E S.atlas p z) ∧
      (∀ (q : P) (v : Fin p → Tan q), z q v = Br q (x q v) (u q 0)) ∧
      ∀ (q : P) (d : Tan q) (v : Fin p → Tan q),
        first p z hz q (Fin.cons d v) =
          Br q (first p x hx q (Fin.cons d v)) (u q 0) -
          Br q (first 0 u hu q (Fin.cons d (0 : Fin 0 → Tan q))) (x q v) := first_right_product.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFirstNativeSplitAndProductSupplyTheFourBracketSteps
