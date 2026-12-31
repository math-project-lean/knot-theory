import KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
import Mathlib.Algebra.Homology.ConcreteCategory
import KnotHolonomy.ProofExecution20261021.Task0304ActualH2BoundaryFilling
import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallPairBridge
import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallChainFiniteSupport
import KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionHomotopy
import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallRelativeComparison
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Module.LinearMap.End

/-! 원래 actual rational 계수의 절대 degree2 Mayer–Vietoris 개발 초안.
실제 단원기저의 계수 확장, Q SMALL-to-FULL H2 비교 및 Q SMALL-cover SES의
native 연결사상을 같은 모델에서 조립했다. SOURCESTOP 초안이며 Lean 검증은 별도다.
등록 전 허용된 파일 작성만 수행하며 native는 Root gate/등록 전 대기한다. -/
noncomputable section
open CategoryTheory Limits AlgebraicTopology Opposite HomologicalComplex Set Function
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11
open KnotHolonomy.ProofExecution20261021.Task0304ActualH2BoundaryFilling
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallUnionExcision
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallPairBridge
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304RationalAbsoluteMVBoundary

section CoefficientExtension
open scoped Simplicial BigOperators
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass

/- 실제 coproduct chain object 위의 계수 확장이다. 대체 chain complex나
원하는 계수 비교 가정을 도입하지 않는다. 모든 보조정리는 아직 SOURCE 초안이다. -/
private abbrev qCoeffZChains (S : SSet.{u}) := S.chainComplex integerCoefficient.{u}
private abbrev qCoeffQChains (S : SSet.{u}) := S.chainComplex rationalCoefficient.{u}

private def qCoeffZUnit (S : SSet.{u}) {n : ℕ} (σ : S _⦋n⦌) :
    (qCoeffZChains S).X n :=
  (S.ιChainComplex (R := integerCoefficient.{u}) σ).hom (ULift.up (1 : ℤ))

private def qCoeffQUnit (S : SSet.{u}) {n : ℕ} (σ : S _⦋n⦌) :
    (qCoeffQChains S).X n :=
  (S.ιChainComplex (R := rationalCoefficient.{u}) σ).hom (ULift.up (1 : ℚ))

private theorem qCoeffZUnit_ext (S : SSet.{u}) (n : ℕ)
    {M : Type u} [AddCommGroup M] [Module ℤ M]
    (f g : (qCoeffZChains S).X n →ₗ[ℤ] M)
    (h : ∀ σ : S _⦋n⦌, f (qCoeffZUnit S σ) = g (qCoeffZUnit S σ)) :
    f = g := by
  have hh : (ModuleCat.ofHom f : (qCoeffZChains S).X n ⟶ ModuleCat.of ℤ M) =
      ModuleCat.ofHom g := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change f ((S.ιChainComplex (R := integerCoefficient.{u}) σ).hom r) =
      g ((S.ιChainComplex (R := integerCoefficient.{u}) σ).hom r)
    have hr : r = integerCoefficientLinearEquiv r • (ULift.up (1 : ℤ)) := by
      apply integerCoefficientLinearEquiv.injective
      rw [map_smul, integerCoefficientLinearEquiv_one]
      simp only [smul_eq_mul, mul_one]
    rw [hr]
    simpa only [int_smul_eq_zsmul, map_zsmul, qCoeffZUnit] using congrArg
      (fun z : M => integerCoefficientLinearEquiv r • z) (h σ)
  exact congrArg (fun k : (qCoeffZChains S).X n ⟶ ModuleCat.of ℤ M => k.hom) hh

private theorem qCoeffQUnit_ext (S : SSet.{u}) (n : ℕ)
    {M : Type u} [AddCommGroup M] [Module ℚ M]
    (f g : (qCoeffQChains S).X n →ₗ[ℚ] M)
    (h : ∀ σ : S _⦋n⦌, f (qCoeffQUnit S σ) = g (qCoeffQUnit S σ)) :
    f = g := by
  have hh : (ModuleCat.ofHom f : (qCoeffQChains S).X n ⟶ ModuleCat.of ℚ M) =
      ModuleCat.ofHom g := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change f ((S.ιChainComplex (R := rationalCoefficient.{u}) σ).hom r) =
      g ((S.ιChainComplex (R := rationalCoefficient.{u}) σ).hom r)
    have hr : r = rationalCoefficientLinearEquiv r • (ULift.up (1 : ℚ)) := by
      apply rationalCoefficientLinearEquiv.injective
      simp [rationalCoefficientLinearEquiv]
    rw [hr]
    simpa only [map_smul, qCoeffQUnit] using congrArg
      (fun z : M => rationalCoefficientLinearEquiv r • z) (h σ)
  exact congrArg (fun k : (qCoeffQChains S).X n ⟶ ModuleCat.of ℚ M => k.hom) hh

private def qCoeffZSpan {M : Type u} [AddCommGroup M] [Module ℤ M] (v : M) :
    integerCoefficient.{u} →ₗ[ℤ] M := by
  exact
    { toFun := fun r => integerCoefficientLinearEquiv r • v
      map_add' := by
        intro a b
        rw [map_add]
        simp only [int_smul_eq_zsmul]
        exact add_zsmul v (integerCoefficientLinearEquiv a)
          (integerCoefficientLinearEquiv b)
      map_smul' := by
        intro a r
        rw [map_smul]
        change (a * integerCoefficientLinearEquiv r) • v =
          (inferInstance : Module ℤ M).smul a (integerCoefficientLinearEquiv r • v)
        rw [int_smul_eq_zsmul (inferInstance : Module ℤ M)]
        exact mul_zsmul v a (integerCoefficientLinearEquiv r) }

private def qCoeffQSpan {M : Type u} [AddCommGroup M] [Module ℚ M] (v : M) :
    rationalCoefficient.{u} →ₗ[ℚ] M :=
  rationalCoefficientLinearEquiv.toLinearMap.smulRight v

/- 실제 정수 simplex 단원을 실제 Q simplex 단원으로 보내는 Z-linear map. -/
private def qCoeffRat (S : SSet.{u}) (n : ℕ) :
    (qCoeffZChains S).X n →ₗ[ℤ] (qCoeffQChains S).X n :=
  (Sigma.desc (fun σ : S _⦋n⦌ =>
    ModuleCat.ofHom (qCoeffZSpan (qCoeffQUnit S σ))) :
      (qCoeffZChains S).X n ⟶ ModuleCat.of ℤ ((qCoeffQChains S).X n)).hom

private theorem qCoeffRat_unit (S : SSet.{u}) {n : ℕ} (σ : S _⦋n⦌) :
    qCoeffRat S n (qCoeffZUnit S σ) = qCoeffQUnit S σ := by
  change (Sigma.ι (fun _ : S _⦋n⦌ => integerCoefficient.{u}) σ ≫
      Sigma.desc (fun τ : S _⦋n⦌ =>
        ModuleCat.ofHom (qCoeffZSpan (qCoeffQUnit S τ)))).hom
      (ULift.up (1 : ℤ)) = _
  rw [Sigma.ι_comp_desc]
  change qCoeffZSpan (qCoeffQUnit S σ) (ULift.up (1 : ℤ)) = _
  change (1 : ℤ) • qCoeffQUnit S σ = _
  exact one_smul ℤ _

/- 정수 homogeneous operator를 실제 Q coproduct의 단원에서 선형 확장한다. -/
private def qCoeffExtend (S T : SSet.{u}) (n m : ℕ)
    (L : (qCoeffZChains S).X n →ₗ[ℤ] (qCoeffZChains T).X m) :
    (qCoeffQChains S).X n →ₗ[ℚ] (qCoeffQChains T).X m :=
  (Sigma.desc (fun σ : S _⦋n⦌ => ModuleCat.ofHom
    (qCoeffQSpan (qCoeffRat T m (L (qCoeffZUnit S σ))))) :
      (qCoeffQChains S).X n ⟶ (qCoeffQChains T).X m).hom

private theorem qCoeffExtend_unit (S T : SSet.{u}) (n m : ℕ)
    (L : (qCoeffZChains S).X n →ₗ[ℤ] (qCoeffZChains T).X m)
    (σ : S _⦋n⦌) :
    qCoeffExtend S T n m L (qCoeffQUnit S σ) =
      qCoeffRat T m (L (qCoeffZUnit S σ)) := by
  change (Sigma.ι (fun _ : S _⦋n⦌ => rationalCoefficient.{u}) σ ≫
      Sigma.desc (fun τ : S _⦋n⦌ => ModuleCat.ofHom
        (qCoeffQSpan (qCoeffRat T m (L (qCoeffZUnit S τ)))))).hom
      (ULift.up (1 : ℚ)) = _
  rw [Sigma.ι_comp_desc]
  change qCoeffQSpan (qCoeffRat T m (L (qCoeffZUnit S σ))) (ULift.up (1 : ℚ)) = _
  simp [qCoeffQSpan, LinearMap.smulRight_apply, rationalCoefficientLinearEquiv]

private theorem qCoeffExtend_rat (S T : SSet.{u}) (n m : ℕ)
    (L : (qCoeffZChains S).X n →ₗ[ℤ] (qCoeffZChains T).X m)
    (x : (qCoeffZChains S).X n) :
    qCoeffExtend S T n m L (qCoeffRat S n x) = qCoeffRat T m (L x) := by
  have h := qCoeffZUnit_ext S n
    (((qCoeffExtend S T n m L).restrictScalars ℤ).comp (qCoeffRat S n))
    ((qCoeffRat T m).comp L) (by
      intro σ
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        qCoeffRat_unit, qCoeffExtend_unit])
  exact congrArg (fun f => f x) h

private theorem qCoeffExtend_id (S : SSet.{u}) (n : ℕ) :
    qCoeffExtend S S n n LinearMap.id = LinearMap.id := by
  apply qCoeffQUnit_ext S n
  intro σ
  simp only [qCoeffExtend_unit, LinearMap.id_apply, qCoeffRat_unit]

private theorem qCoeffExtend_zero (S T : SSet.{u}) (n m : ℕ) :
    qCoeffExtend S T n m 0 = 0 := by
  apply qCoeffQUnit_ext S n
  intro σ
  simp only [qCoeffExtend_unit, LinearMap.zero_apply, map_zero]

private theorem qCoeffExtend_add (S T : SSet.{u}) (n m : ℕ)
    (L K : (qCoeffZChains S).X n →ₗ[ℤ] (qCoeffZChains T).X m) :
    qCoeffExtend S T n m (L + K) =
      qCoeffExtend S T n m L + qCoeffExtend S T n m K := by
  apply qCoeffQUnit_ext S n
  intro σ
  simp only [qCoeffExtend_unit, LinearMap.add_apply, map_add]

private theorem qCoeffExtend_sub (S T : SSet.{u}) (n m : ℕ)
    (L K : (qCoeffZChains S).X n →ₗ[ℤ] (qCoeffZChains T).X m) :
    qCoeffExtend S T n m (L - K) =
      qCoeffExtend S T n m L - qCoeffExtend S T n m K := by
  apply qCoeffQUnit_ext S n
  intro σ
  simp only [qCoeffExtend_unit, LinearMap.sub_apply, map_sub]

private theorem qCoeffExtend_zsmul (S T : SSet.{u}) (n m : ℕ)
    (L : (qCoeffZChains S).X n →ₗ[ℤ] (qCoeffZChains T).X m) (z : ℤ) :
    qCoeffExtend S T n m (z • L) = z • qCoeffExtend S T n m L := by
  let E : ((qCoeffZChains S).X n →ₗ[ℤ] (qCoeffZChains T).X m) →+
      ((qCoeffQChains S).X n →ₗ[ℚ] (qCoeffQChains T).X m) :=
    { toFun := qCoeffExtend S T n m
      map_zero' := qCoeffExtend_zero S T n m
      map_add' := qCoeffExtend_add S T n m }
  simpa [E, int_smul_eq_zsmul] using E.map_zsmul z L

private theorem qCoeffExtend_comp (S T W : SSet.{u}) (n m k : ℕ)
    (L : (qCoeffZChains S).X n →ₗ[ℤ] (qCoeffZChains T).X m)
    (K : (qCoeffZChains T).X m →ₗ[ℤ] (qCoeffZChains W).X k) :
    qCoeffExtend S W n k (K.comp L) =
      (qCoeffExtend T W m k K).comp (qCoeffExtend S T n m L) := by
  apply qCoeffQUnit_ext S n
  intro σ
  simp only [qCoeffExtend_unit, LinearMap.comp_apply, qCoeffExtend_rat]

private theorem qCoeffZUnit_chainComplexMap {S T : SSet.{u}} (f : S ⟶ T)
    (n : ℕ) (σ : S _⦋n⦌) :
    ((SSet.chainComplexMap f integerCoefficient.{u}).f n).hom (qCoeffZUnit S σ) =
      qCoeffZUnit T (f.app _ σ) := by
  have h := congrArg
    (fun k : integerCoefficient.{u} ⟶ (qCoeffZChains T).X n =>
      k.hom (ULift.up (1 : ℤ)))
    (SSet.ι_chainComplexMap_f S T f integerCoefficient.{u} σ)
  exact h

private theorem qCoeffQUnit_chainComplexMap {S T : SSet.{u}} (f : S ⟶ T)
    (n : ℕ) (σ : S _⦋n⦌) :
    ((SSet.chainComplexMap f rationalCoefficient.{u}).f n).hom (qCoeffQUnit S σ) =
      qCoeffQUnit T (f.app _ σ) := by
  have h := congrArg
    (fun k : rationalCoefficient.{u} ⟶ (qCoeffQChains T).X n =>
      k.hom (ULift.up (1 : ℚ)))
    (SSet.ι_chainComplexMap_f S T f rationalCoefficient.{u} σ)
  exact h

private theorem qCoeffExtend_chainComplexMap {S T : SSet.{u}}
    (f : S ⟶ T) (n : ℕ) :
    qCoeffExtend S T n n ((SSet.chainComplexMap f integerCoefficient.{u}).f n).hom =
      ((SSet.chainComplexMap f rationalCoefficient.{u}).f n).hom := by
  apply qCoeffQUnit_ext S n
  intro σ
  rw [qCoeffExtend_unit, qCoeffZUnit_chainComplexMap, qCoeffRat_unit,
    qCoeffQUnit_chainComplexMap]

private theorem qCoeffRat_chainComplexMap {S T : SSet.{u}}
    (f : S ⟶ T) (n : ℕ) (x : (qCoeffZChains S).X n) :
    qCoeffRat T n (((SSet.chainComplexMap f integerCoefficient.{u}).f n).hom x) =
      ((SSet.chainComplexMap f rationalCoefficient.{u}).f n).hom (qCoeffRat S n x) := by
  rw [← qCoeffExtend_chainComplexMap f n]
  exact (qCoeffExtend_rat S T n n
    ((SSet.chainComplexMap f integerCoefficient.{u}).f n).hom x).symm

private def qCoeffEvalZ (M : ModuleCat.{u} ℤ) :
    (integerCoefficient.{u} ⟶ M) →+ M where
  toFun f := f.hom (ULift.up (1 : ℤ))
  map_zero' := rfl
  map_add' _ _ := rfl

private def qCoeffEvalQ (M : ModuleCat.{u} ℚ) :
    (rationalCoefficient.{u} ⟶ M) →+ M where
  toFun f := f.hom (ULift.up (1 : ℚ))
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem qCoeffZUnit_d (S : SSet.{u}) (n : ℕ) (σ : S _⦋n + 1⦌) :
    ((qCoeffZChains S).d (n + 1) n).hom (qCoeffZUnit S σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • qCoeffZUnit S (S.δ i σ) := by
  classical
  have h := congrArg (qCoeffEvalZ ((qCoeffZChains S).X n))
    (S.ιChainComplex_d (R := integerCoefficient.{u}) σ)
  simp only [map_sum, map_zsmul] at h
  simpa only [qCoeffEvalZ, qCoeffZUnit, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, ModuleCat.hom_comp, LinearMap.comp_apply] using h

private theorem qCoeffQUnit_d (S : SSet.{u}) (n : ℕ) (σ : S _⦋n + 1⦌) :
    ((qCoeffQChains S).d (n + 1) n).hom (qCoeffQUnit S σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • qCoeffQUnit S (S.δ i σ) := by
  classical
  have h := congrArg (qCoeffEvalQ ((qCoeffQChains S).X n))
    (S.ιChainComplex_d (R := rationalCoefficient.{u}) σ)
  simp only [map_sum, map_zsmul] at h
  simpa only [qCoeffEvalQ, qCoeffQUnit, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, ModuleCat.hom_comp, LinearMap.comp_apply] using h

private theorem qCoeffExtend_d_succ (S : SSet.{u}) (n : ℕ) :
    qCoeffExtend S S (n + 1) n ((qCoeffZChains S).d (n + 1) n).hom =
      ((qCoeffQChains S).d (n + 1) n).hom := by
  apply qCoeffQUnit_ext S (n + 1)
  intro σ
  rw [qCoeffExtend_unit, qCoeffZUnit_d, qCoeffQUnit_d]
  simp only [map_sum, map_zsmul, qCoeffRat_unit]

private theorem qCoeffRat_d_succ (S : SSet.{u}) (n : ℕ)
    (x : (qCoeffZChains S).X (n + 1)) :
    qCoeffRat S n (((qCoeffZChains S).d (n + 1) n).hom x) =
      ((qCoeffQChains S).d (n + 1) n).hom (qCoeffRat S (n + 1) x) := by
  rw [← qCoeffExtend_d_succ S n]
  exact (qCoeffExtend_rat S S (n + 1) n
    ((qCoeffZChains S).d (n + 1) n).hom x).symm

/- Z chain map도 기존 실제 Q differential과 통하는 Q chain map으로 확장한다. -/
private def qCoeffChainMap (S T : SSet.{u})
    (F : qCoeffZChains S ⟶ qCoeffZChains T) :
    qCoeffQChains S ⟶ qCoeffQChains T :=
  ChainComplex.ofHom
    (fun n => ModuleCat.ofHom (qCoeffExtend S T n n (F.f n).hom)) (by
      intro n
      apply ModuleCat.hom_ext
      change ((qCoeffQChains T).d (n + 1) n).hom.comp
          (qCoeffExtend S T (n + 1) (n + 1) (F.f (n + 1)).hom) =
        (qCoeffExtend S T n n (F.f n).hom).comp
          ((qCoeffQChains S).d (n + 1) n).hom
      rw [← qCoeffExtend_d_succ T n, ← qCoeffExtend_d_succ S n,
        ← qCoeffExtend_comp, ← qCoeffExtend_comp]
      congr 1
      exact congrArg (fun k => k.hom) (F.comm (n + 1) n))

private theorem qCoeffChainMap_f (S T : SSet.{u})
    (F : qCoeffZChains S ⟶ qCoeffZChains T) (n : ℕ) :
    ((qCoeffChainMap S T F).f n).hom = qCoeffExtend S T n n (F.f n).hom := rfl


private theorem qCoeffChainMap_id (S : SSet.{u}) :
    qCoeffChainMap S S (𝟙 (qCoeffZChains S)) = 𝟙 (qCoeffQChains S) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  change qCoeffExtend S S n n LinearMap.id = LinearMap.id
  exact qCoeffExtend_id S n

private theorem qCoeffChainMap_comp (S T W : SSet.{u})
    (F : qCoeffZChains S ⟶ qCoeffZChains T)
    (G : qCoeffZChains T ⟶ qCoeffZChains W) :
    qCoeffChainMap S W (F ≫ G) = qCoeffChainMap S T F ≫ qCoeffChainMap T W G := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  change qCoeffExtend S W n n ((G.f n).hom.comp (F.f n).hom) =
    (qCoeffExtend T W n n (G.f n).hom).comp (qCoeffExtend S T n n (F.f n).hom)
  exact qCoeffExtend_comp S T W n n n (F.f n).hom (G.f n).hom

/- 기존 정수 chain homotopy의 각 실제 성분을 같은 Q chain object로 옮긴다.
따라서 실제 sdHomotopy가 있으면 Q universal filling을 재구축할 필요가 없다. -/
private def qCoeffHomotopy (S T : SSet.{u})
    {F G : qCoeffZChains S ⟶ qCoeffZChains T} (H : Homotopy F G) :
    Homotopy (qCoeffChainMap S T F) (qCoeffChainMap S T G) where
  hom i j := ModuleCat.ofHom (qCoeffExtend S T i j (H.hom i j).hom)
  zero i j hij := by
    apply ModuleCat.hom_ext
    change qCoeffExtend S T i j (H.hom i j).hom = 0
    rw [H.zero i j hij]
    exact qCoeffExtend_zero S T i j
  comm i := by
    cases i with
    | zero =>
        rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
        apply ModuleCat.hom_ext
        change qCoeffExtend S T 0 0 (F.f 0).hom =
          0 + ((qCoeffQChains T).d 1 0).hom.comp
            (qCoeffExtend S T 0 1 (H.hom 0 1).hom) +
            qCoeffExtend S T 0 0 (G.f 0).hom
        have h := H.comm 0
        rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at h
        have hq := congrArg
          (fun k : (qCoeffZChains S).X 0 ⟶ (qCoeffZChains T).X 0 =>
            qCoeffExtend S T 0 0 k.hom) h
        change qCoeffExtend S T 0 0 (F.f 0).hom =
          qCoeffExtend S T 0 0
            (0 + ((qCoeffZChains T).d 1 0).hom.comp (H.hom 0 1).hom +
              (G.f 0).hom) at hq
        simpa only [qCoeffExtend_add, qCoeffExtend_zero,
          qCoeffExtend_comp, qCoeffExtend_d_succ] using hq
    | succ n =>
        rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
        apply ModuleCat.hom_ext
        change qCoeffExtend S T (n + 1) (n + 1) (F.f (n + 1)).hom =
          (qCoeffExtend S T n (n + 1) (H.hom n (n + 1)).hom).comp
              ((qCoeffQChains S).d (n + 1) n).hom +
            ((qCoeffQChains T).d (n + 2) (n + 1)).hom.comp
              (qCoeffExtend S T (n + 1) (n + 2) (H.hom (n + 1) (n + 2)).hom) +
            qCoeffExtend S T (n + 1) (n + 1) (G.f (n + 1)).hom
        have h := H.comm (n + 1)
        rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at h
        have hq := congrArg
          (fun k : (qCoeffZChains S).X (n + 1) ⟶ (qCoeffZChains T).X (n + 1) =>
            qCoeffExtend S T (n + 1) (n + 1) k.hom) h
        change qCoeffExtend S T (n + 1) (n + 1) (F.f (n + 1)).hom =
          qCoeffExtend S T (n + 1) (n + 1)
            ((H.hom n (n + 1)).hom.comp ((qCoeffZChains S).d (n + 1) n).hom +
              ((qCoeffZChains T).d (n + 2) (n + 1)).hom.comp
                (H.hom (n + 1) (n + 2)).hom + (G.f (n + 1)).hom) at hq
        simpa only [qCoeffExtend_add, qCoeffExtend_comp,
          qCoeffExtend_d_succ] using hq


end CoefficientExtension


section SmallFullComparison
open scoped Simplicial BigOperators

private abbrev qSingularSet (X : Type u) [TopologicalSpace X] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of X)
private abbrev qFullChains (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  Task0304ActualSingularCup11.actualChains X
private abbrev qChainMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) : qFullChains X ⟶ qFullChains Y :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
    (TopCat.ofHom f)
private theorem q_iota_chainMap {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X,Y)) {n : ℕ}
    (σ : (qSingularSet X) _⦋n⦌) :
    (qSingularSet X).ιChainComplex (R := rationalCoefficient.{u}) σ ≫
      (qChainMap f).f n =
    (qSingularSet Y).ιChainComplex (R := rationalCoefficient.{u})
      ((TopCat.toSSet.map (TopCat.ofHom f)).app _ σ) :=
  SSet.ι_chainComplexMap_f (qSingularSet X) (qSingularSet Y)
    (TopCat.toSSet.map (TopCat.ofHom f)) rationalCoefficient.{u} σ


private abbrev qSmallChains (X : Type u) [TopologicalSpace X] (U A : Set X) :
    ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (actualSmallSingularUnion X U A).toSSet.chainComplex rationalCoefficient.{u}


private abbrev qSmallInclusion (X : Type u) [TopologicalSpace X] (U A : Set X) :
    qSmallChains X U A ⟶ qFullChains X :=
  SSet.chainComplexMap (actualSmallSingularUnion X U A).ι rationalCoefficient.{u}


private def qSmallDegreeRetraction (X : Type u) [TopologicalSpace X]
    (U A : Set X) (n : ℕ) :
    (qFullChains X).X n ⟶ (qSmallChains X U A).X n := by
  classical
  exact Sigma.desc (fun σ : (qSingularSet X) _⦋n⦌ =>
    if hσ : σ ∈ (actualSmallSingularUnion X U A).obj (op ⦋n⦌) then
      (actualSmallSingularUnion X U A).toSSet.ιChainComplex
        (R := rationalCoefficient.{u}) ⟨σ, hσ⟩
    else 0)


private theorem qSmallInclusion_degree_retract
    (X : Type u) [TopologicalSpace X] (U A : Set X) (n : ℕ) :
    (qSmallInclusion X U A).f n ≫ qSmallDegreeRetraction X U A n =
      𝟙 ((qSmallChains X U A).X n) := by
  classical
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, Category.comp_id]
  change (qSingularSet X).ιChainComplex σ.val ≫
    qSmallDegreeRetraction X U A n =
      (actualSmallSingularUnion X U A).toSSet.ιChainComplex σ
  dsimp only [qSmallDegreeRetraction, SSet.ιChainComplex]
  rw [Sigma.ι_comp_desc, dite_eq_left σ.property]
  congr 1


private theorem qSmallInclusion_degree_injective
    (X : Type u) [TopologicalSpace X] (U A : Set X) (n : ℕ) :
    Function.Injective ((qSmallInclusion X U A).f n) := by
  have hleft : ∀ c : (qSmallChains X U A).X n,
      qSmallDegreeRetraction X U A n ((qSmallInclusion X U A).f n c) = c := by
    intro c
    exact congrArg (fun f : (qSmallChains X U A).X n ⟶
      (qSmallChains X U A).X n => f c)
      (qSmallInclusion_degree_retract X U A n)
  intro c d h
  calc
    c = qSmallDegreeRetraction X U A n ((qSmallInclusion X U A).f n c) :=
      (hleft c).symm
    _ = qSmallDegreeRetraction X U A n ((qSmallInclusion X U A).f n d) :=
      congrArg (qSmallDegreeRetraction X U A n) h
    _ = d := hleft d


private theorem qNaturalDegree_preserves_small_image
    (n m : ℕ)
    (F : ∀ (Y : Type u) [TopologicalSpace Y],
      (qFullChains Y).X n ⟶ (qFullChains Y).X m)
    (hF : ∀ {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
      (f : C(Y, Z)), F Y ≫ (qChainMap f).f m =
        (qChainMap f).f n ≫ F Z)
    (X : Type u) [TopologicalSpace X] (U A : Set X)
    (c : (qSmallChains X U A).X n) :
    ∃ b : (qSmallChains X U A).X m,
      (qSmallInclusion X U A).f m b =
        F X ((qSmallInclusion X U A).f n c) := by
  classical
  let S := actualSmallSingularUnion X U A
  let toSmall (B : Set X) (hB : actualSingularImage X B ≤ S) :
      qFullChains B ⟶ qSmallChains X U A :=
    SSet.chainComplexMap
      (actualSingularImageFactor X B ≫ SSet.Subcomplex.homOfLE hB)
      rationalCoefficient.{u}
  have htoSmall (B : Set X) (hB : actualSingularImage X B ≤ S) :
      toSmall B hB ≫ qSmallInclusion X U A =
        qChainMap (_root_.ContinuousMap.subtypeVal B : C(B, X)) := by
    let C := (SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}
    change C.map (actualSingularImageFactor X B ≫ SSet.Subcomplex.homOfLE hB) ≫
      C.map S.ι = C.map (TopCat.toSSet.map (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion X B))
    rw [← Functor.map_comp, Category.assoc, SSet.Subcomplex.homOfLE_ι]
    exact congrArg C.map (SSet.Subcomplex.toRange_ι _)
  have hOne (τ : S.toSSet _⦋n⦌) (B : Set X)
      (hB : actualSingularImage X B ≤ S)
      (hτ : τ.val ∈ (actualSingularImage X B).obj (op ⦋n⦌)) :
      ∃ g : rationalCoefficient.{u} ⟶ (qSmallChains X U A).X m,
        g ≫ (qSmallInclusion X U A).f m =
          (qSingularSet X).ιChainComplex (R := rationalCoefficient.{u}) τ.val ≫ F X := by
    change ∃ σ : (qSingularSet B) _⦋n⦌,
      (TopCat.toSSet.map (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion X B)).app (op ⦋n⦌) σ = τ.val at hτ
    obtain ⟨σ, hσ⟩ := hτ
    refine ⟨(qSingularSet B).ιChainComplex σ ≫ F B ≫ (toSmall B hB).f m, ?_⟩
    have hdeg := congrArg (fun f : qFullChains B ⟶ qFullChains X => f.f m)
      (htoSmall B hB)
    change (toSmall B hB).f m ≫ (qSmallInclusion X U A).f m =
      (qChainMap (_root_.ContinuousMap.subtypeVal B : C(B, X))).f m at hdeg
    calc
      ((qSingularSet B).ιChainComplex σ ≫ F B ≫ (toSmall B hB).f m) ≫
          (qSmallInclusion X U A).f m =
        (qSingularSet B).ιChainComplex σ ≫ F B ≫
          (qChainMap (_root_.ContinuousMap.subtypeVal B : C(B, X))).f m := by
            rw [Category.assoc, Category.assoc, hdeg]
      _ = (qSingularSet B).ιChainComplex σ ≫
          (qChainMap (_root_.ContinuousMap.subtypeVal B : C(B, X))).f n ≫ F X := by
            rw [hF]
      _ = (qSingularSet X).ιChainComplex τ.val ≫ F X := by
            have hσ' :
                ((TopCat.toSSet.map (TopCat.ofHom
                  (_root_.ContinuousMap.subtypeVal B : C(B, X)))).app (op ⦋n⦌)) σ =
                    τ.val := hσ
            rw [← Category.assoc, q_iota_chainMap]
            exact congrArg (fun θ : (qSingularSet X) _⦋n⦌ =>
              (qSingularSet X).ιChainComplex θ ≫ F X) hσ'
  have hGenerators (τ : S.toSSet _⦋n⦌) :
      ∃ g : rationalCoefficient.{u} ⟶ (qSmallChains X U A).X m,
        g ≫ (qSmallInclusion X U A).f m =
          (qSingularSet X).ιChainComplex (R := rationalCoefficient.{u}) τ.val ≫ F X := by
    have hτ : τ.val ∈ (actualSingularImage X U).obj (op ⦋n⦌) ∨
      τ.val ∈ (actualSingularImage X A).obj (op ⦋n⦌) := τ.property
    rcases hτ with hU | hA
    · exact hOne τ U le_sup_left hU
    · exact hOne τ A le_sup_right hA
  choose g hg using hGenerators
  let lift : (qSmallChains X U A).X n ⟶ (qSmallChains X U A).X m :=
    Sigma.desc g
  have hlift : lift ≫ (qSmallInclusion X U A).f m =
      (qSmallInclusion X U A).f n ≫ F X := by
    apply SSet.chainComplex_hom_ext
    intro τ
    rw [← Category.assoc, ← Category.assoc, SSet.ι_chainComplexMap_f]
    change (Sigma.ι (fun _ : S.toSSet _⦋n⦌ => rationalCoefficient.{u}) τ ≫
      Sigma.desc g) ≫ (qSmallInclusion X U A).f m = _
    rw [Sigma.ι_comp_desc]
    exact hg τ
  refine ⟨lift c, ?_⟩
  exact congrArg (fun f : (qSmallChains X U A).X n ⟶ (qFullChains X).X m => f c) hlift

private lemma qDifferential_map_apply
    {K L : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : K ⟶ L)
    (a b : ℕ) (x : K.X a) :
    L.d a b (f.f a x) = f.f b (K.d a b x) := by
  have h := congrArg (fun g : K.X a ⟶ L.X b => g x) (f.comm a b)
  simpa only [ModuleCat.comp_apply] using h

private lemma qCycle_differential_apply
    (K : ChainComplex (ModuleCat.{u} ℚ) ℕ) (a b : ℕ) (z : K.cycles a) :
    K.d a b (K.iCycles a z) = 0 := by
  have h := congrArg (fun g : K.cycles a ⟶ K.X b => g z) (K.iCycles_d a b)
  change K.d a b (K.iCycles a z) = 0 at h
  exact h

private lemma qCycles_map_inclusion_apply
    {K L : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : K ⟶ L)
    (a : ℕ) (z : K.cycles a) :
    L.iCycles a (cyclesMap f a z) = f.f a (K.iCycles a z) := by
  have h := congrArg (fun g : K.cycles a ⟶ L.X a => g z) (cyclesMap_i f a)
  simpa only [ModuleCat.comp_apply] using h

private lemma qHomology_map_class_apply
    {K L : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : K ⟶ L)
    (a : ℕ) (z : K.cycles a) :
    homologyMap f a (K.homologyπ a z) = L.homologyπ a (cyclesMap f a z) := by
  have h := congrArg (fun g : K.cycles a ⟶ L.homology a => g z)
    (homologyπ_naturality f a)
  simpa only [ModuleCat.comp_apply] using h


private lemma qStandard_class_zero_iff_boundary
    (K : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ)
    (z : K.cycles (n + 1)) :
    K.homologyπ (n + 1) z = 0 ↔
      ∃ b : K.X (n + 2), K.d (n + 2) (n + 1) b = K.iCycles (n + 1) z := by
  have hprev : (ComplexShape.down ℕ).prev (n + 1) = n + 2 :=
    (ComplexShape.down ℕ).prev_eq' (by rfl)
  have hπi :
      K.homologyι (n + 1) (K.homologyπ (n + 1) z) =
        K.pOpcycles (n + 1) (K.iCycles (n + 1) z) := by
    have h := congrArg
      (fun g : K.cycles (n + 1) ⟶ K.opcycles (n + 1) => g z)
      (homology_π_ι (K := K) (n + 1))
    simpa only [ModuleCat.comp_apply] using h
  constructor
  · intro hz
    have hzero : K.pOpcycles (n + 1) (K.iCycles (n + 1) z) = 0 := by
      rw [← hπi, hz]
      exact map_zero _
    have hboundary :=
      ((K.sc (n + 1)).moduleCat_pOpcycles_eq_zero_iff (K.iCycles (n + 1) z)).1
        hzero
    change ∃ b : K.X ((ComplexShape.down ℕ).prev (n + 1)),
      K.d ((ComplexShape.down ℕ).prev (n + 1)) (n + 1) b =
        K.iCycles (n + 1) z at hboundary
    rw [hprev] at hboundary
    exact hboundary
  · rintro ⟨b, hb⟩
    have hboundary : K.iCycles (n + 1) z ∈
        LinearMap.range (K.sc (n + 1)).f.hom := by
      change ∃ b : K.X ((ComplexShape.down ℕ).prev (n + 1)),
        K.d ((ComplexShape.down ℕ).prev (n + 1)) (n + 1) b =
          K.iCycles (n + 1) z
      rw [hprev]
      exact ⟨b, hb⟩
    have hzero : K.pOpcycles (n + 1) (K.iCycles (n + 1) z) = 0 :=
      ((K.sc (n + 1)).moduleCat_pOpcycles_eq_zero_iff (K.iCycles (n + 1) z)).2
        hboundary
    apply (ModuleCat.mono_iff_injective (K.homologyι (n + 1))).1 inferInstance
    calc
      K.homologyι (n + 1) (K.homologyπ (n + 1) z) =
          K.pOpcycles (n + 1) (K.iCycles (n + 1) z) := hπi
      _ = 0 := hzero
      _ = K.homologyι (n + 1) 0 := (map_zero _).symm


private theorem q_positive_homologyMap_isIso_of_eventual_preimages
    (K L : ChainComplex (ModuleCat.{u} ℚ) ℕ) (i : K ⟶ L) (n : ℕ)
    (hinj : ∀ k : ℕ, Function.Injective (i.f k))
    (p : ℕ → (L ⟶ L))
    (hp : ∀ r : ℕ, homologyMap (p r) (n + 1) = 𝟙 (L.homology (n + 1)))
    (T : ∀ (k r : ℕ), L.X k ⟶ L.X (k + 1))
    (hidentity : ∀ (n r : ℕ),
      T (n + 1) r ≫ L.d (n + 2) (n + 1) +
          L.d (n + 1) n ≫ T n r =
        𝟙 (L.X (n + 1)) - (p r).f (n + 1))
    (hsupport : ∀ (k r : ℕ) (x : K.X k),
      ∃ y : K.X (k + 1), i.f (k + 1) y = T k r (i.f k x))
    (heventual : ∀ (k : ℕ) (x : L.X k),
      ∃ (r : ℕ) (y : K.X k), i.f k y = (p r).f k x)
    : IsIso (homologyMap i (n + 1)) := by
  classical
  have hzero : ∀ x : K.homology (n + 1),
      homologyMap i (n + 1) x = 0 → x = 0 := by
    intro x hx
    obtain ⟨z, rfl⟩ :=
      (ModuleCat.epi_iff_surjective (K.homologyπ (n + 1))).1 inferInstance x
    have htarget : L.homologyπ (n + 1) (cyclesMap i (n + 1) z) = 0 := by
      rw [← qHomology_map_class_apply i (n + 1) z]
      exact hx
    obtain ⟨b, hb⟩ :=
      (qStandard_class_zero_iff_boundary L n (cyclesMap i (n + 1) z)).1 htarget
    rw [qCycles_map_inclusion_apply i (n + 1) z] at hb
    obtain ⟨r, a, ha⟩ := heventual (n + 2) b
    obtain ⟨t, ht⟩ := hsupport (n + 1) r (K.iCycles (n + 1) z)
    have hc : L.d (n + 1) n (i.f (n + 1) (K.iCycles (n + 1) z)) = 0 := by
      rw [qDifferential_map_apply i (n + 1) n,
        qCycle_differential_apply K (n + 1) n z, map_zero]
    have hT :
        L.d (n + 2) (n + 1)
            (T (n + 1) r (i.f (n + 1) (K.iCycles (n + 1) z))) =
          i.f (n + 1) (K.iCycles (n + 1) z) -
            (p r).f (n + 1) (i.f (n + 1) (K.iCycles (n + 1) z)) := by
      have h := congrArg
        (fun g : L.X (n + 1) ⟶ L.X (n + 1) =>
          g (i.f (n + 1) (K.iCycles (n + 1) z))) (hidentity n r)
      change L.d (n + 2) (n + 1)
          (T (n + 1) r (i.f (n + 1) (K.iCycles (n + 1) z))) +
          T n r (L.d (n + 1) n (i.f (n + 1) (K.iCycles (n + 1) z))) =
        i.f (n + 1) (K.iCycles (n + 1) z) -
          (p r).f (n + 1) (i.f (n + 1) (K.iCycles (n + 1) z)) at h
      simpa only [hc, map_zero, add_zero] using h
    have hdpa : L.d (n + 2) (n + 1) (i.f (n + 2) a) =
        (p r).f (n + 1) (i.f (n + 1) (K.iCycles (n + 1) z)) := by
      rw [ha, qDifferential_map_apply (p r) (n + 2) (n + 1), hb]
    have hfill : K.d (n + 2) (n + 1) (a + t) = K.iCycles (n + 1) z := by
      apply hinj (n + 1)
      calc
        i.f (n + 1) (K.d (n + 2) (n + 1) (a + t)) =
            L.d (n + 2) (n + 1) (i.f (n + 2) (a + t)) :=
          (qDifferential_map_apply i (n + 2) (n + 1) (a + t)).symm
        _ = L.d (n + 2) (n + 1) (i.f (n + 2) a) +
            L.d (n + 2) (n + 1) (i.f (n + 2) t) := by rw [map_add, map_add]
        _ = (p r).f (n + 1) (i.f (n + 1) (K.iCycles (n + 1) z)) +
            (i.f (n + 1) (K.iCycles (n + 1) z) -
              (p r).f (n + 1) (i.f (n + 1) (K.iCycles (n + 1) z))) := by
          rw [hdpa, ht, hT]
        _ = i.f (n + 1) (K.iCycles (n + 1) z) := by abel
    exact (qStandard_class_zero_iff_boundary K n z).2 ⟨a + t, hfill⟩
  apply (ConcreteCategory.isIso_iff_bijective (homologyMap i (n + 1))).2
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hxy, sub_self]
  · intro y
    obtain ⟨z, rfl⟩ :=
      (ModuleCat.epi_iff_surjective (L.homologyπ (n + 1))).1 inferInstance y
    obtain ⟨r, a, ha⟩ := heventual (n + 1) (L.iCycles (n + 1) z)
    have hcycle : K.d (n + 1) n a = 0 := by
      apply hinj n
      rw [map_zero]
      calc
        i.f n (K.d (n + 1) n a) =
            L.d (n + 1) n (i.f (n + 1) a) :=
          (qDifferential_map_apply i (n + 1) n a).symm
        _ = L.d (n + 1) n ((p r).f (n + 1) (L.iCycles (n + 1) z)) := by rw [ha]
        _ = (p r).f n (L.d (n + 1) n (L.iCycles (n + 1) z)) :=
          qDifferential_map_apply (p r) (n + 1) n _
        _ = 0 := by rw [qCycle_differential_apply L (n + 1) n z, map_zero]
    have hnext : (ComplexShape.down ℕ).next (n + 1) = n :=
      (ComplexShape.down ℕ).next_eq' (by rfl)
    let az : K.cycles (n + 1) := K.cyclesMk a n hnext hcycle
    have haz : K.iCycles (n + 1) az = a := K.i_cyclesMk a n hnext hcycle
    have hlift : cyclesMap i (n + 1) az = cyclesMap (p r) (n + 1) z := by
      apply (ModuleCat.mono_iff_injective (L.iCycles (n + 1))).1 inferInstance
      calc
        L.iCycles (n + 1) (cyclesMap i (n + 1) az) =
            i.f (n + 1) (K.iCycles (n + 1) az) :=
          qCycles_map_inclusion_apply i (n + 1) az
        _ = i.f (n + 1) a := by rw [haz]
        _ = (p r).f (n + 1) (L.iCycles (n + 1) z) := ha
        _ = L.iCycles (n + 1) (cyclesMap (p r) (n + 1) z) :=
          (qCycles_map_inclusion_apply (p r) (n + 1) z).symm
    refine ⟨K.homologyπ (n + 1) az, ?_⟩
    calc
      homologyMap i (n + 1) (K.homologyπ (n + 1) az) =
          L.homologyπ (n + 1) (cyclesMap i (n + 1) az) :=
        qHomology_map_class_apply i (n + 1) az
      _ = L.homologyπ (n + 1) (cyclesMap (p r) (n + 1) z) := by rw [hlift]
      _ = homologyMap (p r) (n + 1) (L.homologyπ (n + 1) z) :=
        (qHomology_map_class_apply (p r) (n + 1) z).symm
      _ = L.homologyπ (n + 1) z := by rw [hp r]; rfl


private theorem qChain_finite_expression
    (X : Type u) [TopologicalSpace X] (n : ℕ) (c : (qFullChains X).X n) :
    ∃ (s : Finset ((qSingularSet X) _⦋n⦌))
      (a : (qSingularSet X) _⦋n⦌ → rationalCoefficient.{u}),
      c = ∑ σ ∈ s,
        (qSingularSet X).ιChainComplex (R := rationalCoefficient.{u}) σ (a σ) := by
  classical
  let I := (qSingularSet X) _⦋n⦌
  let M : ModuleCat.{u} ℚ := ModuleCat.of ℚ (I →₀ rationalCoefficient.{u})
  let toActual : M ⟶ (qFullChains X).X n :=
    ModuleCat.ofHom (Finsupp.lsum ℕ (fun σ : I =>
      ((qSingularSet X).ιChainComplex (R := rationalCoefficient.{u}) σ).hom))
  let fromActual : (qFullChains X).X n ⟶ M :=
    Sigma.desc (fun σ : I => ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) σ))
  have hRetract : fromActual ≫ toActual = 𝟙 ((qFullChains X).X n) := by
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc]
    change (Sigma.ι (fun _ : I => rationalCoefficient.{u}) σ ≫
      Sigma.desc (fun τ : I => ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) τ))) ≫
        toActual = (qSingularSet X).ιChainComplex σ ≫ 𝟙 _
    rw [Sigma.ι_comp_desc, Category.comp_id]
    ext a
    exact Finsupp.lsum_single ℕ
      (fun τ : I => ((qSingularSet X).ιChainComplex
        (R := rationalCoefficient.{u}) τ).hom) σ a
  let b : I →₀ rationalCoefficient.{u} := fromActual c
  refine ⟨b.support, b, ?_⟩
  calc
    c = toActual (fromActual c) := by
      have h := congrArg
        (fun f : (qFullChains X).X n ⟶ (qFullChains X).X n => f c) hRetract
      exact h.symm
    _ = ∑ σ ∈ b.support,
        (qSingularSet X).ιChainComplex (R := rationalCoefficient.{u}) σ (b σ) := by
      rfl

/- 유리수 계수 사슬은 실제 단위 generator들의 유한 유리수 선형결합이다. -/
private def qUnitSimplex (X : Type u) [TopologicalSpace X] {n : ℕ}
    (σ : (qSingularSet X) _⦋n⦌) : (qFullChains X).X n :=
  (qSingularSet X).ιChainComplex (R := rationalCoefficient.{u}) σ (ULift.up (1 : ℚ))

private theorem qChain_finite_unit_expression
    (X : Type u) [TopologicalSpace X] (n : ℕ) (c : (qFullChains X).X n) :
    ∃ (s : Finset ((qSingularSet X) _⦋n⦌))
      (a : (qSingularSet X) _⦋n⦌ → ℚ),
      c = ∑ σ ∈ s, a σ • qUnitSimplex X σ := by
  classical
  obtain ⟨s,a,hc⟩ := qChain_finite_expression X n c
  refine ⟨s,(fun σ => (a σ).down),?_⟩
  rw [hc]
  apply Finset.sum_congr rfl
  intro σ hσ
  have ha : a σ = (a σ).down • (ULift.up (1 : ℚ) : rationalCoefficient.{u}) := by
    apply ULift.ext
    simp
  rw [ha, map_smul]
  rfl


/- 아래 block은 같은 최종 main에 먼저 합병되는 실제 qCoeffRat/qCoeffExtend body를 소비한다.
정수 theorem의 homology 결론을 Q 결론으로 재명명하지 않고 실제 degree operator를 확장한다. -/
private def qSdPowerChainMap (X : Type u) [TopologicalSpace X] (r : ℕ) :
    qFullChains X ⟶ qFullChains X :=
  qCoeffChainMap (qSingularSet X) (qSingularSet X)
    (Task0304ActualSmallRelativeComparison.actualSdPowerChainMap X r)

private theorem qSdPowerChainMap_f (X : Type u) [TopologicalSpace X] (n r : ℕ) :
    ((qSdPowerChainMap X r).f n).hom =
      qCoeffExtend (qSingularSet X) (qSingularSet X) n n
        (Task0304ActualSmallChainFiniteSupport.sdPower X n r).hom := by
  change qCoeffExtend (qSingularSet X) (qSingularSet X) n n
      ((Task0304ActualSmallRelativeComparison.actualSdPowerChainMap X r).f n).hom = _
  rw [Task0304ActualSmallRelativeComparison.actualSdPowerChainMap_f]

private def qTpower (X : Type u) [TopologicalSpace X] (n r : ℕ) :
    (qFullChains X).X n ⟶ (qFullChains X).X (n + 1) :=
  ModuleCat.ofHom (qCoeffExtend (qSingularSet X) (qSingularSet X) n (n + 1)
    (Task0304ActualSmallRelativeComparison.actualTpower X n r).hom)

private theorem qTpower_boundary (X : Type u) [TopologicalSpace X] (n r : ℕ) :
    qTpower X (n + 1) r ≫ (qFullChains X).d (n + 2) (n + 1) +
      (qFullChains X).d (n + 1) n ≫ qTpower X n r =
        𝟙 _ - (qSdPowerChainMap X r).f (n + 1) := by
  let S := qSingularSet X
  have hZ := congrArg (fun f => f.hom)
    (Task0304ActualSmallRelativeComparison.actualTpower_boundary X n r)
  have hQ := congrArg (qCoeffExtend S S (n + 1) (n + 1)) hZ
  change qCoeffExtend S S (n + 1) (n + 1)
    (((Task0304ActualBarycentricChains.actualChains X).d (n + 2) (n + 1)).hom.comp
        (Task0304ActualSmallRelativeComparison.actualTpower X (n + 1) r).hom +
      (Task0304ActualSmallRelativeComparison.actualTpower X n r).hom.comp
        ((Task0304ActualBarycentricChains.actualChains X).d (n + 1) n).hom) =
    qCoeffExtend S S (n + 1) (n + 1)
      (LinearMap.id - (Task0304ActualSmallChainFiniteSupport.sdPower X (n + 1) r).hom) at hQ
  rw [qCoeffExtend_add, qCoeffExtend_sub, qCoeffExtend_id,
    qCoeffExtend_comp, qCoeffExtend_comp] at hQ
  have hD (k : ℕ) :
      qCoeffExtend S S (k + 1) k
        ((Task0304ActualBarycentricChains.actualChains X).d (k + 1) k).hom =
      ((qFullChains X).d (k + 1) k).hom := by
    simpa [S, qCoeffZChains, qCoeffQChains, qFullChains, qSingularSet,
      Task0304ActualBarycentricChains.actualChains,
      Task0304ActualSingularCup11.actualChains,
      AlgebraicTopology.singularChainComplexFunctor, SSet.chainComplex] using
      (qCoeffExtend_d_succ S k)
  rw [hD (n + 1), hD n] at hQ
  apply ModuleCat.hom_ext
  simpa [qTpower, qSdPowerChainMap_f, S, qCoeffQChains,
    qFullChains, qSingularSet, Task0304ActualSingularCup11.actualChains,
    AlgebraicTopology.singularChainComplexFunctor, SSet.chainComplex] using hQ

private theorem qTpower_naturality {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (n r : ℕ) :
    qTpower X n r ≫ (qChainMap f).f (n + 1) =
      (qChainMap f).f n ≫ qTpower Y n r := by
  let S := qSingularSet X
  let T := qSingularSet Y
  have hZ := congrArg (fun k => k.hom)
    (Task0304ActualSmallRelativeComparison.actualTpower_naturality f n r)
  change ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
      (KnotHolonomy.Handoff20261011.IntegralSingularLoopClass.integerCoefficient.{u})).f
      (n + 1)).hom.comp
      (Task0304ActualSmallRelativeComparison.actualTpower X n r).hom =
    (Task0304ActualSmallRelativeComparison.actualTpower Y n r).hom.comp
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
        (KnotHolonomy.Handoff20261011.IntegralSingularLoopClass.integerCoefficient.{u})).f n).hom at hZ
  have hQ := congrArg (qCoeffExtend S T n (n + 1)) hZ
  rw [qCoeffExtend_comp, qCoeffExtend_comp,
    qCoeffExtend_chainComplexMap, qCoeffExtend_chainComplexMap] at hQ
  apply ModuleCat.hom_ext
  exact hQ

private theorem qTpower_preserves_small_image
    (X : Type u) [TopologicalSpace X] (U V : Set X) (n r : ℕ)
    (c : (qSmallChains X U V).X n) :
    ∃ b : (qSmallChains X U V).X (n + 1),
      (qSmallInclusion X U V).f (n + 1) b =
        qTpower X n r ((qSmallInclusion X U V).f n c) := by
  exact qNaturalDegree_preserves_small_image n (n + 1)
    (fun Y => qTpower Y n r)
    (fun f => qTpower_naturality f n r) X U V c

/- Z 단위 simplex의 실제 small preimage를 rationalize하고 유한 Q 지지로 합친다. -/
private theorem qUnit_eventually_sdPower_has_small_preimage
    (X : Type u) [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    (n : ℕ) (σ : (qSingularSet X) _⦋n⦌) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      ∃ b : (qSmallChains X U V).X n,
        (qSmallInclusion X U V).f n b =
          (qSdPowerChainMap X r).f n (qUnitSimplex X σ) := by
  let S := qSingularSet X
  let A := (actualSmallSingularUnion X U V).toSSet
  obtain ⟨R,hR⟩ :=
    Task0304ActualSmallChainFiniteSupport.actualChain_eventually_sdPower_has_small_preimage
      X U V hU hV hcover n (qCoeffZUnit S σ)
  refine ⟨R,?_⟩
  intro r hr
  obtain ⟨d,hd⟩ := hR r hr
  refine ⟨qCoeffRat A n d,?_⟩
  change ((SSet.chainComplexMap (actualSmallSingularUnion X U V).ι
      rationalCoefficient.{u}).f n).hom (qCoeffRat A n d) = _
  rw [← qCoeffRat_chainComplexMap]
  change qCoeffRat S n
    (((SSet.chainComplexMap (actualSmallSingularUnion X U V).ι
      (KnotHolonomy.Handoff20261011.IntegralSingularLoopClass.integerCoefficient.{u})).f n).hom d) = _
  rw [hd]
  change qCoeffRat S n
      ((Task0304ActualSmallChainFiniteSupport.sdPower X n r).hom (qCoeffZUnit S σ)) =
    ((qSdPowerChainMap X r).f n).hom (qCoeffQUnit S σ)
  rw [show ((qSdPowerChainMap X r).f n).hom =
    qCoeffExtend S S n n (Task0304ActualSmallChainFiniteSupport.sdPower X n r).hom from
      qSdPowerChainMap_f X n r]
  exact (qCoeffExtend_unit S S n n
    (Task0304ActualSmallChainFiniteSupport.sdPower X n r).hom σ).symm

private theorem qChain_eventually_sdPower_has_small_preimage
    (X : Type u) [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    (n : ℕ) (c : (qFullChains X).X n) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      ∃ b : (qSmallChains X U V).X n,
        (qSmallInclusion X U V).f n b = (qSdPowerChainMap X r).f n c := by
  classical
  obtain ⟨s,a,hc⟩ := qChain_finite_unit_expression X n c
  choose R hR using fun σ : (qSingularSet X) _⦋n⦌ =>
    qUnit_eventually_sdPower_has_small_preimage X U V hU hV hcover n σ
  refine ⟨s.sup R,?_⟩
  intro r hr
  change (qSdPowerChainMap X r).f n c ∈
    LinearMap.range ((qSmallInclusion X U V).f n).hom
  rw [hc,map_sum]
  apply Submodule.sum_mem
  intro σ hσ
  rw [map_smul]
  apply Submodule.smul_mem
  exact hR σ r ((Finset.le_sup hσ).trans hr)


/- 실제 정수 chain homotopy의 각 성분을 확장한 뒤 Q homology에서 직접 id를 얻는다. -/
private theorem qSd_homologyMap_eq_id (X : Type u) [TopologicalSpace X] (n : ℕ) :
    homologyMap
      (qCoeffChainMap (qSingularSet X) (qSingularSet X)
        (Task0304ActualSubdivisionHomotopy.sdChainMap X)) n =
      𝟙 ((qFullChains X).homology n) := by
  let S := qSingularSet X
  have h :
      homologyMap (qCoeffChainMap S S
        (Task0304ActualSubdivisionHomotopy.sdChainMap X)) n =
      homologyMap (qCoeffChainMap S S (𝟙 (qCoeffZChains S))) n := by
    simpa [S, qCoeffZChains, qSingularSet,
      Task0304ActualBarycentricChains.actualChains,
      AlgebraicTopology.singularChainComplexFunctor, SSet.chainComplex] using
      (qCoeffHomotopy S S
        (Task0304ActualSubdivisionHomotopy.sdHomotopy X)).homologyMap_eq n
  rw [qCoeffChainMap_id, homologyMap_id] at h
  simpa [S, qCoeffQChains, qFullChains, qSingularSet,
    Task0304ActualSingularCup11.actualChains,
    AlgebraicTopology.singularChainComplexFunctor, SSet.chainComplex] using h

private theorem qSdPowerChainMap_succ (X : Type u) [TopologicalSpace X] (r : ℕ) :
    qSdPowerChainMap X (r + 1) = qSdPowerChainMap X r ≫
      qCoeffChainMap (qSingularSet X) (qSingularSet X)
        (Task0304ActualSubdivisionHomotopy.sdChainMap X) := by
  unfold qSdPowerChainMap
  rw [Task0304ActualSmallRelativeComparison.actualSdPowerChainMap_succ,
    qCoeffChainMap_comp]

private theorem qSdPower_homologyMap_eq_id
    (X : Type u) [TopologicalSpace X] (r n : ℕ) :
    homologyMap (qSdPowerChainMap X r) n = 𝟙 ((qFullChains X).homology n) := by
  induction r with
  | zero =>
    change homologyMap
      (qCoeffChainMap (qSingularSet X) (qSingularSet X)
        (𝟙 (qCoeffZChains (qSingularSet X)))) n = _
    rw [qCoeffChainMap_id]
    simpa [qCoeffQChains, qFullChains, qSingularSet,
      Task0304ActualSingularCup11.actualChains,
      AlgebraicTopology.singularChainComplexFunctor, SSet.chainComplex] using
      (homologyMap_id (qCoeffQChains (qSingularSet X)) n)
  | succ r ih =>
    rw [qSdPowerChainMap_succ, homologyMap_comp, ih,
      qSd_homologyMap_eq_id, Category.id_comp]

/- 공개 MV boundary는 degree2만 소비한다. 모든 가정은 위 실제 Q 전이로 채운다. -/
private theorem qSmallInclusion_h2_isIso
    (X : Type u) [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) :
    IsIso (homologyMap (qSmallInclusion X U V) 2) := by
  apply q_positive_homologyMap_isIso_of_eventual_preimages
    (qSmallChains X U V) (qFullChains X) (qSmallInclusion X U V) 1
    (qSmallInclusion_degree_injective X U V)
    (qSdPowerChainMap X) (fun r => qSdPower_homologyMap_eq_id X r 2)
    (qTpower X)
  · intro k r
    exact qTpower_boundary X k r
  · intro k r c
    exact qTpower_preserves_small_image X U V k r c
  · intro k c
    obtain ⟨R,hR⟩ := qChain_eventually_sdPower_has_small_preimage
      X U V hU hV hcover k c
    exact ⟨R,hR R (Nat.le_refl R)⟩



end SmallFullComparison

section SmallCoverSES
open scoped Simplicial

/-- 유리수 자유 사슬 함자의 실제 pushout 보존이다. -/
private theorem rationalChainFunctor_preservesPushouts :
    PreservesColimitsOfShape WalkingSpan
      ((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj
        rationalCoefficient.{u}) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape WalkingSpan
    (((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)) ⋙
      sigmaConst.obj rationalCoefficient.{u})
  infer_instance

/-- 한 simplicial set의 실제 부분복합체 합집합을 유리수 사슬로 보낸다. -/
private theorem rationalImagePushout
    (S : SSet.{u}) (C D : S.Subcomplex) :
    IsPushout
      (SSet.chainComplexMap
        (SSet.Subcomplex.homOfLE (inf_le_left : C ⊓ D ≤ C))
        rationalCoefficient.{u})
      (SSet.chainComplexMap
        (SSet.Subcomplex.homOfLE (inf_le_right : C ⊓ D ≤ D))
        rationalCoefficient.{u})
      (SSet.chainComplexMap
        (SSet.Subcomplex.homOfLE (le_sup_left : C ≤ C ⊔ D))
        rationalCoefficient.{u})
      (SSet.chainComplexMap
        (SSet.Subcomplex.homOfLE (le_sup_right : D ≤ C ⊔ D))
        rationalCoefficient.{u}) := by
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj
    rationalCoefficient.{u}
  letI := rationalChainFunctor_preservesPushouts.{u}
  exact (SSet.Subcomplex.BicartSq.isPushout
    (show SSet.Subcomplex.BicartSq (C ⊓ D) C D (C ⊔ D) from
      { sup_eq := rfl, inf_eq := rfl })).map F

/-- 첫 사상은 (i,-j), 둘째 사상은 두 실제 포함사상의 합이다. -/
private def rationalAbsoluteImageRow (S : SSet.{u}) (C D : S.Subcomplex) :
    ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ) :=
  (rationalImagePushout S C D).shortComplex

/-- 단사성과 정확성, 전사성을 모두 실제 pushout에서 얻는다. -/
private theorem rationalAbsoluteImageRow_shortExact
    (S : SSet.{u}) (C D : S.Subcomplex) :
    (rationalAbsoluteImageRow S C D).ShortExact := by
  let hp := rationalImagePushout S C D
  haveI : Mono (SSet.chainComplexMap
      (SSet.Subcomplex.homOfLE (inf_le_left : C ⊓ D ≤ C))
      rationalCoefficient.{u}) := by
    exact inferInstanceAs (Mono (SSet.chainComplexMap
      (SSetPair.of (SSet.Subcomplex.homOfLE
        (inf_le_left : C ⊓ D ≤ C))).hom rationalCoefficient.{u}))
  haveI : Mono hp.shortComplex.f := by
    have hcomp : hp.shortComplex.f ≫ biprod.fst =
        SSet.chainComplexMap
          (SSet.Subcomplex.homOfLE (inf_le_left : C ⊓ D ≤ C))
          rationalCoefficient.{u} := by
      simp only [CommSq.shortComplex_f, biprod.lift_fst]
    haveI : Mono (hp.shortComplex.f ≫ biprod.fst) := by
      rw [hcomp]
      infer_instance
    exact mono_of_mono _ biprod.fst
  haveI : Epi hp.shortComplex.g := hp.epi_shortComplex_g
  change hp.shortComplex.ShortExact
  exact ShortComplex.ShortExact.mk' hp.exact_shortComplex inferInstance inferInstance

/-- 실제 Sing(U), Sing(V)의 image들로 만든 절대 SMALL 행이다. -/
private def rationalAbsoluteCoverRow
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ) :=
  rationalAbsoluteImageRow (TopCat.toSSet.obj (TopCat.of X))
    (actualSingularImage X U) (actualSingularImage X V)

private theorem qCoverSES
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    (rationalAbsoluteCoverRow X U V).ShortExact :=
  rationalAbsoluteImageRow_shortExact
    (TopCat.toSSet.obj (TopCat.of X))
    (actualSingularImage X U) (actualSingularImage X V)

/-- 원래 subtype의 Sing에서 실제 image로 가는 사상은 계수와 무관한 iso다. -/
private def qCapImageHomologyIso
    (X : Type u) [TopologicalSpace X] (B : Set X) (n : ℕ) :
    (actualChains ↥B).homology n ≅
      ((actualSingularImage X B).toSSet.chainComplex
        rationalCoefficient.{u}).homology n := by
  haveI := actualSingularImageFactor_isIso X B
  exact asIso (SSet.homologyMap
    (actualSingularImageFactor X B) rationalCoefficient.{u} n)

/-- 실제 overlap의 Sing를 image 교집합에 넣는 canonical iso다. -/
private def qOverlapImageFactor
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of ↥(U ∩ V)) ⟶
      (actualSingularImage X U ⊓ actualSingularImage X V).toSSet :=
  actualSingularImageFactor X (U ∩ V) ≫
    (SSet.Subcomplex.eqToIso (actualSingularImage_inf X U V).symm).hom

private theorem qOverlapImageFactor_isIso
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    IsIso (qOverlapImageFactor X U V) := by
  haveI := actualSingularImageFactor_isIso X (U ∩ V)
  dsimp only [qOverlapImageFactor]
  infer_instance

private def qOverlapImageHomologyIso
    (X : Type u) [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    (actualChains ↥(U ∩ V)).homology n ≅
      (rationalAbsoluteCoverRow X U V).X₁.homology n := by
  haveI := qOverlapImageFactor_isIso X U V
  exact asIso (SSet.homologyMap
    (qOverlapImageFactor X U V) rationalCoefficient.{u} n)

private instance qHomology_preservesBinaryBiproducts (n : ℕ) :
    PreservesBinaryBiproducts
      (homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n) :=
  preservesBinaryBiproducts_of_preservesBiproducts _

/-- 두 원래 cap homology를 SMALL 행 가운데 homology와 동일시한다. -/
private def qMiddleImageHomologyIso
    (X : Type u) [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    (actualChains ↥U).homology n ⊞ (actualChains ↥V).homology n ≅
      (rationalAbsoluteCoverRow X U V).X₂.homology n :=
  biprod.mapIso (qCapImageHomologyIso X U n) (qCapImageHomologyIso X V n) ≪≫
    ((homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).mapBiprod
      ((actualSingularImage X U).toSSet.chainComplex rationalCoefficient.{u})
      ((actualSingularImage X V).toSSet.chainComplex rationalCoefficient.{u})).symm

/-- SMALL에서 FULL로 가는 원래 실제 포함사상이다. 아직 iso라고 주장하지 않는다. -/
private def qCoverInclusion
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    (rationalAbsoluteCoverRow X U V).X₃ ⟶ actualChains X :=
  SSet.chainComplexMap (actualSmallSingularUnion X U V).ι rationalCoefficient.{u}

/-- U의 실제 image factor, SMALL 포함, FULL 포함의 합성은 원래 subtype 포함이다. -/
private theorem qCapLeft_toFull
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    SSet.chainComplexMap (actualSingularImageFactor X U) rationalCoefficient.{u} ≫
        SSet.chainComplexMap (SSet.Subcomplex.homOfLE
          (le_sup_left : actualSingularImage X U ≤ actualSmallSingularUnion X U V))
          rationalCoefficient.{u} ≫ qCoverInclusion X U V =
      ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
        rationalCoefficient.{u}).map (actualSubsetInclusion X U) := by
  let i := TopCat.toSSet.map (actualSubsetInclusion X U)
  let j := TopCat.toSSet.map (actualSubsetInclusion X V)
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}
  dsimp only [qCoverInclusion, actualSmallSingularUnion,
    actualSingularImageFactor, actualSingularImage]
  change F.map (SSet.Subcomplex.toRange i) ≫
      F.map (SSet.Subcomplex.homOfLE
        (le_sup_left : SSet.Subcomplex.range i ≤
          SSet.Subcomplex.range i ⊔ SSet.Subcomplex.range j)) ≫
      F.map (SSet.Subcomplex.range i ⊔ SSet.Subcomplex.range j).ι = F.map i
  have h : SSet.Subcomplex.toRange i ≫
      SSet.Subcomplex.homOfLE
        (le_sup_left : SSet.Subcomplex.range i ≤
          SSet.Subcomplex.range i ⊔ SSet.Subcomplex.range j) ≫
      (SSet.Subcomplex.range i ⊔ SSet.Subcomplex.range j).ι = i := by
    rw [SSet.Subcomplex.homOfLE_ι]
    exact SSet.Subcomplex.toRange_ι i
  simpa only [Functor.map_comp] using congrArg F.map h

/-- V도 동일한 실제 포함사상을 복원한다. -/
private theorem qCapRight_toFull
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    SSet.chainComplexMap (actualSingularImageFactor X V) rationalCoefficient.{u} ≫
        SSet.chainComplexMap (SSet.Subcomplex.homOfLE
          (le_sup_right : actualSingularImage X V ≤ actualSmallSingularUnion X U V))
          rationalCoefficient.{u} ≫ qCoverInclusion X U V =
      ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
        rationalCoefficient.{u}).map (actualSubsetInclusion X V) := by
  let i := TopCat.toSSet.map (actualSubsetInclusion X U)
  let j := TopCat.toSSet.map (actualSubsetInclusion X V)
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}
  dsimp only [qCoverInclusion, actualSmallSingularUnion,
    actualSingularImageFactor, actualSingularImage]
  change F.map (SSet.Subcomplex.toRange j) ≫
      F.map (SSet.Subcomplex.homOfLE
        (le_sup_right : SSet.Subcomplex.range j ≤
          SSet.Subcomplex.range i ⊔ SSet.Subcomplex.range j)) ≫
      F.map (SSet.Subcomplex.range i ⊔ SSet.Subcomplex.range j).ι = F.map j
  have h : SSet.Subcomplex.toRange j ≫
      SSet.Subcomplex.homOfLE
        (le_sup_right : SSet.Subcomplex.range j ≤
          SSet.Subcomplex.range i ⊔ SSet.Subcomplex.range j) ≫
      (SSet.Subcomplex.range i ⊔ SSet.Subcomplex.range j).ι = j := by
    rw [SSet.Subcomplex.homOfLE_ι]
    exact SSet.Subcomplex.toRange_ι j
  simpa only [Functor.map_comp] using congrArg F.map h

/-- 실제 Q SES의 native degree2→1 연결사상 뒤에 원래 overlap의 역 iso를 붙인다. -/
private def qNativeCoverBoundary
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    (rationalAbsoluteCoverRow X U V).X₃.homology 2 ⟶
      H1Object ↥(U ∩ V) :=
  (qCoverSES X U V).δ 2 1 (by rfl) ≫
    (qOverlapImageHomologyIso X U V 1).inv

/-- SMALL native 연결사상은 cap-H2가 zero이면 단사다.
여기 hi는 실제 행의 가운데 homology 소멸이며, 원래 cap들에서는
qMiddleImageHomologyIso를 통해 이를 공급해야 한다. -/
private theorem qNativeCoverBoundary_mono
    (X : Type u) [TopologicalSpace X] (U V : Set X)
    (hi : IsZero ((rationalAbsoluteCoverRow X U V).X₂.homology 2)) :
    Mono (qNativeCoverBoundary X U V) := by
  haveI := (qCoverSES X U V).mono_δ 2 1 (by rfl) hi
  dsimp only [qNativeCoverBoundary]
  infer_instance


/-- 원래 실제 두 cap의 H2가 subsingleton이면 native SMALL 경계사상은 단사다. -/
private theorem qNativeCoverBoundary_injective_of_caps
    (X : Type u) [TopologicalSpace X] (U V : Set X)
    (hU : Subsingleton (actualH2Functor.obj (TopCat.of ↥U)))
    (hV : Subsingleton (actualH2Functor.obj (TopCat.of ↥V))) :
    Function.Injective (qNativeCoverBoundary X U V).hom := by
  have hu : IsZero ((actualChains ↥U).homology 2) := by
    letI : Subsingleton ((actualChains ↥U).homology 2) := hU
    exact ModuleCat.isZero_of_subsingleton _
  have hv : IsZero ((actualChains ↥V).homology 2) := by
    letI : Subsingleton ((actualChains ↥V).homology 2) := hV
    exact ModuleCat.isZero_of_subsingleton _
  have hab : IsZero
      ((actualChains ↥U).homology 2 ⊞ (actualChains ↥V).homology 2) :=
    (biprod_isZero_iff _ _).2 ⟨hu,hv⟩
  have hi : IsZero ((rationalAbsoluteCoverRow X U V).X₂.homology 2) :=
    hab.of_iso (qMiddleImageHomologyIso X U V 2).symm
  haveI := qNativeCoverBoundary_mono X U V hi
  exact (ModuleCat.mono_iff_injective (qNativeCoverBoundary X U V)).1 inferInstance

/-- native origin은 같은 실제 Q SES의 δ와 overlap iso의 합성 그대로다. -/
private theorem qNativeCoverBoundary_origin
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    qNativeCoverBoundary X U V =
      (qCoverSES X U V).δ 2 1 (by rfl) ≫
        (qOverlapImageHomologyIso X U V 1).inv := rfl


end SmallCoverSES

/-- 실제 Q small inclusion에서 얻은 H2 동형이며 추가 가정이 아니다. -/
private def qSmallFullH2Iso
    (X : Type u) [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) :
    (rationalAbsoluteCoverRow X U V).X₃.homology 2 ≅
      actualH2Functor.obj (TopCat.of X) := by
  haveI : IsIso (homologyMap (qCoverInclusion X U V) 2) := by
    change IsIso (homologyMap (qSmallInclusion X U V) 2)
    exact qSmallInclusion_h2_isIso X U V hU hV hcover
  exact asIso (homologyMap (qCoverInclusion X U V) 2)

/-- 같은 actual Q SES의 native degree2→1 경계사상을 FULL에 운반한다. -/
def rationalAbsoluteMVBoundary
    (X : Type u) [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) :
    actualH2Functor.obj (TopCat.of X) →ₗ[ℚ] H1Q ↥(U ∩ V) :=
  ((qSmallFullH2Iso X U V hU hV hcover).inv ≫
    qNativeCoverBoundary X U V).hom

/-- 고정 경계사상의 native origin은 실제 SES와 두 실제 iso의 합성이다. -/
private theorem rationalAbsoluteMVBoundary_native_origin
    (X : Type u) [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) :
    rationalAbsoluteMVBoundary X U V hU hV hcover =
      ((qSmallFullH2Iso X U V hU hV hcover).inv ≫
        (qCoverSES X U V).δ 2 1 (by rfl) ≫
          (qOverlapImageHomologyIso X U V 1).inv).hom := rfl

/-- 두 원래 cap의 actual Q H2가 zero이면 고정 actual MV 경계사상은 단사다. -/
theorem rational_absolute_mayer_vietoris_h2_injective_of_caps_zero :
    ∀ (X : Type u) [TopologicalSpace X] (U V : Set X)
      (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
      [Subsingleton (actualH2Functor.obj (TopCat.of ↥U))]
      [Subsingleton (actualH2Functor.obj (TopCat.of ↥V))],
      Function.Injective (rationalAbsoluteMVBoundary X U V hU hV hcover) := by
  intro X instX U V hU hV hcover h2U h2V
  have hNative := qNativeCoverBoundary_injective_of_caps X U V h2U h2V
  haveI : Mono (qNativeCoverBoundary X U V) :=
    (ModuleCat.mono_iff_injective (qNativeCoverBoundary X U V)).2 hNative
  change Function.Injective
    (((qSmallFullH2Iso X U V hU hV hcover).inv ≫
      qNativeCoverBoundary X U V).hom)
  exact (ModuleCat.mono_iff_injective
    ((qSmallFullH2Iso X U V hU hV hcover).inv ≫
      qNativeCoverBoundary X U V)).1 inferInstance


/-- 실제 경계사상의 전체 데이터 타입을 Prop 등식으로 명시 고정한다. -/
theorem rationalAbsoluteMVBoundary_full_type :
    ((@rationalAbsoluteMVBoundary.{u} :
      ∀ (X : Type u) [TopologicalSpace X] (U V : Set X),
        IsOpen U → IsOpen V → U ∪ V = Set.univ →
          actualH2Functor.obj (TopCat.of X) →ₗ[ℚ] H1Q ↥(U ∩ V)) =
      @rationalAbsoluteMVBoundary.{u}) := rfl

end KnotHolonomy.ProofExecution20261021.Task0304RationalAbsoluteMVBoundary
