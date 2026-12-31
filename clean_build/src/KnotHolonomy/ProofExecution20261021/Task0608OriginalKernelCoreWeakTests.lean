import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.LinearAlgebra.LinearPMap
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeOriginalFlatComplex
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeHilbertConnection
import KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection
import KnotHolonomy.Dots.Development.SphereIntegration.ConeHessianGreen
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCoreLinear
import Mathlib.Tactic.Linarith
import KnotHolonomy.FullContracts20261013.IndexContracts

/-!
SOURCE-only COPY port of the fixed core/weak-test foundation.
Actual model, compact core, patched measure and canonical hreg are preserved.
Parse/TC/kernel/exports/universe parameters remain UNKNOWN before strict Native.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelCoreWeakTests
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections GaugeGeometry SphereIntegration
open SingularAnalysis SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open FlatCorrespondence RepresentationDeformation

section ExistingCanonicalInstances
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

private theorem hilbert_smoothD1_comp_smoothD0_of_flat
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg :
      letI : AddCommGroup Matrix2 := Matrix.normedAddCommGroup.toAddCommGroup
      letI : Module ℝ Matrix2 := (Matrix.normedSpace (R := ℝ)).toModule
      letI : TopologicalSpace Matrix2 :=
        (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
      letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
      ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) :
    (nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA)).comp
      (nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)) = 0 := by
  letI : AddCommGroup Matrix2 := Matrix.normedAddCommGroup.toAddCommGroup
  letI : Module ℝ Matrix2 := (Matrix.normedSpace (R := ℝ)).toModule
  letI : TopologicalSpace Matrix2 :=
    (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  haveI (p : Complement K) :
      ContinuousAdd (TangentSpace (𝓡 3) p →L[ℝ]
        Bundle.Trivial (Complement K) HilbertSU2 p) :=
    (ContinuousLinearMap.isTopologicalAddGroup (σ := RingHom.id ℝ)
      (E := TangentSpace (𝓡 3) p) (F := HilbertSU2)).toContinuousAdd
  apply LinearMap.ext
  intro σ
  have hσ : ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ (fun p => σ p) :=
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 σ).mp σ.contMDiff
  let τ : ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement K) su2) :=
    ⟨fun p => toActual (σ p),
      (contMDiff_trivial_section_iff (𝓡 3) su2 (fun p => toActual (σ p))).mpr
        (toActual.contDiff.comp_contMDiff hσ)⟩
  let covH := hilbertNativeAdjointConnection (𝓡 3) A hA
  let covA := nativeAdjointConnection (𝓡 3) A hA
  generalize_proofs (config := { maxDepth := 0 }) at covA
  let hH := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let hActual := nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let actualApply := @CovariantDerivative.toFun
    ℝ _
    _ _ _
    _ _ (𝓡 3)
    (Complement K) _ _
    su2 _ _
    (Bundle.Trivial (Complement K) su2)
    _
    _ _ _ _ _
    _
    covA
  let actualD0 := @nativeSmoothD0
    _ _ _
    _ _ (𝓡 3)
    (Complement K) _ _ _
    su2 _ _
    (Bundle.Trivial (Complement K) su2)
    _
    _ _ _ _ _
    _ _
    covA hActual
  let actualD1 := @nativeSmoothD1
    _ _ _
    _ _ (𝓡 3)
    (Complement K) _ _ _
    su2 _ _
    (Bundle.Trivial (Complement K) su2)
    _
    _ _ _ _ _
    _ _ _ _ _
    covA
  let βH := nativeSmoothD0 covH hH σ
  let βA := actualD0 τ
  have hβ (p : Complement K) (v : TangentSpace (𝓡 3) p) :
      toActual (βH p v) = βA p v := by
    change toActual (hilbertNativeAdjointConnection (𝓡 3) A hA σ p v) =
      actualApply (fun q => toActual (σ q)) p v
    exact hilbertNativeAdjointConnection_toActual (𝓡 3) A hA σ p v
      (hσ.mdifferentiable (by simp) p)
  have hβH : MDifferentiable (𝓡 3).tangent ((𝓡 3).prod 𝓘(ℝ, HilbertSU2))
      (fun z : TangentBundle (𝓡 3) (Complement K) =>
        (⟨z.proj, βH z.proj z.2⟩ :
          TotalSpace HilbertSU2 (Bundle.Trivial (Complement K) HilbertSU2))) :=
    (nativeSmoothOneForm_evaluation_contMDiff βH).mdifferentiable (by simp)
  have hβA : MDifferentiable (𝓡 3).tangent ((𝓡 3).prod 𝓘(ℝ, su2))
      (fun z : TangentBundle (𝓡 3) (Complement K) =>
        (⟨z.proj, βA z.proj z.2⟩ :
          TotalSpace su2 (Bundle.Trivial (Complement K) su2))) :=
    (@nativeSmoothOneForm_evaluation_contMDiff
      _ _ _
      _ _ (𝓡 3)
      (Complement K) _ _ _
      su2 _ _
      (Bundle.Trivial (Complement K) su2)
      _
      _ _ _ _ _
      _ _ _
      βA).mdifferentiable (by simp)
  have hcomplex : actualD1.comp actualD0 = 0 := by
    exact @nativeOriginal_smoothD1_comp_smoothD0_of_flat K A hA hreg hflat
  funext p
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have hβextend (s : TangentSpace (𝓡 3) p) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2)
        (fun q => βH q (_root_.FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) s q)) p := by
    have ht := nativeOneForm_apply_mdifferentiableAt βH hβH
      (_root_.FiberBundle.mdifferentiableAt_extend (𝓡 3) (EuclideanSpace ℝ (Fin 3)) s)
    have hf := (mdifferentiableAt_section
      (F := HilbertSU2) (E := Bundle.Trivial (Complement K) HilbertSU2)
      (𝓡 3) (fun q => βH q (_root_.FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) s q))).mp ht
    rw [_root_.Bundle.Trivial.eq_trivialization
      (Complement K) HilbertSU2
      (_root_.FiberBundle.trivializationAt HilbertSU2
        (_root_.Bundle.Trivial (Complement K) HilbertSU2) p)] at hf
    change MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2)
      (fun q => βH q
        (_root_.FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) s q)) p at hf
    exact hf
  have hconn (s t : TangentSpace (𝓡 3) p) :
      toActual (covH (fun q => βH q (_root_.FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) s q)) p t) =
        actualApply (fun q => βA q (_root_.FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) s q)) p t := by
    change toActual (hilbertNativeAdjointConnection (𝓡 3) A hA
      (fun q => βH q (_root_.FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) s q)) p t) =
      actualApply
        (fun q => βA q (_root_.FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) s q)) p t
    rw [hilbertNativeAdjointConnection_toActual (𝓡 3) A hA
      (fun q => βH q (_root_.FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) s q)) p t (hβextend s)]
    apply congrArg (fun f : Complement K → su2 =>
      actualApply f p t)
    funext q
    exact hβ q (_root_.FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) s q)
  have htransport :
      toActual (nativeSmoothD1 covH βH p v w) =
        actualD1 βA p v w := by
    change toActual (nativeCovariantExteriorDerivative covH βH hβH p v w) =
      actualD1 βA p v w
    let alphaA := fun q : Complement K => βA q
    have hExteriorA : actualD1 βA p v w =
        actualApply (fun q => alphaA q
          (_root_.FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) w q)) p v -
          actualApply (fun q => alphaA q
            (_root_.FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) v q)) p w -
          alphaA p (VectorField.mlieBracket (𝓡 3)
            (_root_.FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) v)
            (_root_.FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) w) p) := by
      dsimp only [actualD1, nativeSmoothD1]
      exact @nativeCovariantExteriorDerivative_apply_extend
        _ _ _
        _ _ (𝓡 3)
        (Complement K) _ _
        su2 _ _
        (Bundle.Trivial (Complement K) su2)
        _
        _ _ _ (by assumption) _
        (@_root_.Bundle.Trivial.fiberBundle (Complement K) su2 _ _) _ _ _ _ _
        covA alphaA hβA p v w
    rw [@nativeCovariantExteriorDerivative_apply_extend
      _ _ _ _ _
      _ _ _ _ _
      _ _ _ _ _
      _ _ _ _ _
      _ _ _ _ _
      covH βH hβH p v w, hExteriorA]
    simp only [map_sub]
    rw [hconn w v, hconn v w,
      hβ p (VectorField.mlieBracket (𝓡 3)
        (_root_.FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) v)
        (_root_.FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) w) p)]
  have hzero : actualD1 βA p v w = 0 := by
    have h := congrArg (fun L => L τ p v w) hcomplex
    change actualD1 βA p v w = 0 at h
    exact h
  apply toActual.injective
  change toActual (nativeSmoothD1 covH βH p v w) = toActual 0
  rw [htransport, hzero, map_zero]

section KPhiCoreGeneric

open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

private theorem kphi_core_inner_eq_integral
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (u v : compactSmoothCore K nu z0) :
    ⟪compactCoreToH K z0 hnu u, compactCoreToH K z0 hnu v⟫_ℝ =
      ∫ p, extendedInner K nu z0 p
        (smoothNativeField K u.val p) (smoothNativeField K v.val p)
        ∂patchedConeMeasure K nu := by
  exact toH_inner K hnu.ne' z0
    (smoothNativeField K u.val) (smoothNativeField K v.val)
    (smoothNativeField_memL2 K hnu z0 u.val u.property)
    (smoothNativeField_memL2 K hnu z0 v.val v.property)

private theorem kphi_core_Green
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg :
      letI : AddCommGroup Matrix2 :=
        Matrix.normedAddCommGroup.toAddCommGroup
      letI : Module ℝ Matrix2 :=
        (Matrix.normedSpace (R := ℝ)).toModule
      letI : TopologicalSpace Matrix2 :=
        (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
      letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
      ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u v : compactSmoothCore K nu z0) :
    ⟪compactCoreToH K z0 hnu (compactCoreHessian K z0 hnu A hA hreg u),
        compactCoreToH K z0 hnu v⟫_ℝ =
      ⟪compactCoreToH K z0 hnu u,
        compactCoreToH K z0 hnu (compactCoreHessian K z0 hnu A hA hreg v)⟫_ℝ := by
  rw [kphi_core_inner_eq_integral, kphi_core_inner_eq_integral]
  exact (nativeConeExtendedHessian_Green K hnu z0 A hA hreg
    u.val v.val u.property v.property).2.2

private theorem kphi_scalar_oneForm_inner_zero
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (p : Complement K)
    (sigma : HilbertSU2) (alpha : NativeOneForm K p) :
    extendedInner K nu z0 p (sigma, 0) (0, alpha) = 0 := by
  rw [extendedInner, coloredCometric_frame K hnu]
  simp

private theorem kphi_core_scalar_cross_inner_of_flat
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg :
      letI : AddCommGroup Matrix2 :=
        Matrix.normedAddCommGroup.toAddCommGroup
      letI : Module ℝ Matrix2 :=
        (Matrix.normedSpace (R := ℝ)).toModule
      letI : TopologicalSpace Matrix2 :=
        (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
      letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
      ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) :
    let C := compactCoreHessian K z0 hnu A hA hreg
    let J := compactCoreToH K z0 hnu
    ∀ u : compactSmoothCore K nu z0,
      ⟪J (C (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarCoreProjection K nu z0 u)),
        J (C (u - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarCoreProjection K nu z0 u))⟫_ℝ = 0 := by
  dsimp only
  intro u
  let C := compactCoreHessian K z0 hnu A hA hreg
  let J := compactCoreToH K z0 hnu
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let s0 : compactSmoothCore K nu z0 :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarCoreProjection K nu z0 u
  let s1 : compactSmoothCore K nu z0 := u - s0
  let q : compactSmoothCore K nu z0 := -(C s0)
  change ⟪J (C s0), J (C s1)⟫_ℝ = 0
  have hs0 : s0.val = (u.val.1, 0) := rfl
  have hs1 : s1.val.1 = 0 := by
    change u.val.1 - u.val.1 = 0
    exact sub_self _
  have hq : q.val = (0, nativeSmoothD0 cov hcov u.val.1) := by
    let F := nativeConeExtendedHessian K hnu.ne' z0 A hA hreg
    change -(F s0.val) = (0, nativeSmoothD0 cov hcov u.val.1)
    have harg : F s0.val = F (u.val.1, 0) :=
      congrArg (fun w => F w) hs0
    have hGauge : F (u.val.1, 0) =
        (0, -nativeSmoothD0 cov hcov u.val.1) :=
      nativeConeExtendedHessian_gauge K hnu.ne' z0 A hA hreg u.val.1
    calc
      -(F s0.val) = -(0, -nativeSmoothD0 cov hcov u.val.1) :=
        congrArg (fun w => -w) (harg.trans hGauge)
      _ = (0, nativeSmoothD0 cov hcov u.val.1) := by
        apply Prod.ext <;> simp
  have hcomplex : (nativeSmoothD1 cov).comp (nativeSmoothD0 cov hcov) = 0 :=
    hilbert_smoothD1_comp_smoothD0_of_flat K A hA hreg hflat
  have hzero (p : Complement K) :
      nativeSmoothD1 cov (nativeSmoothD0 cov hcov u.val.1) p = 0 := by
    have h := congrArg (fun L => L u.val.1 p) hcomplex
    change nativeSmoothD1 cov (nativeSmoothD0 cov hcov u.val.1) p = 0 at h
    exact h
  have hcurl : nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov
      (nativeSmoothD0 cov hcov u.val.1) = 0 := by
    apply DFunLike.ext
    intro p
    apply ContinuousLinearMap.ext
    intro v
    change
      (nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov
        (nativeSmoothD0 cov hcov u.val.1) p) v = 0
    rw [nativeSmoothHodgeD1_apply, patchedConeHodgeTwo_apply]
    simp only [hzero p, ContinuousLinearMap.zero_apply, smul_zero, Finset.sum_const_zero]
  have hCq : (C q).val.2 = 0 := by
    let F := nativeConeExtendedHessian K hnu.ne' z0 A hA hreg
    have harg : (F q.val).2 =
        (F (0, nativeSmoothD0 cov hcov u.val.1)).2 :=
      congrArg (fun w => (F w).2) hq
    have hApply : (F (0, nativeSmoothD0 cov hcov u.val.1)).2 =
        -nativeSmoothD0 cov hcov 0 +
          nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov
            (nativeSmoothD0 cov hcov u.val.1) :=
      congrArg Prod.snd
        (coneSmoothExtendedHessian_apply K hnu.ne' z0 cov hcov
          (0, nativeSmoothD0 cov hcov u.val.1))
    change (F q.val).2 = 0
    calc
      (F q.val).2 = (F (0, nativeSmoothD0 cov hcov u.val.1)).2 := harg
      _ = -nativeSmoothD0 cov hcov 0 +
          nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov
            (nativeSmoothD0 cov hcov u.val.1) := hApply
      _ = 0 := by
        rw [map_zero, hcurl]
        simp
  have hpoint (p : Complement K) :
      extendedInner K nu z0 p
        (smoothNativeField K (C q).val p) (smoothNativeField K s1.val p) = 0 := by
    change extendedInner K nu z0 p
      ((C q).val.1 p, (C q).val.2 p) (s1.val.1 p, s1.val.2 p) = 0
    rw [hCq, hs1]
    simpa using kphi_scalar_oneForm_inner_zero K hnu.ne' z0 p
      ((C q).val.1 p) (s1.val.2 p)
  have hleft : ⟪J (C q), J s1⟫_ℝ = 0 := by
    rw [kphi_core_inner_eq_integral]
    have heq : (fun p => extendedInner K nu z0 p
        (smoothNativeField K (C q).val p) (smoothNativeField K s1.val p)) =
        (fun _ => (0 : ℝ)) := funext hpoint
    rw [heq]
    simp
  have hG := kphi_core_Green K hnu z0 A hA hreg q s1
  change ⟪J (C q), J s1⟫_ℝ = ⟪J q, J (C s1)⟫_ℝ at hG
  rw [hleft] at hG
  have hqJ : J q = -J (C s0) := by
    simpa only [q] using J.map_neg (C s0)
  rw [hqJ, inner_neg_left] at hG
  exact neg_eq_zero.mp hG.symm

private theorem kphi_core_scalar_hessian_norm_le_of_flat
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg :
      letI : AddCommGroup Matrix2 :=
        Matrix.normedAddCommGroup.toAddCommGroup
      letI : Module ℝ Matrix2 :=
        (Matrix.normedSpace (R := ℝ)).toModule
      letI : TopologicalSpace Matrix2 :=
        (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
      letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
      ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) :
    let C := compactCoreHessian K z0 hnu A hA hreg
    let J := compactCoreToH K z0 hnu
    ∀ u : compactSmoothCore K nu z0,
      ‖J (C (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarCoreProjection K nu z0 u))‖ ≤
        ‖J (C u)‖ := by
  dsimp only
  intro u
  let C := compactCoreHessian K z0 hnu A hA hreg
  let J := compactCoreToH K z0 hnu
  let s0 : compactSmoothCore K nu z0 :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarCoreProjection K nu z0 u
  let s1 : compactSmoothCore K nu z0 := u - s0
  let X := J (C s0)
  let Y := J (C s1)
  have hxy : ⟪X, Y⟫_ℝ = 0 :=
    kphi_core_scalar_cross_inner_of_flat K hnu z0 A hA hreg hflat u
  have hyx : ⟪Y, X⟫_ℝ = 0 := by rw [real_inner_comm, hxy]
  have htotal : J (C u) = X + Y := by
    change J (C u) = J (C s0) + J (C s1)
    have hsplit : s0 + s1 = u := by
      dsimp only [s1]
      exact (add_comm s0 (u - s0)).trans (sub_add_cancel u s0)
    calc
      J (C u) = J (C (s0 + s1)) :=
        congrArg (fun t => J (C t)) hsplit.symm
      _ = J (C s0 + C s1) := congrArg J (C.map_add s0 s1)
      _ = J (C s0) + J (C s1) := J.map_add (C s0) (C s1)
  have hpyth : ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, hxy, hyx,
      add_zero, zero_add, real_inner_self_eq_norm_sq]
  have hsq : ‖X‖ ^ 2 ≤ ‖X + Y‖ ^ 2 := by
    rw [hpyth]
    nlinarith [sq_nonneg ‖Y‖]
  have hnorm : ‖X‖ ≤ ‖X + Y‖ := by
    by_contra h
    have hlt : ‖X + Y‖ < ‖X‖ := lt_of_not_ge h
    have hprod : 0 < (‖X‖ - ‖X + Y‖) * (‖X‖ + ‖X + Y‖) :=
      mul_pos (sub_pos.mpr hlt) (by linarith [norm_nonneg (X + Y)])
    nlinarith
  change ‖X‖ ≤ ‖J (C u)‖
  rw [htotal]
  exact hnorm

end KPhiCoreGeneric

private theorem kphi_zero_graph_projection_closure
    {D E : Type*} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : D →ₗ[ℝ] E) (C P : D →ₗ[ℝ] D) (P0 : E →L[ℝ] E)
    (hPJ : ∀ c, P0 (J c) = J (P c))
    (hPC : ∀ c, ‖J (C (P c))‖ ≤ ‖J (C c)‖)
    (hP0 : ∀ x, ‖P0 x‖ ≤ ‖x‖) {u : E}
    (hu : (u, 0) ∈ closure (Set.range (fun c : D => (J c, J (C c))))) :
    (P0 u, 0) ∈ closure (Set.range (fun c : D => (J c, J (C c)))) := by
  rw [Metric.mem_closure_iff] at hu ⊢
  intro epsilon hepsilon
  obtain ⟨w, ⟨c, rfl⟩, hc⟩ := hu epsilon hepsilon
  refine ⟨(J (P c), J (C (P c))), ⟨P c, rfl⟩, ?_⟩
  have hpair : max (dist u (J c)) (dist (0 : E) (J (C c))) < epsilon := by
    simpa only [Prod.dist_eq] using hc
  have hx : dist u (J c) < epsilon :=
    (le_max_left _ _).trans_lt hpair
  have hy : ‖J (C c)‖ < epsilon := by
    have h := (le_max_right (dist u (J c)) (dist (0 : E) (J (C c)))).trans_lt hpair
    simpa only [dist_zero_left] using h
  change max (dist (P0 u) (J (P c)))
    (dist (0 : E) (J (C (P c)))) < epsilon
  apply max_lt_iff.mpr
  constructor
  · have hdiff : P0 (u - J c) = P0 u - J (P c) := by
      rw [map_sub, hPJ c]
    calc
      dist (P0 u) (J (P c)) = ‖P0 (u - J c)‖ := by
        rw [dist_eq_norm, hdiff]
      _ ≤ ‖u - J c‖ := hP0 (u - J c)
      _ = dist u (J c) := (dist_eq_norm _ _).symm
      _ < epsilon := hx
  · simpa only [dist_zero_left] using (hPC c).trans_lt hy

theorem scalar_projection_zero_graph
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg :
      letI : AddCommGroup Matrix2 := Matrix.normedAddCommGroup.toAddCommGroup
      letI : Module ℝ Matrix2 := (Matrix.normedSpace (R := ℝ)).toModule
      letI : TopologicalSpace Matrix2 :=
        (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
      letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
      ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) (u : H K nu)
    (hu : (u, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph) :
    (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu u, 0)
      ∈ (minimalHessian K hnu z0 A hA hreg).graph := by
  letI : AddCommGroup Matrix2 := Matrix.normedAddCommGroup.toAddCommGroup
  letI : Module ℝ Matrix2 := (Matrix.normedSpace (R := ℝ)).toModule
  letI : TopologicalSpace Matrix2 :=
    (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  trace "KCORE_C_SCALAR_BODY"
  let J : compactSmoothCore K nu z0 →ₗ[ℝ] H K nu := compactCoreToH K z0 hnu
  let C : compactSmoothCore K nu z0 →ₗ[ℝ] compactSmoothCore K nu z0 :=
    compactCoreHessian K z0 hnu A hA hreg
  let P : compactSmoothCore K nu z0 →ₗ[ℝ] compactSmoothCore K nu z0 :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarCoreProjection K nu z0
  let P0 : H K nu →L[ℝ] H K nu :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu
  let T : H K nu →ₗ.[ℝ] H K nu := minimalHessian K hnu z0 A hA hreg
  let S : Submodule ℝ (H K nu × H K nu) := compactHessianGraphSubmodule K z0 hnu A hA hreg
  let G : Set (H K nu × H K nu) := Set.range (fun c : compactSmoothCore K nu z0 =>
    (J c, J (C c)))
  trace "KCORE_C_SCALAR_LOCALS"
  have hGS : T.graph = S.topologicalClosure :=
    minimalHessian_graph_submodule K hnu z0 A hA hreg
  trace "KCORE_C_SCALAR_GRAPH_SUBMODULE"
  have hS : (S : Set (H K nu × H K nu)) = G := rfl
  have hGraph : (T.graph : Set (H K nu × H K nu)) = closure G :=
    (congrArg (fun Q : Submodule ℝ (H K nu × H K nu) =>
      (Q : Set (H K nu × H K nu))) hGS).trans
        ((Submodule.topologicalClosure_coe S).trans
          (congrArg (fun Q : Set (H K nu × H K nu) => closure Q) hS))
  trace "KCORE_C_SCALAR_GRAPH_SET"
  have hU : (u, 0) ∈ closure G :=
    Eq.mp (congrArg (fun Q : Set (H K nu × H K nu) => (u, 0) ∈ Q) hGraph) hu
  have hPJ : ∀ c : compactSmoothCore K nu z0, P0 (J c) = J (P c) :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarCoreProjection_toH K hnu z0
  have hPC : ∀ c : compactSmoothCore K nu z0, ‖J (C (P c))‖ ≤ ‖J (C c)‖ :=
    kphi_core_scalar_hessian_norm_le_of_flat K hnu z0 A hA hreg hflat
  have hP0 : ∀ x : H K nu, ‖P0 x‖ ≤ ‖x‖ :=
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH_contraction K nu
  trace "KCORE_C_SCALAR_INPUT_FACTS"
  have hOut : (P0 u, 0) ∈ closure G := by
    trace "KCORE_D_CLOSURE_ENTER"
    refine Metric.mem_closure_iff.mpr ?_
    intro epsilon hepsilon
    trace "KCORE_D_CLOSURE_EPS"
    have hApprox : ∃ w ∈ G, dist (u, (0 : H K nu)) w < epsilon :=
      (Metric.mem_closure_iff.mp hU) epsilon hepsilon
    obtain ⟨w, hw, hd⟩ := hApprox
    have hRange : ∃ c : compactSmoothCore K nu z0, (J c, J (C c)) = w := hw
    obtain ⟨c, hcw⟩ := hRange
    have hc : dist (u, (0 : H K nu)) (J c, J (C c)) < epsilon := hcw.symm ▸ hd
    trace "KCORE_D_CLOSURE_RANGE"
    refine ⟨(J (P c), J (C (P c))), ?_, ?_⟩
    · exact ⟨P c, rfl⟩
    · have hpair : max (dist u (J c)) (dist (0 : H K nu) (J (C c))) < epsilon := by
        simpa only [Prod.dist_eq] using hc
      have hx : dist u (J c) < epsilon := (le_max_left _ _).trans_lt hpair
      have hy : ‖J (C c)‖ < epsilon := by
        have hh := (le_max_right (dist u (J c)) (dist (0 : H K nu) (J (C c)))).trans_lt hpair
        simpa only [dist_zero_left] using hh
      change max (dist (P0 u) (J (P c))) (dist (0 : H K nu) (J (C (P c)))) < epsilon
      apply max_lt_iff.mpr
      constructor
      · have hdiff : P0 (u - J c) = P0 u - J (P c) := by rw [map_sub, hPJ c]
        calc
          dist (P0 u) (J (P c)) = ‖P0 (u - J c)‖ := by rw [dist_eq_norm, hdiff]
          _ ≤ ‖u - J c‖ := hP0 (u - J c)
          _ = dist u (J c) := (dist_eq_norm _ _).symm
          _ < epsilon := hx
      · simpa only [dist_zero_left] using (hPC c).trans_lt hy
  trace "KCORE_C_SCALAR_PROJECTED"
  exact Eq.mp (congrArg (fun Q : Set (H K nu × H K nu) => (P0 u, 0) ∈ Q)
    hGraph.symm) hOut

private theorem kphi_core_Green_on_closure
    {D E : Type*} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : D →ₗ[ℝ] E) (C : D →ₗ[ℝ] D)
    (hGreen : ∀ c d, ⟪J (C c), J d⟫_ℝ = ⟪J c, J (C d)⟫_ℝ)
    {u v : E}
    (huv : (u, v) ∈ closure (Set.range (fun c : D => (J c, J (C c)))))
    (d : D) : ⟪u, J (C d)⟫_ℝ = ⟪v, J d⟫_ℝ := by
  have hclosed : IsClosed {w : E × E | ⟪w.1, J (C d)⟫_ℝ = ⟪w.2, J d⟫_ℝ} :=
    isClosed_eq (continuous_fst.inner continuous_const)
      (continuous_snd.inner continuous_const)
  have hsubset : Set.range (fun c : D => (J c, J (C c))) ⊆
      {w : E × E | ⟪w.1, J (C d)⟫_ℝ = ⟪w.2, J d⟫_ℝ} := by
    rintro w ⟨c, rfl⟩
    exact (hGreen c d).symm
  exact (closure_minimal hsubset hclosed) huv

theorem minimal_kernel_compact_test
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg :
      letI : AddCommGroup Matrix2 := Matrix.normedAddCommGroup.toAddCommGroup
      letI : Module ℝ Matrix2 := (Matrix.normedSpace (R := ℝ)).toModule
      letI : TopologicalSpace Matrix2 :=
        (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
      letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
      ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : H K nu)
    (hu : (u, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph)
    (d : compactSmoothCore K nu z0) :
    ⟪u, compactCoreToH K z0 hnu (compactCoreHessian K z0 hnu A hA hreg d)⟫_ℝ = 0 := by
  letI : AddCommGroup Matrix2 := Matrix.normedAddCommGroup.toAddCommGroup
  letI : Module ℝ Matrix2 := (Matrix.normedSpace (R := ℝ)).toModule
  letI : TopologicalSpace Matrix2 :=
    (Matrix.normedAddCommGroup : NormedAddCommGroup Matrix2).toUniformSpace.toTopologicalSpace
  letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
  rw [minimalHessian_graph_submodule K hnu z0 A hA hreg] at hu
  change (u, 0) ∈ closure (Set.range (fun c : compactSmoothCore K nu z0 =>
    (compactCoreToH K z0 hnu c,
      compactCoreToH K z0 hnu (compactCoreHessian K z0 hnu A hA hreg c)))) at hu
  have h := kphi_core_Green_on_closure
    (compactCoreToH K z0 hnu) (compactCoreHessian K z0 hnu A hA hreg)
    (kphi_core_Green K hnu z0 A hA hreg) hu d
  simpa only [inner_zero_left] using h

end ExistingCanonicalInstances

end KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelCoreWeakTests
