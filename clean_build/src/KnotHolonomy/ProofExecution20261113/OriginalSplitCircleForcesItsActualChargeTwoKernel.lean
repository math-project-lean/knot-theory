import KnotHolonomy.ProofExecution20261113.OriginalActualScalarGraphIsPreservedByTheSplitCircle
import KnotHolonomy.ProofExecution20261113.OriginalSplitCircleActsOnItsActualWeightedChart
import KnotHolonomy.ProofExecution20261113.OriginalPositiveCoulombStabilizationSuppliesItsWeightTwoDisk
import KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 35000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open private positiveRange positiveStabilization from KnotHolonomy.ProofExecution20261113.OriginalPositiveCoulombStabilizationSuppliesItsWeightTwoDisk
open private axisSquare threeConjugates auxiliaryUnit from KnotHolonomy.ProofExecution20261113.OriginalSplitCircleActsOnItsActualWeightedChart

namespace KnotHolonomy.ProofExecution20261113.OriginalSplitCircleForcesItsActualChargeTwoKernel
universe u

/-- We use the stabilized inverse only as a germ. Its differential on the
entire kernel is the inclusion; the auxiliary projection need not commute
with the circle. Invariance of the nonlinear zero germ then forces the
linear kernel to be invariant, even when the perturbation changes row two. -/
private theorem tangentKernel {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (F : A → B) (L : A →L[ℝ] B) (Λ : B →L[ℝ] ℝ) (c : B)
    (κ : A →L[ℝ] ℂ) (e : L.ker ≃L[ℝ] ℂ)
    (hk : ∀ z, κ (e.symm z).val = z) (hc : Λ c = 1)
    (hL : ∀ a, Λ (L a) = 0) (hr : L.range = Λ.ker)
    (h0 : F 0 = 0) (hf : ContDiffAt ℝ 1 F 0) (hDer : HasFDerivAt F L 0)
    (haux : ∀ a (t : ℝ), Λ (F a + t • c) = t)
    (U₀ : Set A) (ho : IsOpen U₀) (hz : 0 ∈ U₀)
    (R : A →L[ℝ] A) (hinv : ∀ a ∈ U₀, F a = 0 → R a ∈ U₀ → F (R a) = 0) :
    ∀ v : L.ker, R v.val ∈ L.ker := by
  obtain ⟨T,hT,hder⟩ := positiveStabilization F L Λ c κ e hk hc hL hr hDer
  let Γ : A × ℝ → ℂ × B := fun p => (κ p.1, F p.1 + p.2 • c)
  let fst := ContinuousLinearMap.fst ℝ A ℝ
  let ins := (ContinuousLinearMap.snd ℝ A ℝ).smulRight c
  have hΓ : ContDiffAt ℝ 1 Γ (0,0) :=
    (κ.comp fst).contDiff.contDiffAt.prodMk
      ((hf.comp (0,0) fst.contDiff.contDiffAt).add ins.contDiff.contDiffAt)
  let E := hΓ.toOpenPartialHomeomorph Γ (f' := T) hder one_ne_zero
  have hE : ((0 : A),(0 : ℝ)) ∈ E.source :=
    hΓ.mem_toOpenPartialHomeomorph_source (f' := T) hder one_ne_zero
  have he0 : E (0,0) = (0,0) := by
    change (κ 0,F 0 + (0 : ℝ) • c) = (0,0)
    rw [map_zero,h0,zero_smul,add_zero]
  have ht0 : ((0 : ℂ),(0 : B)) ∈ E.target := he0 ▸ E.map_source hE
  have heS : E.symm (0,0) = (0,0) := by
    rw [← he0,E.left_inv hE]
  have hDinv := E.hasFDerivAt_symm (f' := T) ht0 (by rw [heS]; exact hder)
  let ι := e.toContinuousLinearMap.prod (0 : L.ker →L[ℝ] B)
  let ξ : L.ker → A := fun x => (E.symm (ι x)).1
  have hξ0 : ξ 0 = 0 := by
    dsimp only [ξ]
    rw [map_zero]
    exact congrArg Prod.fst heS
  have hDξ : HasFDerivAt ξ L.ker.subtypeL 0 := by
    have hDi : HasFDerivAt E.symm T.symm.toContinuousLinearMap (ι 0) := by
      rw [map_zero]
      exact hDinv
    have hcomp := (fst.hasFDerivAt (x := E.symm (ι 0))).comp (0 : L.ker)
      (hDi.comp (0 : L.ker) ι.hasFDerivAt)
    have heq : fst.comp (T.symm.toContinuousLinearMap.comp ι) = L.ker.subtypeL := by
      ext v
      have htv : T.symm (ι v) = (v.val,0) := by
        apply T.injective
        rw [T.apply_symm_apply,hT]
        have hkv := hk (e v)
        rw [e.symm_apply_apply] at hkv
        have hv : L v.val = 0 := v.property
        change (e v,(0 : B)) = (κ v.val,L v.val + (0 : ℝ) • c)
        rw [hkv,hv,zero_smul,zero_add]
      change (T.symm (ι v)).1 = v.val
      rw [htv]
    rw [← heq]
    exact hcomp
  have hDtrace : HasFDerivAt (fun v => R (ξ v)) (R.comp L.ker.subtypeL) 0 :=
    R.hasFDerivAt.comp _ hDξ
  have hDz : HasFDerivAt F L (R (ξ 0)) := by rw [hξ0,map_zero]; exact hDer
  have hTrace : HasFDerivAt (fun v => F (R (ξ v))) (L.comp (R.comp L.ker.subtypeL)) 0 :=
    hDz.comp (0 : L.ker) (f := fun v => R (ξ v)) hDtrace
  have ht : ∀ᶠ x : L.ker in 𝓝 0, ι x ∈ E.target :=
    (E.open_target.preimage ι.continuous).mem_nhds (show ι 0 ∈ E.target by rw [map_zero]; exact ht0)
  have hU : ∀ᶠ x : L.ker in 𝓝 0, ξ x ∈ U₀ :=
    hDξ.continuousAt.eventually (ho.eventually_mem (by rw [hξ0];exact hz))
  have hV : ∀ᶠ x : L.ker in 𝓝 0, R (ξ x) ∈ U₀ :=
    hDtrace.continuousAt.eventually (ho.eventually_mem (by change R (ξ 0) ∈ U₀; rw [hξ0,map_zero];exact hz))
  have hzero : (fun v => F (R (ξ v))) =ᶠ[𝓝 0] (fun _ => (0 : B)) := by
    filter_upwards [ht,hU,hV] with x hx hu hv
    have he : F (ξ x) + (E.symm (ι x)).2 • c = 0 :=
      congrArg Prod.snd (E.right_inv hx)
    have ht' := haux (ξ x) (E.symm (ι x)).2
    rw [he,map_zero] at ht'
    rw [← ht',zero_smul,add_zero] at he
    exact hinv _ hu he hv
  have hd : L.comp (R.comp L.ker.subtypeL) = 0 :=
    hTrace.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : B) (0 : L.ker)).congr_of_eventuallyEq hzero)
  intro v
  exact DFunLike.congr_fun hd v

/-- Only the fixed Cartan line is excluded. The real orientation of the
complex kernel is chosen from the action itself, not imposed from outside. -/
private theorem splitCharacter {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (K : Submodule ℝ A) [FiniteDimensional ℝ K] (e₀ : K ≃L[ℝ] ℂ)
    (ρ : ℂ → A →L[ℝ] A)
    (hm : ∀ w v : Circle, ∀ a, ρ (w * v : Circle) a = ρ w (ρ v a))
    (hk : ∀ w : ℂ, ‖w‖ = 1 → ∀ x : K, ρ w x.val ∈ K)
    (hid : ∀ x, ρ 1 x = x)
    (hfix : ∀ x : K, ρ Complex.I x.val = x.val → x = 0)
    (hp : ∀ w : ℂ, ‖w‖ = 1 → ∀ x,
        ρ w x = (w.re ^ 2 - 3/4 * w.re * w.im) • ρ 1 x +
        (w.im ^ 2 - 4/3 * w.re * w.im) • ρ Complex.I x +
        (25/12 * w.re * w.im) • ρ (⟨3/5,4/5⟩ : ℂ) x) :
    ∃ e : K ≃L[ℝ] ℂ,
      ∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val := by
  classical
  have hsq (w : ℂ) (hw : ‖w‖ = 1) (x : A) : ρ w (ρ w x) = ρ (w*w) x := by
    let a : Circle := ⟨w, by change w ∈ Metric.sphere (0 : ℂ) 1; simpa [Metric.mem_sphere] using hw⟩
    exact (hm a a x).symm
  have hii (x : A) : ρ Complex.I (ρ Complex.I x) = x := by
    rw [hsq Complex.I Complex.norm_I,Complex.I_mul_I,hp (-1) (by simp) x]
    simp [hid]
  have hanti (x : K) : ρ Complex.I x.val = -x.val := by
    let y : K := ⟨x.val + ρ Complex.I x.val,
      K.add_mem x.property (hk Complex.I Complex.norm_I x)⟩
    have hy : ρ Complex.I y.val = y.val := by
      change ρ Complex.I (x.val + ρ Complex.I x.val) = x.val + ρ Complex.I x.val
      rw [map_add,hii,add_comm]
    have he : x.val + ρ Complex.I x.val = 0 := congrArg Subtype.val (hfix y hy)
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)
  let c : ℂ := ⟨3/5,4/5⟩
  have hc : ‖c‖ = 1 := auxiliaryUnit
  let T : A →L[ℝ] A := (25/24 : ℝ) • ρ c + (7/24 : ℝ) • ContinuousLinearMap.id ℝ A
  have hT (x : A) : T x = (25/24 : ℝ) • ρ c x + (7/24 : ℝ) • x := rfl
  have hr (w : ℂ) (hw : ‖w‖ = 1) (x : K) :
      ρ w x.val = (w^2).re • x.val + (w^2).im • T x.val := by
    rw [hp w hw,hid,hanti,hT,pow_two w,Complex.mul_re,Complex.mul_im]
    dsimp only [c]
    all_goals module
  have htk (x : K) : T x.val ∈ K := by
    rw [hT]
    exact K.add_mem (K.smul_mem _ (hk c hc x)) (K.smul_mem _ x.property)
  have htt (x : K) : T (T x.val) = -x.val := by
    calc
      _ = (625/576 : ℝ) • ρ c (ρ c x.val) + (350/576 : ℝ) • ρ c x.val +
          (49/576 : ℝ) • x.val := by
        rw [hT, hT, map_add, map_smul, map_smul]
        all_goals module
      _ = -x.val := by
        rw [hsq c hc,hr (c*c) (by rw [norm_mul,hc,one_mul]) x,hT]
        rw [show ((c*c)^2).re = -527/625 by
              simp only [pow_two,Complex.mul_re,Complex.mul_im,show c.re = 3/5 from rfl,
                show c.im = 4/5 from rfl]; norm_num,
            show ((c*c)^2).im = -336/625 by
              simp only [pow_two,Complex.mul_im,Complex.mul_re,show c.re = 3/5 from rfl,
                show c.im = 4/5 from rfl]; norm_num]
        all_goals module
  let v := e₀.symm 1
  have hv : v.val ≠ 0 := by
    intro h
    have hz : e₀.symm 1 = e₀.symm 0 := by rw [map_zero]; exact Subtype.ext h
    exact one_ne_zero (e₀.symm.injective hz)
  let B : ℂ →L[ℝ] A := Complex.reCLM.smulRight v.val + Complex.imCLM.smulRight (T v.val)
  have hB (z : ℂ) : B z = z.re • v.val + z.im • T v.val := rfl
  have hmem (z : ℂ) : B z ∈ K := by
    rw [hB]
    exact K.add_mem (K.smul_mem _ v.property) (K.smul_mem _ (htk v))
  let C : ℂ →L[ℝ] K := B.codRestrict K hmem
  have hzero (z : ℂ) (hz : B z = 0) : z = 0 := by
    have he : (z.re^2+z.im^2) • v.val = 0 := by
      calc
        _ = z.re • B z - z.im • T (B z) := by
          rw [hB,map_add,map_smul,map_smul,htt]
          all_goals module
        _ = 0 := by rw [hz,map_zero,smul_zero,smul_zero,sub_zero]
    have he' := (smul_eq_zero.mp he).resolve_right hv
    apply Complex.ext
    · change z.re = 0
      nlinarith [sq_nonneg z.im]
    · change z.im = 0
      nlinarith [sq_nonneg z.re]
  have hinj : Function.Injective C := by
    intro z y hz
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val hz
  have hsur : Function.Surjective C := by
    have hb : Function.Surjective (e₀.toLinearEquiv.toLinearMap.comp C.toLinearMap) :=
      LinearMap.surjective_of_injective (e₀.injective.comp hinj)
    intro x
    obtain ⟨z,hz⟩ := hb (e₀ x)
    exact ⟨z,e₀.injective hz⟩
  let E : ℂ ≃L[ℝ] K :=
    (LinearEquiv.ofBijective C.toLinearMap ⟨hinj,hsur⟩).toContinuousLinearEquiv
  refine ⟨E.symm,?_⟩
  intro w z
  change ρ w (C z).val = B ((w : ℂ)^2 * z)
  rw [hr w (Circle.norm_coe _) (C z)]
  change ((w : ℂ)^2).re • B z + ((w : ℂ)^2).im • T (B z) = B ((w : ℂ)^2 * z)
  rw [hB z, hB, map_add, map_smul, map_smul, htt, Complex.mul_re, Complex.mul_im]
  all_goals module

theorem the_same_original_split_circle_forces_its_actual_charge_two_kernel :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let basis := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q basis
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let AdjMap := ad →L[ℝ] ad
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q))) →
    (let H := S.endGeometry
     letI := H.fiberBundle
     letI := H.vectorBundle
     let F := ASDWeightedGauge.EndModel
     let V := ASDWeightedGauge.EndFiber E
     ∀ a : P, @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
       (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
         ((trivializationAt F V a).symmL ℝ q))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (Line : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G Line.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ m S.adjoint Aref Dref S.nativeEnd (fun _ => 1)
    let central := ASDWeightedGauge.IsCentral E S.endGeometry S.atlas g μ m Aref S.nativeEnd
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m →
    ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m)
      (readAh : Ah → ASDAdjoint.CovariantTensor E 1) (incl : Ah → S.Configuration),
    (∀ x, (encAh x).val = x.val) →
    (∀ x, ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m φ (encAh x) (readAh x)) →
    (∀ x, ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m (incl x) (b + readAh x)) →
    ∃ (δ : ℂ → S.Gauge) (ρ : ℂ → Ah →L[ℝ] Ah),
      Continuous (fun p : Circle × Ah => ρ p.1 p.2) ∧
      (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) ∧
      (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s) ∧
      inter (δ w) a.val a.val ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ x, inter (δ w) (incl x) (incl (ρ w x)))) ∧
      ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m)) (L₀ L : Ah →L[ℝ] Y),
      ASDLinearization.Realizes E S.adjoint S.atlas g μ Aref Dref m φ b Ah Y L₀ →
      (∀ x, (WithLp.ofLp (L x).val).1 = (WithLp.ofLp (L₀ x).val).1) →
      (∀ w : ℂ, ‖w‖ = 1 → ∀ x : Ah,
        ((WithLp.ofLp (L (ρ w x)).val).1 = 0 ↔ (WithLp.ofLp (L x).val).1 = 0)) ∧
      ∀ (X : Set S.Configuration),
      (∀ a ∈ X, ∀ b, S.Equivalent a b → b ∈ X) →
      let jet := ASDDomains.jetMap E S.adjoint S.atlas g μ Aref.val.val Dref
      let π₀ := fun y : Y => (WithLp.ofLp y.val).1.ofLp 0
      ∀ (c₀ : ASDLinearization.ScalarCore E S.adjoint S.atlas g μ Aref Dref m) (c : Y),
      (∀ q, ‖J q 0‖ = 1) →
      c₀.val.val = (fun q => φ q • J q) →
      c.val = WithLp.toLp 2 (jet 0 (m-1) c₀, 0) →
      let j := π₀ c
      (∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
      ∀ F : Ah → Y,
      F 0 = 0 → ContDiffAt ℝ 1 F 0 → HasFDerivAt F L 0 →
      (∀ a, (WithLp.ofLp (F a).val).1 = (WithLp.ofLp (L a).val).1) →
      Module.finrank ℝ (↥Y ⧸ L.range) = 1 →
      Module.finrank ℝ L.ker = 2 →
      (∀ x : L.ker, (∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (readAh x.val q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (readAh x.val q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
        x = 0) →
      let Coulomb := fun a : Ah => (WithLp.ofLp (L a).val).1 = 0
      ∀ U₀ : Set Ah,
      IsOpen U₀ → (0 : Ah) ∈ U₀ →
      (∀ a ∈ U₀, F a = 0 ↔ Coulomb a ∧ incl a ∈ X) →
      (∀ x, (∫ q, φ q * inner ℝ (Read q (J q)) (π₀ (L x) q) ∂μ) = 0) ∧
      ∃ e : L.ker ≃L[ℝ] ℂ,
        ∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad basis Adj Read Tan TanMap
    fixedTan hTan AdjMap hAdj hEnd hAb hWeight a U n Line e pr hN hpar b hrep hA
    inter central J hAct Ah hX encAh readAh incl hEnc hReal hIncl
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  obtain ⟨δ,ρ,hcont,hcomp,haction⟩ :=
    @KnotHolonomy.ProofExecution20261113.OriginalSplitCircleActsOnItsActualWeightedChart.the_same_original_split_circle_acts_continuously_on_its_actual_weighted_chart
      K disk ν omega S hGeom hTan hAdj hEnd hAb hWeight a U n Line e hN hpar b hrep hA
      J hAct Ah hX encAh readAh incl hEnc hReal hIncl
  refine ⟨δ,ρ,hcont,hcomp,?_,?_⟩
  · intro w hw
    obtain ⟨hphase,hfix,hcen,hw',_⟩ := haction w hw
    exact ⟨hphase,hfix,hcen,hw'⟩
  intro Y L₀ L hr hsame
  have hconj := fun (w : ℂ) (hw : ‖w‖ = 1) =>
    And.intro (haction w hw).2.1 (haction w hw).2.2.2.2
  have hrow :=
    @KnotHolonomy.ProofExecution20261113.OriginalActualScalarGraphIsPreservedByTheSplitCircle.the_same_original_closed_graph_coulomb_row_is_preserved_by_the_split_circle
      K disk ν omega S hGeom hWeight a U b hrep hA Ah encAh readAh hEnc hReal
      δ ρ hconj Y L₀ L hr hsame
  refine ⟨hrow,?_⟩
  intro X hsat jet π₀ c₀ c hJ hJc hc j hparallel F hF0 hF hDer hfirst hcok hdim hCartan
    Coulomb U₀ ho hz hsol
  have hφ : ∀ q, 0 < φ q := fun q => (hWeight.1.2.1 q).1
  have hscalar (x : Ah) : (∫ q, φ q * inner ℝ (Read q (J q)) (π₀ (L x) q) ∂μ) = 0 := by
    have hmem : (x.val, (L₀ x).val) ∈
        ASDLinearization.ClosedGraph E S.adjoint S.atlas g μ Aref Dref m φ b := by
      rw [← hr.2.2.2.2]
      exact ⟨x,rfl⟩
    have hpair :=
      @KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis.the_same_original_closed_coulomb_graph_annihilates_its_physical_parallel_axis
        K disk ν omega S hGeom hTan hWeight.1.1 a.val b hrep J c₀ hJ hφ hJc hparallel
        (x.val, (L₀ x).val) hmem
    have he : π₀ (L x) = π₀ (L₀ x) := by
      dsimp only [π₀]
      rw [hsame]
    rw [he]
    exact hpair.2
  refine ⟨hscalar,?_⟩
  letI : FiniteDimensional ℝ L.ker := Module.finite_of_finrank_pos (by rw [hdim];decide)
  let e₀ : L.ker ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq
    (hdim.trans Complex.finrank_real_complex.symm)
  have hker (w : ℂ) (hw : ‖w‖ = 1) (v : L.ker) : ρ w v.val ∈ L.ker := by
    have hcl : (Ah : Set _) = closure (Set.range (jet 1 m)) := hX
    have hAclosed : IsClosed (Ah : Set (ASDLinearization.SourceSpace μ m)) := by rw [hcl]; exact isClosed_closure
    have hYclosed : IsClosed (Y : Set (ASDLinearization.TargetSpace μ m)) := by
      rw [hr.2.1]
      exact isClosed_closure
    letI : CompleteSpace ↥Ah := completeSpace_coe_iff_isComplete.mpr hAclosed.isComplete
    letI : CompleteSpace ↥Y := completeSpace_coe_iff_isComplete.mpr hYclosed.isComplete
    have hμ : μ ≠ 0 := by
      intro h
      have heq : e₀.symm 1 = e₀.symm 0 := by
        apply Subtype.ext
        apply Subtype.ext
        apply WithLp.ofLp_injective 2
        funext i
        apply Lp.ext
        have hbot : ae μ = ⊥ := by rw [h]; simp
        change Filter.Eventually _ (ae μ)
        rw [hbot]
        exact Filter.eventually_bot
      exact one_ne_zero (e₀.symm.injective heq)
    have hj : ∀ᵐ q ∂μ, j q = φ q • Read q (J q) := by
      have h0 : ∀ᵐ q ∂μ, j q =
          CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) c₀.val.val 0 q := by
        dsimp only [j,π₀]
        rw [hc]
        exact (c₀.val.property.2 (0 : Fin (m-1+1))).coeFn_toLp
      filter_upwards [h0] with q hq
      rw [hq,← map_smul]
      have hq0 : c₀.val.val q = φ q • J q := congrFun hJc q
      rw [← hq0]
      apply WithLp.ofLp_injective 2
      funext i
      change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad basis q
         (CovariantSobolev.jetAt ad g Dref.val c₀.val.val 0 q
           (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2 =
         CovariantSobolev.metricFiberCoefficient ad basis q
           (c₀.val.val q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2
      rw [one_mul]
      apply congrArg (fun x : Adj q => CovariantSobolev.metricFiberCoefficient ad basis q x i.2)
      change c₀.val.val q _ = c₀.val.val q _
      exact congrArg (c₀.val.val q) (Subsingleton.elim _ _)
    have hnorm (q : P) : ‖Read q (J q)‖ ^ 2 = 1 := by
      let e₀ := CFCMetricReadout.originalMetricONB g q
      refine (CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj) ad g q basis e₀ (J q)).trans ?_
      letI : Unique (Fin 0 → Fin 4) := ⟨⟨fun i => Fin.elim0 i⟩,fun _ => Subsingleton.elim _ _⟩
      rw [Fintype.sum_unique]
      have hr : ‖J q 0‖ ^ 2 = 1 := by rw [hJ,one_pow]
      refine Eq.trans ?_ hr
      exact congrArg (fun v : Fin 0 → TangentSpace (𝓡 4) (M := P) q => ‖J q v‖ ^ 2)
        (Subsingleton.elim _ _)
    have hjsq : ∀ᵐ q ∂μ, ‖j q‖ ^ 2 = (φ q)^2 := by
      filter_upwards [hj] with q hq
      rw [hq,norm_smul,mul_pow,hnorm,mul_one,Real.norm_eq_abs,sq_abs]
    have hjne : j ≠ 0 := by
      intro hh
      have hzj := Lp.eq_zero_iff_ae_eq_zero.mp hh
      letI : (ae μ).NeBot := ae_neBot.mpr hμ
      obtain ⟨q,h₁,h₂⟩ := (hjsq.and hzj).exists
      change j q = 0 at h₂
      rw [h₂,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h₁
      exact (pow_ne_zero 2 (hφ q).ne') h₁.symm
    let V₀ := fun i : Fin (m-1+1) =>
      ↥(Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 i.val) 2 μ)
    let p₁ : Y →L[ℝ] ASDDomains.JetSpace μ 0 (m-1) :=
      (WithLp.fstL 2 ℝ _ _).comp Y.subtypeL
    let p₀ : Y →L[ℝ] V₀ 0 := (PiLp.proj (𝕜 := ℝ) (p := 2) (β := V₀) 0).comp p₁
    let Λ := (innerSL ℝ j).comp p₀
    have hΛ (y : Y) : Λ y = inner ℝ j (π₀ y) := rfl
    have hphys (y : Y) : Λ y = ∫ q, φ q * inner ℝ (Read q (J q)) (π₀ y q) ∂μ := by
      rw [hΛ,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hj] with q hq
      rw [hq,real_inner_smul_left]
    have hpos : 0 < Λ c := by
      change 0 < inner ℝ j j
      rw [real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr hjne) 2
    have hL (x : Ah) : Λ (L x) = 0 := (hphys _).trans (hscalar x)
    have hFL (a : Ah) : Λ (F a) = 0 := by
      have hh : π₀ (F a) = π₀ (L a) := congrArg (fun y : ASDDomains.JetSpace μ 0 (m-1) => WithLp.ofLp y 0) (hfirst a)
      rw [hΛ,hh,← hΛ,hL]
    let c₁ := (Λ c)⁻¹ • c
    have hΛc : Λ c₁ = 1 := by
      dsimp only [c₁]
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hpos.ne']
    have haux (a : Ah) (t : ℝ) : Λ (F a + t • c₁) = t := by
      rw [map_add,hFL,map_smul,hΛc,zero_add,smul_eq_mul,mul_one]
    have hrange := positiveRange L Λ c₁ hΛc hL hcok
    let κ₀ := e₀.toContinuousLinearMap.comp L.ker.orthogonalProjectionOnto
    have hκ₀ (z : ℂ) : κ₀ (e₀.symm z).val = z := by
      change e₀ (L.ker.orthogonalProjectionOnto (e₀.symm z).val) = z
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,e₀.apply_symm_apply]
    refine tangentKernel F L Λ c₁ κ₀ e₀ hκ₀ hΛc hL hrange hF0 hF hDer haux U₀ ho hz
      (ρ w) ?_ v
    intro x hx hfx hwx
    obtain ⟨hcA,hxA⟩ := (hsol x hx).mp hfx
    exact (hsol _ hwx).mpr ⟨(hrow w hw x).2 hcA,
      hsat _ hxA _ ⟨δ w,(haction w hw).2.2.2.1 x⟩⟩
  let Z := fun q : P => ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (J q 0)
  let γ := fun (q : P) (w : ℂ) => (δ w).val.1.map q
  have hZ (q : P) : ∀ s, Z q (Z q s) = -s := by
    refine axisSquare (fun s : E.Fiber q => show E.Fiber q from pr q.val s) ?_
      (ASDAdjoint.AdjointFiber.toEnd _ (J q 0)) (hAct q)
    intro s
    simp only [pr,ContinuousLinearEquiv.symm_apply_apply]
  have hγ (q : P) (w : ℂ) (hw : ‖w‖ = 1) (s : E.Fiber q) :
      γ q w s = w.re • s + w.im • Z q s :=
    (haction w hw).1 q s
  let T := fun (x : Ah) (q : P) (v : Tan q) =>
    ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (readAh x q ![v])
  have hConj (w : ℂ) (hw : ‖w‖ = 1) (x : Ah) :
      ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        T (ρ w x) q v s = γ q w (T x q v ((γ q w).symm s)) :=
    (haction w hw).2.2.2.2 x
  have hR (x : Ah) : ∀ᵐ q ∂μ,
      CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis
        (readAh x q) = φ q • x.val.ofLp 0 q := by
    filter_upwards [hReal x] with q hq
    change CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (readAh x) q =
      φ q • (encAh x).val.ofLp 0 q at hq
    have hr : CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) (readAh x) q =
        CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis
          (readAh x q) := by
      apply PiLp.ext
      intro i
      simp only [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout_full_value,
        one_mul]
      rfl
    rw [hr, hEnc] at hq
    exact hq
  -- Pass from the same a.e. point evaluations back to the entire original high space.
  have hLift (t x y z : Ah) (l d r : ℝ)
      (hh : ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        T t q v s = l • T x q v s + d • T y q v s + r • T z q v s) :
      t = l • x + d • y + r • z := by
    apply encAh.injective
    apply AdjointZeroJetFaithfulness.zeroJet_injective E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
      hGeom.volume
    change (encAh t).val.ofLp 0 = (encAh (l • x + d • y + r • z)).val.ofLp 0
    rw [hEnc,hEnc]
    change t.val.ofLp 0 =
      l • x.val.ofLp 0 + d • y.val.ofLp 0 + r • z.val.ofLp 0
    apply Lp.ext
    filter_upwards [hh, hR t, hR x, hR y, hR z,
      Lp.coeFn_add (l • x.val.ofLp 0 + d • y.val.ofLp 0) (r • z.val.ofLp 0),
      Lp.coeFn_add (l • x.val.ofLp 0) (d • y.val.ofLp 0),
      Lp.coeFn_smul l (x.val.ofLp 0), Lp.coeFn_smul d (y.val.ofLp 0), Lp.coeFn_smul r (z.val.ofLp 0)]
      with q ht hrt hrx hry hrz habc hab hl hd hr
    have hTensor : readAh t q = l • readAh x q + d • readAh y q + r • readAh z q := by
      apply ContinuousMultilinearMap.ext
      intro f
      have hf : f = ![f 0] := by funext i; fin_cases i; rfl
      rw [hf]
      apply Subtype.ext
      apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
      apply ContinuousLinearMap.ext
      intro s
      let I := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
      change I (readAh t q ![f 0]) s =
        I (l • readAh x q ![f 0] + d • readAh y q ![f 0] + r • readAh z q ![f 0]) s
      simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      exact ht (f 0) s
    rw [habc, Pi.add_apply, hab, Pi.add_apply, hl, hd, hr,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis
      (readAh t q) = φ q • t.val.ofLp 0 q at hrt
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis
      (readAh x q) = φ q • x.val.ofLp 0 q at hrx
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis
      (readAh y q) = φ q • y.val.ofLp 0 q at hry
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q basis
      (readAh z q) = φ q • z.val.ofLp 0 q at hrz
    erw [hTensor, map_add, map_add, map_smul, map_smul, map_smul, hrx, hry, hrz] at hrt
    have hnq : φ q ≠ 0 := (hWeight.1.2.1 q).1.ne'
    apply smul_right_injective _ hnq
    dsimp only
    rw [smul_add, smul_add, smul_comm (φ q) l, smul_comm (φ q) d, smul_comm (φ q) r]
    exact hrt.symm
  apply splitCharacter L.ker e₀ ρ hcomp hker
  · intro x
    suffices h : ρ 1 x = (1 : ℝ) • x + (0 : ℝ) • x + (0 : ℝ) • x by simpa using h
    apply hLift
    filter_upwards [hConj 1 norm_one x] with q hq
    intro v s
    have hg (t : E.Fiber q) : γ q 1 t = t := by
      rw [hγ q 1 norm_one, Complex.one_re,Complex.one_im,one_smul,zero_smul,add_zero]
    have hinv : (γ q 1).symm s = s := by
      apply (γ q 1).injective
      rw [ContinuousLinearEquiv.apply_symm_apply,hg]
    rw [hq,hinv,hg,one_smul,zero_smul,add_zero,add_zero]
  · intro x hx
    apply hCartan x
    have hh := hConj Complex.I Complex.norm_I x.val
    rw [hx] at hh
    filter_upwards [hh] with q hq
    intro v s
    have ht := hq v (γ q Complex.I s)
    rw [ContinuousLinearEquiv.symm_apply_apply] at ht
    have hg (r : E.Fiber q) : γ q Complex.I r = Z q r := by
      rw [hγ q Complex.I Complex.norm_I,Complex.I_re,Complex.I_im,zero_smul,one_smul,zero_add]
    rw [hg,hg] at ht
    exact ht.symm
  · intro w hw x
    apply hLift
    let c : ℂ := ⟨3/5,4/5⟩
    filter_upwards [hConj w hw x, hConj 1 norm_one x, hConj Complex.I Complex.norm_I x,
      hConj c auxiliaryUnit x] with q h h1 hi hc'
    intro v s
    rw [h,h1,hi,hc']
    exact threeConjugates (Z q) (hZ q) (γ q) (hγ q) (T x q v) w hw s

end KnotHolonomy.ProofExecution20261113.OriginalSplitCircleForcesItsActualChargeTwoKernel
