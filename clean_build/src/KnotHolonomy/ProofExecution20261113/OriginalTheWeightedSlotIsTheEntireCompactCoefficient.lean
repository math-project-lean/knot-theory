import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalBracketAndWeightedCompactShearCoincideOnEverySmoothColumn
import KnotHolonomy.ProofExecution20261113.OriginalProjectingTheActualHighDifferenceRetainsEveryCompactSecondRow

import KnotHolonomy.ProofExecution20261113.OriginalASDCompactCoreShearPreservesItsActualIndex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open private sameExterior samePlus from
  KnotHolonomy.ProofExecution20261113.OriginalThePhysicalBracketAndWeightedCompactShearCoincideOnEverySmoothColumn
open OriginalProjectingTheActualHighDifferenceRetainsEveryCompactSecondRow

namespace KnotHolonomy.ProofExecution20261113.OriginalTheWeightedSlotIsTheEntireCompactCoefficient

universe u

private theorem fredholm_with_injective_read.{v,w,z}
    {E : Type v} {F : Type w} {Z : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : E →L[ℝ] F) (J : E →L[ℝ] Z)
    (hT : T.IsFredholm) (hJ : Injective J) :
    ∃ L : ℝ, 0 < L ∧ ∀ x, ‖x‖ ≤ L * (‖T x‖ + ‖J x‖) := by
  obtain ⟨R,hR⟩ := hT.exists_isQuasiInverse
  let N := ContinuousLinearMap.id ℝ E - R.comp T
  have hN : N.toLinearMap.HasNoetherianRange := by
    let _ : Setoid (E →ₗ[ℝ] E) := LinearMap.FiniteRangeSetoid.setoid
    exact (LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange
      (u := (LinearMap.id : E →ₗ[ℝ] E)) (v := R.toLinearMap.comp T.toLinearMap)).mp
        (Setoid.comm.mp hR.1.equiv)
  let _ : IsNoetherian ℝ N.range := hN.isNoetherian_range
  let A := J.comp N.range.subtypeL
  have hi : Injective A.toLinearMap := fun _ _ h => Subtype.ext (hJ h)
  obtain ⟨K,_,hk⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hi
  let c : ℝ := K
  have hc : 0 ≤ c := K.property
  let L := 1 + c + (c * ‖J‖ + 1) * ‖R‖
  refine ⟨L,by unfold L; positivity,?_⟩
  intro x
  have hnf : ‖x - R (T x)‖ ≤ c * ‖J (x - R (T x))‖ :=
    ZeroHomClass.bound_of_antilipschitz A.toLinearMap hk (N.rangeRestrict x)
  rw [map_sub] at hnf
  have hjr := (J.le_opNorm (R (T x))).trans
    (mul_le_mul_of_nonneg_left (R.le_opNorm (T x)) (norm_nonneg _))
  have hL : (c * ‖J‖ + 1) * ‖R‖ ≤ L :=
    le_add_of_nonneg_left (by positivity)
  have hL' : c ≤ L := by
    calc
      c ≤ 1 + c := le_add_of_nonneg_left zero_le_one
      _ ≤ L := le_add_of_nonneg_right (by positivity)
  calc
    ‖x‖ ≤ ‖x - R (T x)‖ + ‖R (T x)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - R (T x)) (R (T x))
    _ ≤ c * (‖J x‖ + ‖J‖ * (‖R‖ * ‖T x‖)) + ‖R‖ * ‖T x‖ := by
      refine add_le_add (hnf.trans (mul_le_mul_of_nonneg_left ?_ hc)) (R.le_opNorm _)
      exact (norm_sub_le _ _).trans (add_le_add le_rfl hjr)
    _ = (c * ‖J‖ + 1) * ‖R‖ * ‖T x‖ + c * ‖J x‖ := by ring
    _ ≤ L * ‖T x‖ + L * ‖J x‖ := add_le_add
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hL' (norm_nonneg _))
    _ = _ := (mul_add _ _ _).symm

theorem the_weighted_slot_is_the_entire_compact_coefficient :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace M := borel M;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let m := S.order;
  let φ := S.weight;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let _Tan := TangentSpace (𝓡 4) (M := M);
  let Y := ASDLinearization.TargetSpace μ m;
  let _Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D m;
  let _jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 m;
  let _var := ASDLinearization.physicalVariation E J S.atlas g μ S.reference D m φ;
  let Sob := fun p => ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D p (m-1);
  let U := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S 1 (m-1);
  let _enc := fun (x : U) =>
    (⟨x.val, by
      rw [← OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (m-1)]
      exact x.property⟩ : Sob 1);
  let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0;
  let L2 := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ;
  let Y1 := ASDLinearization.TargetSpace μ 1;
  ∀ (reducible : Bool → Prop), S.EndWeightConditions reducible →
  (∀ a : M, Measurable fun q : M =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : M, Measurable fun q : M =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  ∀ (_hGeom : S.GeometryConditions) (_q₀ : M)
      (Q₁ : Submodule ℝ Y1) (_hQ₁ : (Q₁ : Set Y1) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1)
      (IY : L2 ≃L[ℝ] Q₁) (targetFrame : M → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
      (∀ f : L2, (fun q : M =>
        (WithLp.toLp 2 ((WithLp.ofLp (IY f : Y1)).1 0 q,
                         (WithLp.ofLp (IY f : Y1)).2 0 q) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun q => targetFrame q (f q)) →
  ∀ (Q : Submodule ℝ Y),
    (Q : Set Y) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    let Xall := originalNativeSobolevSubmodule S;
    let P := Xall 1 m;
    let encP (p : P) : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 m :=
      ⟨p.val, by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
        exact p.property⟩;
    let PhysOne := fun (p : P) (v : Tensor 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 m (fun _ => 1) (encP p) v;
    ∀ (ι : P →L[ℝ] U), (∀ p : P, ∀ᵐ q ∂μ, (ι p).val 0 q = φ q • p.val 0 q) →
    (∀ q : M, 0 < φ q) →
    ∀ (Aall : Q →L[ℝ] L2) (B : P →L[ℝ] P →L[ℝ] Q), Function.Injective Aall →
      (∀ y : Q, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
          (∀ (p z : P) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : WithLp 2 (J0 × J2))
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt S.completion g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →
    ∃ C : U →L[ℝ] P →L[ℝ] Q,
      (∀ d : U, IsCompactOperator (C d : P → Q)) ∧
      (∀ d x, (WithLp.ofLp (C d x).val).1 = 0) ∧
      (∀ p : P, B p = C (ι p)) ∧
      ∀ T : P →L[ℝ] Q, T.IsFredholm → Function.Injective ι →
        ∃ A : ℝ, 0 < A ∧ ∀ x, ‖x‖ ≤ A * (‖T x‖ + ‖ι x‖) := by
  intro K disk ν omega S G M
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace M := borel M
  intro E J g D μ m φ Tensor Tan Y Core jet var Sob U enc J0 J2 L2 Y1
    reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame Q hQ
    Xall P encP PhysOne ι hι hpos Aall B hinj hslots hbr
  have hP := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m
  obtain ⟨_,_,_,L,hL,C,_,hcompact,hsplit⟩ :=
    projecting_the_actual_high_difference_retains_every_compact_second_row
      S reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame P Q hP hQ
  have hzero (d : U) (x : P) := (hsplit d x).1
  refine ⟨C,hcompact,hzero,?_,fun T hT hi => fredholm_with_injective_read T ι hT hi⟩
  let lift (v : Core) : P := ⟨jet v,by
    change jet v ∈ (P : Set _)
    rw [hP]
    exact subset_closure (mem_range_self v)⟩
  have hDense : DenseRange lift := by
    intro x
    apply closure_subtype.mpr
    have he : ((Subtype.val : P → ASDDomains.JetSpace μ 1 m) '' range lift) = range jet := by
      ext w
      constructor
      · rintro ⟨_,⟨v,rfl⟩,rfl⟩
        exact ⟨v,rfl⟩
      · rintro ⟨v,rfl⟩
        exact ⟨lift v,mem_range_self v,rfl⟩
    rw [he]
    have hh := x.property
    change x.val ∈ (P : Set _) at hh
    rw [hP] at hh
    exact hh
  let read (a : Tensor 1) :=
    CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) a
  have hcore (v : Core) : PhysOne (lift v) v.val.val := by
    change read v.val.val =ᵐ[μ] (fun q => (1 : ℝ) • (jet v) 0 q)
    have he : (fun q => jet v 0 q) =ᵐ[μ]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
          ASDDomains.coefficientBasis (fun _ => 1) v.val.val 0 :=
      (v.val.property.2 0).coeFn_toLp
    filter_upwards [he] with q hq
    rw [one_smul,hq]
    apply PiLp.ext
    intro i
    simp only [read,CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,one_mul]
    change CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis q
      (v.val.val q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2 =
      CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis q
      (v.val.val q (fun j => FiberBundle.extend (Model 4)
        (CovariantSobolev.metricFrame g q (i.1 j)) q)) i.2
    simp only [FiberBundle.extend_apply_self]
  have hscale (p : P) (w : Tensor 1) (hw : PhysOne p w) :
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 (m-1)
        (fun _ => 1) (enc (ι p)) (fun q => (φ q • w q) - (0 : Tensor 1) q) := by
    change read w =ᵐ[μ] (fun q => (1 : ℝ) • p.val 0 q) at hw
    change read (fun q => φ q • w q - (0 : Tensor 1) q) =ᵐ[μ]
      (fun q => (1 : ℝ) • (ι p).val 0 q)
    let R (q : M) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      (p := 1) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
    have hr (t : Tensor 1) (q : M) : read t q = R q (t q) := by
      apply PiLp.ext
      intro i
      simp only [read,CovariantWeakSobolev.weightedTensor,R,
        CFCMetricReadout.originalTensorReadout_full_value,one_mul]
    filter_upwards [hw,hι p] with q hq hi
    rw [hr,Pi.zero_apply,sub_zero,map_smul,← hr w q,one_smul,hi]
    simpa only [one_smul] using congrArg (fun v => φ q • v) hq
  have agree (p z : P) (w : Tensor 1) (hw : PhysOne p w)
      (v : Core) (hz : z.val = jet v) (hv : PhysOne z v.val.val) :
      B p z = C (ι p) z := by
    let b : Tensor 1 := fun q => φ q • w q
    obtain ⟨u₀,u₂,r₀,F,he,_,hphys,_,heq⟩ :=
      hL.2 0 b (ι p) (hscale p w hw) v z hz
    have hsame : (WithLp.ofLp (C (ι p) z).val).2 = u₂.val := by
      rw [(hsplit (ι p) z).2,he]
    let R (q : M) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      (p := 2) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
    let plus : Tensor 2 := fun q => (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap
    have coeff (q : M) :
        CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
          ASDDomains.coefficientBasis (fun _ => 1) plus q = R q (plus q) := by
      apply PiLp.ext
      intro i
      simp only [CovariantWeakSobolev.weightedTensor, R,
        CFCMetricReadout.originalTensorReadout_full_value, one_mul]
    change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) plus q) =ᵐ[μ]
      (fun q => φ q • u₂.val 0 q) at hphys
    have hfirst : (WithLp.ofLp (C (ι p) z).val).1 0 = (0 : Lp J0 2 μ) :=
      congrArg (fun y : ASDDomains.JetSpace μ 0 (m-1) => y 0) (hzero (ι p) z)
    have hfirstAE : ⇑((WithLp.ofLp (C (ι p) z).val).1 0) =ᵐ[μ] fun _ => (0 : J0) := by
      rw [hfirst]
      exact Lp.coeFn_zero J0 2 μ
    apply hinj
    apply Lp.ext
    filter_upwards [hbr p z w v.val.val hw hv, hslots (C (ι p) z), hfirstAE, hphys, heq]
      with q hq hslot h₀ hp hf
    obtain ⟨H, hh, hcomm⟩ := hq
    have hF : F q = φ q • H :=
      sameExterior S q (φ q) (fun x => w q ![x]) (fun x => v.val.val q ![x])
        (F q) H hcomm (by
          intro x y s
          let op := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
          have diff (e f : Tan q) :
              ASDLinearization.covariantAction E J g S.reference D b (var v) q e f s -
                ASDLinearization.covariantAction E J g S.reference D 0 (var v) q e f s =
              op (φ q • w q ![e]) (op (φ q • v.val.val q ![f]) s) -
                op (φ q • v.val.val q ![f]) (op (φ q • w q ![e]) s) := by
            let A := op (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val
              (var v) 1 q ![e,f]) s
            let u := φ q • w q ![e]
            let r := φ q • v.val.val q ![f]
            change (A + op u (op r s) - op r (op u s)) -
              (A + op 0 (op r s) - op r (op 0 s)) = op u (op r s) - op r (op u s)
            simp only [map_zero,_root_.zero_apply]
            abel
          rw [hf x y s,sub_sub_sub_comm,diff,diff]
          rfl)
    let Hplus := (1 / 2 : ℝ) • (H + ASDGeometry.hodgeAt G g q H)
    have hplus : plus q = φ q • Hplus.toContinuousMultilinearMap :=
      samePlus S F q (φ q) H hF
    have h₂ : u₂.val 0 q = R q Hplus.toContinuousMultilinearMap := by
      apply smul_right_injective _ (ne_of_gt (hpos q))
      calc
        φ q • u₂.val 0 q = R q (plus q) := hp.symm.trans (coeff q)
        _ = φ q • R q Hplus.toContinuousMultilinearMap :=
          (congrArg (R q) hplus).trans (map_smul (R q) _ _)
    apply (targetFrame q).injective
    refine hh.trans (Eq.trans ?_ hslot.symm)
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact h₀.symm
    · change R q Hplus.toContinuousMultilinearMap = (WithLp.ofLp (C (ι p) z).val).2 0 q
      rw [hsame]
      exact h₂.symm
  have hfun : (fun p => B p) = fun p => C (ι p) := by
    apply hDense.equalizer B.continuous (C.continuous.comp ι.continuous)
    funext a
    apply ContinuousLinearMap.ext
    exact congrFun (hDense.equalizer (B (lift a)).continuous (C (ι (lift a))).continuous
      (funext fun v => agree (lift a) (lift v) a.val.val (hcore a) v rfl (hcore v)))
  exact congrFun hfun

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace M := borel M;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let m := S.order;
  let φ := S.weight;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let _Tan := TangentSpace (𝓡 4) (M := M);
  let Y := ASDLinearization.TargetSpace μ m;
  let _Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D m;
  let _jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 m;
  let _var := ASDLinearization.physicalVariation E J S.atlas g μ S.reference D m φ;
  let Sob := fun p => ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D p (m-1);
  let U := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S 1 (m-1);
  let _enc := fun (x : U) =>
    (⟨x.val, by
      rw [← OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (m-1)]
      exact x.property⟩ : Sob 1);
  let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0;
  let L2 := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ;
  let Y1 := ASDLinearization.TargetSpace μ 1;
  ∀ (reducible : Bool → Prop), S.EndWeightConditions reducible →
  (∀ a : M, Measurable fun q : M =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : M, Measurable fun q : M =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  ∀ (_hGeom : S.GeometryConditions) (_q₀ : M)
      (Q₁ : Submodule ℝ Y1) (_hQ₁ : (Q₁ : Set Y1) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1)
      (IY : L2 ≃L[ℝ] Q₁) (targetFrame : M → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
      (∀ f : L2, (fun q : M =>
        (WithLp.toLp 2 ((WithLp.ofLp (IY f : Y1)).1 0 q,
                         (WithLp.ofLp (IY f : Y1)).2 0 q) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun q => targetFrame q (f q)) →
  ∀ (Q : Submodule ℝ Y),
    (Q : Set Y) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    let Xall := originalNativeSobolevSubmodule S;
    let P := Xall 1 m;
    let encP (p : P) : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 m :=
      ⟨p.val, by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
        exact p.property⟩;
    let PhysOne := fun (p : P) (v : Tensor 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 m (fun _ => 1) (encP p) v;
    ∀ (ι : P →L[ℝ] U), (∀ p : P, ∀ᵐ q ∂μ, (ι p).val 0 q = φ q • p.val 0 q) →
    (∀ q : M, 0 < φ q) →
    ∀ (Aall : Q →L[ℝ] L2) (B : P →L[ℝ] P →L[ℝ] Q), Function.Injective Aall →
      (∀ y : Q, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
          (∀ (p z : P) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : WithLp 2 (J0 × J2))
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt S.completion g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →
    ∃ C : U →L[ℝ] P →L[ℝ] Q,
      (∀ d : U, IsCompactOperator (C d : P → Q)) ∧
      (∀ d x, (WithLp.ofLp (C d x).val).1 = 0) ∧
      (∀ p : P, B p = C (ι p)) ∧
      ∀ T : P →L[ℝ] Q, T.IsFredholm → Function.Injective ι →
        ∃ A : ℝ, 0 < A ∧ ∀ x, ‖x‖ ≤ A * (‖T x‖ + ‖ι x‖) := the_weighted_slot_is_the_entire_compact_coefficient.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheWeightedSlotIsTheEntireCompactCoefficient
