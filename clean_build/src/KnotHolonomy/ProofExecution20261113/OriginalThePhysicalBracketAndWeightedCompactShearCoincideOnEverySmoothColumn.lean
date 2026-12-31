import KnotHolonomy.ProofExecution20261113.OriginalTheActualDisplacementFeedsTheSameCompactSecondRow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalBracketAndWeightedCompactShearCoincideOnEverySmoothColumn

universe u


private theorem scaledCommutator.{v,w}
    {A : Type v} {V : Type w} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : A →L[ℝ] V →L[ℝ] V) (c : ℝ) (a b t : A)
    (ht : ∀ s : V, ρ t s = ρ a (ρ b s) - ρ b (ρ a s)) (s : V) :
    ρ (c • a) (ρ (c • b) s) - ρ (c • b) (ρ (c • a) s) =
      c • c • ρ t s := by
  rw [ht]
  simp only [map_smul, _root_.smul_apply, smul_sub]

private theorem scaledExterior.{v,w}
    {A : Type v} {V : Type w} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : A →L[ℝ] V →L[ℝ] V) (c : ℝ) (a b d e t u H : A)
    (ht : ∀ s : V, ρ t s = ρ a (ρ b s) - ρ b (ρ a s))
    (hu : ∀ s : V, ρ u s = ρ d (ρ e s) - ρ e (ρ d s))
    (hH : H = c • (t - u)) (s : V) :
    (ρ (c • a) (ρ (c • b) s) - ρ (c • b) (ρ (c • a) s)) -
      (ρ (c • d) (ρ (c • e) s) - ρ (c • e) (ρ (c • d) s)) =
      ρ (c • H) s := by
  rw [scaledCommutator ρ c a b t ht, scaledCommutator ρ c d e u hu, hH]
  simp only [map_smul, map_sub, _root_.smul_apply,
    _root_.sub_apply, smul_sub]

private theorem sameExterior {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let E := S.bundle;
    ∀ (q : ASDGeometry.Complement G) (c : ℝ),
    let T := TangentSpace (𝓡 4) q;
    let A := ASDAdjoint.Fiber E q;
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
    ∀ (a b : T → A) (F H : T [⋀^Fin 2]→L[ℝ] A),
      (∀ x y : T, ∃ t u : A,
        (∀ s : E.Fiber q, op t s = op (a x) (op (b y) s) - op (b y) (op (a x) s)) ∧
        (∀ s : E.Fiber q, op u s = op (a y) (op (b x) s) - op (b x) (op (a y) s)) ∧
        H ![x,y] = c • (t - u)) →
      (∀ (x y : T) (s : E.Fiber q),
        op (F ![x,y]) s =
          (op (c • a x) (op (c • b y) s) - op (c • b y) (op (c • a x) s)) -
          (op (c • a y) (op (c • b x) s) - op (c • b x) (op (c • a y) s))) →
      F = c • H := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E q c T A op a b F H hH hF
  let ρ := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
  apply ContinuousAlternatingMap.ext
  intro xy
  have hv : ![xy 0, xy 1] = xy := by
    funext i
    fin_cases i <;> rfl
  rw [← hv]
  obtain ⟨t, u, ht, hu, he⟩ := hH (xy 0) (xy 1)
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro s
  exact (hF (xy 0) (xy 1) s).trans
    (scaledExterior ρ c (a (xy 0)) (b (xy 1)) (a (xy 1)) (b (xy 0))
      t u (H ![xy 0, xy 1]) ht hu he s)

private theorem samePlus {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let E := S.bundle;
    let g := S.metricData.metric;
    ∀ (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) (c : ℝ)
      (H : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
      F q = c • H →
      (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap =
        c • ((1 / 2 : ℝ) • (H + ASDGeometry.hodgeAt G g q H)).toContinuousMultilinearMap := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E g F q c H he
  have hs : ASDGeometry.hodgeAt G g q (c • H) = c • ASDGeometry.hodgeAt G g q H := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, Finset.smul_sum,
      smul_smul, mul_assoc, mul_comm]
  have hp : ASDClosedGraph.selfDualPart E g F q =
      c • ((1 / 2 : ℝ) • (H + ASDGeometry.hodgeAt G g q H)) := by
    change (1 / 2 : ℝ) • (F q + ASDGeometry.hodgeAt G g q (F q)) = _
    rw [he, hs]
    have hd := smul_add c H (ASDGeometry.hodgeAt G g q H)
    exact (congrArg (fun z => (1 / 2 : ℝ) • z) hd.symm).trans
      (smul_comm (1 / 2 : ℝ) c (H + ASDGeometry.hodgeAt G g q H))
  exact congrArg (fun W => ContinuousAlternatingMap.toContinuousMultilinearMap W) hp

theorem the_physical_bracket_and_weighted_compact_shear_coincide_on_every_smooth_column :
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
  let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D m;
  let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 m;
  let _var := ASDLinearization.physicalVariation E J S.atlas g μ S.reference D m φ;
  let Sob := fun p => ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D p (m-1);
  let _Phys := fun (p : ℕ) (u : Sob p) (a : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D p (m-1) φ u a;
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
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 (m-1) (fun _ => 1);
    ∀ (β : Tensor 1) (incl : P → S.Configuration),
    Continuous incl → Function.Injective incl → read (incl 0) β →
    (∀ (p : P) (v : Tensor 1), PhysOne p v → read (incl p) (fun q => β q + φ q • v q)) →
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
    ∃ C : P →L[ℝ] P →L[ℝ] Q,
      (∀ p : P, IsCompactOperator (C p : P → Q)) ∧
      (∀ p x : P, (WithLp.ofLp (C p x).val).1 = 0) ∧
      ∀ (p z : P) (w : Tensor 1), PhysOne p w →
        ∀ v : Core, z.val = jet v → PhysOne z v.val.val → B p z = C p z := by
  intro K disk ν omega S G M
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace M := borel M
  intro E J g D μ m φ Tensor Tan Y Core jet var Sob Phys U enc J0 J2 L2 Y1
    reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame Q hQ
    Xall P encP PhysOne read β incl hc hi hb ha hpos Aall B hinj hslots hbr
  obtain ⟨_, _, _, _, _, C, hcompact, hzero, hrow⟩ :=
    OriginalTheActualDisplacementFeedsTheSameCompactSecondRow.the_actual_displacement_feeds_the_same_compact_second_row
      S reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame Q hQ β incl hc hi hb ha
  refine ⟨C, hcompact, hzero, ?_⟩
  intro p z w hw v hz hv
  obtain ⟨u₂, F, hsame, hphys, heq⟩ := hrow p w hw v z hz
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
  have hfirst : (WithLp.ofLp (C p z).val).1 0 = (0 : Lp J0 2 μ) :=
    congrArg (fun y : ASDDomains.JetSpace μ 0 (m-1) => y 0) (hzero p z)
  have hfirstAE : ⇑((WithLp.ofLp (C p z).val).1 0) =ᵐ[μ] fun _ => (0 : J0) := by
    rw [hfirst]
    exact Lp.coeFn_zero J0 2 μ
  apply hinj
  apply Lp.ext
  filter_upwards [hbr p z w v.val.val hw hv, hslots (C p z), hfirstAE, hphys, heq]
    with q hq hslot h₀ hp hf
  obtain ⟨H, hh, hcomm⟩ := hq
  have hF : F q = φ q • H :=
    sameExterior S q (φ q) (fun x => w q ![x]) (fun x => v.val.val q ![x])
      (F q) H hcomm hf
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
  · change R q Hplus.toContinuousMultilinearMap = (WithLp.ofLp (C p z).val).2 0 q
    rw [hsame]
    exact h₂.symm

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
  let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D m;
  let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 m;
  let _var := ASDLinearization.physicalVariation E J S.atlas g μ S.reference D m φ;
  let Sob := fun p => ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D p (m-1);
  let _Phys := fun (p : ℕ) (u : Sob p) (a : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D p (m-1) φ u a;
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
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 (m-1) (fun _ => 1);
    ∀ (β : Tensor 1) (incl : P → S.Configuration),
    Continuous incl → Function.Injective incl → read (incl 0) β →
    (∀ (p : P) (v : Tensor 1), PhysOne p v → read (incl p) (fun q => β q + φ q • v q)) →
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
    ∃ C : P →L[ℝ] P →L[ℝ] Q,
      (∀ p : P, IsCompactOperator (C p : P → Q)) ∧
      (∀ p x : P, (WithLp.ofLp (C p x).val).1 = 0) ∧
      ∀ (p z : P) (w : Tensor 1), PhysOne p w →
        ∀ v : Core, z.val = jet v → PhysOne z v.val.val → B p z = C p z := the_physical_bracket_and_weighted_compact_shear_coincide_on_every_smooth_column.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalBracketAndWeightedCompactShearCoincideOnEverySmoothColumn
