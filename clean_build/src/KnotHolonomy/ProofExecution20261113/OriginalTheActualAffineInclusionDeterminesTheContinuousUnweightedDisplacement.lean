import KnotHolonomy.ProofExecution20261113.OriginalTheSameTwoEndsUseOnlyTheSelectedConstantWeight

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
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped Bundle

open CFCMetricReadout
open private pointTensorOfReadout readout_pointTensor from KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualAffineInclusionDeterminesTheContinuousUnweightedDisplacement

universe u

private theorem linearOfWeightedValues.{v₁, v₂, v₃}
    {H : Type v₁} {V : Type v₂} {Ω : Type v₃} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (src : H →ₗ[ℝ] Lp Z 2 μ) (dst : V →ₗ[ℝ] Lp Z 2 μ)
    (faithful : Function.Injective dst) (φ : Ω → ℝ)
    (f : H → V) (hc : Continuous f)
    (hv : ∀ x : H, ⇑(dst (f x)) =ᵐ[μ] fun q => φ q • src x q) :
    ∃ d : H →L[ℝ] V, ∀ x, d x = f x := by
  have hadd (x y : H) : f (x + y) = f x + f y := by
    apply faithful
    rw [map_add]
    apply Lp.ext
    have hxy := hv (x + y)
    rw [map_add] at hxy
    filter_upwards [hxy, hv x, hv y, Lp.coeFn_add (src x) (src y),
      Lp.coeFn_add (dst (f x)) (dst (f y))] with q h hx hy hs ht
    change (src x + src y) q = src x q + src y q at hs
    change (dst (f x) + dst (f y)) q = dst (f x) q + dst (f y) q at ht
    rw [h, ht, hs, smul_add, hx, hy]
  have hscale (c : ℝ) (x : H) : f (c • x) = c • f x := by
    apply faithful
    rw [map_smul]
    apply Lp.ext
    have hcx := hv (c • x)
    rw [map_smul] at hcx
    filter_upwards [hcx, hv x, Lp.coeFn_smul c (src x),
      Lp.coeFn_smul c (dst (f x))] with q h hx hs ht
    change (c • src x) q = c • src x q at hs
    change (c • dst (f x)) q = c • dst (f x) q at ht
    rw [h, ht, hs, hx, smul_comm]
  let L : H →ₗ[ℝ] V := { toFun := f, map_add' := hadd, map_smul' := hscale }
  exact ⟨⟨L,hc⟩,fun _ => rfl⟩

theorem the_actual_affine_inclusion_determines_the_continuous_unweighted_displacement :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions →
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let φ := S.weight;
  let Xall : (p n : ℕ) → Submodule ℝ (ASDDomains.JetSpace μ p n) :=
    originalNativeSobolevSubmodule S;
  let hXall : ∀ p n, (Xall p n : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p n :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S;
  let Ah := Xall 1 S.order;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (a : Ah) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order :=
    ⟨a.val,by
      rw [← hXall 1 S.order]
      exact a.property⟩;
  let PhysOne := fun (x : Ah) (v : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order (fun _ => 1) (enc x) v;
  let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (S.order-1) (fun _ => 1);
  ∀ (β : Tensor 1) (incl : Ah → S.Configuration),
  Continuous incl → Function.Injective incl → read (incl 0) β →
  (∀ (x : Ah) (v : Tensor 1), PhysOne x v → read (incl x) (fun q => β q + φ q • v q)) →
  let U := Xall 1 (S.order-1);
  let encU (a : U) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 (S.order-1) :=
    ⟨a.val, by
      rw [← hXall 1 (S.order-1)]
      exact a.property⟩;
  ∃ d : Ah →L[ℝ] U, Function.Injective d ∧
    (∀ x : Ah, (d x).val = (incl x).val - (incl 0).val) ∧
    (∀ (x : Ah) (v : Tensor 1), PhysOne x v → read (encU (d x)) (fun q => φ q • v q)) ∧
    ∀ (x y : Ah) (v w : Tensor 1), PhysOne x v → PhysOne y w →
      read (encU (d x - d y)) (fun q => φ q • (v q - w q)) := by
  intro K disk ν omega S hGeom G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ φ Xall hXall Ah Tensor enc PhysOne read
    β incl hc hi hb ha U encU
  classical
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0
  let ad := ASDAdjoint.AdjointModel
  let b := ASDDomains.coefficientBasis
  let R (q : P) := originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1) ad g q b
  let src : Ah →ₗ[ℝ] Lp Z 2 μ :=
    { toFun := fun x => x.val.ofLp 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let dst : U →ₗ[ℝ] Lp Z 2 μ :=
    { toFun := fun x => x.val.ofLp 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have faithful : Function.Injective dst := by
    intro x y he
    have h : encU x = encU y :=
      AdjointZeroJetFaithfulness.zeroJet_injective E J S.atlas g μ Aref Dref
        1 (S.order-1) hGeom.volume he
    exact Subtype.ext (congrArg Subtype.val h)
  have coeff (v : Tensor 1) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) v q = R q (v q) := by
    apply PiLp.ext
    intro i
    simp only [CovariantWeakSobolev.weightedTensor, R, originalTensorReadout_full_value, one_mul]
  have unitRead (z : Lp Z 2 μ) (v : Tensor 1) :
      ((fun q => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) v q) =ᵐ[μ]
        (fun q => (1 : ℝ) • z q)) ↔ ((fun q => R q (v q)) =ᵐ[μ] ⇑z) := by
    simp only [coeff, one_smul]
    exact Iff.rfl
  have high (x : Ah) (v : Tensor 1) :
      PhysOne x v ↔ ((fun q => R q (v q)) =ᵐ[μ] ⇑(src x)) :=
    unitRead (src x) v
  have low (z : S.Configuration) (v : Tensor 1) :
      read z v ↔ ((fun q => R q (v q)) =ᵐ[μ] ⇑(z.val.ofLp 0)) :=
    unitRead (z.val.ofLp 0) v
  have supply (x : Ah) : ∃ v : Tensor 1, PhysOne x v := by
    refine ⟨fun q => pointTensorOfReadout E J g q 1 (src x q), (high x _).mpr ?_⟩
    exact Filter.Eventually.of_forall fun q => readout_pointTensor E J g q 1 (src x q)
  let place : Ah → U := fun x => ⟨(incl x).val, by
    change (incl x).val ∈ (Xall 1 (S.order-1) : Set _)
    rw [hXall]
    exact (incl x).property⟩
  have cp : Continuous place :=
    (continuous_subtype_val.comp hc).subtype_mk _
  have ip : Function.Injective place := by
    intro x y h
    exact hi (Subtype.ext (congrArg Subtype.val h))
  let f : Ah → U := fun x => place x - place 0
  have cf : Continuous f := cp.sub continuous_const
  have hf (x : Ah) : ⇑(dst (f x)) =ᵐ[μ] fun q => φ q • src x q := by
    obtain ⟨v,hv⟩ := supply x
    have h₁ : (fun q => R q (β q + φ q • v q)) =ᵐ[μ] ⇑(dst (place x)) :=
      (low (incl x) _).mp (ha x v hv)
    have h₀ : (fun q => R q (β q)) =ᵐ[μ] ⇑(dst (place 0)) :=
      (low (incl 0) β).mp hb
    dsimp only [f]
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (dst (place x)) (dst (place 0)), h₁, h₀,
      (high x v).mp hv] with q hsub h1 h0 hx
    change (dst (place x) - dst (place 0)) q =
      dst (place x) q - dst (place 0) q at hsub
    rw [hsub, ← h1, ← h0, map_add, map_smul, hx, add_sub_cancel_left]
  obtain ⟨d,hd⟩ := linearOfWeightedValues src dst faithful φ f cf hf
  have rd (x : Ah) (v : Tensor 1) (hv : PhysOne x v) :
      (fun q => R q (φ q • v q)) =ᵐ[μ] ⇑(dst (d x)) := by
    rw [hd]
    filter_upwards [(high x v).mp hv, hf x] with q hx hq
    rw [map_smul, hx, hq]
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro x y h
    rw [hd, hd] at h
    apply ip
    simpa only [f, sub_add_cancel] using congrArg (fun z : U => z + place 0) h
  · intro x
    exact congrArg (fun z : U => z.val) (hd x)
  · intro x v hv
    exact (low _ _).mpr (rd x v hv)
  · intro x y v w hv hw
    apply (low _ _).mpr
    change (fun q => R q (φ q • (v q - w q))) =ᵐ[μ] ⇑(dst (d x - d y))
    rw [map_sub]
    filter_upwards [rd x v hv, rd y w hw, Lp.coeFn_sub (dst (d x)) (dst (d y))]
      with q hx hy hsub
    change (dst (d x) - dst (d y)) q = dst (d x) q - dst (d y) q at hsub
    have hdistrib : φ q • (v q - w q) = φ q • v q - φ q • w q :=
      smul_sub (φ q) (v q) (w q)
    calc
      R q (φ q • (v q - w q)) = R q (φ q • v q - φ q • w q) :=
        congrArg (R q) hdistrib
      _ = R q (φ q • v q) - R q (φ q • w q) :=
        map_sub (R q) (φ q • v q) (φ q • w q)
      _ = dst (d x) q - dst (d y) q :=
        congrArg₂ (fun a b : Z => a - b) hx hy
      _ = (dst (d x) - dst (d y)) q := hsub.symm

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions →
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let φ := S.weight;
  let Xall : (p n : ℕ) → Submodule ℝ (ASDDomains.JetSpace μ p n) :=
    originalNativeSobolevSubmodule S;
  let hXall : ∀ p n, (Xall p n : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p n :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S;
  let Ah := Xall 1 S.order;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (a : Ah) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order :=
    ⟨a.val,by
      rw [← hXall 1 S.order]
      exact a.property⟩;
  let PhysOne := fun (x : Ah) (v : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order (fun _ => 1) (enc x) v;
  let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (S.order-1) (fun _ => 1);
  ∀ (β : Tensor 1) (incl : Ah → S.Configuration),
  Continuous incl → Function.Injective incl → read (incl 0) β →
  (∀ (x : Ah) (v : Tensor 1), PhysOne x v → read (incl x) (fun q => β q + φ q • v q)) →
  let U := Xall 1 (S.order-1);
  let encU (a : U) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 (S.order-1) :=
    ⟨a.val, by
      rw [← hXall 1 (S.order-1)]
      exact a.property⟩;
  ∃ d : Ah →L[ℝ] U, Function.Injective d ∧
    (∀ x : Ah, (d x).val = (incl x).val - (incl 0).val) ∧
    (∀ (x : Ah) (v : Tensor 1), PhysOne x v → read (encU (d x)) (fun q => φ q • v q)) ∧
    ∀ (x y : Ah) (v w : Tensor 1), PhysOne x v → PhysOne y w →
      read (encU (d x - d y)) (fun q => φ q • (v q - w q)) := the_actual_affine_inclusion_determines_the_continuous_unweighted_displacement.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualAffineInclusionDeterminesTheContinuousUnweightedDisplacement
