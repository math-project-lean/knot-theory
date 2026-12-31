import KnotHolonomy.ProofExecution20261113.OriginalASingleSmoothHighExponentialActsSimultaneouslyAtEveryOriginalPoint
import KnotHolonomy.ProofExecution20261113.OriginalTheSimultaneousTwoPointArrowRelationIsClosedOnTheOriginalSpace

noncomputable section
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
open KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

attribute [local instance high] actualBothScalarGaugeBorel158
attribute [local instance high] KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows.actualBothEndOperatorTopology158
open private affineGenerator affineGenerator_apply affineExponential_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open KnotHolonomy.ProofExecution20261113.OriginalASingleSmoothHighExponentialActsSimultaneouslyAtEveryOriginalPoint
open KnotHolonomy.ProofExecution20261113.OriginalTheSimultaneousTwoPointArrowRelationIsClosedOnTheOriginalSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalExponentialHasTwoSimultaneousArrowsAtEveryHighInput

universe u

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 90000

private theorem continuous_high_action.{v,w}
    {Z : Type v} {A : Type w}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (H : Z →L[ℝ] ((A × ℝ) →L[ℝ] (A × ℝ))) :
    Continuous (fun (z : Z) (a : A) => (NormedSpace.exp (H z) (a,1)).1) := by
  let Op := (A × ℝ) →L[ℝ] (A × ℝ)
  let _ : NormedAlgebra ℚ Op := NormedAlgebra.restrictScalars ℚ ℝ Op
  have hexp : Continuous (NormedSpace.exp : Op → Op) := NormedSpace.exp_continuous
  have he : Continuous (fun z : Z => (NormedSpace.exp (H z) : Op)) :=
    hexp.comp H.continuous
  apply continuous_pi
  intro a
  have ha : Continuous (fun _ : Z => (a,(1 : ℝ))) := continuous_const
  have hev : Continuous (fun z : Z => NormedSpace.exp (H z) (a,(1 : ℝ))) :=
    he.clm_apply ha
  exact hev.fst

private theorem simultaneous_arrows_of_dense_action.{v,w,g}
    {Z : Type v} {A : Type w} [TopologicalSpace Z] [TopologicalSpace A]
    (Gauge : Type g) (arrow : Gauge → A → A → Prop)
    (act : Z → A → A) (hc : Continuous act)
    (hclosed : IsClosed {f : A → A | ∀ x y, ∃ u : Gauge, arrow u x (f x) ∧ arrow u y (f y)})
    (hcore : ∃ D : Set Z, Dense D ∧ ∀ z ∈ D, ∃ u : Gauge, ∀ x, arrow u x (act z x)) :
    ∀ z x y, ∃ u : Gauge, arrow u x (act z x) ∧ arrow u y (act z y) := by
  refine Exists.elim hcore ?_
  intro D hD
  let B := {f : A → A | ∀ x y, ∃ u : Gauge, arrow u x (f x) ∧ arrow u y (f y)}
  have hsub : D ⊆ act ⁻¹' B := by
    intro z hz
    refine Exists.elim (hD.2 z hz) ?_
    intro u hu
    exact fun x y => ⟨u,hu x,hu y⟩
  exact fun z => closure_minimal hsub (hclosed.preimage hc) (hD.1 z)

private theorem extend_original_action_preserving_weight.{v}
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (hGeom : S.GeometryConditions) (hM : Measured S)
    (A : Type) [TopologicalSpace A] (Z : Type v) [TopologicalSpace Z]
    (incl : A → S.Configuration) (hi : Continuous incl)
    (act : Z → A → A) (hc : Continuous act) (W : Prop)
    (hfull : W ∧ ∃ D : Set Z, Dense D ∧ ∀ z ∈ D, ∃ u : S.Gauge,
      ∀ x : A, weakArrow S u (incl x) (incl (act z x))) :
    W ∧ ∀ (z : Z) (x y : A), ∃ u : S.Gauge,
      weakArrow S u (incl x) (incl (act z x)) ∧ weakArrow S u (incl y) (incl (act z y)) := by
  have hclosed :=
    ((the_simultaneous_two_point_arrow_relation_is_closed_on_the_original_space
      S hGeom hM).2 A incl hi).1
  exact ⟨hfull.1, simultaneous_arrows_of_dense_action S.Gauge
    (fun u x y => weakArrow S u (incl x) (incl y)) act hc hclosed hfull.2⟩

theorem the_same_physical_exponential_has_two_simultaneous_arrows_at_every_high_input :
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
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let _TanMap := Model 4 →L[ℝ] Model 4;
  let _AdjMap := ad →L[ℝ] ad;
  S.GeometryConditions →
  Measured S →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
    let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
      (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
      let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
        ⟨x.val,by
          change x.val ∈ Native p k
          rw [← hX p k]
          exact x.property⟩;
      let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let s := S.order;
        let Ah := X 1 s;
        ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
              (ASDAdjoint.addToConnection E Aref β))
          (j : Tensor 0), SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
          (∀ p : P, ‖j p 0‖ = 1) → ∀ aH : Ah, Phys 1 s aH β →
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let cR : Tensor 0 := fun q => χ true q • j q;
  ∀ (_hcR : SmoothTensor ad cR)
    (dA : (X 0 (s+1) × ℝ) →L[ℝ] Ah)
    (bracket : (X 0 (s+1) × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
    (H : (X 0 (s+1) × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ))),
    (∀ (u : Core 0 (s+1)) (x : X 0 (s+1)), x.val = coreJet 0 (s+1) u →
      ∀ c : ℝ, let v := (fun p => S.weight p • u.val.val p) + c • cR;
        ∀ hv : SmoothTensor ad v, Phys 1 s (dA (x,c))
          (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q)) →
    (∀ (z : X 0 (s+1) × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
      Phys 0 (s+1) z.1 (x - z.2 • cR) → Phys 1 s a y →
      ∃ b : Tensor 1, Phys 1 s (bracket z a) b ∧
        ∀ (q : P) (v : Tan q), b q ![v] =
          originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v])) →
    (∀ z p, H z p = (bracket z p.1 - p.2 • dA z, 0)) →
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1);
    ∀ incl : Ah → S.Configuration, Continuous incl →
      (∀ (a : Ah) (t : Tensor 1), Phys 1 s a t → read (incl a) (β+t)) →
      let act := fun (ξ : X 0 (s+1) × ℝ) (a : Ah) => (NormedSpace.exp (H ξ) (a,1)).1;
      (∃ Mφ : Ah →L[ℝ] Ah, ∀ a : Ah, (fun q => (Mφ a).val.ofLp 0 q) =ᵐ[μ] fun q => S.weight q • a.val.ofLp 0 q) ∧
      ∀ (ξ : X 0 (s+1) × ℝ) (x y : Ah), ∃ u : S.Gauge,
        weakArrow S u (incl x) (incl (act ξ x)) ∧ weakArrow S u (incl y) (incl (act ξ y)) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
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
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ ad Tan TanMap AdjMap hGeom hM hRegular
    Tensor Jet Native Core coreJet X hX enc Phys s Ah β DA j hj hOrb hj0 aH haH
    endMap height domain R χ cR hcR dA bracket H hGrad hBracket hH read incl hi hIncl act
  let W : Prop := ∃ Mφ : Ah →L[ℝ] Ah, ∀ a : Ah,
    (fun q => (Mφ a).val.ofLp 0 q) =ᵐ[μ] fun q => S.weight q • a.val.ofLp 0 q
  have closedAh : IsClosed (X 1 s : Set (Jet 1 s)) := by
    rw [hX 1 s]
    exact isClosed_closure
  let _ : CompleteSpace Ah := closedAh.completeSpace_coe
  have hcont : Continuous act :=
    continuous_high_action (Z := X 0 (s+1) × ℝ) (A := Ah) H
  have hfull : W ∧ ∃ D : Set (X 0 (s+1) × ℝ), Dense D ∧
      ∀ ξ ∈ D, ∃ u : S.Gauge, ∀ a : Ah, weakArrow S u (incl a) (incl (act ξ a)) :=
    a_single_smooth_high_exponential_acts_simultaneously_at_every_original_point
      S hGeom hM hRegular X hX β DA j hj hOrb hj0 aH haH hcR dA bracket H
      hGrad hBracket hH incl hIncl
  exact extend_original_action_preserving_weight S hGeom hM Ah (X 0 (s+1) × ℝ)
    incl hi act hcont W hfull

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
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let _TanMap := Model 4 →L[ℝ] Model 4;
  let _AdjMap := ad →L[ℝ] ad;
  S.GeometryConditions →
  Measured S →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
    let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
      (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
      let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
        ⟨x.val,by
          change x.val ∈ Native p k
          rw [← hX p k]
          exact x.property⟩;
      let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let s := S.order;
        let Ah := X 1 s;
        ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
              (ASDAdjoint.addToConnection E Aref β))
          (j : Tensor 0), SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
          (∀ p : P, ‖j p 0‖ = 1) → ∀ aH : Ah, Phys 1 s aH β →
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let cR : Tensor 0 := fun q => χ true q • j q;
  ∀ (_hcR : SmoothTensor ad cR)
    (dA : (X 0 (s+1) × ℝ) →L[ℝ] Ah)
    (bracket : (X 0 (s+1) × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
    (H : (X 0 (s+1) × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ))),
    (∀ (u : Core 0 (s+1)) (x : X 0 (s+1)), x.val = coreJet 0 (s+1) u →
      ∀ c : ℝ, let v := (fun p => S.weight p • u.val.val p) + c • cR;
        ∀ hv : SmoothTensor ad v, Phys 1 s (dA (x,c))
          (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q)) →
    (∀ (z : X 0 (s+1) × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
      Phys 0 (s+1) z.1 (x - z.2 • cR) → Phys 1 s a y →
      ∃ b : Tensor 1, Phys 1 s (bracket z a) b ∧
        ∀ (q : P) (v : Tan q), b q ![v] =
          originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v])) →
    (∀ z p, H z p = (bracket z p.1 - p.2 • dA z, 0)) →
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1);
    ∀ incl : Ah → S.Configuration, Continuous incl →
      (∀ (a : Ah) (t : Tensor 1), Phys 1 s a t → read (incl a) (β+t)) →
      let act := fun (ξ : X 0 (s+1) × ℝ) (a : Ah) => (NormedSpace.exp (H ξ) (a,1)).1;
      (∃ Mφ : Ah →L[ℝ] Ah, ∀ a : Ah, (fun q => (Mφ a).val.ofLp 0 q) =ᵐ[μ] fun q => S.weight q • a.val.ofLp 0 q) ∧
      ∀ (ξ : X 0 (s+1) × ℝ) (x y : Ah), ∃ u : S.Gauge,
        weakArrow S u (incl x) (incl (act ξ x)) ∧ weakArrow S u (incl y) (incl (act ξ y)) := the_same_physical_exponential_has_two_simultaneous_arrows_at_every_high_input.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalExponentialHasTwoSimultaneousArrowsAtEveryHighInput
