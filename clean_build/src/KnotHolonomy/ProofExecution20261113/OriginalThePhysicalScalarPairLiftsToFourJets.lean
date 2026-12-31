import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRealizationIdentifiesItsNativeCore
import KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
import KnotHolonomy.ProofExecution20261113.OriginalFirstNativeSplitAndProductSupplyTheFourBracketSteps
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDActualNativeReferenceGradientAndCodifferential
open OriginalASDSmoothPhysicalRealizationIdentifiesItsNativeCore
open Module KnotHolonomy.Dots.Development.GaugeGeometry
open scoped MeasureTheory _root_.Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal NNReal Matrix
open private smooth_native_first_and_codiff from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
open private first_connection from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 450000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalScalarPairLiftsToFourJets

universe u

private theorem pair_lift.{v,w,z,y} {E : Type v} {F : Type w} {A : Type z} {B : Type y}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (P : F →L[ℝ] A) (D : F →L[ℝ] B)
    (p : E →L[ℝ] A) (d : E →L[ℝ] B)
    (hNorm : ∀ y, ‖y‖ ≤ ‖P y‖ + ‖D y‖)
    (hDense : Dense {x | ∃ y, P y = p x ∧ D y = d x}) :
    ∃ j : E →L[ℝ] F, (∀ x, P (j x) = p x) ∧ (∀ x, D (j x) = d x) := by
  let R := P.prod D
  let T := p.prod d
  have hR : AntilipschitzWith 2 R := by
    apply R.antilipschitz_of_bound
    intro y
    refine (hNorm y).trans ?_
    change ‖(R y).1‖ + ‖(R y).2‖ ≤ (↑(2:ℝ≥0) : ℝ) * ‖R y‖
    rw [NNReal.coe_ofNat,two_mul]
    exact add_le_add (norm_fst_le (R y)) (norm_snd_le (R y))
  have hC : IsClosed (Set.range R) := hR.isClosed_range R.uniformContinuous
  have hmem (x : E) : T x ∈ R.range := by
    change x ∈ T ⁻¹' Set.range R
    refine closure_minimal ?_ (hC.preimage T.continuous) (hDense x)
    rintro z ⟨y,hp,hd⟩
    exact ⟨y,Prod.ext hp hd⟩
  let U := T.codRestrict R.range hmem
  let e := R.equivRange hR.injective hC
  let j := e.symm.toContinuousLinearMap.comp U
  have hj (x : E) : R (j x) = T x := congrArg Subtype.val (e.apply_symm_apply (U x))
  exact ⟨j,fun x => congrArg Prod.fst (hj x),fun x => congrArg Prod.snd (hj x)⟩

private theorem measured_weight.{v,w}
    {P : Type v} {A : Type w} [MeasurableSpace P] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (μ : Measure P) (φ : P → ℝ) (hφ : Measurable φ) (hB : ∀ q, 0 < φ q ∧ φ q ≤ 1) :
    ∃ m : Lp A 2 μ →L[ℝ] Lp A 2 μ,
      ∀ x, ∀ᵐ q ∂μ, m x q = φ q • x q := by
  have hLp : MemLp φ ∞ μ := memLp_top_of_bound hφ.aestronglyMeasurable 1
    (Eventually.of_forall (fun q => by
      rw [Real.norm_of_nonneg (hB q).1.le]
      exact (hB q).2))
  let _ : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let M : ℝ →L[ℝ] A →L[ℝ] A := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨M.holderL μ ∞ 2 2 (hLp.toLp φ),?_⟩
  intro x
  filter_upwards [M.coeFn_holder (r := 2) (hLp.toLp φ) x,hLp.coeFn_toLp] with q hq hc
  change M.holder 2 (hLp.toLp φ) x q = _
  change M.holder 2 (hLp.toLp φ) x q = M (hLp.toLp φ q) (x q) at hq
  change hLp.toLp φ q = φ q at hc
  rw [hq,hc]
  rfl


private theorem scalar_pair_suffices :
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
  S.GeometryConditions →
  let X := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t;
  let First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  let val := fun (p : ℕ) (t : Tensor p) (j : ℕ) =>
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) t j;
  ∀ D : X 0 4 →L[ℝ] X 1 3,
    (∀ (a : Core 0 4) (x : X 0 4), x.val = jet 0 4 a →
      ∃ b : Core 1 3, b.val.val = First 0 a.val.val a.val.property.1 ∧
        (D x).val = jet 1 3 b) →
  ∀ (f : Tensor 0) (hf : CovariantSobolev.SmoothTensor ad f),
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 f →
  ∀ (x : Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0) 2 μ) (y : X 1 3),
    val 0 f 0 =ᵐ[μ] ⇑x → Phys 1 3 y (First 0 f hf) →
      ∃ u : X 0 4, u.val 0 = x ∧ D u = y := by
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
  intro E J g Aref Dref μ ad hGeom X Core jet Tensor enc Phys First val D hD
    f hf ho x y hx hy
  obtain ⟨hs,hso,hgrad⟩ := (smooth_native_first_and_codiff S hGeom).1 0 f hf
  obtain ⟨v,hv,hc⟩ :=
    the_same_smooth_physical_realization_identifies_the_actual_native_core S hGeom 1 3
      (enc 1 3 y) (First 0 f hf) hs (hso ho) hy
  have hm (i : Fin 5) : MemLp (val 0 f i.val) 2 μ := by
    cases i using Fin.cases with
    | zero => exact (memLp_congr_ae hx).mpr (Lp.memLp x)
    | succ j =>
      have ht : MemLp (val 1 (First 0 f hf) j.val) 2 μ := by
        rw [← hv]
        exact v.val.property.2 j
      have hgradj := hgrad j.val
      fin_cases j
      all_goals
        refine MemLp.ae_eq ?_ ht
        refine ae_of_all μ fun q => ?_
        apply PiLp.ext
        intro i
        exact hgradj q i
  let u : Core 0 4 := ⟨⟨f,hf,hm⟩,ho⟩
  let w : X 0 4 := ⟨jet 0 4 u,by
    change jet 0 4 u ∈ (X 0 4 : Set (ASDDomains.JetSpace μ 0 4))
    have hX : (X 0 4 : Set (ASDDomains.JetSpace μ 0 4)) = closure (Set.range (jet 0 4)) :=
      AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ Aref Dref 0 4
    rw [hX]
    exact subset_closure (mem_range_self u)⟩
  refine ⟨w,?_,?_⟩
  · have hread : (fun q => w.val 0 q) =ᵐ[μ] val 0 f 0 := (u.val.property.2 0).coeFn_toLp
    exact Lp.ext (hread.trans hx)
  · obtain ⟨b,hb,he⟩ := hD u w rfl
    have hu : b = v := Subtype.ext (Subtype.ext (hb.trans hv.symm))
    rw [hu] at he
    exact Subtype.ext (he.trans (congrArg Subtype.val hc))

theorem scalar_weight_gradient :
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
  S.GeometryConditions →
  let X : (p k : ℕ) → Submodule ℝ (ASDDomains.JetSpace μ p k) := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet (p k : ℕ) : Core p k → ASDDomains.JetSpace μ p k := ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys (p k : ℕ) (x : X p k) (t : Tensor p) : Prop :=
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let First (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) : Tensor (p+1) :=
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  let Br := fun q : P => originalAdjointCommutator (E.Fiber q);
  let φ : P → ℝ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
      (ASDAdjoint.addToConnection E Aref β))
    (aH : X 1 4), WPhys 1 4 aH β →
  let FirstA (t : Tensor 0) (h : CovariantSobolev.SmoothTensor ad t) : Tensor 1 :=
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val t h q;
  ∀ (ι : X 1 4 →L[ℝ] X 1 3)
    (d : X 0 5 →L[ℝ] X 1 4) (K : X 0 5 →L[ℝ] X 1 4 →L[ℝ] X 1 4),
    (∀ a : X 1 4, ∀ᵐ q : P ∂μ, (ι a : X 1 3).val.ofLp (0 : Fin 4) q = φ q • a.val.ofLp (0 : Fin 5) q) →
    (∀ (u : Core 0 5) (x : X 0 5), x.val = jet 0 5 u →
      let f : Tensor 0 := fun q : P => φ q • u.val.val q;
      ∀ hf : CovariantSobolev.SmoothTensor ad f, WPhys 1 4 (d x : X 1 4) (FirstA f hf)) →
    (∀ (x : X 0 5) (a : X 1 4) (f : Tensor 0) (v : Tensor 1),
      WPhys 0 5 x f → WPhys 1 4 a v →
      ∃ t : Tensor 1, WPhys 1 4 (K x a : X 1 4) t ∧
        ∀ (q : P) (w : Tan q), t q (![w] : Fin 1 → Tan q) = Br q (f q (0 : Fin 0 → Tan q)) (v q (![w] : Fin 1 → Tan q))) →
  ∀ D : X 0 4 →L[ℝ] X 1 3,
    (∀ (a : Core 0 4) (x : X 0 4), x.val = jet 0 4 a →
      ∃ b : Core 1 3, b.val.val = First 0 a.val.val a.val.property.1 ∧
        (D x : X 1 3).val = jet 1 3 b) →
    (∀ f : X 0 4, ‖f‖ ≤ ‖f.val.ofLp (0 : Fin 5)‖ + ‖(D f : X 1 3)‖) →
  ∃ j : X 0 5 →L[ℝ] X 0 4,
    (∀ x : X 0 5, ∀ᵐ q : P ∂μ, (j x : X 0 4).val.ofLp (0 : Fin 5) q = φ q • x.val.ofLp (0 : Fin 6) q) ∧
    (∀ x : X 0 5, D (j x) = ι ((d x : X 1 4) + (K x aH : X 1 4))) := by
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
  intro E J g Aref Dref μ ad Tan hGeom X Core jet Tensor enc WPhys First
    Br φ hReg β DA aH hβ FirstA ι d K hι hd hK D hD hNorm
  let Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t
  have hLift :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hReg
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hLift.2.1
  have hWeight : ∀ q, 0 < φ q ∧ φ q ≤ 1 := hLift.2.2.1
  have hOrb : ASDDomains.OrbifoldScalar E S.atlas φ := by
    intro w
    obtain ⟨v,hv,hr,he,_⟩ := hLift.2.2.2 w
    exact ⟨v,hv,hr,he⟩
  let _ : BorelSpace P := ⟨rfl⟩
  let coord (p j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j
  let proj (p k : ℕ) (j : Fin (k+1)) : X p k →L[ℝ] Lp (coord p j.val) 2 μ :=
    (PiLp.proj 2 (fun i : Fin (k+1) => Lp (coord p i.val) 2 μ) j).domRestrict (X p k)
  let Z := coord 0 0
  let zero (k : ℕ) : X 0 k →L[ℝ] Lp Z 2 μ := proj 0 k 0
  obtain ⟨m,hm⟩ := measured_weight (A := Z) μ φ hφ.continuous.measurable hWeight
  let P₀ := m.comp (zero 5)
  let Y := ι.comp (d + K.flip aH)
  let b := ASDDomains.coefficientBasis
  let jread {p : ℕ} (a : Tensor p) :=
    CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) a
  let reads (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p) ad g q b
  have cfc_read {p : ℕ} (t : Tensor p) (q : P) :
      jread t q = reads p q (t q) := by
    apply PiLp.ext
    intro i
    simp [jread,reads,CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value]
  have zero_read {p : ℕ} (t : Tensor p) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) t 0 q = jread t q := by
    apply PiLp.ext
    intro i
    simp only [jread,CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,one_mul]
    change CovariantSobolev.metricFiberCoefficient ad b q
      (t q (fun j => FiberBundle.extend (Model 4) (CovariantSobolev.metricFrame g q (i.1 j)) q)) i.2 =
      CovariantSobolev.metricFiberCoefficient ad b q
      (t q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2
    simp only [FiberBundle.extend_apply_self]
  have hX (p k : ℕ) :
      (X p k : Set (ASDDomains.JetSpace μ p k)) = closure (Set.range (jet p k)) :=
    AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ Aref Dref p k
  let _ : CompleteSpace (X 0 4) :=
    (show IsClosed (X 0 4 : Set (ASDDomains.JetSpace μ 0 4)) from by rw [hX]; exact isClosed_closure).completeSpace_coe
  let _ : CompleteSpace (X 1 3) :=
    (show IsClosed (X 1 3 : Set (ASDDomains.JetSpace μ 1 3)) from by rw [hX]; exact isClosed_closure).completeSpace_coe
  have hDense : Dense {x | ∃ u, zero 4 u = P₀ x ∧ D u = Y x} := by
    intro x
    apply closure_subtype.mpr
    have hx : x.val ∈ closure (Set.range (jet 0 5)) := by
      rw [← hX]
      exact x.property
    refine closure_mono ?_ hx
    rintro _ ⟨a,rfl⟩
    let z : X 0 5 := ⟨jet 0 5 a,by
      change jet 0 5 a ∈ (X 0 5 : Set (ASDDomains.JetSpace μ 0 5))
      rw [hX]
      exact subset_closure (mem_range_self a)⟩
    refine ⟨z,?_,rfl⟩
    let f : Tensor 0 := fun q => φ q • a.val.val q
    have hf : CovariantSobolev.SmoothTensor ad f :=
      original_smooth_scalar_mul_tensor E J _ hφ 0 _ a.val.property.1
    have ho : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 f :=
      original_orbifold_scalar_mul_tensor E S.atlas _ hOrb 0 _ a.property
    have hplain : WPhys 0 5 z f := by
      change jread f =ᵐ[μ] fun q => φ q • z.val 0 q
      have h0 : (fun q => z.val 0 q) =ᵐ[μ]
          CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) a.val.val 0 :=
        (a.val.property.2 0).coeFn_toLp
      filter_upwards [h0] with q hq
      change z.val 0 q = CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) a.val.val 0 q at hq
      change jread f q = φ q • z.val 0 q
      rw [hq,zero_read,cfc_read,cfc_read]
      exact map_smul (reads 0 q) (φ q) (a.val.val q)
    have hP : CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) f 0 =ᵐ[μ] ⇑(P₀ z) := by
      have hr := hplain
      change jread f =ᵐ[μ] fun q => φ q • z.val 0 q at hr
      have hmz : ⇑(P₀ z) =ᵐ[μ] (fun q => φ q • z.val 0 q) := hm (zero 5 z)
      have hz : CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) f 0 =ᵐ[μ] jread f :=
        ae_of_all μ (zero_read f)
      exact hz.trans (hr.trans hmz.symm)
    let F := FirstA f hf
    let g₁ := First 0 f hf
    have hF : WPhys 1 4 (d z) F := hd a z rfl hf
    obtain ⟨t,ht,hbr⟩ := hK z aH f β hplain hβ
    have swap (q : P) (u v : ASDAdjoint.Fiber E q) : Br q u v = -Br q v u := by
      apply Subtype.ext
      change (ASDAdjoint.AdjointFiber.toEnd _ u).comp (ASDAdjoint.AdjointFiber.toEnd _ v) -
        (ASDAdjoint.AdjointFiber.toEnd _ v).comp (ASDAdjoint.AdjointFiber.toEnd _ u) =
        -((ASDAdjoint.AdjointFiber.toEnd _ v).comp (ASDAdjoint.AdjointFiber.toEnd _ u) -
          (ASDAdjoint.AdjointFiber.toEnd _ u).comp (ASDAdjoint.AdjointFiber.toEnd _ v))
      rw [neg_sub]
    have hFirst : F + t = g₁ := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      have h := first_connection S β DA f hf q v
      have hc : (fun _ : Fin 1 => v 0) = v := by
        funext i
        rw [Subsingleton.elim i 0]
      change F q v = g₁ q v + Br q (β q (fun _ : Fin 1 => v 0)) (f q (fun i => v i.succ)) at h
      rw [hc,show (fun i : Fin 0 => v i.succ) = 0 from Subsingleton.elim _ _] at h
      have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
      change F q v + t q v = g₁ q v
      rw [h,hv,hbr,swap q (f q 0) (β q ![v 0])]
      abel
    have hY : Phys 1 3 (Y z) g₁ := by
      change jread g₁ =ᵐ[μ] fun q => (1:ℝ) • (Y z).val 0 q
      change jread F =ᵐ[μ] fun q => φ q • (d z).val 0 q at hF
      change jread t =ᵐ[μ] fun q => φ q • (K z aH).val 0 q at ht
      filter_upwards [hF,ht,hι (d z + K z aH),Lp.coeFn_add ((d z).val 0) ((K z aH).val 0)]
        with q hq hq' eq eq'
      change jread F q = φ q • (d z).val 0 q at hq
      change jread t q = φ q • (K z aH).val 0 q at hq'
      change jread g₁ q = (1:ℝ) • (ι (d z+K z aH)).val 0 q
      change (ι (d z + K z aH)).val 0 q = φ q • (d z + K z aH).val 0 q at eq
      rw [one_smul,eq]
      change jread g₁ q = φ q • ((d z).val 0 + (K z aH).val 0) q
      change ((d z).val 0 + (K z aH).val 0) q = (d z).val 0 q + (K z aH).val 0 q at eq'
      rw [eq']
      rw [smul_add,← hq,← hq',← hFirst,cfc_read,cfc_read,cfc_read]
      exact map_add (reads 1 q) (F q) (t q)
    exact scalar_pair_suffices S hGeom D hD f hf ho (P₀ z) (Y z) hP hY
  obtain ⟨j,hj,hjD⟩ := pair_lift (zero 4) D P₀ Y hNorm hDense
  refine ⟨j,?_,hjD⟩
  intro x
  change ∀ᵐ q ∂μ, zero 4 (j x) q = φ q • x.val 0 q
  rw [hj]
  exact hm (zero 5 x)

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
  S.GeometryConditions →
  let X : (p k : ℕ) → Submodule ℝ (ASDDomains.JetSpace μ p k) := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet (p k : ℕ) : Core p k → ASDDomains.JetSpace μ p k := ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys (p k : ℕ) (x : X p k) (t : Tensor p) : Prop :=
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let First (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) : Tensor (p+1) :=
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  let Br := fun q : P => originalAdjointCommutator (E.Fiber q);
  let φ : P → ℝ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
      (ASDAdjoint.addToConnection E Aref β))
    (aH : X 1 4), WPhys 1 4 aH β →
  let FirstA (t : Tensor 0) (h : CovariantSobolev.SmoothTensor ad t) : Tensor 1 :=
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val t h q;
  ∀ (ι : X 1 4 →L[ℝ] X 1 3)
    (d : X 0 5 →L[ℝ] X 1 4) (K : X 0 5 →L[ℝ] X 1 4 →L[ℝ] X 1 4),
    (∀ a : X 1 4, ∀ᵐ q : P ∂μ, (ι a : X 1 3).val.ofLp (0 : Fin 4) q = φ q • a.val.ofLp (0 : Fin 5) q) →
    (∀ (u : Core 0 5) (x : X 0 5), x.val = jet 0 5 u →
      let f : Tensor 0 := fun q : P => φ q • u.val.val q;
      ∀ hf : CovariantSobolev.SmoothTensor ad f, WPhys 1 4 (d x : X 1 4) (FirstA f hf)) →
    (∀ (x : X 0 5) (a : X 1 4) (f : Tensor 0) (v : Tensor 1),
      WPhys 0 5 x f → WPhys 1 4 a v →
      ∃ t : Tensor 1, WPhys 1 4 (K x a : X 1 4) t ∧
        ∀ (q : P) (w : Tan q), t q (![w] : Fin 1 → Tan q) = Br q (f q (0 : Fin 0 → Tan q)) (v q (![w] : Fin 1 → Tan q))) →
  ∀ D : X 0 4 →L[ℝ] X 1 3,
    (∀ (a : Core 0 4) (x : X 0 4), x.val = jet 0 4 a →
      ∃ b : Core 1 3, b.val.val = First 0 a.val.val a.val.property.1 ∧
        (D x : X 1 3).val = jet 1 3 b) →
    (∀ f : X 0 4, ‖f‖ ≤ ‖f.val.ofLp (0 : Fin 5)‖ + ‖(D f : X 1 3)‖) →
  ∃ j : X 0 5 →L[ℝ] X 0 4,
    (∀ x : X 0 5, ∀ᵐ q : P ∂μ, (j x : X 0 4).val.ofLp (0 : Fin 5) q = φ q • x.val.ofLp (0 : Fin 6) q) ∧
    (∀ x : X 0 5, D (j x) = ι ((d x : X 1 4) + (K x aH : X 1 4))) := scalar_weight_gradient.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalScalarPairLiftsToFourJets
