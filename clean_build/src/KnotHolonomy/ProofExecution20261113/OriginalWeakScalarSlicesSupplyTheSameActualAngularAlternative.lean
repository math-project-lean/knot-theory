import KnotHolonomy.ProofExecution20261113.OriginalActualSpatialCoulombSlicesHaveTheirSameAngularGap
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout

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
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualWeakSliceBorel
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakScalarSlicesSupplyTheSameActualAngularAlternative

universe u

private theorem liftNullToSlices {P X I : Type*} [MeasurableSpace P] [MeasurableSpace X]
    [MeasurableSpace I] (μ : Measure P) (m : Measure X) (l : Measure I)
    [SigmaFinite m] [SigmaFinite l] (s : Set P) (c : X × I → P)
    (hc : Measurable c) (hv : Measure.map c (m.prod l) = μ.restrict s)
    (B : P → Prop) (hB : ∀ᵐ p ∂μ.restrict s, B p) :
    ∀ᵐ t ∂l, ∀ᵐ x ∂m, B (c (x,t)) := by
  have h : ∀ᵐ z ∂m.prod l, B (c z) := ae_of_ae_map hc.aemeasurable (hv.symm ▸ hB)
  have h' : ∀ᵐ z ∂Measure.map (Prod.swap : I × X → X × I) (l.prod m), B (c z) := by
    rw [Measure.prod_swap]
    exact h
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable h')

private theorem actualL2Slices {P X I F : Type*} [MeasurableSpace P] [MeasurableSpace X]
    [MeasurableSpace I] [NormedAddCommGroup F] (μ : Measure P) (m : Measure X) (l : Measure I)
    [SigmaFinite m] [SigmaFinite l] (s : Set P) (c : X × I → P)
    (hc : Measurable c) (hv : Measure.map c (m.prod l) = μ.restrict s) (u : Lp F 2 μ) :
    ∀ᵐ t ∂l, MemLp (fun x => u (c (x,t))) 2 m := by
  have h : MemLp (fun z => u (c z)) 2 (m.prod l) :=
    ((show MemLp u 2 (Measure.map c (m.prod l)) from hv.symm ▸ (Lp.memLp u).restrict s).comp_of_map
      hc.aemeasurable)
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  filter_upwards [h.aestronglyMeasurable.prodMk_right, hi.prod_left_ae] with t ht hit
  exact (memLp_two_iff_integrable_sq_norm ht).mpr hit

private theorem errorMass {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (μ : Measure P) (u v : Lp F 2 μ) :
    (∫ p, ‖u p - v p‖ ^ 2 ∂μ) = ‖u - v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with p hp
  simp only [hp,real_inner_self_eq_norm_sq,Pi.sub_apply]

private theorem twoErrorsOnOneSequence {P X I F G : Type*} [MeasurableSpace P] [MeasurableSpace X]
    [MeasurableSpace I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (μ : Measure P) (m : Measure X) (l : Measure I) [SigmaFinite m] [SigmaFinite l]
    (s : Set P) (c : X × I → P) (hc : Measurable c)
    (hv : Measure.map c (m.prod l) = μ.restrict s)
    (f : ℕ → Lp F 2 μ) (g : ℕ → Lp G 2 μ) (u : Lp F 2 μ) (v : Lp G 2 μ)
    (hf : Tendsto f atTop (𝓝 u)) (hg : Tendsto g atTop (𝓝 v)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ t ∂l,
      Tendsto (fun n => ∫ x, ‖u (c (x,t)) - f (r n) (c (x,t))‖ ^ 2 +
        ‖v (c (x,t)) - g (r n) (c (x,t))‖ ^ 2 ∂m) atTop (𝓝 0) := by
  let err := fun (n : ℕ) (p : P) => ‖u p - f n p‖ ^ 2 + ‖v p - g n p‖ ^ 2
  have ha (n : ℕ) : Integrable (fun p => ‖u p - f n p‖ ^ 2) μ := by
    have h := (Lp.memLp u).sub (Lp.memLp (f n))
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hb (n : ℕ) : Integrable (fun p => ‖v p - g n p‖ ^ 2) μ := by
    have h := (Lp.memLp v).sub (Lp.memLp (g n))
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hi (n : ℕ) : Integrable (err n) μ := (ha n).add (hb n)
  have hr (n : ℕ) : Integrable (err n) (Measure.map c (m.prod l)) := by
    rw [hv]
    exact (hi n).integrableOn
  have hp (n : ℕ) : Integrable (fun z => err n (c z)) (m.prod l) :=
    (integrable_map_measure (hr n).aestronglyMeasurable hc.aemeasurable).mp (hr n)
  let E := fun (n : ℕ) (t : I) => ∫ x, err n (c (x,t)) ∂m
  have hE (n : ℕ) : Integrable (E n) l := (hp n).integral_prod_right
  have hnonneg (n : ℕ) (t : I) : 0 ≤ E n t := integral_nonneg fun x =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  let L := fun n => (hE n).toL1 (E n)
  have hub (n : ℕ) : ‖L n‖ ≤ ‖u - f n‖ ^ 2 + ‖v - g n‖ ^ 2 := by
    rw [← errorMass μ u (f n),← errorMass μ v (g n),← integral_add (ha n) (hb n)]
    change ‖(hE n).toL1 (E n)‖ ≤ ∫ p, err n p ∂μ
    rw [L1.norm_of_fun_eq_integral_norm]
    simp_rw [Real.norm_of_nonneg (hnonneg n _)]
    have heq : (∫ p in s, err n p ∂μ) = ∫ t, E n t ∂l := by
      rw [← hv,integral_map hc.aemeasurable (hr n).aestronglyMeasurable,
        integral_prod_symm (fun z => err n (c z)) (hp n)]
    rw [← heq]
    exact setIntegral_le_integral (hi n) (Eventually.of_forall fun p =>
      add_nonneg (sq_nonneg _) (sq_nonneg _))
  have ht : Tendsto L atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := ((tendsto_const_nhds (x := u)).sub hf).norm.pow 2
    have h2 := ((tendsto_const_nhds (x := v)).sub hg).norm.pow 2
    exact squeeze_zero (fun n => norm_nonneg _) hub (by simpa using h1.add h2)
  obtain ⟨r,hstrict,hr⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hval : ∀ᵐ t ∂l, ∀ n, L n t = E n t :=
    ae_all_iff.mpr fun n => (hE n).coeFn_toL1
  refine ⟨r,hstrict,?_⟩
  filter_upwards [hr,hval,Lp.coeFn_zero ℝ 1 l] with t hh hj hz
  change (0 : Lp ℝ 1 l) t = 0 at hz
  rw [hz] at hh
  exact hh.congr' (Eventually.of_forall fun n => hj (r n))


private theorem sumSquarePrice {Z : Type*} [NormedAddCommGroup Z]
    (x y : Z) {r : ℝ} (hr : 0 < r) :
    ‖x + y‖ ^ 2 ≤ (1+r)*‖x‖^2 + (1+r⁻¹)*‖y‖^2 := by
  refine le_trans (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr
    (norm_add_le x y)) ?_
  apply (mul_le_mul_iff_right₀ hr).mp
  have he : r * ((1+r)*‖x‖^2 + (1+r⁻¹)*‖y‖^2) =
      r * (‖x‖+‖y‖)^2 + (r * ‖x‖ - ‖y‖)^2 := by
    field_simp
    ring
  rw [he]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem oneWeakSlice {X F G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
    (m : Measure X) [IsFiniteMeasure m] (K : ℝ) (hK : 0 ≤ K)
    (u j : X → F) (g : X → G) (d : ℝ)
    (v : ℕ → X → F) (r : ℕ → X → G)
    (hu : MemLp u 2 m) (hg : MemLp g 2 m)
    (hv : ∀ n, MemLp (v n) 2 m) (hr : ∀ n, MemLp (r n) 2 m)
    (hj : ∀ x, ‖j x‖ = 1)
    (hi : Integrable (fun x => inner ℝ (u x - d • j x) (j x)) m)
    (hz : (∫ x, inner ℝ (u x - d • j x) (j x) ∂m) = 0)
    (hs : ∀ n, ∃ b : ℝ, Integrable (fun x => ‖v n x - b • j x‖ ^ 2) m ∧
      (∫ x, ‖v n x - b • j x‖ ^ 2 ∂m) ≤ K * (∫ x, ‖r n x‖ ^ 2 ∂m))
    (he : Tendsto (fun n => ∫ x, ‖u x - v n x‖^2 + ‖g x - r n x‖^2 ∂m) atTop (𝓝 0)) :
    Integrable (fun x => ‖u x - d • j x‖^2) m ∧
    (∫ x, ‖u x - d • j x‖^2 ∂m) ≤ K * (∫ x, ‖g x‖^2 ∂m) := by
  let η := fun x => u x - d • j x
  let w := fun x => inner ℝ (η x) (j x)
  let E := fun (n : ℕ) (x : X) => ‖u x - v n x‖^2 + ‖g x - r n x‖^2
  have ht : Integrable (fun x => ‖η x‖^2) m := by
    have iu := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
    refine ((iu.sub (hi.const_mul (2*d))).sub (integrable_const (d^2))).congr ?_
    refine Eventually.of_forall fun x => ?_
    change ‖u x‖ ^ 2 - 2*d*inner ℝ (u x - d • j x) (j x) - d^2 = ‖u x - d • j x‖^2
    rw [norm_sub_sq_real,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      real_inner_smul_right,norm_smul,hj,Real.norm_eq_abs,mul_one,sq_abs]
    ring
  refine ⟨ht,?_⟩
  change (∫ x, ‖η x‖^2 ∂m) ≤ _
  change (∫ x, w x ∂m) = 0 at hz
  change Integrable w m at hi
  let Y := ∫ x, ‖g x‖^2 ∂m
  let Z := ∫ x, ‖η x‖^2 ∂m
  have gy := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have step (a : ℝ) (ha : 0 < a) : Z ≤ (1+a)*(K*((1+a)*Y)) := by
    let A := 1 + a
    let B := 1 + a⁻¹
    have hA : 0 ≤ A := by unfold A; positivity
    have hB : 0 ≤ B := by unfold B; positivity
    have hbound (n : ℕ) : Z ≤ A*(K*(A*Y+B*(∫ x, E n x ∂m))) + B*(∫ x, E n x ∂m) := by
      obtain ⟨b,ib,hb⟩ := hs n
      have fu := hu.sub (hv n)
      have fg := hg.sub (hr n)
      have ie : Integrable (E n) m :=
        ((memLp_two_iff_integrable_sq_norm fu.aestronglyMeasurable).mp fu).add
          ((memLp_two_iff_integrable_sq_norm fg.aestronglyMeasurable).mp fg)
      have rg : (∫ x, ‖r n x‖^2 ∂m) ≤ A*Y+B*(∫ x, E n x ∂m) := by
        have cmp := integral_mono ((memLp_two_iff_integrable_sq_norm (hr n).aestronglyMeasurable).mp (hr n))
          ((gy.const_mul A).add (ie.const_mul B)) (fun x => by
            have bnd := sumSquarePrice (g x) (-(g x - r n x)) ha
            rw [← sub_eq_add_neg,sub_sub_cancel,norm_neg] at bnd
            exact bnd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_left (sq_nonneg _)) hB)))
        rw [integral_add' (gy.const_mul A) (ie.const_mul B),integral_const_mul,integral_const_mul] at cmp
        exact cmp
      have bound (x : X) : ‖η x‖^2 ≤ A * ‖v n x - b • j x‖^2 +
          B * E n x + 2*(b-d)*w x := by
        have eq : v n x - b • j x + (u x - v n x) = η x - (b-d) • j x := by
          dsimp [η]
          rw [sub_smul]
          abel
        have bnd := sumSquarePrice (v n x - b • j x) (u x - v n x) ha
        rw [eq,norm_sub_sq_real (η x),real_inner_smul_right] at bnd
        have err : ‖u x - v n x‖^2 ≤ E n x := le_add_of_nonneg_right (sq_nonneg _)
        have bnd' : ‖η x‖^2 - 2*((b-d)*w x) + ‖(b-d) • j x‖^2 ≤
            A * ‖v n x - b • j x‖^2 + B * E n x :=
          bnd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left err hB))
        linarith only [bnd',sq_nonneg ‖(b-d) • j x‖]
      have cmp := integral_mono ht
        (((ib.const_mul A).add (ie.const_mul B)).add (hi.const_mul (2*(b-d)))) bound
      rw [integral_add' ((ib.const_mul A).add (ie.const_mul B)) (hi.const_mul _),
        integral_add' (ib.const_mul A) (ie.const_mul B),integral_const_mul,integral_const_mul,
        integral_const_mul,hz,mul_zero,add_zero] at cmp
      exact cmp.trans (add_le_add (mul_le_mul_of_nonneg_left
        (hb.trans (mul_le_mul_of_nonneg_left rg hK)) hA) le_rfl)
    change Tendsto (fun n => ∫ x, E n x ∂m) atTop (𝓝 0) at he
    have lim := ((tendsto_const_nhds (x := A*Y)).add (he.const_mul B)).const_mul K
    have pass := le_of_tendsto_of_tendsto tendsto_const_nhds
      ((lim.const_mul A).add (he.const_mul B)) (Eventually.of_forall hbound)
    simpa only [mul_zero,add_zero] using pass
  have l : Tendsto (fun a : ℝ => (1+a)*(K*((1+a)*Y))) (𝓝[>] 0) (𝓝 (K*Y)) := by
    have c : Continuous (fun a : ℝ => (1+a)*(K*((1+a)*Y))) := by fun_prop
    simpa using (c.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  exact le_of_tendsto_of_tendsto tendsto_const_nhds l (mem_of_superset self_mem_nhdsWithin
    (fun a ha => step a ha))


private theorem rescaleOnSlice {X Z F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : Measure X) (K w : ℝ) (hw : 0 < w)
    (u j v : X → Z) (f g : X → F)
    (hf : MemLp f 2 m) (he : ∀ᵐ x ∂m, u x = w • v x ∧ f x = w • g x)
    (hs : MemLp g 2 m → ∃ a : ℝ, Integrable (fun x => ‖v x - a • j x‖ ^ 2) m ∧
      (∫ x, ‖v x - a • j x‖ ^ 2 ∂m) ≤ K * (∫ x, ‖g x‖ ^ 2 ∂m)) :
    ∃ b : ℝ, Integrable (fun x => ‖u x - b • j x‖ ^ 2) m ∧
      (∫ x, ‖u x - b • j x‖ ^ 2 ∂m) ≤ K * (∫ x, ‖f x‖ ^ 2 ∂m) := by
  have hg : MemLp g 2 m := by
    refine (hf.const_smul w⁻¹).ae_eq ?_
    filter_upwards [he] with x hx
    change w⁻¹ • f x = g x
    rw [hx.2,inv_smul_smul₀ hw.ne']
  obtain ⟨a,ha,hb⟩ := hs hg
  have hl : (fun x => ‖u x - (w*a) • j x‖ ^ 2) =ᵐ[m]
      (fun x => w^2 * ‖v x - a • j x‖ ^ 2) := by
    filter_upwards [he] with x hx
    rw [hx.1,mul_smul,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hr : (fun x => ‖f x‖ ^ 2) =ᵐ[m] (fun x => w^2 * ‖g x‖ ^ 2) := by
    filter_upwards [he] with x hx
    rw [hx.2,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  refine ⟨w*a,(ha.const_mul _).congr hl.symm,?_⟩
  rw [integral_congr_ae hl,integral_congr_ae hr,integral_const_mul,integral_const_mul,
    mul_left_comm K]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

theorem the_same_actual_weak_scalar_candidate_satisfies_both_physical_slice_bounds :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S.boundary e).val omega β R) →
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let Base := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => Base e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∃ C : ℝ, 0 < C ∧
  ∀ (Y : Submodule ℝ (Jet 0)),
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A) (j : T),
    CovariantSobolev.SmoothTensor ad j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let H := KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule
    E J S.atlas g μ Aref Dref 0 1;
  let Core₁ := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 1;
  let jet₁ := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 1;
  let GradF := EuclideanSpace ℝ (Fin (4 * ASDDomains.coefficientDimension));
  let grad := fun (V : T) (p : P) =>
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) V 1 p);
  let reads := fun (Dp Dm : H →L[ℝ] Lp GradF 2 μ) =>
    ∀ (a : Core₁) (v : H), v.val = jet₁ a → ∀ᵐ p : P ∂μ,
      Dp v p = (φ p)⁻¹ • grad (fun q => φ q • a.val.val q) p ∧
      Dm v p = φ p • grad (fun q => (φ q)⁻¹ • a.val.val q) p;
  let time := fun p : P => height p.val;
  ∀ τ : ℝ, 5 ≤ τ →
  let βr := fun (p : P) => CFCMetricReadout.originalTensorReadout (V := Adj) ad g p b (β p);
  ∀ b₀ : ℝ, 0 ≤ b₀ → C * (2 * b₀) ≤ 1 / 2 →
    (∀ e, ∀ᵐ p : P ∂μ.restrict (R e), τ < time p → ‖βr p‖ ^ 2 ≤ b₀ ^ 2) →
  let axis : Bool → P → Z := fun (e : Bool) (p : P) => (φ p * χ e p) • coef j p;
  let center := fun (h : H) (a : Bool → ℝ) (p : P) =>
    (show Z from h.val.ofLp 0 p) - (a false / (baseVol false).real Set.univ) • axis false p -
      (a true / (baseVol true).real Set.univ) • axis true p;
  let projection := fun (v : P → Z) (p : P) =>
    inner ℝ ((φ p)⁻¹ • v p) (coef j p);
  let Candidate := fun (Dp Dm : H →L[ℝ] Lp GradF 2 μ) (y : Y) (h : H)
      (cyl : ∀ e : Bool, Cyl e ≃ₜ (R e : Set P)) (a : Bool → ℝ) =>
    zeroY y = h.val.ofLp 0 ∧ reads Dp Dm ∧
    (∀ v : H, inner ℝ (Dp v) (Dm h) = 0) ∧
    (∀ e (p : Cyl e), ((cyl e p).val : P).val =
      endMap e (p.1.val,⟨p.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
    (∀ e (p : Cyl e), time (cyl e p).val = p.2.val) ∧
    (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) = μ.restrict (R e)) ∧
    (∀ e, ∀ᵐ t : Time ∂timeVol, τ < t.val →
      Integrable (fun x : Base e => projection (h.val.ofLp 0) (cyl e (x,t)).val) (baseVol e) ∧
      (∫ x : Base e, projection (h.val.ofLp 0) (cyl e (x,t)).val ∂baseVol e) = a e ∧
      Integrable (fun x : Base e => projection (center h a) (cyl e (x,t)).val) (baseVol e) ∧
      (∫ x : Base e, projection (center h a) (cyl e (x,t)).val ∂baseVol e) = 0);
  let Slices := fun (Dm : H →L[ℝ] Lp GradF 2 μ) (h : H)
      (cyl : ∀ e : Bool, Cyl e ≃ₜ (R e : Set P)) (a : Bool → ℝ) =>
    ∀ e, ∀ᵐ t : Time ∂timeVol, τ < t.val →
      Integrable (fun x : Base e => ‖center h a (cyl e (x,t)).val‖ ^ 2) (baseVol e) ∧
      Integrable (fun x : Base e => ‖Dm h (cyl e (x,t)).val‖ ^ 2) (baseVol e) ∧
      (∫ x : Base e, ‖center h a (cyl e (x,t)).val‖ ^ 2 ∂baseVol e) ≤
        4 * C ^ 2 * (∫ x : Base e, ‖Dm h (cyl e (x,t)).val‖ ^ 2 ∂baseVol e);
  ∀ (Dp Dm : H →L[ℝ] Lp GradF 2 μ) (y : Y) (h : H)
      (cyl : ∀ e : Bool, Cyl e ≃ₜ (R e : Set P)) (a : Bool → ℝ),
    Candidate Dp Dm y h cyl a → Slices Dm h cyl a
:= by
  classical
  intro K disk ν omega S ell z₀ hν he ho hu hflat hcollar G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Aref Dref b ad hS Adj Tan AdjMap TanMap hAdj hTan μ Z
  intro timeSet Time Base Cyl baseVol timeVol cylVol
  intro endMap height domain R χ T coef φ Native Jet hWeight
  letI : BorelSpace P := ⟨rfl⟩
  obtain ⟨C,hC,hSpatial⟩ :=
    OriginalActualSpatialCoulombSlicesHaveTheirSameAngularGap.the_actual_spatial_coulomb_slices_have_the_same_angular_gap
      S ell z₀ hν he ho hu hflat hcollar hS hWeight
  refine ⟨C,hC,?_⟩
  intro Y zeroY β A DA j hj hj0 hCom H Core₁ jet₁ GradF grad reads time τ h5 βr b₀ hb₀ hbC htail
  intro axis center projection Candidate Slices Dp Dm y h cyl a hcand
  obtain ⟨_,hr,_,hc,hTime,hVol,hmean⟩ := hcand
  obtain ⟨region,readTime,p₀,hU,hDisj,hopen,hread,htEq,hTimeM,_,hp₀,_,_,_,_,hbox,Kb,hKb,hband⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hS
  have hH : (H : Set (Jet 1)) = Native 1 :=
    KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule_carrier
      E J S.atlas g μ Aref Dref 0 1
  have hstr :=
    (OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs.the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights
      S hS).1
  have hdense :=
    OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets.the_actual_scalar_domain_has_dense_ambient_compact_cores_with_every_physical_jet_bounded
      S hS hAdj hTan region readTime (fun _ => True) hopen hDisj hread htEq
      (fun e => (hTimeM e).1) (fun e => ⟨p₀ e,(hp₀ e).1⟩) hstr hWeight 1 H hH
  have hUR : region = R := funext hU
  rw [hUR] at hDisj
  have hfinite (e : Bool) : IsFiniteMeasure (baseVol e) := by
    have hb' := hband e 0
    have eq := hbox e 3 4 (by norm_num) (by norm_num)
    norm_num [Real.volume_Icc] at hb' eq
    exact ⟨lt_of_le_of_lt (eq ▸ hb') hKb⟩
  have hTimeMap : Measure.map (Subtype.val : Time → ℝ) timeVol = volume.restrict timeSet :=
    map_comap_subtype_coe measurableSet_Ioi volume
  letI : SigmaFinite timeVol :=
    SigmaFinite.of_map timeVol measurable_subtype_coe.aemeasurable (by rw [hTimeMap]; infer_instance)
  let F : H →L[ℝ] Jet 1 := H.subtypeL
  let Z0 : H →L[ℝ] Lp Z 2 μ := originalJetComponent μ F (0 : Fin 2)
  have hzero (x : H) (d : Core₁) (hx : x.val = jet₁ d) :
      ∀ᵐ p : P ∂μ, Z0 x p = coef d.val.val p := by
    let J₀ := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) d.val.val 0
    have hJet : (fun p : P => originalJetComponent μ F (0 : Fin 2) x p) =ᵐ[μ] J₀ := by
      rw [originalJetComponent_value]
      change (fun q : P => x.val.ofLp (0 : Fin 2) q) =ᵐ[μ] _
      rw [hx]
      exact (show MemLp J₀ 2 μ from d.val.property.2 (0 : Fin 2)).coeFn_toLp
    filter_upwards [hJet] with q hq
    refine hq.trans ?_
    change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) d.val.val 0 q = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref d.val.val]
    apply PiLp.ext
    intro i
    exact one_mul _
  have hNormCoef (p : P) (x : (Tan p) [×0]→L[ℝ] Adj p) :
      ‖CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b x‖ = ‖x 0‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    refine (CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj) ad g p b
      (CFCMetricReadout.originalMetricONB g p) x).trans ?_
    letI : Unique (Fin 0 → Fin 4) := ⟨⟨fun i => Fin.elim0 i⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun v : Fin 0 → Tan p => ‖x v‖ ^ 2) (Subsingleton.elim _ _)
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp (hdense h)
  intro e
  letI : IsFiniteMeasure (baseVol e) := hfinite e
  let c : Cyl e → P := fun u => (cyl e u).val
  have hcont : Continuous c := continuous_subtype_val.comp (cyl e).continuous
  have hβ := liftNullToSlices μ (baseVol e) timeVol (R e) c hcont.measurable (hVol e)
    (fun p => τ < time p → ‖βr p‖ ^ 2 ≤ b₀ ^ 2) (htail e)
  have htest (n : ℕ) : ∀ᵐ t : Time ∂timeVol, ∃ (d : Core₁) (L : ℝ),
      (∀ p : P, p.val ∉ originalCompletionCompactBody disk L → d.val.val p = 0) ∧
      ∀ᵐ x : Base e ∂baseVol e, Z0 (z n) (c (x,t)) = coef d.val.val (c (x,t)) ∧
        Dm (z n) (c (x,t)) =
          φ (c (x,t)) • grad (fun q => (φ q)⁻¹ • d.val.val q) (c (x,t)) := by
    obtain ⟨d,L,hz',hs,_⟩ := hz n
    have hi : ∀ᵐ p : P ∂μ, Z0 (z n) p = coef d.val.val p ∧
        Dm (z n) p = φ p • grad (fun q => (φ q)⁻¹ • d.val.val q) p :=
      (hzero (z n) d hz').and ((hr d (z n) hz').mono fun _ hq => hq.2)
    filter_upwards [liftNullToSlices μ (baseVol e) timeVol (R e) c hcont.measurable
      (hVol e) _ (ae_restrict_of_ae hi)] with t hdt
    exact ⟨d,L,hs,hdt⟩
  have hzs (n : ℕ) := actualL2Slices μ (baseVol e) timeVol (R e) c hcont.measurable (hVol e) (Z0 (z n))
  have hgs (n : ℕ) := actualL2Slices μ (baseVol e) timeVol (R e) c hcont.measurable (hVol e) (Dm (z n))
  obtain ⟨r,_,herror⟩ := twoErrorsOnOneSequence μ (baseVol e) timeVol (R e) c
    hcont.measurable (hVol e) (fun n => Z0 (z n)) (fun n => Dm (z n)) (Z0 h) (Dm h)
    ((Z0.continuous.tendsto h).comp hlim) ((Dm.continuous.tendsto h).comp hlim)
  filter_upwards [hmean e, hβ, herror, ae_all_iff.mpr htest, ae_all_iff.mpr hzs,
    ae_all_iff.mpr hgs, actualL2Slices μ (baseVol e) timeVol (R e) c hcont.measurable (hVol e) (Z0 h),
    actualL2Slices μ (baseVol e) timeVol (R e) c hcont.measurable (hVol e) (Dm h)]
    with t hmean' hβ' herr hread' hz' hg' hu' hv'
  intro ht
  let tm : Completion.PositiveTime := ⟨t.val, lt_trans (by norm_num : (0 : ℝ) < 1) t.property⟩
  obtain ⟨hp,Z₃,J₃,hφ,_,_,_,_,_,hcore⟩ := hSpatial β DA j hj hj0 hCom e tm t.property
  let q : Base e → P := fun x => ASDGeometry.endPoint G e (x.val,tm) (hp x)
  have hq (x : Base e) : c (x,t) = q x := Subtype.ext (hc e (x,t))
  let w := Real.exp (-S.delta e * tm.val)
  have hw : 0 < w := Real.exp_pos _
  have hwc (x : Base e) : φ (c (x,t)) = w := (congrArg φ (hq x)).trans (hφ x)
  have hβt : ∀ᵐ x ∂baseVol e, ‖βr (q x)‖ ^ 2 ≤ b₀ ^ 2 := by
    filter_upwards [hβ'] with x hx
    rw [← hq]
    exact hx (ht.trans_eq (hTime e (x,t)).symm)
  let U := fun x => Z0 h (c (x,t))
  let V := fun x => Dm h (c (x,t))
  let J₀ : Base e → Z := fun x => coef j (c (x,t))
  let d := a e / (baseVol e).real Set.univ * w
  have hcenter (x : Base e) : center h a (c (x,t)) = U x - d • J₀ x := by
    have hp' : c (x,t) ∈ R e := (cyl e (x,t)).property
    have hχ : χ e (c (x,t)) = 1 := by
      dsimp only [χ]
      rw [if_pos hp']
      apply Real.smoothTransition.one_of_one_le
      have hh : height (c (x,t)).val = t.val := hTime e (x,t)
      linarith
    have off (i : Bool) (hn : c (x,t) ∉ R i) : axis i (c (x,t)) = 0 := by
      dsimp only [axis,χ]
      rw [if_neg hn,mul_zero,zero_smul]
    have onEnd : axis e (c (x,t)) = w • J₀ x := by
      dsimp only [axis]
      rw [hχ,mul_one,hwc]
    change U x - (a false / (baseVol false).real Set.univ) • axis false (c (x,t)) -
      (a true / (baseVol true).real Set.univ) • axis true (c (x,t)) = _
    dsimp only [d]
    rw [mul_smul,← onEnd]
    cases e
    · rw [off true (Set.disjoint_left.mp hDisj hp'),smul_zero,sub_zero]
    · rw [off false (Set.disjoint_left.mp hDisj.symm hp'),smul_zero,sub_zero]
  have hpair : (fun x => inner ℝ (U x - d • J₀ x) (J₀ x)) =
      fun x => w * projection (center h a) (c (x,t)) := by
    funext x
    dsimp only [projection]
    rw [hcenter,hwc,real_inner_smul_left,mul_inv_cancel_left₀ hw.ne']
  obtain ⟨_,_,him,hzm⟩ := hmean' ht
  have hi : Integrable (fun x => inner ℝ (U x - d • J₀ x) (J₀ x)) (baseVol e) := by
    rw [hpair]
    exact him.const_mul w
  have hm : (∫ x, inner ℝ (U x - d • J₀ x) (J₀ x) ∂baseVol e) = 0 := by
    rw [hpair,integral_const_mul]
    exact (congrArg (w * ·) hzm).trans (mul_zero _)
  have hs (n : ℕ) : ∃ b' : ℝ,
      Integrable (fun x => ‖Z0 (z (r n)) (c (x,t)) - b' • J₀ x‖ ^ 2) (baseVol e) ∧
      (∫ x, ‖Z0 (z (r n)) (c (x,t)) - b' • J₀ x‖ ^ 2 ∂baseVol e) ≤
        4 * C ^ 2 * (∫ x, ‖Dm (z (r n)) (c (x,t))‖ ^ 2 ∂baseVol e) := by
    obtain ⟨aₙ,L,hout,hreads⟩ := hread' (r n)
    let W : T := fun p => (φ p)⁻¹ • aₙ.val.val p
    obtain ⟨ζ,_,_,_,_,_,_,hzeta⟩ := hcore aₙ L hout
    refine rescaleOnSlice (baseVol e) (4 * C ^ 2) w hw _ J₀ (fun x => coef W (q x))
      _ (fun x => grad W (q x)) (hg' (r n)) ?_ ?_
    · filter_upwards [hreads] with x hx
      constructor
      · rw [hx.1,hq]
        change coef aₙ.val.val (q x) = w • coef W (q x)
        dsimp only [coef,W]
        rw [map_smul, show φ (q x) = w from hφ x, smul_inv_smul₀ hw.ne']
      · rw [hx.2,hwc,hq]
    · intro hg
      obtain ⟨hi',_,_,_,hb'⟩ := hzeta b₀ hb₀ hbC hβt hg
      have hjq : J₀ = fun x => coef j (q x) := funext fun x => congrArg (coef j) (hq x)
      rw [hjq]
      exact ⟨_,hi',hb'⟩
  have hj' (x : Base e) : ‖J₀ x‖ = 1 := (hNormCoef _ _).trans (hj0 _)
  have fin := oneWeakSlice (baseVol e) (4 * C ^ 2) (by positivity) U J₀ V d
    (fun n x => Z0 (z (r n)) (c (x,t))) (fun n x => Dm (z (r n)) (c (x,t)))
    hu' hv' (fun n => hz' (r n)) (fun n => hg' (r n)) hj' hi hm hs herr
  change Integrable (fun x => ‖center h a (c (x,t))‖^2) (baseVol e) ∧
    Integrable (fun x => ‖V x‖^2) (baseVol e) ∧
    (∫ x, ‖center h a (c (x,t))‖^2 ∂baseVol e) ≤
      4 * C ^ 2 * (∫ x, ‖V x‖^2 ∂baseVol e)
  simp_rw [hcenter]
  exact ⟨fin.1,(memLp_two_iff_integrable_sq_norm hv'.aestronglyMeasurable).mp hv',fin.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalWeakScalarSlicesSupplyTheSameActualAngularAlternative

end

attribute [local instance high] actualWeakSliceBorel
