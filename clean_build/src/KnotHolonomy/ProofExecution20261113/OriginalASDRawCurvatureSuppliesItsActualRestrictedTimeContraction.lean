import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures

noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace Pointwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRawCurvatureSuppliesItsActualRestrictedTimeContraction

universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2507 : Prop :=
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
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
  let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩;
    let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) a;
    let m := S.order;
    let A := X 1 (m-1);
    let Y := X 2 (m-2);
    let qForm (a : Tensor 1) (da : (q : P) → (Fin 2 → Tan q) → ASDAdjoint.Fiber E q)
        (q : P) (v w : Tan q) :=
      da q ![v,w] - da q ![w,v] +
        originalAdjointCommutator (E.Fiber q) (a q ![v]) (a q ![w]);
    ∃ (D : A →L[ℝ] Y) (Alt : Y →L[ℝ] Y) (B : A →L[ℝ] A →L[ℝ] Y) (CB : ℝ),
      let inc : A → Y := fun x => Alt (D x) + B x x;
      ‖D‖ ≤ 1 ∧ ‖Alt‖ ≤ 2 ∧ 0 ≤ CB ∧
      (∀ x y : A, ‖B x y‖ ≤ CB * ‖x‖ * ‖y‖) ∧ Continuous inc ∧
      (∀ x y : A, ‖inc x - inc y‖ ≤
        (2 + CB * (‖x‖ + ‖y‖)) * ‖x - y‖) ∧
      (∀ (x y : A) (a b : Tensor 1), Phys 1 (m-1) x a → Phys 1 (m-1) y b →
        ∃ c : Tensor 2, Phys 2 (m-2) (B x y) c ∧
          ∀ᵐ q ∂μ, ∀ v w : Tan q,
            c q ![v,w] = originalAdjointCommutator (E.Fiber q) (a q ![v]) (b q ![w])) ∧
      (∀ (a : Core 1 (m-1)) (x : A), x.val = coreJet 1 (m-1) a →
        ∃ c : Core 2 (m-2), (inc x).val = coreJet 2 (m-2) c ∧
          ∀ (q : P) (v w : Tan q),
            c.val.val q ![v,w] = qForm a.val.val
              (CovariantSobolev.jetAt ad g Dref.val a.val.val 1) q v w) ∧
      (∀ x : A, ∃ (a : Tensor 1) (da c : Tensor 2),
        Phys 1 (m-1) x a ∧ Phys 2 (m-2) (D x) da ∧
        CovariantWeakSobolev.WeakCovariantDerivative ad g Dref.val ASDDomains.coefficientBasis a da ∧
        Phys 2 (m-2) (inc x) c ∧
        (∀ (q : P) (v : Tan q), c q ![v,v] = 0) ∧
        ∀ᵐ q ∂μ, ∀ v w : Tan q, c q ![v,w] = qForm a (fun z directions => da z directions) q v w) ∧
      ∀ (C : Set P), MeasurableSet C →
        let μC := μ.restrict C
        let nC := ASDDomains.coefficientDimension
        let W := EuclideanSpace ℝ (Fin 3 × Fin nC)
        ∀ (tc : P → Fin 4 → ℝ) (sc : P → Fin 3 → Fin 4 → ℝ),
          (∀ i, Measurable (fun q => tc q i)) →
          (∀ j i, Measurable (fun q => sc q j i)) →
          (∀ q i, |tc q i| ≤ 1) →
          (∀ q j i, |sc q j i| ≤ 1) →
          let time := fun q => ∑ i : Fin 4, tc q i • CovariantSobolev.metricFrame g q i
          let space := fun q (j : Fin 3) => ∑ i : Fin 4, sc q j i • CovariantSobolev.metricFrame g q i
          ∃ (L : Y →L[ℝ] Lp W 2 μC) (C₁ : ℝ),
            0 ≤ C₁ ∧ ‖L‖ ≤ C₁ ∧
            (∀ y : Y, ∀ᵐ q ∂μC, ∀ j : Fin 3, ∀ α : Fin nC,
              L y q (j,α) =
                ∑ i : Fin 4, ∑ k : Fin 4, tc q i * sc q j k * (y.val.ofLp 0) q (![i,k],α)) ∧
            (∀ (y : Y) (c : Tensor 2), Phys 2 (m-2) y c →
              ∀ᵐ q ∂μC, ∀ j : Fin 3, ∀ α : Fin nC,
                L y q (j,α) =
                  CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
                    (c q ![time q,space q j]) α) ∧
            Continuous (fun x : A => L (inc x)) ∧
            (∀ x y : A, ‖L (inc x) - L (inc y)‖ ≤
               (C₁ * (2 + CB * (‖x‖ + ‖y‖))) * ‖x - y‖)

private abbrev CurvatureValue (r : ℕ) := EuclideanSpace ℝ ((Fin 2 → Fin 4) × Fin r)
private abbrev TimeContractionValue (r : ℕ) := EuclideanSpace ℝ (Fin 3 × Fin r)

/-- Extract one ordinary curvature entry and place it in the designated output slot. -/
private def contractionEntry {r : ℕ} (p : Fin 3 × Fin r) (i k : Fin 4) :
    CurvatureValue r →L[ℝ] TimeContractionValue r :=
  (PiLp.proj 2 (fun _ : (Fin 2 → Fin 4) × Fin r => ℝ) (![i,k],p.2)).smulRight
    (PiLp.single 2 p (1 : ℝ))

private theorem contractionEntry_norm {r : ℕ} (p : Fin 3 × Fin r) (i k : Fin 4) :
    ‖contractionEntry p i k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  change ‖z (![i,k],p.2) • (PiLp.single 2 p (1 : ℝ) : TimeContractionValue r)‖ ≤ 1 * ‖z‖
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, one_mul]
  exact PiLp.norm_apply_le z (![i,k],p.2)

/-- The finite coordinate matrix acts on the restricted measure and on the same zero slot. -/
private theorem measuredTimeContraction {M : Type*} [MeasurableSpace M]
    (μ : Measure M) (C : Set M) (r : ℕ)
    (tc : M → Fin 4 → ℝ) (sc : M → Fin 3 → Fin 4 → ℝ)
    (htc : ∀ i, Measurable (fun q => tc q i)) (hsc : ∀ j k, Measurable (fun q => sc q j k))
    (ht : ∀ q i, |tc q i| ≤ 1) (hs : ∀ q j k, |sc q j k| ≤ 1) :
    ∃ M₀ : Lp (CurvatureValue r) 2 μ →L[ℝ] Lp (TimeContractionValue r) 2 (μ.restrict C),
      ‖M₀‖ ≤ (48 : ℝ) * r ∧
      ∀ z, ∀ᵐ q ∂μ.restrict C, ∀ j : Fin 3, ∀ α : Fin r,
        M₀ z q (j,α) = ∑ i : Fin 4, ∑ k : Fin 4, tc q i * sc q j k * z q (![i,k],α) := by
  classical
  let μC := μ.restrict C
  let Z := CurvatureValue r
  let W := TimeContractionValue r
  let b : ℝ := (48 : ℝ) * r
  have hb : 0 ≤ b := by positivity
  let field (q : M) : Z →L[ℝ] W :=
    ∑ p : Fin 3 × Fin r, ∑ i : Fin 4, ∑ k : Fin 4, (tc q i * sc q p.1 k) • contractionEntry p i k
  have hfieldMeas : AEStronglyMeasurable field μC := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro p _
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    apply Finset.aestronglyMeasurable_fun_sum
    intro k _
    exact ((htc i).mul (hsc p.1 k)).aestronglyMeasurable.smul aestronglyMeasurable_const
  have hTerm (q : M) (p : Fin 3 × Fin r) (i k : Fin 4) :
      ‖(tc q i * sc q p.1 k) • contractionEntry p i k‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hWeight : |tc q i| * |sc q p.1 k| ≤ 1 := by
      simpa only [one_mul] using mul_le_mul (ht q i) (hs q p.1 k) (abs_nonneg _) zero_le_one
    simpa only [one_mul] using
      mul_le_mul hWeight (contractionEntry_norm p i k) (norm_nonneg _) zero_le_one
  have hFieldBound (q : M) : ‖field q‖ ≤ b := calc
    _ ≤ ∑ p : Fin 3 × Fin r, ∑ i : Fin 4, ∑ k : Fin 4, (1 : ℝ) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro p _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hTerm q p i k)
    _ = b := by simp [b, Fintype.card_prod]; ring
  have hFieldRead (q : M) (z : Z) (j : Fin 3) (α : Fin r) :
      field q z (j,α) = ∑ i : Fin 4, ∑ k : Fin 4, tc q i * sc q j k * z (![i,k],α) := by
    let read : W →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 × Fin r => ℝ) (j,α)
    have hReadW (w : W) : read w = w (j,α) := rfl
    have hReadZ (p : (Fin 2 → Fin 4) × Fin r) :
        (PiLp.proj 2 (fun _ : (Fin 2 → Fin 4) × Fin r => ℝ) p : Z →L[ℝ] ℝ) z = z p := rfl
    change read (field q z) = _
    simp only [field, sum_apply, smul_apply,
      map_sum, map_smul, contractionEntry, ContinuousLinearMap.smulRight_apply]
    simp only [hReadW, hReadZ, smul_eq_mul]
    rw [Finset.sum_eq_single (j,α)]
    · simp
    · intro p _ hp
      simp [Ne.symm hp]
    · simp
  let hfieldLp : MemLp field ∞ μC := memLp_top_of_bound hfieldMeas b (ae_of_all _ hFieldBound)
  let eval : (Z →L[ℝ] W) →L[ℝ] Z →L[ℝ] W := ContinuousLinearMap.id ℝ (Z →L[ℝ] W)
  let mulField : Lp Z 2 μC →L[ℝ] Lp W 2 μC := (eval.holderL μC ∞ 2 2) (hfieldLp.toLp field)
  have hMulRead (z : Lp Z 2 μC) :
      (fun q => mulField z q) =ᵐ[μC] fun q => field q (z q) := by
    filter_upwards [eval.coeFn_holder (r := 2) (hfieldLp.toLp field) z, hfieldLp.coeFn_toLp]
      with q h₁ h₂
    exact h₁.trans (congrArg (fun T : Z →L[ℝ] W => T (z q)) h₂)
  have hMulNorm : ‖mulField‖ ≤ b := by
    apply ContinuousLinearMap.opNorm_le_bound _ hb
    intro z
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hMulRead z] with q hq
    rw [hq]
    exact ((field q).le_opNorm (z q)).trans
      (mul_le_mul_of_nonneg_right (hFieldBound q) (norm_nonneg _))
  have hμC : μC ≤ (1 : ℝ≥0∞) • μ := by
    simpa only [one_smul] using (Measure.restrict_le_self : μC ≤ μ)
  let restrict : Lp Z 2 μ →L[ℝ] Lp Z 2 μC :=
    Lp.LpToLpOfMeasureLeSMul (p := 2) (by simp) hμC
  have hRestrictNorm : ‖restrict‖ ≤ 1 := by
    simpa using Lp.norm_LpToLpOfMeasureLeSMul_le (p := 2) (E := Z) (by simp) hμC
  refine ⟨mulField.comp restrict, ?_, ?_⟩
  · exact (mulField.opNorm_comp_le restrict).trans
      (by simpa only [mul_one] using mul_le_mul hMulNorm hRestrictNorm (norm_nonneg _) hb)
  · intro z
    filter_upwards [hMulRead (restrict z), Lp.coeFn_LpToLpOfMeasureLeSMul (p := 2) (by simp) hμC z]
      with q hMul hRestrict
    intro j α
    change mulField (restrict z) q (j,α) = _
    rw [hMul, hRestrict, hFieldRead]

/-- Expand the two slots of a curvature tensor against finite linear combinations. -/
private theorem contraction_two_slots {U V : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (f : MultilinearMap ℝ (fun _ : Fin 2 => U) V) (l : V →ₗ[ℝ] ℝ)
    (frame : Fin 4 → U) (t s : Fin 4 → ℝ) :
    l (f ![∑ i : Fin 4, t i • frame i, ∑ k : Fin 4, s k • frame k]) =
      ∑ i : Fin 4, ∑ k : Fin 4, t i * s k * l (f ![frame i,frame k]) := by
  let b : U →ₗ[ℝ] U →ₗ[ℝ] V :=
    ((MultilinearMap.ofSubsingletonₗ ℝ ℝ U V (0 : Fin 1)).symm.toLinearMap).comp f.curryLeft
  have hApply (v w : U) : b v w = f ![v,w] := by
    change f (Fin.cons v (fun _ : Fin 1 => w)) = f ![v,w]
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [← hApply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

open scoped MatrixOrder Matrix.Norms.L2Operator in
set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
theorem the_same_original_raw_curvature_supplies_its_actual_restricted_time_contraction :
    ExpectedWholeB2507.{u} := by
  classical
  intro K disk ν omega S G P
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
  intro E J g Aref Dref μ ad Tan hGeom Tensor Jet Native Core coreJet X hX enc Phys m A Y qForm
  obtain ⟨D, Alt, B, CB, hD, hAlt, hCB, hB, hCont, hDiff, hBracket, hCore, hWeak⟩ :=
    OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures.the_same_original_unweighted_connection_has_its_bounded_weak_curvature_increment.{u}
      S hGeom X hX
  refine ⟨D, Alt, B, CB, hD, hAlt, hCB, hB, hCont, hDiff, hBracket, hCore, hWeak, ?_⟩
  intro C _hC μC nC W tc sc htc hsc ht hs time space
  let Z := CurvatureValue nC
  let zeroJet : Jet 2 (m-2) →L[ℝ] Lp Z 2 μ :=
    PiLp.proj 2 (fun j : Fin (m-2+1) => Lp (CovariantSobolev.JetValue
      (n := 4) (r := nC) 2 j.val) 2 μ) 0
  obtain ⟨M₀, hM, hRead⟩ := measuredTimeContraction μ C nC tc sc htc hsc ht hs
  let L : Y →L[ℝ] Lp W 2 μC := M₀.comp (zeroJet.comp (X 2 (m-2)).subtypeL)
  let C₁ : ℝ := 48 * nC
  have hC₁ : 0 ≤ C₁ := by positivity
  have hL : ‖L‖ ≤ C₁ := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC₁
    intro y
    have hZ : ‖zeroJet y.val‖ ≤ ‖y‖ := by
      change ‖y.val.ofLp 0‖ ≤ ‖y.val‖
      exact PiLp.norm_apply_le y.val 0
    change ‖M₀ (zeroJet y.val)‖ ≤ C₁ * ‖y‖
    exact (M₀.le_opNorm _).trans (mul_le_mul hM hZ (norm_nonneg _) hC₁)
  have hReadZero (y : Y) : ∀ᵐ q ∂μC, ∀ j : Fin 3, ∀ α : Fin nC,
      L y q (j,α) = ∑ i : Fin 4, ∑ k : Fin 4,
        tc q i * sc q j k * (y.val.ofLp 0) q (![i,k],α) :=
    hRead (zeroJet y.val)
  refine ⟨L, C₁, hC₁, hL, hReadZero, ?_, L.continuous.comp hCont, ?_⟩
  · intro y c hc
    let coeff := ASDDomains.coefficientBasis
    have hPhysical : (fun q => CovariantWeakSobolev.weightedTensor ad g coeff (fun _ => 1) c q)
        =ᵐ[μ] fun q => (1 : ℝ) • y.val.ofLp 0 q := hc
    filter_upwards [hReadZero y, ae_restrict_of_ae (s := C) hPhysical] with q hReadq hPhysq
    intro j α
    let coeffLin : ASDAdjoint.Fiber E q →ₗ[ℝ] ℝ :=
      ∑ l : Fin nC, CFC.sqrt (CovariantSobolev.fiberGram ad (V := ASDAdjoint.Fiber E) coeff q) α l •
        (coeff.coord l).comp (CovariantSobolev.fiberCoordinates ad (V := ASDAdjoint.Fiber E) q).toLinearMap
    have hCoeff (v : ASDAdjoint.Fiber E q) :
        coeffLin v = CovariantSobolev.metricFiberCoefficient ad coeff q v α := by
      unfold coeffLin CovariantSobolev.metricFiberCoefficient
      rw [LinearMap.sum_apply]
      rfl
    have hSlot (i k : Fin 4) : (y.val.ofLp 0) q (![i,k],α) =
        CovariantSobolev.metricFiberCoefficient ad coeff q
          (c q ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q k]) α := by
      have h := congrArg (fun z : Z => z (![i,k],α)) hPhysq
      simp only [one_smul] at h
      rw [← h]
      change 1 * CovariantSobolev.metricFiberCoefficient ad coeff q
        (c q (fun l => CovariantSobolev.metricFrame g q ((![i,k] : Fin 2 → Fin 4) l))) α = _
      rw [one_mul]
      apply congrArg (fun v : Fin 2 → Tan q =>
        CovariantSobolev.metricFiberCoefficient ad coeff q (c q v) α)
      funext l
      fin_cases l <;> rfl
    calc
      L y q (j,α) = ∑ i : Fin 4, ∑ k : Fin 4, tc q i * sc q j k *
          coeffLin (c q ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q k]) := by
        rw [hReadq j α]
        simp_rw [hSlot, ← hCoeff]
      _ = coeffLin (c q ![time q,space q j]) :=
        (contraction_two_slots (c q).toMultilinearMap coeffLin
          (CovariantSobolev.metricFrame g q) (tc q) (sc q j)).symm
      _ = _ := hCoeff _
  · intro x y
    let inc : A → Y := fun z => Alt (D z) + B z z
    change ‖L (inc x) - L (inc y)‖ ≤ (C₁ * (2 + CB * (‖x‖ + ‖y‖))) * ‖x-y‖
    rw [← map_sub]
    calc
      _ ≤ ‖L‖ * ‖inc x - inc y‖ := L.le_opNorm _
      _ ≤ C₁ * ((2 + CB * (‖x‖ + ‖y‖)) * ‖x-y‖) :=
        mul_le_mul hL (hDiff x y) (norm_nonneg _) hC₁
      _ = _ := (mul_assoc _ _ _).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDRawCurvatureSuppliesItsActualRestrictedTimeContraction
