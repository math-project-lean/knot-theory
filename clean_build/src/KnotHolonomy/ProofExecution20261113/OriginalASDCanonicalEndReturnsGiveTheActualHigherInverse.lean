import KnotHolonomy.ProofExecution20261113.OriginalASDLiteralHigherOperatorAndEndEnergiesAssembleTheSameInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherExtendedScalarActionHasTheSameLiteralLowOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCartanHighColumnHasItsSameTwoStripEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedReferenceCartanShellEntersEveryActualHighNativeDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDSameHigherCartanDifferenceHasItsActualLocalStripEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDActualCompactEndWindowsHaveAnOrbifoldPartition
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndWindowsUseOnlyThreeBaseCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 360000
set_option linter.style.haveILetI false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCanonicalEndReturnsGiveTheActualHigherInverse

universe u

open private l2_norm_squared from
  KnotHolonomy.ProofExecution20261113.OriginalASDSameHigherCartanDifferenceHasItsActualLocalStripEnergy

-- The norm of a literal restricted slot is the energy of that same representative.
private theorem restricted_slot_energy {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ : Measure P} (A : Set P) (x : Lp F 2 μ) (v : Lp F 2 (μ.restrict A))
    (hv : (fun q : P => v q) =ᵐ[μ.restrict A] fun q => x q) :
    (∫ q in A, ‖x q‖ ^ 2 ∂μ) = ‖v‖ ^ 2 := by
  refine (integral_congr_ae (hv.symm.mono fun q hq => congrArg (fun u : F => ‖u‖ ^ 2) hq)).trans ?_
  exact (l2_norm_squared v).symm

private theorem slot_energy_mono {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    {μ : Measure P} {A B : Set P} (hAB : A ⊆ B) (v : Lp F 2 μ) :
    (∫ q in A, ‖v q‖ ^ 2 ∂μ) ≤ ∫ q in B, ‖v q‖ ^ 2 ∂μ := by
  have hi : Integrable (fun q => ‖v q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  exact integral_mono_measure (Measure.restrict_mono hAB le_rfl)
    (Eventually.of_forall fun _ => sq_nonneg _) (hi.mono_measure Measure.restrict_le_self)

private theorem slot_energy_of_sub_add {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    {μ : Measure P} (A : Set P) (y r d : Lp F 2 μ) :
    (∫ q in A, ‖(y - (r + d)) q‖ ^ 2 ∂μ) ≤
      3 * ((∫ q in A, ‖y q‖ ^ 2 ∂μ) + (∫ q in A, ‖r q‖ ^ 2 ∂μ) + ∫ q in A, ‖d q‖ ^ 2 ∂μ) := by
  let ν := μ.restrict A
  have hi (v : Lp F 2 μ) : Integrable (fun q => ‖v q‖ ^ 2) ν :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)).mono_measure
      Measure.restrict_le_self
  have hInt : Integrable (fun q => 3 * (‖y q‖ ^ 2 + ‖r q‖ ^ 2 + ‖d q‖ ^ 2)) ν :=
    (((hi y).add (hi r)).add (hi d)).const_mul 3
  have hPoint : ∀ᵐ q ∂ν, ‖(y - (r + d)) q‖ ^ 2 ≤ 3 * (‖y q‖ ^ 2 + ‖r q‖ ^ 2 + ‖d q‖ ^ 2) := by
    filter_upwards [ae_mono Measure.restrict_le_self (Lp.coeFn_sub y (r + d)),
      ae_mono Measure.restrict_le_self (Lp.coeFn_add r d)] with q hsub hadd
    change (y - (r + d)) q = y q - (r + d) q at hsub
    change (r + d) q = r q + d q at hadd
    rw [hsub, hadd]
    have hn : ‖y q - (r q + d q)‖ ≤ ‖y q‖ + ‖r q‖ + ‖d q‖ := by
      calc
        _ ≤ ‖y q‖ + ‖r q + d q‖ := norm_sub_le _ _
        _ ≤ ‖y q‖ + (‖r q‖ + ‖d q‖) := add_le_add le_rfl (norm_add_le _ _)
        _ = _ := (add_assoc _ _ _).symm
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    nlinarith [sq_nonneg (‖y q‖ - ‖r q‖), sq_nonneg (‖y q‖ - ‖d q‖), sq_nonneg (‖r q‖ - ‖d q‖)]
  calc
    _ ≤ ∫ q, 3 * (‖y q‖ ^ 2 + ‖r q‖ ^ 2 + ‖d q‖ ^ 2) ∂ν :=
      integral_mono_ae (hi _) hInt hPoint
    _ = _ := by
      rw [integral_const_mul]
      have hSplit := integral_add ((hi y).add (hi r)) (hi d)
      have hSplit' := integral_add (hi y) (hi r)
      exact congrArg (fun a : ℝ => 3 * a)
        (hSplit.trans (congrArg (fun a : ℝ => a + ∫ q, ‖d q‖ ^ 2 ∂ν) hSplit'))

private theorem corrected_slot_energy_bound {x y a shell c Dref Ddiff small : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hShell : 0 ≤ shell)
    (hRef : 0 < Dref) (hDiff : 0 < Ddiff)
    (hSmall : small ≤ 3 * (y + Dref * c ^ 2 * shell + Ddiff * c ^ 2 * a)) :
    x + small ≤ (3 * (1 + Dref + Ddiff)) * (y + x + c ^ 2 * (a + shell)) := by
  let B := 3 * (1 + Dref + Ddiff)
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hB3 : 3 ≤ B := by dsimp [B]; linarith
  have hBR : 3 * Dref ≤ B := by dsimp [B]; linarith
  have hBD : 3 * Ddiff ≤ B := by dsimp [B]; linarith
  have he₁ := mul_le_mul_of_nonneg_right hB1 hx
  have he₂ := mul_le_mul_of_nonneg_right hB3 hy
  have he₃ := mul_le_mul_of_nonneg_right hBR (mul_nonneg (sq_nonneg c) hShell)
  have he₄ := mul_le_mul_of_nonneg_right hBD (mul_nonneg (sq_nonneg c) ha)
  calc
    x + small ≤ x + 3 * (y + Dref * c ^ 2 * shell + Ddiff * c ^ 2 * a) :=
      add_le_add le_rfl hSmall
    _ = 1*x + 3*y + (3*Dref)*(c^2*shell) + (3*Ddiff)*(c^2*a) := by ring
    _ ≤ B*x + B*y + B*(c^2*shell) + B*(c^2*a) :=
      add_le_add (add_le_add (add_le_add he₁ he₂) he₃) he₄
    _ = _ := by change _ = B * (y + x + c^2*(a+shell)); ring

-- A finite sum of native jets retains the same zeroth partition and support of each slot.
private theorem finite_window_zero_read
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : ℕ} (read : X →L[ℝ] Lp F 2 μ) (v : Fin N → X) (z : P → F)
    (γ : Fin N → P → ℝ) (a : P → ℝ) (hsum : ∀ q, ∑ i, γ i q = a q)
    (hRead : ∀ i, (fun q => read (v i) q) =ᵐ[μ] fun q => γ i q • z q) :
    (fun q => read (∑ i, v i) q) =ᵐ[μ] fun q => a q • z q := by
  classical
  rw [map_sum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => read (v i)), ae_all_iff.mpr hRead]
    with q hSum hq
  calc
    (∑ i, read (v i)) q = ∑ i, read (v i) q := by simpa using hSum
    _ = ∑ i, γ i q • z q := Finset.sum_congr rfl fun i _ => hq i
    _ = a q • z q := by rw [← Finset.sum_smul, hsum q]

private theorem finite_window_slot_support
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : ℕ} (read : X →L[ℝ] Lp F 2 μ) (v : Fin N → X) (A : Set P)
    (hRead : ∀ i, ∀ᵐ q ∂μ, q ∉ A → read (v i) q = 0) :
    ∀ᵐ q ∂μ, q ∉ A → read (∑ i, v i) q = 0 := by
  classical
  rw [map_sum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => read (v i)), ae_all_iff.mpr hRead]
    with q hSum hq hOff
  calc
    (∑ i, read (v i)) q = ∑ i, read (v i) q := by simpa using hSum
    _ = 0 := Finset.sum_eq_zero fun i _ => hq i hOff

private theorem finite_window_squared_norm {X : Type*} [SeminormedAddCommGroup X]
    {N : ℕ} (v : Fin N → X) : ‖∑ i, v i‖ ^ 2 ≤ (N : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
  have hNorm := norm_sum_le Finset.univ v
  exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans
    (by simpa [nsmul_eq_mul] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N => (1 : ℝ)) (fun i => ‖v i‖)))

theorem the_same_original_canonical_end_windows_and_corrected_forcing_give_the_higher_inverse :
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
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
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
  let preferredAdj := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt ad Adj a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  0 < ν → S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    (∀ e q, readTime e q = actualCompletedHeight disk q.val) →
    (∀ e, Continuous (readTime e)) →
    (∀ e, ∃ z : cyl, off e z) →
    (∀ (e : Bool) (m : ℕ),
      let Am := em e '' {z : cyl | z.2.val ∈ Icc ((3 / 2 : ℝ)+m) (3+m)};
      let Bm := em e '' {z : cyl | z.2.val ∈ Ioo ((5 / 4 : ℝ)+m) (13/4+m)};
      IsCompact Am ∧ IsOpen Bm ∧ Am ⊆ Bm) →
    ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ region false then Real.smoothTransition (readTime false q-2) else 0;
      let cR : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • ζ q;
      let Δref := scalarNativeDeltaCore E S.adjoint g S.reference.val.val Dref;
      let J := S.adjoint;
      let μ := S.measure;
      let Aref := S.reference.val.val;
      let b := ASDDomains.coefficientBasis;
      let Tensor := ASDAdjoint.CovariantTensor E;
      let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
      let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
      let Sob := fun p k : ℕ => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k;
      let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
      let jet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
      let phys := fun (p k : ℕ) (a : Sob p k) (u : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight a u;
      let scalar := fun (u : Tensor 0) (q : P) => S.weight q • u q;
      let invScale := fun (u : Tensor 0) (q : P) => (S.weight q)⁻¹ • u q;
      let coeff := fun (u : Tensor 0) (j : ℕ) =>
        CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) u j;
      let s := S.order;
      let k := s+1;
      let h := s-1;
      ∀ (h2 : 2 ≤ k) (q₀ : P) (model : ASDAdjoint.ModelIdentification)
        (XA : Submodule ℝ (Jet 1 s)) (hXA : (XA : Set (Jet 1 s)) = Native 1 s),
        4 ≤ s →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
        ∀ (aH : XA) (aNorm : Tensor 1),
          CovariantSobolev.SmoothTensor ad aNorm →
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s (fun _ => 1)
            ⟨aH.val,by
              change aH.val ∈ Native 1 s
              rw [← hXA]
              exact aH.property⟩ aNorm →
          let aRef : Tensor 1 := fun q : P => S.weight q • aNorm q;
          phys 1 s ⟨aH.val,by
            change aH.val ∈ Native 1 s
            rw [← hXA]
            exact aH.property⟩ aRef →
          CovariantSobolev.SmoothTensor ad aRef →
          let Ac := ASDAdjoint.addToConnection E Aref aRef;
          ∀ DA : ASDAdjoint.NativeAdjointConnection E J Ac,
          let ΔA := scalarNativeDeltaCore E J g Ac DA;
          ∀ (X : (j : ℕ) → Submodule ℝ (Jet 0 j)),
            ∀ (hX : ∀ j, (X j : Set (Jet 0 j)) = Native 0 j),
            ∀ (loX : X k →L[ℝ] X 2) (loY : X h →L[ℝ] X 0),
              (∀ x (i : Fin 3), (loX x).val.ofLp i =
                x.val.ofLp (Fin.castLE (Nat.succ_le_succ h2) i)) →
              (∀ y, (loY y).val.ofLp 0 = y.val.ofLp 0) →
              ∀ (encY : X 0 ≃ₜ Sob 0 0) (readY : X 0 → Tensor 0),
                (∀ y, (encY y).val = y.val) → (∀ y, phys 0 0 (encY y) (readY y)) →
                (∀ y z (c : ℝ), readY (y+c•z) = readY y+c•readY z) →
                ∀ (Nref L₀ : X 2 →L[ℝ] X 0)
                  (gRef gR : ℝ →L[ℝ] X 0) (Rlow : WithLp 2 (X 2 × ℝ) ≃L[ℝ] X 0),
                  (∀ (u : Core 0 2) (x : X 2), x.val = jet 0 2 u →
                    ∃ out : Core 0 0, out.val.val = invScale (Δref (scalar u.val.val)) ∧ (Nref x).val = jet 0 0 out) →
                  (∀ (u : Core 0 2) (x : X 2), x.val = jet 0 2 u →
                    ∀ᵐ q ∂μ, readY (L₀ x) q 0 = ΔA (scalar u.val.val) q 0) →
                  (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gRef c) q 0 = Δref (c • cR) q 0) →
                  (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gR c) q 0 = ΔA (c • cR) q 0) →
                  (∀ d : WithLp 2 (X 2 × ℝ), Rlow d = L₀ (WithLp.ofLp d).1 + gR (WithLp.ofLp d).2) →
                  let M := Completion.Ambient disk;
                  let Am := fun e m => em e '' {z : cyl | z.2.val ∈ Icc ((3/2 : ℝ)+m) (3+m)};
                  let Bm := fun e m => em e '' {z : cyl | z.2.val ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)};
                  let strip := fun e m => {q : P | q ∈ region e ∧ readTime e q ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)};
                  let small := fun e m => {q : P | q ∈ region e ∧ readTime e q ∈ Ioo ((23/16 : ℝ)+m) (49/16+m)};
                  let tail := fun e m => {q : P | q ∈ region e ∧ 1+(m : ℝ) < readTime e q};
                  let mode := fun m : ℕ => if m = 0 then (0 : Fin 3) else if m = 1 then 1 else 2;
                  let b := fun (m : ℕ) (t : ℝ) => Real.smoothTransition (2 * ((t-m)-3/2)) -
                    Real.smoothTransition (2 * ((t-(m+1 : ℕ))-3/2));
                  let cut := fun t : ℝ => Real.sin ((Real.pi/2) * Real.smoothTransition (t-2));
                  let base := fun (j : Fin 3) (t : ℝ) => (cut (t+j.val))^2 * b 0 t;
                  let SmoothLift := fun (χ : M → ℝ) =>
                    ∀ s : Completion.Surface disk,
                      let C := S.atlas.charts s;
                      let U := ASDGeometry.uniformizingSource G ν C.chart;
                      let Φ := ASDGeometry.uniformizingMap G ν C.chart;
                      ContDiffOn ℝ ∞ (χ ∘ Φ) U ∧
                        ∀ a : ℤ, Set.EqOn ((χ ∘ Φ) ∘ ASDAdjoint.deckCoordinates ν a) (χ ∘ Φ) U;
                  let CutoffData := fun (γ₀ : Bool → Fin 3 → M → ℝ) =>
                    ∀ e j, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (γ₀ e j) ∧ HasCompactSupport (γ₀ e j) ∧
                      tsupport (γ₀ e j) ⊆ Am e 0 ∧ SmoothLift (γ₀ e j) ∧
                      (∀ q : M, 0 ≤ γ₀ e j q ∧ γ₀ e j q ≤ 1) ∧
                      ∀ z : cyl, γ₀ e j (em e z) = base j z.2.val;
                  let ShiftData := fun (f : Bool → ℕ → OpenPartialHomeomorph P P) =>
                    ∀ e m, (f e m).source = region e ∧ (f e m).target = tail e m ∧
                      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m) (f e m).source ∧
                      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m).symm (f e m).target ∧
                      (∀ q ∈ region e, readTime e (f e m q) = readTime e q + m) ∧
                      (∀ q ∈ region e, ∀ v w : TangentSpace (𝓡 4) q,
                        g.tensor q v w = g.tensor (f e m q)
                          (mfderiv (𝓡 4) (𝓡 4) (f e m) q v) (mfderiv (𝓡 4) (𝓡 4) (f e m) q w)) ∧
                      (∀ (z : cyl) (ht : 1 < z.2.val) (hz : off e z),
                        let hShift : 0 ≤ (m : ℝ) := Nat.cast_nonneg m;
                        f e m (ASDGeometry.endPoint G e z hz) =
                          ASDGeometry.endPoint G e (originalCylinderTimeShift (m : ℝ) hShift z)
                            (original_actual_end_time_shift_preserves_complement G e z hz (m : ℝ) hShift)) ∧
                      let push : P → P := by classical exact (region e).piecewise (f e m) id;
                      MeasurePreserving push (μ.restrict (region e)) (μ.restrict (tail e m));
                  ∀ (η : Bool → ℕ → P → ℝ) (Cut : Bool → ℕ → XA →L[ℝ] XA) (Dcut : ℝ),
                    0 < Dcut →
                    (∀ e m, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (η e m) ∧ ∀ q ∈ small e m, η e m q = 1) →
                    (∀ e m, (fun q : P => (Cut e m aH).val.ofLp 0 q) =ᵐ[μ]
                      fun q => η e m q • aH.val.ofLp 0 q) →
                    (∀ e m, ‖Cut e m aH‖^2 ≤ Dcut^2 *
                      (∑ j : Fin (s+1), ∫ q in strip e m, ‖aH.val.ofLp j q‖^2 ∂μ)) →
                    ∀ (N : ℕ) (W : Bool → Fin N → Set M),
                      (∀ e i, IsOpen (W e i)) → (∀ e, Am e 0 ⊆ ⋃ i, W e i) →
                      (∀ bodyWeight : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ bodyWeight →
                        HasCompactSupport bodyWeight →
                        (∀ e (z : cyl), bodyWeight (em e z) =
                          Real.cos ((Real.pi/2) * Real.smoothTransition (z.2.val-2))) →
                        (∀ q ∉ Set.range (em false) ∪ Set.range (em true), bodyWeight q = 1) →
                        ∃ Dbody > (0 : ℝ), ∀ y : X h,
                          let low := WithLp.ofLp (Rlow.symm (loY y));
                          ∃ body : X k, ‖body‖ ≤ Dbody * ‖y‖ ∧
                            ((fun q : P => body.val.ofLp 0 q) =ᵐ[μ]
                              fun q => (bodyWeight q.val)^2 • low.1.val.ofLp 0 q)) →
                      (∀ (f : Bool → ℕ → OpenPartialHomeomorph P P) (γ₀ : Bool → Fin 3 → M → ℝ),
                        ShiftData f → CutoffData γ₀ →
                        ∀ (ρ : Bool → Fin N → M → ℝ),
                          (∀ e i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ρ e i) ∧ HasCompactSupport (ρ e i) ∧
                            tsupport (ρ e i) ⊆ W e i ∧ (∀ q : M, 0 ≤ ρ e i q ∧ ρ e i q ≤ 1) ∧ SmoothLift (ρ e i)) →
                          (∀ e q, q ∈ Am e 0 → ∑ i, ρ e i q = 1) →
                          let γbase := fun e (j : Fin 3) i (q : M) => γ₀ e j q * ρ e i q;
                          ∀ (γ : Bool → ℕ → Fin N → P → ℝ),
                            (∀ e m i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (γ e m i) ∧
                              tsupport (γ e m i) ⊆ strip e m ∧
                              (∀ q ∈ region e, γ e m i (f e m q) = γbase e (mode m) i q.val)) →
                          ∃ Dpatch > (0 : ℝ),
                            ∀ (x : X 2) (yCorrected : X h), (L₀ x).val.ofLp 0 = yCorrected.val.ofLp 0 →
                              ∀ e m i, ∃ patch : X k,
                                ((fun q : P => patch.val.ofLp 0 q) =ᵐ[μ]
                                  fun q => γ e m i q • x.val.ofLp 0 q) ∧
                                (∀ (j : Fin (k+1)), ∀ᵐ q ∂μ,
                                  q ∉ strip e m → patch.val.ofLp j q = 0) ∧
                                ‖patch‖^2 ≤ Dpatch *
                                  ((∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖^2 ∂μ) +
                                   (∑ j : Fin (h+1), ∫ q in small e m, ‖yCorrected.val.ofLp j q‖^2 ∂μ))) →
                        ∃ (Ghigh : WithLp 2 (X k × ℝ) →L[ℝ] X h)
                          (Rhigh : WithLp 2 (X k × ℝ) ≃L[ℝ] X h) (C : ℝ),
                          Rhigh.toContinuousLinearMap = Ghigh ∧ 0 < C ∧
                          (∀ d, loY (Ghigh d) =
                            Rlow (WithLp.toLp 2 (loX (WithLp.ofLp d).1,(WithLp.ofLp d).2))) ∧
                          (∀ (u : Core 0 k) (x : X k), x.val = jet 0 k u →
                            ∀ c : ℝ,
                              (fun q : P => (Ghigh (WithLp.toLp 2 (x,c))).val.ofLp 0 q) =ᵐ[μ]
                                coeff (invScale (ΔA (scalar u.val.val) + ΔA (c • cR))) 0) ∧
                          ∀ y : X h,
                            let low := WithLp.ofLp (Rlow.symm (loY y));
                            let high := WithLp.ofLp (Rhigh.symm y);
                            loX high.1 = low.1 ∧ high.2 = low.2 ∧
                            ‖Rhigh.symm y‖ ≤ C * ‖y‖ ∧
                            high.1.val.ofLp 0 = low.1.val.ofLp 0 ∧
                            ∀ T : Tensor 0,
                              phys 0 2 ⟨low.1.val,by
                                change low.1.val ∈ Native 0 2
                                rw [← hX 2]
                                exact low.1.property⟩ T →
                              phys 0 k ⟨high.1.val,by
                                change high.1.val ∈ Native 0 k
                                rw [← hX k]
                                exact high.1.property⟩ T := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E g Dref ad Adj Tan AdjMap TanMap hAdj hTan
    preferredAdj fixedAdj preferredTan fixedTan hFrames hν hGeom hRegular cyl em off
    region readTime hOpen hDisj hRegion hTime hHeight hReadCont hNonempty hShells
    ζ hζ hζPar χ cR Δref J μ Aref b Tensor Jet Native Sob Core jet phys scalar invScale coeff
    s k h h2 q₀ model XA hXA hs hw hwPos aH aNorm haNorm hNormReal aRef hPhysARef haRef Ac DA ΔA
    X hX loX loY hLoX hLoY encY readY hEnc hPhysY hReadLin Nref L₀ gRef gR Rlow
    hNrefCore hLcore hGRef hGR hLowOp M Am Bm strip small tail mode bump cut base SmoothLift CutoffData ShiftData
    η Cut Dcut hDcut hCutSmooth hCutZero hCutEnergy N W hW hWCover hBody hLocalWindows

  obtain ⟨Ghigh, hHighDown, hHighCore⟩ :=
    OriginalASDHigherExtendedScalarActionHasTheSameLiteralLowOperator.the_original_higher_extended_action_has_the_same_low_operator_and_physical_core_value
      S hAdj hTan hGeom hRegular region readTime hOpen hDisj hRegion hTime
      hHeight hReadCont hNonempty hShells ζ hζ hζPar h2 q₀ model XA hXA aH aRef hPhysARef
      haRef DA X hX loX loY hLoX hLoY encY readY hEnc hPhysY hReadLin Nref L₀ gRef gR Rlow
      hNrefCore hLcore hGRef hGR hLowOp
  obtain ⟨refCore, GrefHigh, hRefCore, hRefMap, _hRefDown, hReferenceShell⟩ :=
    OriginalASDReferenceCartanHighColumnHasItsSameTwoStripEnergy.the_original_high_reference_cartan_column_is_supported_on_the_same_two_incoming_strips
      S hGeom hRegular hFrames region readTime hOpen hDisj hRegion hTime hHeight hReadCont
      ζ hζ hζPar X hX encY readY gRef hEnc hPhysY hGRef
  obtain ⟨_, _, _, hCInf, _, _, _⟩ :=
    OriginalASDNormalizedReferenceCartanShellEntersEveryActualHighNativeDomain.the_original_reference_cartan_column_has_the_same_native_high_value_and_low_read
      S hAdj hTan hGeom hRegular region readTime hOpen hDisj hRegion hTime ζ hζ hζPar
      X hX encY readY gRef hEnc hPhysY hGRef
  obtain ⟨hCSmooth, hCOrb, _, _, _, _, _, _⟩ :=
    OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport.the_same_incoming_cartan_and_normalized_reference_shell_are_orbifold_smooth_with_exact_higher_support
      S hGeom hRegular region readTime hOpen hDisj hRegion hTime ζ hζ hζPar

  let readAt (q : P) := CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b
  have hZeroCoeff (t : Tensor 0) (q : P) : coeff t 0 q = readAt q (t q) := by
    apply WithLp.ofLp_injective 2
    funext i
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q
      (CovariantSobolev.jetAt ad g Dref.val t 0 q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2 =
      CovariantSobolev.metricFiberCoefficient ad b q (t q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2
    rw [one_mul]
    apply congrArg (fun x : Adj q => CovariantSobolev.metricFiberCoefficient ad b q x i.2)
    change t q (fun l => FiberBundle.extend (Model 4) (CovariantSobolev.metricFrame g q (i.1 l)) q) =
      t q (fun l => CovariantSobolev.metricFrame g q (i.1 l))
    exact congrArg (t q) (funext fun l => FiberBundle.extend_apply_self _ _)
  have hReadZero : readY (0 : X 0) = 0 := by
    have hz := hReadLin (0 : X 0) 0 1
    simp only [smul_zero, add_zero, one_smul] at hz
    exact add_right_cancel (hz.symm.trans (zero_add _).symm)
  have hOrbZero : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (0 : Tensor 0) := by
    intro p
    refine ⟨0, contDiffOn_const, ?_, ?_⟩
    · intro z v
      let q := ASDAdjoint.coverPoint ν (S.atlas.charts p).chart z
      have hq : (0 : Tensor 0) q =
          (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Tan q) (Adj q)) := rfl
      change (0 : ad) = (S.atlas.charts p).fiberIsometry z
        (((0 : Tensor 0) q) (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts p).chart z (v i)))
      rw [hq, zero_apply, map_zero]
    · intro m z hz v
      simp only [Pi.zero_apply, zero_apply, map_zero]
  let zeroCore (j : ℕ) : Core 0 j :=
    ⟨CovariantSobolev.zeroCore (n := 4) ad g Dref.val b μ (fun _ => 1) 0 j, hOrbZero⟩
  have hCoreZero (j : ℕ) : (0 : X j).val = jet 0 j (zeroCore j) :=
    (CovariantSobolev.jetLpMap_zero (n := 4) ad g Dref.val b μ (fun _ => 1) 0 j).symm
  have hScalarZero (j : ℕ) : scalar (zeroCore j).val.val = 0 := by
    funext q
    change S.weight q • (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Tan q) (Adj q)) = 0
    exact smul_zero (A := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Tan q) (Adj q)) (S.weight q)
  have hDeltaZero : ∀ᵐ q ∂μ, ΔA (0 : Tensor 0) q 0 = 0 := by
    have hz := hLcore (zeroCore 2) 0 (hCoreZero 2)
    rw [map_zero, hReadZero, hScalarZero 2] at hz
    exact hz.mono fun q hq => hq.symm
  let oneCartan : X h := Ghigh (WithLp.toLp 2 ((0 : X k), (1 : ℝ)))
  have hCartanOne : (fun q : P => oneCartan.val.ofLp 0 q) =ᵐ[μ] coeff (invScale (ΔA cR)) 0 := by
    have hg := hHighCore (zeroCore k) 0 (hCoreZero k) 1
    change (fun q : P => oneCartan.val.ofLp 0 q) =ᵐ[μ]
      coeff (invScale (ΔA (scalar (zeroCore k).val.val) + ΔA ((1 : ℝ) • cR))) 0 at hg
    rw [hScalarZero k, one_smul] at hg
    filter_upwards [hg, hDeltaZero] with q hq hq0
    change oneCartan.val.ofLp 0 q = coeff (invScale (ΔA cR)) 0 q
    rw [hq, hZeroCoeff, hZeroCoeff]
    apply congrArg (readAt q)
    have hzero : ΔA (0 : Tensor 0) q = 0 := by
      apply ContinuousMultilinearMap.ext
      intro v
      have hv : v = 0 := Subsingleton.elim _ _
      rw [hv, hq0, zero_apply]
    change (S.weight q)⁻¹ • (ΔA 0 q + ΔA cR q) = (S.weight q)⁻¹ • ΔA cR q
    rw [hzero, zero_add]
  have hReferenceOne : (fun q : P => (GrefHigh h 1).val.ofLp 0 q) =ᵐ[μ]
      coeff (invScale (Δref cR)) 0 := by
    have hRead : (fun q : P => (jet 0 h (refCore h)).ofLp 0 q) =ᵐ[μ]
        coeff (refCore h).val.val 0 := ((refCore h).val.property.2 0).coeFn_toLp
    rw [hRefCore h] at hRead
    rw [hRefMap h 1, one_smul]
    exact hRead
  let highDiff : ℝ →L[ℝ] X h := ContinuousLinearMap.toSpanSingleton ℝ oneCartan - GrefHigh h
  have hDiffOne : (fun q : P => (highDiff 1).val.ofLp 0 q) =ᵐ[μ]
      coeff (fun q => (S.weight q)⁻¹ • (ΔA cR q - Δref cR q)) 0 := by
    have hl : (highDiff 1).val.ofLp 0 =
        oneCartan.val.ofLp 0 - (GrefHigh h 1).val.ofLp 0 := by
      change ((1 : ℝ) • oneCartan - GrefHigh h 1).val.ofLp 0 = _
      rw [one_smul]
      rfl
    rw [hl]
    filter_upwards [Lp.coeFn_sub (oneCartan.val.ofLp 0) ((GrefHigh h 1).val.ofLp 0),
      hCartanOne, hReferenceOne] with q hq ha hr
    rw [hq]
    change oneCartan.val.ofLp 0 q - (GrefHigh h 1).val.ofLp 0 q = _
    rw [ha, hr, hZeroCoeff, hZeroCoeff, hZeroCoeff]
    change readAt q ((S.weight q)⁻¹ • ΔA cR q) - readAt q ((S.weight q)⁻¹ • Δref cR q) =
      readAt q ((S.weight q)⁻¹ • (ΔA cR q - Δref cR q))
    rw [smul_sub, map_sub]
  have hCartan (c : ℝ) : Ghigh (WithLp.toLp 2 ((0 : X k), c)) = GrefHigh h c + highDiff c := by
    have hPair : WithLp.toLp 2 ((0 : X k), c) = c • WithLp.toLp 2 ((0 : X k), (1 : ℝ)) := by
      apply WithLp.ofLp_injective 2
      change ((0 : X k), c) = (c • (0 : X k), c * 1)
      rw [smul_zero, mul_one]
    rw [hPair, map_smul]
    change c • oneCartan = GrefHigh h c + (c • oneCartan - GrefHigh h c)
    abel
  let smallStrip (e : Bool) (m : ℕ) := small e (m : ℝ)
  let bigStrip (e : Bool) (m : ℕ) := strip e (m : ℝ)
  have hSmallStrip (e : Bool) (m : ℕ) : smallStrip e m ⊆ bigStrip e m := by
    intro q hq
    refine ⟨hq.1, ?_⟩
    exact ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hOpenSmall (e : Bool) (m : ℕ) : IsOpen (smallStrip e m) :=
    (hOpen e).inter (isOpen_Ioo.preimage (hReadCont e))
  have hOpenStrip (e : Bool) (m : ℕ) : IsOpen (bigStrip e m) :=
    (hOpen e).inter (isOpen_Ioo.preimage (hReadCont e))
  obtain ⟨_, _, Ddiff, hDdiff, hDiffBound⟩ :=
    OriginalASDSameHigherCartanDifferenceHasItsActualLocalStripEnergy.the_same_actual_cartan_difference_has_its_local_native_slot_energy
      S hGeom hTan (fun e : Bool => e = false) hRegular region hOpen hRegion hs hw hwPos
      cR hCSmooth hCOrb (fun j => (hCInf j).2.1) q₀ XA (X h) hXA (hX h)
      aH aNorm haNorm hNormReal model DA (X k) Ghigh (GrefHigh h) (hX k) hDiffOne
      smallStrip bigStrip η Cut Dcut hDcut
      (fun e m => ⟨hOpenSmall e m, (hOpenStrip e m).measurableSet, hSmallStrip e m⟩)
      hCutSmooth hCutZero hCutEnergy
  let shell : Finset (Bool × ℕ) := {(false,0),(false,1)}
  obtain ⟨DrefEnergy, hDrefEnergy, hShellBounds⟩ := hReferenceShell h
  have hReferenceBound (c : ℝ) (e : Bool) (m : ℕ) :
      (∑ j : Fin (h+1), ∫ q in smallStrip e m, ‖(GrefHigh h c).val.ofLp j q‖ ^ 2 ∂μ) ≤
        DrefEnergy * c^2 * (if (e,m) ∈ shell then (1 : ℝ) else 0) := by
    obtain ⟨slots, hSlots, _, hSlotsEnergy⟩ := hShellBounds c
    calc
      _ ≤ ∑ j : Fin (h+1), ∫ q in bigStrip e m, ‖(GrefHigh h c).val.ofLp j q‖ ^ 2 ∂μ :=
        Finset.sum_le_sum fun j _ => slot_energy_mono (hSmallStrip e m) _
      _ = ∑ j : Fin (h+1), ‖slots j (e,m)‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => restricted_slot_energy (bigStrip e m) _ _ (hSlots j (e,m))
      _ ≤ _ := hSlotsEnergy (e,m)
  obtain ⟨down, hDownSlots, hDownFaithful, _, _, _, _, _⟩ :=
    OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain.the_same_original_completed_scalar_jet_has_a_bounded_faithful_order_restriction
      S hGeom X hX
  have hLoYInjective : Function.Injective loY := by
    intro a z haz
    apply hDownFaithful 0 h (Nat.zero_le h)
    apply Subtype.ext
    apply PiLp.ext
    intro j
    have hj : j = 0 := by
      apply Fin.ext
      have hjLt := j.isLt
      omega
    subst j
    rw [hDownSlots, hDownSlots]
    have hZero := congrArg (fun y : X 0 => y.val.ofLp 0) haz
    rw [hLoY, hLoY] at hZero
    exact hZero

  obtain ⟨endWeight, bodyWeight, localCut, _hEndSmooth, hBodySmooth, hCompact, hOn, hOutside,
    hLocal, _hSeries, _hOne, _hCover, hToInverse⟩ :=
    OriginalASDLiteralHigherOperatorAndEndEnergiesAssembleTheSameInverse.the_same_original_higher_operator_gives_the_inverse_from_actual_supported_local_returns
      S hAdj hTan hGeom hRegular region readTime hOpen hDisj hRegion hTime
      hHeight hReadCont hNonempty hShells ζ hζ hζPar h2 q₀ model XA hXA aH aRef hPhysARef
      haRef DA X hX loX loY hLoX hLoY encY readY hEnc hPhysY hReadLin Nref L₀ gRef gR Rlow
      hNrefCore hLcore hGRef hGR hLowOp
  obtain ⟨Dbody, hDbody, hGetBody⟩ := hBody bodyWeight hBodySmooth hCompact
    (fun e z => (hOn e z).2.2) (fun q hq => (hOutside q hq).1)

  let αM (e : Bool) (m : ℕ) := localCut e (1 : Fin 2) m
  have hαM (e : Bool) (m : ℕ) : tsupport (αM e m) ⊆ Am e m ∧
      ∀ z : cyl, αM e m (em e z) = cut z.2.val ^ 2 * bump m z.2.val :=
    ⟨(hLocal e (1 : Fin 2) m).2.2.1, (hLocal e (1 : Fin 2) m).2.2.2.2.1⟩
  have hFullWeight :=
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.regularEndWeightConditions_to_original S hRegular
  obtain ⟨f, γ₀, cylHomeo, hF, ⟨hCylPoint, _hCylTime, hCylData⟩, hGamma₀, _hTransport, hGammaSupply⟩ :=
    OriginalASDActualEndWindowsUseOnlyThreeBaseCutoffs.the_same_actual_end_cutoffs_and_windows_come_from_three_fixed_base_profiles
      S hGeom hAdj hTan (fun e : Bool => e = false) hFullWeight region readTime
      hOpen hRegion hTime hNonempty αM hαM
  have hEmInjective (e : Bool) : Function.Injective (em e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding.injective
    · exact G.outerOpenEnd_openEmbedding.injective
  have hShiftData : ShiftData f := by
    intro e m
    obtain ⟨hSource, hTarget, hSmooth, hSmoothInv, hTimeShift⟩ := hF e m
    obtain ⟨hMetric, hCylShift, hPush⟩ := hCylData e m
    refine ⟨hSource, hTarget, hSmooth, hSmoothInv, hTimeShift, hMetric, ?_, hPush⟩
    intro z hzTime hz hm
    have hq : ASDGeometry.endPoint G e z hz ∈ region e :=
      (hRegion e _).2 ⟨z, hz, hzTime, rfl⟩
    let w := (cylHomeo e).symm ⟨ASDGeometry.endPoint G e z hz, hq⟩
    have hw : (cylHomeo e w).val = ASDGeometry.endPoint G e z hz :=
      congrArg Subtype.val ((cylHomeo e).apply_symm_apply ⟨_, hq⟩)
    have hwTime : (1 : ℝ) < w.2.val := Set.mem_Ioi.mp w.2.property
    let p : cyl := (w.1.val, ⟨w.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) hwTime⟩)
    have hpRead : (((cylHomeo e w).val : P).val : M) = em e p := hCylPoint e w
    have hp : p = z :=
      hEmInjective e (hpRead.symm.trans (congrArg (fun q : P => q.val) hw))
    let wShift : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e) ×
        ↥(Ioi (1 : ℝ)) :=
      (w.1, ⟨w.2.val + (m : ℝ), lt_of_lt_of_le hwTime (le_add_of_nonneg_right hm)⟩)
    calc
      f e m (ASDGeometry.endPoint G e z hz) = f e m (cylHomeo e w).val :=
        congrArg (f e m) hw.symm
      _ = (cylHomeo e wShift).val := hCylShift w
      _ = _ := by
        apply Subtype.ext
        have hPointShift : (((cylHomeo e wShift).val : P).val : M) =
            em e (originalCylinderTimeShift (m : ℝ) hm p) := hCylPoint e wShift
        exact hPointShift.trans (congrArg (fun p => em e (originalCylinderTimeShift (m : ℝ) hm p)) hp)

  let AmNat (e : Bool) (m : ℕ) := Am e (m : ℝ)
  have hAmZero (e : Bool) : AmNat e 0 = Am e 0 := by simp only [AmNat, Nat.cast_zero]
  have hCutoffData : CutoffData γ₀ := by
    intro e j
    obtain ⟨hSmooth, hCompact, hSupport, hRange, hLift, hProfile⟩ := hGamma₀ e j
    have hSupportN : tsupport (γ₀ e j) ⊆ AmNat e 0 := hSupport
    exact ⟨hSmooth, hCompact, hAmZero e ▸ hSupportN, hLift, hRange, hProfile⟩
  have hPartition (e : Bool) :=
    OriginalASDActualCompactEndWindowsHaveAnOrbifoldPartition.the_same_actual_compact_windows_admit_a_finite_partition_smooth_in_every_original_axis_cover
      S hν hGeom (AmNat e 0) (hShells e 0).1 N (W e) (hW e) (by rw [hAmZero]; exact hWCover e)
  choose ρ hPartition using hPartition
  have hRho e := (hPartition e).1
  have hRhoSum e := (hPartition e).2.1
  have hRhoSumZero (e : Bool) (q : M) (hq : q ∈ Am e 0) : ∑ i, ρ e i q = 1 :=
    hRhoSum e q ((hAmZero e).symm ▸ hq)
  obtain ⟨_hGammaBase, γ, hGamma, hGammaSum⟩ :=
    hGammaSupply N W ρ
      (fun e i => ⟨(hRho e i).1, (hRho e i).2.2.1, (hRho e i).2.2.2.1, (hRho e i).2.2.2.2⟩)
      hRhoSum
  obtain ⟨Dpatch, hDpatch, hGetPatch⟩ :=
    hLocalWindows f γ₀ hShiftData hCutoffData ρ hRho hRhoSumZero γ
      (fun e m i => ⟨(hGamma e m i).1, (hGamma e m i).2.2.1, (hGamma e m i).2.2.2.2⟩)

  let B : ℝ := 3 * (1 + DrefEnergy + Ddiff)
  have hB : 0 < B := by dsimp [B]; positivity
  let Dend : ℝ := max 1 ((N : ℝ)^2 * Dpatch * B)
  have hDend : 0 < Dend := zero_lt_one.trans_le (le_max_left _ _)
  refine Exists.elim (hToInverse Dbody Dend hDbody hDend ?_) (fun Gfinal hFinal => ?_)
  · intro y low z
    obtain ⟨body, hBodyNorm, hBodyZero⟩ := hGetBody y
    let yCorrected : X h := y - Ghigh (WithLp.toLp 2 ((0 : X k), low.2))
    have hLow : L₀ low.1 + gR low.2 = loY y := by
      have heq : Rlow (WithLp.toLp 2 (low.1, low.2)) = loY y := by
        change Rlow (Rlow.symm (loY y)) = loY y
        exact Rlow.apply_symm_apply _
      simpa only [hLowOp, WithLp.ofLp_toLp] using heq
    have hColumnDown : loY (Ghigh (WithLp.toLp 2 ((0 : X k), low.2))) = gR low.2 := by
      rw [hHighDown, hLowOp]
      simp only [map_zero, zero_add]
    have hCorrectedDown : loY yCorrected = L₀ low.1 := by
      dsimp only [yCorrected]
      rw [map_sub, hColumnDown, ← hLow, add_sub_cancel_right]
    have hCorrectedValue : (L₀ low.1).val.ofLp 0 = yCorrected.val.ofLp 0 :=
      (congrArg (fun y : X 0 => y.val.ofLp 0) hCorrectedDown.symm).trans (hLoY yCorrected)
    have hPatches (e : Bool) (m : ℕ) (i : Fin N) :=
      hGetPatch low.1 yCorrected hCorrectedValue e m i
    choose patch hPatch using hPatches
    let endPiece (e : Bool) (m : ℕ) : X k := ∑ i, patch e m i
    let Z (j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j
    let readSlot (j : Fin (k+1)) : X k →L[ℝ] Lp (Z j.val) 2 μ :=
      (PiLp.proj (𝕜 := ℝ) 2 _ j).comp (X k).subtypeL
    refine ⟨body, endPiece, hBodyNorm, hBodyZero, ?_, ?_, ?_⟩
    · intro e m j
      exact finite_window_slot_support μ (readSlot j) (patch e m) (bigStrip e m)
        (fun i => (hPatch e m i).2.1 j)
    · intro e m
      exact finite_window_zero_read μ (readSlot 0) (patch e m) z (γ e m)
        (fun q => αM e m q.val) (hGammaSum e m) (fun i => (hPatch e m i).1)
    · intro e m
      let Ex := ∑ i : Fin 3, ∫ q in bigStrip e m, ‖low.1.val.ofLp i q‖ ^ 2 ∂μ
      let Ey := ∑ j : Fin (h+1), ∫ q in bigStrip e m, ‖y.val.ofLp j q‖ ^ 2 ∂μ
      let Ea := ∑ j : Fin (s+1), ∫ q in bigStrip e m, ‖aH.val.ofLp j q‖ ^ 2 ∂μ
      let Sh : ℝ := if (e,m) ∈ shell then 1 else 0
      let Ec := ∑ j : Fin (h+1), ∫ q in smallStrip e m, ‖yCorrected.val.ofLp j q‖ ^ 2 ∂μ
      have hEx : 0 ≤ Ex := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have hEy : 0 ≤ Ey := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have hEa : 0 ≤ Ea := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have hSh : 0 ≤ Sh := by dsimp only [Sh]; split <;> norm_num
      have hFull : 0 ≤ Ey + Ex + low.2^2 * (Ea + Sh) :=
        add_nonneg (add_nonneg hEy hEx) (mul_nonneg (sq_nonneg _) (add_nonneg hEa hSh))
      have hSlot (j : Fin (h+1)) : yCorrected.val.ofLp j =
          y.val.ofLp j - ((GrefHigh h low.2).val.ofLp j + (highDiff low.2).val.ofLp j) := by
        dsimp only [yCorrected]
        rw [hCartan]
        rfl
      have hEc : Ec ≤ 3 * (Ey + DrefEnergy * low.2^2 * Sh + Ddiff * low.2^2 * Ea) := by
        let ey (j : Fin (h+1)) := ∫ q in smallStrip e m, ‖y.val.ofLp j q‖ ^ 2 ∂μ
        let er (j : Fin (h+1)) := ∫ q in smallStrip e m, ‖(GrefHigh h low.2).val.ofLp j q‖ ^ 2 ∂μ
        let ed (j : Fin (h+1)) := ∫ q in smallStrip e m, ‖(highDiff low.2).val.ofLp j q‖ ^ 2 ∂μ
        have hYS : (∑ j, ey j) ≤ Ey :=
          Finset.sum_le_sum fun j _ => slot_energy_mono (hSmallStrip e m) _
        have hRS : (∑ j, er j) ≤ DrefEnergy * low.2^2 * Sh :=
          hReferenceBound low.2 e m
        have hDS : (∑ j, ed j) ≤ Ddiff * low.2^2 * Ea :=
          (hDiffBound low.2 e m).2
        calc
          Ec ≤ ∑ j, 3 * (ey j + er j + ed j) := by
            apply Finset.sum_le_sum
            intro j _
            rw [hSlot]
            exact slot_energy_of_sub_add (smallStrip e m) (y.val.ofLp j)
              ((GrefHigh h low.2).val.ofLp j) ((highDiff low.2).val.ofLp j)
          _ = 3 * ((∑ j, ey j) + (∑ j, er j) + ∑ j, ed j) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hYS hRS) hDS) (by norm_num)
      have hLocalEnergy : Ex + Ec ≤ B * (Ey + Ex + low.2^2 * (Ea + Sh)) :=
        corrected_slot_energy_bound hEx hEy hEa hSh hDrefEnergy hDdiff hEc
      have hCountNonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
      have hScaleNonneg : 0 ≤ (N : ℝ)^2 * Dpatch := mul_nonneg (sq_nonneg _) hDpatch.le
      have hNormSum : ‖endPiece e m‖ ^ 2 ≤ (N : ℝ)^2 * Dpatch * (Ex + Ec) := by
        calc
          ‖endPiece e m‖ ^ 2 ≤ (N : ℝ) * ∑ i, ‖patch e m i‖ ^ 2 :=
            finite_window_squared_norm (patch e m)
          _ ≤ (N : ℝ) * ∑ _ : Fin N, Dpatch * (Ex + Ec) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hPatch e m i).2.2) hCountNonneg
          _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      change ‖endPiece e m‖ ^ 2 ≤ Dend * (Ey + Ex + low.2^2 * (Ea + Sh))
      calc
        _ ≤ (N : ℝ)^2 * Dpatch * (Ex + Ec) := hNormSum
        _ ≤ ((N : ℝ)^2 * Dpatch) * (B * (Ey + Ex + low.2^2 * (Ea + Sh))) :=
          mul_le_mul_of_nonneg_left hLocalEnergy hScaleNonneg
        _ = ((N : ℝ)^2 * Dpatch * B) * (Ey + Ex + low.2^2 * (Ea + Sh)) :=
          (mul_assoc _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hFull
  · obtain ⟨Rhigh, C, hOperator, hC, hFinalDown, _hFinalCore, hFinalInverse⟩ := hFinal
    have hSameHigh : Gfinal = Ghigh := by
      apply ContinuousLinearMap.ext
      intro d
      exact hLoYInjective ((hFinalDown d).trans (hHighDown d).symm)
    exact ⟨Ghigh, Rhigh, C, hOperator.trans hSameHigh, hC, hHighDown, hHighCore, hFinalInverse⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDCanonicalEndReturnsGiveTheActualHigherInverse
