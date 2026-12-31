import KnotHolonomy.ProofExecution20261113.OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothCoefficientsAreDenseInTheirActualNativeSpace

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 30000000

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCompactCoreMakesEveryLowerActualSlotUniformlySmallOffIt

universe u

/- The target space of a slot depends on its order.  Using separate open
sets avoids any comparison of norms in different jet fibers. -/
private theorem simultaneous_read_neighborhood
    {ι : Type} [Finite ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)]
    (read : ∀ i, V →L[ℝ] F i)
    (D : Set V) (hd : Dense D) (x : V)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v ∈ D, ∀ i, ‖read i (x - v)‖ < ε := by
  let U (i : ι) : Set V := {v | ‖read i (x - v)‖ < ε}
  have hopen (i : ι) : IsOpen (U i) := by
    have hsub : Continuous (fun v : V => x - v) :=
      continuous_const.sub continuous_id
    have hread : Continuous (fun v : V => read i (x - v)) :=
      (read i).continuous.comp hsub
    exact isOpen_lt hread.norm continuous_const
  have hx : x ∈ ⋂ i, U i := by
    refine Set.mem_iInter.mpr fun i => ?_
    change ‖read i (x - x)‖ < ε
    rw [sub_self, map_zero, norm_zero]
    exact hε
  obtain ⟨v, hv, hvD⟩ :=
    mem_closure_iff.mp (hd x) _ (isOpen_iInter_of_finite hopen) hx
  have hall : ∀ i, v ∈ U i := Set.mem_iInter.mp hv
  exact ⟨v, hvD, hall⟩

/- Pass through the essential supremum of the actual L∞ representative.
All comparisons are with respect to the original measure. -/
private theorem linfty_read_controls_difference
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {F : Type*} [NormedAddCommGroup F]
    (w : Lp F ∞ μ) (x v : Lp F 2 μ)
    (hw : ⇑w =ᵐ[μ] ⇑(x - v))
    {ε : ℝ} (hsmall : ‖w‖ < ε) :
    ∀ᵐ q ∂μ, ‖x q - v q‖ < ε := by
  have hbound : ∀ᵐ q ∂μ, ‖w q‖ ≤ ‖w‖ := by
    have hwLp := Lp.memLp w
    have htop : eLpNormEssSup (⇑w) μ ≠ (⊤ : ℝ≥0∞) := by
      simpa only [eLpNorm_exponent_top hwLp.aestronglyMeasurable] using hwLp.eLpNorm_ne_top
    filter_upwards [ae_le_eLpNormEssSup (f := ⇑w) (μ := μ)] with p hp
    rw [← toReal_enorm (w p), Lp.norm_def,
      eLpNorm_exponent_top hwLp.aestronglyMeasurable]
    exact (ENNReal.toReal_le_toReal enorm_ne_top htop).2 hp
  filter_upwards [hbound, hw, Lp.coeFn_sub x v] with q hq heq hsub
  have hid : w q = x q - v q := heq.trans hsub
  rw [← hid]
  exact lt_of_le_of_lt hq hsmall

/- Each bounded read agrees with its L² projection only almost everywhere.
Use the agreement on the difference itself, without choosing a common
representative on the whole native submodule. -/
private theorem simultaneous_projected_differences
    {ι : Type} [Finite ι]
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)]
    (proj : ∀ i, V → Lp (F i) 2 μ)
    (hsub : ∀ i x v, proj i (x - v) = proj i x - proj i v)
    (hread : ∀ i, ∃ I : V →L[ℝ] Lp (F i) ∞ μ,
      ∀ y, ⇑(I y) =ᵐ[μ] ⇑(proj i y))
    (D : Set V) (hd : Dense D) (x : V)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v ∈ D, ∀ i, ∀ᵐ q ∂μ, ‖proj i x q - proj i v q‖ < ε := by
  choose I hI using hread
  obtain ⟨v, hv, hsmall⟩ :=
    simultaneous_read_neighborhood (F := fun i => Lp (F i) ∞ μ)
      I D hd x ε hε
  refine ⟨v, hv, fun i => ?_⟩
  have heq : ⇑(I i (x - v)) =ᵐ[μ] ⇑(proj i x - proj i v) := by
    rw [← hsub]
    exact hI i (x - v)
  exact linfty_read_controls_difference (I i (x - v))
    (proj i x) (proj i v) heq (hsmall i)

/- The support assertion concerns the smooth row, whereas the estimate
concerns the canonical L² representative of the chosen point. -/
private theorem compare_compact_representative
    {P M : Type*} [MeasurableSpace P] {μ : Measure P}
    {F : Type*} [NormedAddCommGroup F]
    (base : P → M) (Q : Set M) (row : P → F)
    (x v : Lp F 2 μ)
    (heq : ⇑v =ᵐ[μ] row)
    (hzero : ∀ q, base q ∉ Q → row q = 0)
    {ε : ℝ} (hdiff : ∀ᵐ q ∂μ, ‖x q - v q‖ < ε) :
    (∀ᵐ q ∂μ, v q = row q ∧ ‖x q - v q‖ < ε) ∧
    (∀ᵐ q ∂μ, base q ∉ Q → ‖x q‖ < ε) := by
  have hboth : ∀ᵐ q ∂μ, v q = row q ∧ ‖x q - v q‖ < ε :=
    Filter.Eventually.and heq hdiff
  refine ⟨hboth, ?_⟩
  filter_upwards [hboth] with q hq
  intro hqQ
  have hv : v q = 0 := hq.1.trans (hzero q hqQ)
  have h := hq.2
  rw [hv, sub_zero] at h
  exact h

theorem one_compact_core_makes_every_lower_actual_slot_uniformly_small_off_it :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let X := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A D 1 k;
  let jet := fun k (b : Core k) => ASDDomains.jetMap E J S.atlas g μ A D 1 k b;
  let row := fun k (b : Core k) (j : ℕ) => CovariantSobolev.weightedJet
    ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  ∀ (_q₀ : P) (n k : ℕ) (_hk : n + 4 ≤ k),
    ∀ x : X 1 k, ∀ ε : ℝ, 0 < ε →
      ∃ (v : X 1 k) (b : Core k) (Q : Set M),
        v.val = jet k b ∧ IsCompact Q ∧
        ∀ i : Fin (n + 1),
          let ix : Fin (k + 1) := ⟨i.val, by omega⟩;
          (∀ᵐ q ∂μ, v.val ix q = row k b i.val q ∧
            ‖x.val ix q - v.val ix q‖ < ε) ∧
          (∀ᵐ q ∂μ, q.val ∉ Q → ‖x.val ix q‖ < ε) := by
  classical
  intro K disk ν omega S G P M
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g A D μ X Core jet row hGeom hAdj hTan q₀ n k hk x ε hε
  let ix : Fin (n + 1) → Fin (k + 1) := fun i => ⟨i.val, by omega⟩
  let F := fun i : Fin (n + 1) =>
    CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 i.val
  let proj : ∀ i, X 1 k → Lp (F i) 2 μ :=
    fun i y => y.val (ix i)
  have hsub (i : Fin (n + 1)) (y v : X 1 k) :
      proj i (y - v) = proj i y - proj i v := by
    rfl
  have hX : (X 1 k : Set (ASDDomains.JetSpace μ 1 k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ A D 1 k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k
  have hread (i : Fin (n + 1)) :
      ∃ I : X 1 k →L[ℝ] Lp (F i) ∞ μ,
        ∀ y, ⇑(I y) =ᵐ[μ] ⇑(proj i y) := by
    obtain ⟨_, _, bound⟩ :=
      OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty.the_actual_native_sobolev_slot_with_four_remaining_derivatives_has_a_bounded_Linfty_read
        S hGeom q₀ 1 i.val
    have hi : i.val + 4 ≤ k := by omega
    obtain ⟨I, _, hI⟩ := bound k hi (X 1 k) hX
    exact ⟨I, hI⟩
  let good : Set (X 1 k) := {v | ∃ (b : Core k) (Q : Set M) (B : ℝ),
    v.val = jet k b ∧ IsCompact Q ∧ 0 ≤ B ∧
    ∀ j ≤ k, ∀ q : P, ‖row k b j q‖ ≤ B ∧
      (q.val ∉ Q → row k b j q = 0)}
  have hd : Dense good :=
    OriginalASDCompactSmoothCoefficientsAreDenseInTheirActualNativeSpace.the_same_original_compact_smooth_coefficients_are_dense_in_their_actual_native_space
      S hGeom hAdj hTan k
  obtain ⟨v, hv, hdiff⟩ :=
    simultaneous_projected_differences (F := F) (μ := μ)
      proj hsub hread good hd x ε hε
  obtain ⟨b, Q, _B, hjet, hQ, _, hsupp⟩ := hv
  refine ⟨v, b, Q, hjet, hQ, fun i => ?_⟩
  have hrow : ⇑(proj i v) =ᵐ[μ] row k b i.val := by
    change ⇑(v.val (ix i)) =ᵐ[μ] row k b i.val
    rw [hjet]
    exact MemLp.coeFn_toLp (b.val.property.2 (ix i))
  have hzero (q : P) (hq : q.val ∉ Q) : row k b i.val q = 0 :=
    (hsupp i.val (by omega) q).2 hq
  exact compare_compact_representative (fun q : P => q.val) Q
    (row k b i.val) (proj i x) (proj i v) hrow hzero (hdiff i)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let X := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A D 1 k;
  let jet := fun k (b : Core k) => ASDDomains.jetMap E J S.atlas g μ A D 1 k b;
  let row := fun k (b : Core k) (j : ℕ) => CovariantSobolev.weightedJet
    ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  ∀ (_q₀ : P) (n k : ℕ) (_hk : n + 4 ≤ k),
    ∀ x : X 1 k, ∀ ε : ℝ, 0 < ε →
      ∃ (v : X 1 k) (b : Core k) (Q : Set M),
        v.val = jet k b ∧ IsCompact Q ∧
        ∀ i : Fin (n + 1),
          let ix : Fin (k + 1) := ⟨i.val, by omega⟩;
          (∀ᵐ q ∂μ, v.val ix q = row k b i.val q ∧
            ‖x.val ix q - v.val ix q‖ < ε) ∧
          (∀ᵐ q ∂μ, q.val ∉ Q → ‖x.val ix q‖ < ε) := one_compact_core_makes_every_lower_actual_slot_uniformly_small_off_it.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCompactCoreMakesEveryLowerActualSlotUniformlySmallOffIt
