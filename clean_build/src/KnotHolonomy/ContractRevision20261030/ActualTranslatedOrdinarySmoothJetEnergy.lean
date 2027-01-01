import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinarySmoothJetAdmission
import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryRestrictedEnergy

/-!
SOURCE_ONLY. Not elaborated, built, or axiom audited.

The fixed ordinary jet-kernel norm estimate is applied to the actual
smooth jet array. Its input norm is bounded by the SAME physical E21
finite-jet density on the literal translated outer patch. No global norm
is substituted for the local energy. The geometric constants and cutoff
are chosen before every shift and before the smooth tensor.

The intended forcing tensors are the original genuine scalar/SD core
witnesses. Their equality to the selected target's complete finite-jet
classes will replace the physical density in the following row consumer.
This file makes no unknown-solution high-jet assumption and does not
assert the final global high bound.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace SchwartzMap

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinarySmoothJetEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.CovariantSobolev (SmoothTensor tensorRank)
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev (chartDomain)
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeFourierRegularity
open PositiveWeightSupply NativeEndReferenceCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission
open KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate
open KnotHolonomy.ContractRevision20261030
open ActualOrdinaryJetGraphEstimate ActualTranslatedOrdinaryTensorReadout ActualOrdinaryEndGeometry
open ActualTranslatedOrdinaryRestrictedEnergy ActualTranslatedOrdinarySmoothJetAdmission

private theorem finitePi_enorm_sq_le
    {I : Type*} [Fintype I] {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]
    (x : ∀ i, E i) (A : ℝ≥0∞) (h : ∀ i, ‖x i‖ₑ^(2 : ℕ) ≤ A) :
    ‖x‖ₑ^(2 : ℕ) ≤ A := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · letI := hI
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  · letI := hI
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => ‖x i‖₊)
    have hn : ‖x‖₊ = ‖x i‖₊ := by
      rw [Pi.nnnorm_def]
      exact he
    simpa only [enorm,hn] using h i

private theorem term_le_double_sum
    {I J : Type*} [Fintype I] [Fintype J] (a : I → J → ℝ≥0∞) (i : I) (j : J) :
    a i j ≤ ∑ ii : I, ∑ jj : J, a ii jj := by
  exact (Finset.single_le_sum (fun jj _ => (bot_le : 0 ≤ a i jj)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun ii _ => (bot_le : 0 ≤ ∑ jj : J, a ii jj)) (Finset.mem_univ i))

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle

/-- The actual original E21 finite smooth jets. The physical integration
measure and tensor in this density are not changed by the local estimate. -/
def actualOrdinarySmoothFiniteJetEnergy (p k : ℕ) (T : CovariantTensor S.bundle p)
    (a : ASDGeometry.Complement S.completion) : ℝ≥0∞ :=
  ∑ j : Fin (k+1),
    ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis (fun _ => 1) T j.val a‖ₑ^(2 : ℕ)

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q : ASDGeometry.Complement S.completion) (Q : Set (Model 4))
  (hQ : IsCompact Q) (hsub : Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
  (hend : ∀ z ∈ Q, ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z ∈ Q, 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)

include hS hQ hsub hend ht in
/-- A single finite array norm is bounded by the literal translated-patch
energy. C precedes every shift and tensor; it does not depend on a
solution or on its unproved higher norm. -/
theorem actualTranslatedOrdinarySmoothJetArray_restricted_energy
    (p k : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T),
      ‖actualTranslatedOrdinarySmoothJetArray S side anchor q Q hQ hsub hend c hc p k T hT‖ₑ^(2 : ℕ) ≤
        C * ∫⁻ a in actualTranslatedOrdinaryBase S side anchor c hc q '' Q,
          actualOrdinarySmoothFiniteJetEnergy S p k T a ∂S.measure := by
  classical
  have hrow (j : Fin (k+1)) (out : Fin coefficientDimension) :=
    actualTranslatedOrdinaryScalar_restricted_energy S hS side anchor q Q hQ hsub hend ht
      (tensorRank p j.val) out
  choose C hC hbound using hrow
  let M : ℝ≥0∞ := ∑ j : Fin (k+1), ∑ out : Fin coefficientDimension, C j out
  have hM : M < ⊤ := ENNReal.sum_lt_top.mpr (fun j _ =>
    ENNReal.sum_lt_top.mpr (fun out _ => hC j out))
  refine ⟨M,hM,?_⟩
  intro c hc T hT
  apply finitePi_enorm_sq_le
  intro j
  apply finitePi_enorm_sq_le
  intro index
  apply finitePi_enorm_sq_le
  intro out
  let J := nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
    S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j.val
  let f := actualTranslatedOrdinarySmoothScalarJet S side anchor c hc q p T hT j.val index out
  have hf : MemLp f 2 (volume.restrict Q) := nativeContinuousOn_compact_memLp Q hQ f
    (actualTranslatedOrdinarySmoothScalarJet_contDiffOn S side anchor c hc q Q hsub hend
      p T hT j.val index out).continuousOn
  have hnorm :
      ‖actualTranslatedOrdinarySmoothJetArray S side anchor q Q hQ hsub hend
        c hc p k T hT j index out‖ₑ^(2 : ℕ) = ∫⁻ z in Q, ‖f z‖ₑ^(2 : ℕ) := by
    rw [actualTranslatedOrdinarySmoothJetArray,Lp.enorm_toLp,
      eLpNorm_indicator_eq_eLpNorm_restrict hQ.measurableSet]
    change eLpNorm (fun z => (f z : ℂ)) 2 (volume.restrict Q) ^ (2 : ℕ) = _
    rw [eLpNorm_congr_norm_ae hf.ofReal.aestronglyMeasurable hf.aestronglyMeasurable
      (Eventually.of_forall (fun z => Complex.norm_real (f z)))]
    simpa only [ENNReal.coe_ofNat,NNReal.coe_ofNat,ENNReal.rpow_two] using
      (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
        hf.aestronglyMeasurable)
  have hb := hbound j out c hc J.val J.property index Q hQ.measurableSet subset_rfl
  dsimp only [J] at hb
  rw [KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission.nativeSmoothTensorJet_weighted_eq] at hb
  have hj : (∫⁻ a in actualTranslatedOrdinaryBase S side anchor c hc q '' Q,
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis (fun _ => 1) T j.val a‖ₑ^(2 : ℕ) ∂S.measure) ≤
      ∫⁻ a in actualTranslatedOrdinaryBase S side anchor c hc q '' Q,
        actualOrdinarySmoothFiniteJetEnergy S p k T a ∂S.measure := by
    apply lintegral_mono
    intro a
    exact Finset.single_le_sum (fun jj _ => (bot_le : 0 ≤
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
        (fun _ => 1) T jj.val a‖ₑ^(2 : ℕ))) (Finset.mem_univ j)
  rw [hnorm]
  exact hb.trans (mul_le_mul (term_le_double_sum C j out) hj bot_le bot_le)

variable (U : Set (Model 4)) (hU : IsOpen U) (hUQ : U ⊆ Q)

include hS hQ hsub hend ht hU hUQ in
/-- The actual same-smooth cutoff distribution has H^k norm bounded by
the same translated restricted physical finite-jet energy. It is enough
to apply this to original genuine target core tensors. -/
theorem actualTranslatedOrdinarySmooth_cutoff_Bessel_energy
    (p k : ℕ) (chi : ActualNormalCompactTest U) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T),
      ∃ b : (Fin p → Fin 4) → Fin coefficientDimension → H^{(k : ℝ)}(Model 4,ℂ),
        ‖b‖ₑ^(2 : ℕ) ≤ C * ∫⁻ a in actualTranslatedOrdinaryBase S side anchor c hc q '' Q,
          actualOrdinarySmoothFiniteJetEnergy S p k T a ∂S.measure ∧
        ∀ index out, ∃ hLp : MemLp (fun z => chi.fn z *
          actualTranslatedOrdinaryScalar S side anchor c hc q T index out z) 2 volume,
          (b index out).toDistr = nativeRealL2Distribution (fun z => chi.fn z *
            actualTranslatedOrdinaryScalar S side anchor c hc q T index out z) hLp := by
  obtain ⟨B,hB,hgraph⟩ := actualOrdinaryJetDomain_cutoff_norm_bound S q U hU
    (hUQ.trans hsub) p k chi
  obtain ⟨A,hA,harray⟩ := actualTranslatedOrdinarySmoothJetArray_restricted_energy
    S hS side anchor q Q hQ hsub hend ht p k
  refine ⟨(ENNReal.ofReal B)^2*A,
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hA,?_⟩
  intro c hc T hT
  let x : ActualOrdinaryJetDomain S q U p k :=
    ⟨actualTranslatedOrdinarySmoothJetArray S side anchor q Q hQ hsub hend c hc p k T hT,
      actualTranslatedOrdinarySmoothJetArray_mem_domain S hS side anchor q Q hQ hsub hend ht
        U hU hUQ c hc p k T hT⟩
  obtain ⟨b,hb,hn⟩ := hgraph x
  refine ⟨b,?_,?_⟩
  · have he : ‖b‖ₑ^(2 : ℕ) ≤ (ENNReal.ofReal B)^2*‖x.val‖ₑ^(2 : ℕ) := by
      have ht := ENNReal.ofReal_le_ofReal hn
      rw [ENNReal.ofReal_mul hB,ofReal_norm,ofReal_norm] at ht
      simpa only [mul_pow] using (show ‖b‖ₑ^(2 : ℕ) ≤ (ENNReal.ofReal B * ‖x.val‖ₑ)^(2 : ℕ) from ENNReal.pow_le_pow_left ht)
    exact he.trans (by
      rw [mul_assoc]
      exact _root_.mul_le_mul_right (harray c hc T hT) _)
  · intro index out
    have hLp : MemLp (fun z => chi.fn z *
        actualTranslatedOrdinaryScalar S side anchor c hc q T index out z) 2 volume := by
      apply nativeLocallyL2_compact_mul_memLp U _ chi.fn ?_
        (tsupport chi.fn) chi.compact chi.subset chi.smooth.continuous.continuousOn
        (fun z hz => image_eq_zero_of_notMem_tsupport hz)
      intro P hP hPU
      exact nativeContinuousOn_compact_memLp P hP _
        ((actualTranslatedOrdinaryScalar_contDiffOn S side anchor c hc q U
          (hUQ.trans hsub) (fun z hz => hend z (hUQ hz)) T hT index out).continuousOn.mono hPU)
    refine ⟨hLp,?_⟩
    exact (hb index out).trans
      (actualTranslatedOrdinarySmoothJetArray_cutoff_distribution S side anchor q Q hQ hsub hend
        U hUQ c hc p k T hT 0 index out chi hLp)

#print axioms actualTranslatedOrdinarySmoothJetArray_restricted_energy
#print axioms actualTranslatedOrdinarySmooth_cutoff_Bessel_energy
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinarySmoothJetEnergy
end
