import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeSlotReindex
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets
import Mathlib.MeasureTheory.Function.Holder

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- Actual native finite-slot operators on completed L2 tuples.
This fragment is source-only until its exact candidate has passed a gate. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeHodgeCompletion

open OriginalASDRegularSourcePRO002HigherHodgeRows
open OriginalASDRegularSourcePRO002HigherNativeSlotReindex

universe u

private theorem same_signed_rows_have_a_bounded_L2_action
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ι : Type) [Fintype ι] (s : Ω → ℝ)
    (hs : AEStronglyMeasurable s μ)
    (hSign : ∀ᵐ q ∂μ, s q = 1 ∨ s q = -1) :
    ∃ L : Lp (Rows ι) 2 μ →L[ℝ] Lp (Rows ι) 2 μ,
      ∀ x : Lp (Rows ι) 2 μ,
        (fun q => L x q) =ᵐ[μ] fun q => selfdualAlternatingRows ι (s q) (x q) := by
  have hsLp : MemLp s ∞ μ := memLp_top_of_bound hs 1 (by
    filter_upwards [hSign] with q hq
    rcases hq with hq | hq <;> rw [hq] <;> norm_num)
  letI : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let A := (alternatingRows ι).compLpL 2 μ
  let B := ((hodgeRows ι).comp (alternatingRows ι)).compLpL 2 μ
  let SM : ℝ →L[ℝ] Rows ι →L[ℝ] Rows ι := ContinuousLinearMap.lsmul ℝ ℝ
  let M : Lp (Rows ι) 2 μ →L[ℝ] Lp (Rows ι) 2 μ :=
    SM.holderL μ ∞ 2 2 (hsLp.toLp s)
  let L : Lp (Rows ι) 2 μ →L[ℝ] Lp (Rows ι) 2 μ :=
    (1 / 2 : ℝ) • (A + M.comp B)
  refine ⟨L, ?_⟩
  intro x
  filter_upwards [(alternatingRows ι).coeFn_compLpL x,
    ((hodgeRows ι).comp (alternatingRows ι)).coeFn_compLpL x,
    SM.coeFn_holder (r := 2) (hsLp.toLp s) (B x), hsLp.coeFn_toLp,
    Lp.coeFn_add (A x) (M (B x)),
    Lp.coeFn_smul (1 / 2 : ℝ) (A x + M (B x))] with q ha hb hm hs' hadd hsmul
  change ((1 / 2 : ℝ) • (A x + M (B x))) q = _
  rw [hsmul]
  change (1 / 2 : ℝ) • ((A x + M (B x)) q) = _
  rw [hadd]
  change (1 / 2 : ℝ) • (A x q + SM.holder 2 (hsLp.toLp s) (B x) q) = _
  rw [ha, hm, hs', hb]
  rfl

/-- The actual signed Hodge row acts boundedly on the same native L2 slot.
Only its already recovered original sign is used, with no frame alteration. -/
theorem same_native_signed_hodge_rows_have_a_bounded_L2_action
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (j : ℕ)
    (s : Ω → ℝ) (hs : AEStronglyMeasurable s μ)
    (hSign : ∀ᵐ q ∂μ, s q = 1 ∨ s q = -1) :
    ∃ L : Lp (NativeTwoJet j) 2 μ →L[ℝ] Lp (NativeTwoJet j) 2 μ,
      ∀ x : Lp (NativeTwoJet j) 2 μ,
        (fun q => L x q) =ᵐ[μ]
          fun q => sameNativeSelfdualAlternatingRows j (s q) (x q) := by
  obtain ⟨R,hR⟩ := same_signed_rows_have_a_bounded_L2_action μ (Prefix j) s hs hSign
  let E := (sameNativeTwoJetReindex j).toContinuousLinearEquiv.toContinuousLinearMap
  let E' := (sameNativeTwoJetReindex j).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L := (E'.compLpL 2 μ).comp (R.comp (E.compLpL 2 μ))
  refine ⟨L, ?_⟩
  intro x
  filter_upwards [E'.coeFn_compLpL (R (E.compLpL 2 μ x)),
    hR (E.compLpL 2 μ x), E.coeFn_compLpL x] with q hE' hR' hE
  change (E'.compLpL 2 μ (R (E.compLpL 2 μ x))) q = _
  rw [hE',hR',hE]
  rfl

abbrev NativeScalarJet (j : ℕ) :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j

/-- The scalar row contracts precisely the last two original tensor slots. -/
def sameNativePhysicalTraceLinear (j : ℕ) : NativeTwoJet j →ₗ[ℝ] NativeScalarJet j where
  toFun u := WithLp.toLp 2 (fun idx => ∑ i : Fin 4,
    u (fun t => Fin.append
      (fun d => idx.1 (Fin.cast (same_native_tensor_rank 0 j).symm (Fin.cast (Nat.add_zero j) d)))
      ![i,i] (Fin.cast (same_native_tensor_rank 2 j) t), idx.2))
  map_add' := by
    intro x y
    ext idx
    simp only [PiLp.add_apply, Pi.add_apply, Finset.sum_add_distrib] <;> rfl
  map_smul' := by
    intro a x
    ext idx
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]

def sameNativePhysicalTrace (j : ℕ) : NativeTwoJet j →L[ℝ] NativeScalarJet j :=
  (sameNativePhysicalTraceLinear j).toContinuousLinearMap

theorem sameNativePhysicalTrace_value (j : ℕ) (u : NativeTwoJet j)
    (d : Fin j → Fin 4) (c : Fin ASDDomains.coefficientDimension) :
    sameNativePhysicalTrace j u
      (fun t => d (Fin.cast (Nat.add_zero j) (Fin.cast (same_native_tensor_rank 0 j) t)),c) =
        ∑ i : Fin 4, u
          (fun t => Fin.append d ![i,i] (Fin.cast (same_native_tensor_rank 2 j) t),c) := by
  simp [sameNativePhysicalTrace, sameNativePhysicalTraceLinear]

/-- Dependent finite native jet slots are read without changing their normed
completion; this is a continuous map between the original PiLp tuples. -/
def sameFiniteNativeJetMap {ι : Type} [Fintype ι]
    {E F : ι → Type u} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (L : ∀ i, E i →L[ℝ] F i) : PiLp 2 E →L[ℝ] PiLp 2 F :=
  (PiLp.continuousLinearEquiv 2 ℝ F).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (L i).comp (PiLp.proj 2 E i))

theorem sameFiniteNativeJetMap_value {ι : Type} [Fintype ι]
    {E F : ι → Type u} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (L : ∀ i, E i →L[ℝ] F i) (x : PiLp 2 E) (i : ι) :
    sameFiniteNativeJetMap L x i = L i (x i) := rfl

/-- The exact native trace and signed self-dual rows have a bounded action on
all completed jets. Their original target-carrier membership is established
separately by the actual covariant-jet commutation formula on the dense core. -/
theorem same_native_trace_and_signed_hodge_have_a_bounded_jet_action
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (k : ℕ) (s : ASDGeometry.Complement S.completion → ℝ) (hs : AEStronglyMeasurable s S.measure)
    (hSign : ∀ᵐ q ∂S.measure, s q = 1 ∨ s q = -1),
    ∃ L : ASDDomains.JetSpace S.measure 2 k →L[ℝ]
        WithLp 2 (ASDDomains.JetSpace S.measure 0 k × ASDDomains.JetSpace S.measure 2 k),
      ∀ x : ASDDomains.JetSpace S.measure 2 k, ∀ j : Fin (k+1),
        (fun q => (WithLp.ofLp (L x)).1 j q) =ᵐ[S.measure]
          (fun q => sameNativePhysicalTrace j.val (x j q)) ∧
        (fun q => (WithLp.ofLp (L x)).2 j q) =ᵐ[S.measure]
          (fun q => sameNativeSelfdualAlternatingRows j.val (s q) (x j q)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro k s hs hSign
  choose H hH using (fun j : Fin (k+1) =>
    same_native_signed_hodge_rows_have_a_bounded_L2_action S.measure j.val s hs hSign)
  let T : ASDDomains.JetSpace S.measure 2 k →L[ℝ] ASDDomains.JetSpace S.measure 0 k :=
    sameFiniteNativeJetMap (fun j : Fin (k+1) => (sameNativePhysicalTrace j.val).compLpL 2 S.measure)
  let U : ASDDomains.JetSpace S.measure 2 k →L[ℝ] ASDDomains.JetSpace S.measure 2 k :=
    sameFiniteNativeJetMap H
  let E := WithLp.prodContinuousLinearEquiv 2 ℝ
    (ASDDomains.JetSpace S.measure 0 k) (ASDDomains.JetSpace S.measure 2 k)
  refine ⟨E.symm.toContinuousLinearMap.comp (T.prod U), ?_⟩
  intro x j
  exact ⟨(sameNativePhysicalTrace j.val).coeFn_compLpL (x j), hH j (x j)⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeHodgeCompletion

/- The actual nested-jet parent, read on the same finite native coordinates.
Source-only until separately checked. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherFirstJetShift

open OriginalASDRegularSourcePRO002HigherNativeSlotReindex

universe u

theorem same_first_jet_slot_rank (j : ℕ) :
    CovariantSobolev.tensorRank 1 (1+j) = CovariantSobolev.tensorRank 2 j := by
  rw [same_native_tensor_rank, same_native_tensor_rank]
  omega

def sameFirstJetIndexShift (j : ℕ) :
    CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 (1+j) ≃
      CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 2 j :=
  Equiv.prodCongr
    (Equiv.arrowCongr (finCongr (same_first_jet_slot_rank j)) (Equiv.refl (Fin 4)))
    (Equiv.refl (Fin ASDDomains.coefficientDimension))

/-- Re-reading a first derivative followed by j derivatives only changes the
name of the identical original slot type, by an actual linear isometry. -/
def sameFirstJetShift (j : ℕ) :
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 (1+j) ≃ₗᵢ[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 j :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (sameFirstJetIndexShift j)

theorem sameFirstJetShift_value (j : ℕ)
    (u : CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 (1+j))
    (i : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 2 j) :
    sameFirstJetShift j u i =
      u (fun t => i.1 (Fin.cast (same_first_jet_slot_rank j) t),i.2) := rfl

/-- The original nested-covariant-jet parent supplies the exact shift of the
same physical first tensor. No artificial jet or frame is introduced. -/
theorem same_actual_first_tensor_has_exact_shifted_native_jets
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    ∀ (b : ASDAdjoint.CovariantTensor S.bundle 1)
      (hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b),
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 b →
      let T : ASDAdjoint.CovariantTensor S.bundle 2 :=
        AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint b hb 1;
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T ∧
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 T ∧
      ∀ (j : ℕ) (q : P),
        sameFirstJetShift j
          (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b (1+j) q) =
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j q := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro b hb hOrb T
  have h :=
    OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets.the_original_higher_covariant_tensor_is_orbifold_smooth_and_its_nested_jets_are_the_same_original_slots
        S hGeom 1 b hb hOrb 1
  refine ⟨AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint b hb 1, h.1, ?_⟩
  intro j q
  apply PiLp.ext
  intro i
  exact (h.2 j q i).symm

/-- All weighted L2 slots of that first tensor are the same next slots of the
existing admitted original one-form, with the same scalar normalization. -/
theorem same_actual_first_tensor_inherits_every_normalized_L2_slot
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (k : ℕ)
      (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (k+1)) (ρ : P → ℝ),
      (∀ j : Fin (k+1+1), MemLp (fun q => ρ q •
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j q) 2 S.measure) →
      let T : ASDAdjoint.CovariantTensor S.bundle 2 :=
        AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint b.val.val b.val.property.1 1;
      ∀ j : Fin (k+1), MemLp (fun q => ρ q •
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j q) 2 S.measure := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro k b ρ hLp T j
  let n : Fin (k+1+1) := ⟨1+j.val, by omega⟩
  let E := (sameFirstJetShift j.val).toContinuousLinearEquiv.toContinuousLinearMap
  have hMapped := (hLp n).continuousLinearMap_comp E
  apply (memLp_congr_ae ?_).mp hMapped
  filter_upwards [] with q
  rw [map_smul]
  exact congrArg (ρ q • ·)
    ((same_actual_first_tensor_has_exact_shifted_native_jets
      S hGeom b.val.val b.val.property.1 b.property).2.2 j.val q)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherFirstJetShift
